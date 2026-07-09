import CoreFi.Alts
import CoreFi.SyncOffers

/-!
# §5.4.3 Global LTS (glts)

The global LTS `ζ = |||ₚ A_p` composes the per-PD *alts* (§5.4.2) over a shared
global channel store `Γ`, reconstructed on the new local layer.

## Global state (def:global-store, def:global-lts)

`⟨ (ρ_p, σ_p)_p , Γ ⟩` — each PD contributes a process term and local store
(the paper's `s_p = ⟨ρ_p, σ_p⟩`); the channel-buffer view `γ_p` is **not stored**.

## Γ as each PD's view — G-Coh by construction

A local channel step touches only a channel `c` of which the PD is an endpoint,
where `γ_p(c) = Γ(c)` (G-Coh). So running a PD's alts step with `view := Γ`
gives the identical result on `c`, and the result's view is `Γ` with `c`
updated. Consequently:

* (G-Coh) holds *by construction* — `γ_p` is never stored, it is `Γ` at the
  moment a step runs;
* `AltsTr` is reused verbatim — no buffer logic is re-derived globally;
* the **Send/Loss split lives in the local rule** (`LocalTr.evtSend`/`evtLoss`
  already carry the capacity check over the view), so a single `gIleave` rule
  lifts whatever the local rule decided — no separate send/loss/recv
  constructors;
* **sync channels need no global buffer machinery here**: they are `∉ dom(Γ)`
  (invariant `GammaBufWf`, `Invariants.lean`), so `LocalTr.evtSend`/`evtRecv`, whose premises demand
  `view.lookup c = some …`, cannot fire for a sync channel — it has no buffer
  entry. Sync rendezvous is therefore left entirely to `G-Sync`, deferred to a
  follow-up PR (it needs a structural sync-readiness predicate). This module
  was the **asynchronous** fragment: `G-Tau` and `G-Ileave`; `G-Sync` (below)
  completes the paper's rule set, with readiness matched on the endpoint terms
  via the `SendOffer`/`RecvOffer` relations of `SyncOffers.lean`. The
  sync-aware `WellTyped` discipline has landed: bodies may use declared
  channels of either kind (the async-scoping `chanUsageAsync` field is gone),
  Wf2's dependency graph carries the sync sender→receiver edges, Wf3 gains
  the `DefaultsSyncFree` clause (no sync events under default branches — see
  the Ext-Default/sync tension in `Sync.lean`'s header), and `DeadlockFree`
  treats a bufferless sync send-offer as a genuine waiting state.

## Rules (paper Table tab:sos-compose)

* **G-Tau** — lift a silent alts step (`τ̂` or `[b]τ̂`) of one PD; `Γ` unchanged.
* **G-Ileave** — lift a channel alts step of one PD; `Γ ←` the step's result
  view. The global label erases the guard (`glabel`).
* **G-Sync** — sync rendezvous: both endpoints' offers matched on a declared
  sync channel, label `c.v`, `Γ` unchanged.

No `G-Restart`: removed with the merged recursive handler (DD-1); the
grammar-derived loop `μX.(ρ_notified; X)` means a PD never reaches a terminal
state to restart from. The initial process is `pd.handler`, not `pd.init`.
-/

namespace CoreFi

open Cslib

-- ───────────────────────────────────────────────────────────────────
-- §5.4.1  Global channel store Γ
-- ───────────────────────────────────────────────────────────────────

/-- Global channel-buffer state `Γ : ChanId ⇀ Val*` (async channels only;
    sync channels are not in the domain). Reuses the local `ChanView` type. -/
abbrev ChanState := ChanView

-- ───────────────────────────────────────────────────────────────────
-- §5.4  Global configuration
-- ───────────────────────────────────────────────────────────────────

/-- Global configuration `⟨ (ρ_p, σ_p)_p , Γ ⟩`. The per-PD channel view is not
    stored; it is `Γ` when a step runs (G-Coh by construction). -/
structure GlobalState where
  proc  : PDId → Proc
  store : PDId → LocalStore
  chan  : ChanState

/-- The local state of PD `p`, synthesised with `Γ` as its channel view. -/
def GlobalState.localStateOf (gs : GlobalState) (p : PDId) : LocalState :=
  ⟨gs.proc p, gs.store p, gs.chan⟩

/-- Write back a local step's result `sp' = ⟨ρ', σ', Γ'⟩`: update `p`'s process
    and store, and set the global `Γ` to the step's result view (`Γ` with the
    touched channel updated for a channel step; unchanged for a `τ̂` step). -/
def GlobalState.setLocalFrom (gs : GlobalState) (p : PDId) (sp' : LocalState) :
    GlobalState :=
  { proc  := fun p' => if p' = p then sp'.proc  else gs.proc p',
    store := fun p' => if p' = p then sp'.store else gs.store p',
    chan  := sp'.view }

theorem GlobalState.setLocalFrom_proc_self (gs : GlobalState) (p : PDId)
    (sp' : LocalState) : (gs.setLocalFrom p sp').proc p = sp'.proc := by
  simp [GlobalState.setLocalFrom]

theorem GlobalState.setLocalFrom_proc_ne (gs : GlobalState) {p q : PDId}
    (sp' : LocalState) (hqp : q ≠ p) :
    (gs.setLocalFrom p sp').proc q = gs.proc q := by
  simp [GlobalState.setLocalFrom, hqp]

-- ───────────────────────────────────────────────────────────────────
-- §5.4.3  Global labels and the alts→global projection
-- ───────────────────────────────────────────────────────────────────

/-- Global event alphabet `Σ_g ∪ {τ}` (def:global-lts): silent, asynchronous
    channel events, and synchronous rendezvous `c.v` (the last produced only by
    the deferred `G-Sync`). -/
inductive GlobalLabel : Type where
  | tau                          : GlobalLabel
  | send (c : ChanId) (v : Val)  : GlobalLabel
  | recv (c : ChanId) (v : Val)  : GlobalLabel
  | sync (c : ChanId) (v : Val)  : GlobalLabel
  deriving DecidableEq, Repr

/-- Project an alts label to the global alphabet, erasing guards (Σ_g carries no
    guards — §5.4.2 trace remark). Silent labels map to `τ`. -/
def glabel : AltsLabel → GlobalLabel
  | .tau                => .tau
  | .gtau _             => .tau
  | .ev  (.send c v)    => .send c v
  | .gev _ (.send c v)  => .send c v
  | .ev  (.recv c v)    => .recv c v
  | .gev _ (.recv c v)  => .recv c v
  | .ev  (.comp _)      => .tau   -- unreachable in the alts (comp is hidden); total
  | .gev _ (.comp _)    => .tau

-- ───────────────────────────────────────────────────────────────────
-- §5.4.3  Global transition relation (asynchronous fragment)
-- ───────────────────────────────────────────────────────────────────

/-- Global transition relation `GlobalTr prog env gs α gs'`, composing the alts
    of each PD. Capacities come from the channel declarations
    (`prog.capacity`); `env` gives meaning to external calls. Two rules here
    (the asynchronous fragment); `G-Sync` is a deferred follow-up. -/
inductive GlobalTr (prog : Program) (env : FnEnv) :
    GlobalState → GlobalLabel → GlobalState → Prop where

  /-- **G-Tau**: lift a silent alts step (`τ̂` / `[b]τ̂`) of one PD. `Γ` unchanged
      (a `τ̂` step never writes a buffer), emitted as the global silent label. -/
  | gTau {p : PDId} {lab : AltsLabel} {sp' : LocalState} {gs : GlobalState}
      (hsil : lab.silent)
      (h : AltsTr env prog.capacity (gs.localStateOf p) lab sp') :
      GlobalTr prog env gs .tau (gs.setLocalFrom p sp')

  /-- **G-Ileave**: lift a channel alts step of one PD (Send/Loss/Recv, with the
      buffer logic already discharged in the local rule over the view `Γ`). The
      global label erases the guard. Only async channels can produce such a step,
      since sync channels have no buffer entry in `Γ`. -/
  | gIleave {p : PDId} {lab : AltsLabel} {sp' : LocalState} {gs : GlobalState}
      (hchan : lab.isChan)
      (h : AltsTr env prog.capacity (gs.localStateOf p) lab sp') :
      GlobalTr prog env gs (glabel lab) (gs.setLocalFrom p sp')

  /-- **G-Sync**: synchronous rendezvous. Both endpoints of a declared sync
      channel simultaneously offer the send and the receive — readiness is
      matched on the *terms* (`SendOffer`/`RecvOffer`, `SyncOffers.lean`),
      since sync channels have no buffer (`c ∉ dom Γ`). The label is the
      rendezvous event `c.v`; `Γ` is unchanged (offers preserve the view). -/
  | gSync {c : ChanId} {ch : Chan} {v : Val} {ss' sr' : LocalState}
      {gs : GlobalState}
      (hch : prog.chanDecl.lookup c = some ch) (hkind : ch.kind = .sync)
      (hΓ : gs.chan.lookup c = none)
      (hne : ch.sender ≠ ch.receiver)
      (hs : SendOffer env prog.capacity (gs.localStateOf ch.sender) c v ss')
      (hr : RecvOffer env prog.capacity (gs.localStateOf ch.receiver) c v sr') :
      GlobalTr prog env gs (.sync c v)
        ((gs.setLocalFrom ch.sender ss').setLocalFrom ch.receiver sr')

open Cslib in
/-- The glts as a CSLib `LTS`. -/
def globalLTS (prog : Program) (env : FnEnv) : LTS GlobalState GlobalLabel :=
  ⟨GlobalTr prog env⟩

open Cslib in
/-- `τ` is the silent label of the glts. -/
instance : HasTau GlobalLabel := ⟨.tau⟩

-- ───────────────────────────────────────────────────────────────────
-- §5.4  Initial configuration and reachability
-- ───────────────────────────────────────────────────────────────────

/-- Post-constructor local stores, one per PD (the store after `init` runs). -/
abbrev InitStoreFn := PDId → LocalStore

/-- Initial global configuration: each PD runs its grammar-derived handler
    `pd.handler = μX.(ρ_notified; X)` over its post-constructor store; channel
    buffers start at `Γ₀` (possibly non-empty if constructors enqueue). -/
def initGlobalState (prog : Program) (initStore : InitStoreFn) (Γ₀ : ChanState) :
    GlobalState where
  proc  := fun p => match prog.pdDecl.lookup p with
                    | some pd => pd.handler
                    | none    => .skip
  store := initStore
  chan  := Γ₀

/-- Reachability of `gs` from the initial configuration. -/
def Reachable (prog : Program) (env : FnEnv) (gs₀ gs : GlobalState) : Prop :=
  ∃ μs, (globalLTS prog env).MTr gs₀ μs gs

/-!
## Deferred obligations (follow-up PRs)

The channel-store well-formedness invariant — a channel has a buffer iff it
is asynchronous, which is what confines the local `Send`/`Recv` rules to
async channels — is `GammaBufWf` (`Invariants.lean`), preserved by every
global rule (`Preservation.lean`).

* **`cor:composition-refinement`** (`|||p ⊑_T |||A_p`): parameterise this
  composition over the per-PD step relation and instantiate on llts and alts.
-/

end CoreFi
