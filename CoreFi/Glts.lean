import CoreFi.Llts
import CoreFi.SyncOffers

/-!
# Global Composition: the glts `ζ = |||ₚ llts_p`

The global LTS composes the per-PD **llts** directly — no abstraction step in
between — over the shared global channel store `Γ` (paper §Global
Composition, Table tab:sos-compose).

## Global configuration (def:global-store, def:global-lts)

`⟨ (ρ_p, σ_p)_p , Γ ⟩` — each PD contributes a process term and local store;
the channel-buffer view `γ_p` is **not stored**: it is `Γ` at the moment a
step runs (`localStateOf`), and the step's result view is written back as the
new `Γ` (`setLocalFrom`). (G-Coh) therefore holds by construction.

## Rules

* **Ileave** — lift *any* local step of one PD: a computation event, or an
  asynchronous Send/Loss/Recv (the buffer logic is already discharged in the
  local rule over the view `Γ`). The global label erases the guard and
  qualifies a computation event by its PD (`liftLabel`), so the per-PD
  alphabets are disjoint as the paper assumes. Sync channels have no buffer
  entry in `Γ` (`GammaBufWf`), so the local Send/Recv rules cannot fire for
  them — sync rendezvous is `G-Sync`'s alone.
* **G-Sync** — synchronous rendezvous: both endpoints of a declared sync
  channel offer the send and the receive at their enabled frontier, matched
  on the *terms* (`SendOffer`/`RecvOffer`, `SyncOffers.lean`); label `c.v`;
  `Γ` unchanged.

Computation events are labels of the glts, not hidden behind `τ`: the paper's
Σ_g has no silent event. The label constructor `GlobalLabel.tau` exists only
for the *alts-composed* glts of `AltsGlts.lean` (the archived line, branch
`alts-glts`), which the direct composition never emits.
-/

namespace CoreFi

open Cslib

-- ───────────────────────────────────────────────────────────────────
-- Global channel store Γ
-- ───────────────────────────────────────────────────────────────────

/-- Global channel-buffer state `Γ : ChanId ⇀ Val*` (async channels only;
    sync channels are not in the domain). Reuses the local `ChanView` type. -/
abbrev ChanState := ChanView

-- ───────────────────────────────────────────────────────────────────
-- Global configuration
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
    and store, and set the global `Γ` to the step's result view (`Γ ⊕ γ'^p` in
    the paper: `Γ` with the touched channel updated for a channel step;
    unchanged for a computation step). -/
def GlobalState.setLocalFrom (gs : GlobalState) (p : PDId) (sp' : LocalState) :
    GlobalState :=
  { proc  := fun p' => if p' = p then sp'.proc  else gs.proc p',
    store := fun p' => if p' = p then sp'.store else gs.store p',
    chan  := sp'.view }

-- ── Write-back algebra ───────────────────────────────────────────────

theorem GlobalState.setLocalFrom_proc_self (gs : GlobalState) (p : PDId)
    (sp' : LocalState) : (gs.setLocalFrom p sp').proc p = sp'.proc := by
  simp [GlobalState.setLocalFrom]

theorem GlobalState.setLocalFrom_proc_ne (gs : GlobalState) {p q : PDId}
    (sp' : LocalState) (hqp : q ≠ p) :
    (gs.setLocalFrom p sp').proc q = gs.proc q := by
  simp [GlobalState.setLocalFrom, hqp]

/-- Reading back a written local state returns it (proc/store by the if-true
    branch; the view is exactly the written-back `Γ`). -/
@[simp] theorem GlobalState.localStateOf_setLocalFrom_self
    (gs : GlobalState) (p : PDId) (sp' : LocalState) :
    (gs.setLocalFrom p sp').localStateOf p = sp' := by
  simp [GlobalState.setLocalFrom, GlobalState.localStateOf]

/-- Two consecutive write-backs at the same PD collapse to the last one. -/
theorem GlobalState.setLocalFrom_setLocalFrom_self
    (gs : GlobalState) (p : PDId) (s₁ s₂ : LocalState) :
    (gs.setLocalFrom p s₁).setLocalFrom p s₂ = gs.setLocalFrom p s₂ := by
  simp only [GlobalState.setLocalFrom]
  congr 1 <;> funext p' <;> by_cases h : p' = p <;> simp [h]

/-- Writing back the local state just read is the identity (in particular the
    view read out is exactly `Γ`, which is then written back unchanged). -/
theorem GlobalState.setLocalFrom_localStateOf_self
    (gs : GlobalState) (p : PDId) :
    gs.setLocalFrom p (gs.localStateOf p) = gs := by
  cases gs with
  | mk proc store chan =>
      simp only [GlobalState.setLocalFrom, GlobalState.localStateOf]
      congr 1 <;> funext p' <;> by_cases h : p' = p <;> simp [h]

-- ───────────────────────────────────────────────────────────────────
-- Global labels Σ_g and the local→global label lift
-- ───────────────────────────────────────────────────────────────────

/-- Global event alphabet `Σ_g` (def:global-lts): the local events of every
    PD — computation events qualified by their PD, asynchronous channel
    events — and the synchronous rendezvous labels `c.v`.

    `tau` is **not** in the paper's Σ_g and is never emitted by `GlobalTr`; it
    is retained only for the alts-composed glts (`AltsGlts.lean`). -/
inductive GlobalLabel : Type where
  | tau                          : GlobalLabel
  | comp (p : PDId) (a : Var)    : GlobalLabel
  | send (c : ChanId) (v : Val)  : GlobalLabel
  | recv (c : ChanId) (v : Val)  : GlobalLabel
  | sync (c : ChanId) (v : Val)  : GlobalLabel
  deriving DecidableEq, Repr

/-- Guard merge does not change the base event. -/
@[simp] theorem gmerge_base (b : BExpr) (l : LocalLabel) :
    (gmerge b l).base = l.base := by
  cases l <;> rfl

/-- Lift a local label of PD `p` to `Σ_g`: the guard is erased (a guard is an
    execution-time constraint, not an observable) and a computation event is
    qualified by the PD that fired it. -/
def liftLabel (p : PDId) (l : LocalLabel) : GlobalLabel :=
  match l.base with
  | .comp a   => .comp p a
  | .send c v => .send c v
  | .recv c v => .recv c v

@[simp] theorem liftLabel_gmerge (p : PDId) (b : BExpr) (l : LocalLabel) :
    liftLabel p (gmerge b l) = liftLabel p l := by
  simp [liftLabel, gmerge_base]

@[simp] theorem liftLabel_ev_comp (p : PDId) (a : Var) :
    liftLabel p (.ev (.comp a)) = .comp p a := rfl
@[simp] theorem liftLabel_ev_send (p : PDId) (c : ChanId) (v : Val) :
    liftLabel p (.ev (.send c v)) = .send c v := rfl
@[simp] theorem liftLabel_ev_recv (p : PDId) (c : ChanId) (v : Val) :
    liftLabel p (.ev (.recv c v)) = .recv c v := rfl
@[simp] theorem liftLabel_gev_comp (p : PDId) (b : BExpr) (a : Var) :
    liftLabel p (.gev b (.comp a)) = .comp p a := rfl
@[simp] theorem liftLabel_gev_send (p : PDId) (b : BExpr) (c : ChanId) (v : Val) :
    liftLabel p (.gev b (.send c v)) = .send c v := rfl
@[simp] theorem liftLabel_gev_recv (p : PDId) (b : BExpr) (c : ChanId) (v : Val) :
    liftLabel p (.gev b (.recv c v)) = .recv c v := rfl

/-- The lift never produces `tau` or a rendezvous label. -/
theorem liftLabel_ne_tau (p : PDId) (l : LocalLabel) : liftLabel p l ≠ .tau := by
  rcases l with ℓ | ⟨b, ℓ⟩ <;> rcases ℓ with a | ⟨c, v⟩ | ⟨c, v⟩ <;> simp [liftLabel, LocalLabel.base]

theorem liftLabel_ne_sync (p : PDId) (l : LocalLabel) (c : ChanId) (v : Val) :
    liftLabel p l ≠ .sync c v := by
  rcases l with ℓ | ⟨b, ℓ⟩ <;> rcases ℓ with a | ⟨c', v'⟩ | ⟨c', v'⟩ <;>
    simp [liftLabel, LocalLabel.base]

/-- Inversion of the lift on each label shape. -/
theorem liftLabel_eq_comp {p q : PDId} {l : LocalLabel} {a : Var}
    (h : liftLabel p l = .comp q a) : p = q ∧ l.base = .comp a := by
  rcases l with ℓ | ⟨b, ℓ⟩ <;> rcases ℓ with a' | ⟨c, v⟩ | ⟨c, v⟩ <;>
    simp_all [liftLabel, LocalLabel.base]

theorem liftLabel_eq_send {p : PDId} {l : LocalLabel} {c : ChanId} {v : Val}
    (h : liftLabel p l = .send c v) : l.base = .send c v := by
  rcases l with ℓ | ⟨b, ℓ⟩ <;> rcases ℓ with a' | ⟨c', v'⟩ | ⟨c', v'⟩ <;>
    simp_all [liftLabel, LocalLabel.base]

theorem liftLabel_eq_recv {p : PDId} {l : LocalLabel} {c : ChanId} {v : Val}
    (h : liftLabel p l = .recv c v) : l.base = .recv c v := by
  rcases l with ℓ | ⟨b, ℓ⟩ <;> rcases ℓ with a' | ⟨c', v'⟩ | ⟨c', v'⟩ <;>
    simp_all [liftLabel, LocalLabel.base]

-- ───────────────────────────────────────────────────────────────────
-- Global transition relation (Table tab:sos-compose)
-- ───────────────────────────────────────────────────────────────────

/-- Global transition relation `GlobalTr prog env gs α gs'`, composing the
    llts of each PD directly. Capacities come from the channel declarations
    (`prog.capacity`); `env` gives meaning to external calls. -/
inductive GlobalTr (prog : Program) (env : FnEnv) :
    GlobalState → GlobalLabel → GlobalState → Prop where

  /-- **Ileave**: lift any local step of one PD, read against the current `Γ`;
      the result view is written back, the guard is erased from the label and
      a computation event is qualified by its PD. -/
  | ileave {p : PDId} {l : LocalLabel} {sp' : LocalState} {gs : GlobalState}
      (h : LocalTr env prog.capacity (gs.localStateOf p) l sp') :
      GlobalTr prog env gs (liftLabel p l) (gs.setLocalFrom p sp')

  /-- **G-Sync**: synchronous rendezvous. Both endpoints of a declared sync
      channel simultaneously offer the send and the receive — readiness is
      matched on the *terms* (`SendOffer`/`RecvOffer`), since sync channels
      have no buffer (`c ∉ dom Γ`). The label is the rendezvous event `c.v`;
      `Γ` is unchanged (offers preserve the view). -/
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
/-- CSLib's silent label for `GlobalLabel`. Only the alts-composed glts
    (`AltsGlts.lean`) ever emits it; the direct composition has no silent
    step. -/
instance : HasTau GlobalLabel := ⟨.tau⟩

/-- A local step of any PD is a global transition. -/
theorem globalTr_of_localTr {prog : Program} {env : FnEnv} {gs : GlobalState}
    {p : PDId} {l : LocalLabel} {sp' : LocalState}
    (h : LocalTr env prog.capacity (gs.localStateOf p) l sp') :
    GlobalTr prog env gs (liftLabel p l) (gs.setLocalFrom p sp') :=
  .ileave h

-- ───────────────────────────────────────────────────────────────────
-- Initial configuration and reachability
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

end CoreFi
