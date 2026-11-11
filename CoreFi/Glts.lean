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
step runs (`invocationState`), and the step's result view is written back as the
new `Γ` (`setLocalFrom`). (G-Coh) therefore holds by construction.

## Invocations (MK-Restart)

A PD's process is the residual of its current invocation of `notified`. When
that residual is `terminated` the PD has returned to the kernel, and its next
step is the first step of a fresh run of its body (`GlobalState.invocation`):
the kernel's re-invocation, folded into the next event as Σ_g has no silent
label. Initially every PD is parked this way, its residual `Skip`.

## Rules

* **Ileave** — lift *any* local step of one PD's invocation: a computation event, or an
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
Σ_g has no silent event, and neither has `GlobalLabel`.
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

/-- The notified body of PD `p`, or `Skip` if undeclared. -/
def bodyOf (prog : Program) (p : PDId) : Proc :=
  (prog.orchestrations.lookup p).map (·.notifiedBody) |>.getD .skip

open Classical in
/-- **MK-Restart.** The invocation PD `p` is in: its residual, or — when that
    has terminated, the PD having returned to the kernel — a fresh run of its
    notified body. The restart is no step of its own (Σ_g has no silent
    label): it is folded into the next step of the fresh body, as the kernel
    folds the re-invocation into the next notification. -/
noncomputable def GlobalState.invocation (prog : Program) (gs : GlobalState) (p : PDId) : Proc :=
  if terminated prog.capacity (gs.store p) gs.chan (gs.proc p) then bodyOf prog p
  else gs.proc p

/-- The local state of `p`'s invocation, with `Γ` as its channel view. -/
noncomputable def GlobalState.invocationState (prog : Program) (gs : GlobalState) (p : PDId) :
    LocalState :=
  ⟨gs.invocation prog p, gs.store p, gs.chan⟩

theorem GlobalState.invocation_of_terminated {prog : Program} {gs : GlobalState} {p : PDId}
    (ht : terminated prog.capacity (gs.store p) gs.chan (gs.proc p)) :
    gs.invocation prog p = bodyOf prog p := by
  simp [GlobalState.invocation, ht]

theorem GlobalState.invocation_of_not_terminated {prog : Program} {gs : GlobalState} {p : PDId}
    (ht : ¬ terminated prog.capacity (gs.store p) gs.chan (gs.proc p)) :
    gs.invocation prog p = gs.proc p := by
  simp [GlobalState.invocation, ht]

/-- The two shapes of an invocation. -/
theorem GlobalState.invocation_cases (prog : Program) (gs : GlobalState) (p : PDId) :
    (terminated prog.capacity (gs.store p) gs.chan (gs.proc p) ∧
      gs.invocation prog p = bodyOf prog p) ∨
    (¬ terminated prog.capacity (gs.store p) gs.chan (gs.proc p) ∧
      gs.invocation prog p = gs.proc p) := by
  by_cases ht : terminated prog.capacity (gs.store p) gs.chan (gs.proc p)
  · exact Or.inl ⟨ht, gs.invocation_of_terminated ht⟩
  · exact Or.inr ⟨ht, gs.invocation_of_not_terminated ht⟩

/-- An invocation is never terminated once the body is not: a terminated
    residual restarts. -/
theorem GlobalState.invocation_not_terminated {prog : Program} {gs : GlobalState} {p : PDId}
    (hbody : ¬ terminated prog.capacity (gs.store p) gs.chan (bodyOf prog p)) :
    ¬ terminated prog.capacity (gs.store p) gs.chan (gs.invocation prog p) := by
  rcases gs.invocation_cases prog p with ⟨_, h⟩ | ⟨ht, h⟩ <;> rw [h]
  · exact hbody
  · exact ht

@[simp] theorem GlobalState.invocationState_proc (prog : Program) (gs : GlobalState) (p : PDId) :
    (gs.invocationState prog p).proc = gs.invocation prog p := rfl
@[simp] theorem GlobalState.invocationState_store (prog : Program) (gs : GlobalState) (p : PDId) :
    (gs.invocationState prog p).store = gs.store p := rfl
@[simp] theorem GlobalState.invocationState_view (prog : Program) (gs : GlobalState) (p : PDId) :
    (gs.invocationState prog p).view = gs.chan := rfl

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
    events — and the synchronous rendezvous labels `c.v`. No silent label. -/
inductive GlobalLabel : Type where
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

@[simp] theorem liftLabel_evt_comp (p : PDId) (a : Var) :
    liftLabel p (.evt (.comp a)) = .comp p a := rfl
@[simp] theorem liftLabel_evt_send (p : PDId) (c : ChanId) (v : Val) :
    liftLabel p (.evt (.send c v)) = .send c v := rfl
@[simp] theorem liftLabel_evt_recv (p : PDId) (c : ChanId) (v : Val) :
    liftLabel p (.evt (.recv c v)) = .recv c v := rfl
@[simp] theorem liftLabel_gevt_comp (p : PDId) (b : BExpr) (a : Var) :
    liftLabel p (.gevt b (.comp a)) = .comp p a := rfl
@[simp] theorem liftLabel_gevt_send (p : PDId) (b : BExpr) (c : ChanId) (v : Val) :
    liftLabel p (.gevt b (.send c v)) = .send c v := rfl
@[simp] theorem liftLabel_gevt_recv (p : PDId) (b : BExpr) (c : ChanId) (v : Val) :
    liftLabel p (.gevt b (.recv c v)) = .recv c v := rfl

/-- The lift never produces a rendezvous label. -/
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

  /-- **Ileave**: lift any local step of one PD's invocation, read against the
      current `Γ`; the result view is written back, the guard is erased from
      the label and a computation event is qualified by its PD. With the
      invocation of a terminated residual being a fresh body, this is also
      MK-Restart. -/
  | ileave {p : PDId} {l : LocalLabel} {sp' : LocalState} {gs : GlobalState}
      (h : LocalTr env prog.capacity (gs.invocationState prog p) l sp') :
      GlobalTr prog env gs (liftLabel p l) (gs.setLocalFrom p sp')

  /-- **G-Sync**: synchronous rendezvous. Both endpoints of a declared sync
      channel simultaneously offer the send and the receive — readiness is
      matched on the *terms* (`SendOffer`/`RecvOffer`), since sync channels
      have no buffer (`c ∉ dom Γ`). The label is the rendezvous event `c.v`;
      `Γ` is unchanged (offers preserve the view). A parked PD offers what
      its fresh body offers (its invocation). -/
  | gSync {c : ChanId} {ch : Chan} {v : Val} {ss' sr' : LocalState}
      {gs : GlobalState}
      (hch : prog.channels.lookup c = some ch) (hkind : ch.kind = .sync)
      (hΓ : gs.chan.lookup c = none)
      (hne : ch.sender ≠ ch.receiver)
      (hs : SendOffer env prog.capacity (gs.invocationState prog ch.sender) c v ss')
      (hr : RecvOffer env prog.capacity (gs.invocationState prog ch.receiver) c v sr') :
      GlobalTr prog env gs (.sync c v)
        ((gs.setLocalFrom ch.sender ss').setLocalFrom ch.receiver sr')

open Cslib in
/-- The glts as a CSLib `LTS`. -/
def globalLTS (prog : Program) (env : FnEnv) : LTS GlobalState GlobalLabel :=
  ⟨GlobalTr prog env⟩

/-- A local step of any PD's invocation is a global transition. -/
theorem globalTr_of_localTr {prog : Program} {env : FnEnv} {gs : GlobalState}
    {p : PDId} {l : LocalLabel} {sp' : LocalState}
    (h : LocalTr env prog.capacity (gs.invocationState prog p) l sp') :
    GlobalTr prog env gs (liftLabel p l) (gs.setLocalFrom p sp') :=
  .ileave h

-- ───────────────────────────────────────────────────────────────────
-- Initial configuration and reachability
-- ───────────────────────────────────────────────────────────────────

/-- Post-constructor local stores, one per PD (the store after `init` runs). -/
abbrev InitStoreFn := PDId → LocalStore

/-- Initial global configuration: every PD is parked, its residual `Skip`,
    so its first step is its body's (MK-Restart); the stores are the
    post-constructor ones and channel buffers start at `Γ₀` (possibly
    non-empty if constructors enqueue). -/
def initGlobalState (initStore : InitStoreFn) (Γ₀ : ChanState) : GlobalState where
  proc  := fun _ => .skip
  store := initStore
  chan  := Γ₀

/-- Reachability of `gs` from the initial configuration. -/
def Reachable (prog : Program) (env : FnEnv) (gs₀ gs : GlobalState) : Prop :=
  ∃ μs, (globalLTS prog env).MTr gs₀ μs gs

end CoreFi
