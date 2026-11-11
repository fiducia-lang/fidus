import CoreFi.Microkit.Restart
import CoreFi.SyncOffers

/-!
# Global Composition: the glts `ζ = |||ₚ llts_p`

The global LTS composes the per-PD **llts** directly — no abstraction step in
between — over the shared global channel store `Γ` (paper §Global
Composition, Table tab:sos-compose).

The global configuration `⟨ (ρ_p, σ_p)_p , Γ ⟩` and the write-back of a step's
result are in `GlobalState.lean`. The invocation a PD is in (MK-Restart) is
MicroKit's, in `Microkit/Restart.lean`; the rules read it (`invocationState`).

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
