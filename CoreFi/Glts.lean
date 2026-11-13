module

public import CoreFi.Microkit.PPCall
public import CoreFi.SyncOffers

/-!
# Global Composition: the glts `ζ = |||ₚ llts_p`

The global LTS composes the per-PD **llts** directly — no abstraction step in
between — over the shared global channel store `Γ` (paper §Global
Composition, Table tab:sos-compose).

The global configuration `⟨ (ρ_p, σ_p)_p , Γ ⟩` and the write-back of a step's
result are in `GlobalState.lean`. Two things the rules read are MicroKit's:
the invocation a PD is in and when a run is over (HandlerLoop,
`Microkit/Scheduler.lean`), and what a PD's thread runs when a send on a
sync channel is a protected procedure call (`Microkit/PPCall.lean`).

## Rules

* **Ileave** — lift *any* local step of what one PD's thread runs: its own
  invocation, or the `protected` of the PD it is calling. A computation
  event, or an asynchronous Send/Loss/Recv (the buffer logic is already
  discharged in the local rule over the view `Γ`). The global label erases
  the guard and qualifies a computation event by the PD whose code ran
  (`liftLabel`), so the per-PD alphabets are disjoint as the paper assumes.
  Sync channels have no buffer entry in `Γ` (`GammaBufWf`), so the local
  Send/Recv rules cannot fire for them — a sync event is `G-Sync`'s alone.
* **G-Sync** — a protected procedure call on a declared sync channel: a
  thread running the sender's code offers the send, the receiver is idle,
  and its `protected` body offers the receive, matched on the *terms*
  (`SendOffer`/`RecvOffer`, `SyncOffers.lean`); label `c.v`; `Γ` unchanged.
  The thread enters the receiver's `protected`, and the sender's code waits
  below it until that run is over.

Every step settles (`GlobalState.settle`): the runs that are over are
recorded. A `notified` residual whose run is over is reset to `Skip`, and
the calls whose run is over are dropped, so neither the return of
`notified` to the kernel nor the return of a call has a label of its own.

Computation events are labels of the glts, not hidden behind `τ`: the paper's
Σ_g has no silent event, and neither has `GlobalLabel`.
-/

@[expose] public section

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

  /-- **Ileave**: lift any local step of what PD `p`'s thread runs, read
      against the current `Γ`; the result is written back, the guard is
      erased from the label and a computation event is qualified by the PD
      whose code ran. With the invocation of a PD in its event loop being
      a fresh body, this is also HandlerLoop. -/
  | ileave {p : PDId} {l : LocalLabel} {sp' : LocalState} {gs : GlobalState}
      (hruns : gs.runs p)
      (h : LocalTr env prog.capacity (gs.runState prog p) l sp') :
      GlobalTr prog env gs (liftLabel (gs.runner p) l) ((gs.setRun p sp').settle prog)

  /-- **G-Sync**: a protected procedure call. PD `p`'s thread runs the code
      of the sender of a declared sync channel, and that code offers the
      send; the receiver is idle, and its `protected` body offers the
      receive — readiness is matched on the *terms*
      (`SendOffer`/`RecvOffer`), since sync channels have no buffer
      (`c ∉ dom Γ`). The label is the event `c.v`; `Γ` is unchanged (offers
      preserve the view). The thread enters the receiver's `protected`. -/
  | gSync {c : ChanId} {ch : Chan} {v : Val} {p : PDId} {ss' sr' : LocalState}
      {gs : GlobalState}
      (hch : prog.channels.lookup c = some ch) (hkind : ch.kind = .sync)
      (hΓ : gs.chan.lookup c = none)
      (hne : ch.sender ≠ ch.receiver)
      (hruns : gs.runs p) (hsender : gs.runner p = ch.sender)
      (hidle : gs.idle prog ch.receiver)
      (hs : SendOffer env prog.capacity (gs.runState prog p) c v ss')
      (hr : RecvOffer env prog.capacity
        ⟨protectedOf prog ch.receiver, gs.store ch.receiver, gs.chan⟩ c v sr') :
      GlobalTr prog env gs (.sync c v)
        (((gs.setRun p ss').enter p ch.receiver sr').settle prog)

open Cslib in
/-- The glts as a CSLib `LTS`. -/
def globalLTS (prog : Program) (env : FnEnv) : LTS GlobalState GlobalLabel :=
  ⟨GlobalTr prog env⟩

/-- A local step of what a PD's thread runs is a global transition. -/
theorem globalTr_of_localTr {prog : Program} {env : FnEnv} {gs : GlobalState}
    {p : PDId} {l : LocalLabel} {sp' : LocalState} (hruns : gs.runs p)
    (h : LocalTr env prog.capacity (gs.runState prog p) l sp') :
    GlobalTr prog env gs (liftLabel (gs.runner p) l) ((gs.setRun p sp').settle prog) :=
  .ileave hruns h

/-- With no call in progress, a step of a PD's invocation is a step of the
    glts: the thread runs its own `notified`. -/
theorem GlobalTr.of_invocation {prog : Program} {env : FnEnv} {gs : GlobalState}
    {p : PDId} {l : LocalLabel} {sp' : LocalState} (hcalls : ∀ q, gs.calls q = [])
    (h : LocalTr env prog.capacity (gs.invocationState prog p) l sp') :
    GlobalTr prog env gs (liftLabel p l) ((gs.setLocalFrom p sp').settle prog) := by
  have hstep := GlobalTr.ileave (prog := prog) (env := env) (gs := gs) (p := p) (l := l)
    (sp' := sp') (fun _ ⟨q, f, hf, _⟩ => by rw [hcalls q] at hf; simp at hf)
    (by rw [GlobalState.runState_of_nil (hcalls p)]; exact h)
  rwa [GlobalState.runner_of_nil (hcalls p), GlobalState.setRun_of_nil (hcalls p)] at hstep

-- ───────────────────────────────────────────────────────────────────
-- Reachability
-- ───────────────────────────────────────────────────────────────────

/-- Reachability of `gs` from the initial configuration. -/
def Reachable (prog : Program) (env : FnEnv) (gs₀ gs : GlobalState) : Prop :=
  ∃ μs, (globalLTS prog env).MTr gs₀ μs gs

end CoreFi
