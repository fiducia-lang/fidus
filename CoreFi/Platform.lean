module

public import CoreFi.GlobalState

/-!
# What the glts needs of a platform

The glts (`Glts.lean`) composes the PDs' local LTSs. Two things it reads are
not the calculus's but the platform's, so it takes them as interfaces, as a
program takes a trait: a platform is a type `π`, and its instances of these
classes are its implementation. MicroKit's are in `Microkit/`
(`Scheduler.lean`, `PPCall.lean`), and `GlobalTr MicroKit` is the glts on
MicroKit.

* `HandlerLoop π`: what a PD runs (its `invocation`), and what is left of the
  runs after a step (`settle`: the runs that are over are recorded).
* `Rendezvous π`: which body of a sync channel's receiver answers the
  rendezvous (`body`), and when the receiver can take it (`ready`).

The classes carry no laws. The theorems are proved for MicroKit's instances;
laws come when a second platform does.
-/

@[expose] public section

namespace CoreFi

/-- **The handler loop**: what a PD runs, and the end of its runs. -/
class HandlerLoop (π : Type) where
  /-- The run PD `p` is in. -/
  invocation : Program → GlobalState → PDId → Proc
  /-- What is left after a step: the runs that are over are recorded. -/
  settle : Program → GlobalState → GlobalState

/-- **The rendezvous**: how a sync channel's receiver answers. -/
class Rendezvous (π : Type) where
  /-- The body of PD `r` that takes the value. -/
  body : Program → PDId → Proc
  /-- PD `r` can take a rendezvous. -/
  ready : Program → GlobalState → PDId → Prop

/-- What PD `p` runs, with `Γ` as its channel view. -/
def GlobalState.runState (π : Type) [HandlerLoop π] (prog : Program) (gs : GlobalState)
    (p : PDId) : LocalState :=
  ⟨HandlerLoop.invocation (π := π) prog gs p, gs.store p, gs.chan⟩

@[simp] theorem GlobalState.runState_store (π : Type) [HandlerLoop π] (prog : Program)
    (gs : GlobalState) (p : PDId) : (gs.runState π prog p).store = gs.store p := rfl
@[simp] theorem GlobalState.runState_view (π : Type) [HandlerLoop π] (prog : Program)
    (gs : GlobalState) (p : PDId) : (gs.runState π prog p).view = gs.chan := rfl

end CoreFi
