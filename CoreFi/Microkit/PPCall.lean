module

public import CoreFi.Platform
public import CoreFi.Microkit.Entry

/-!
# MicroKit's protected procedure call

On MicroKit a sync channel is a protected procedure call (`microkit_ppcall`):
a send on it invokes the receiver's `protected` entry point. The glts's
rendezvous (G-Sync, `Glts.lean`) asks the platform which body of the
receiver answers and when the receiver can take it (`Rendezvous`,
`Platform.lean`). MicroKit's answer:

* `body`: the receiver's `protected` body (`protectedOf`), receive-headed on
  its sync channels (`ProtectedWf`, `WellFormed.lean`).
* `ready`: the receiver is in its event loop (its residual `Skip`), and its
  `notified` has no step enabled, so a message already there is taken first.

After the rendezvous the receiver runs the rest of its `protected` as its
run; when that run is over, the handler loop puts the PD back in its event
loop (`Scheduler.lean`).

On MicroKit the caller also waits until the `protected` run returns. The
glts lets it go on; the caller's wait is in MicroKit's machine
(`Scheduler.lean`: `waiting`, Reply), which refines the glts
(`ParkRefines.lean`).
-/

@[expose] public section

namespace CoreFi

/-- **Ready.** PD `r` can take a protected procedure call: it is in its event
    loop, and its `notified` has no step enabled. -/
def GlobalState.ready (prog : Program) (gs : GlobalState) (r : PDId) : Prop :=
  gs.proc r = .skip ∧ ¬ canStep prog.capacity (gs.store r) gs.chan (bodyOf prog r)

/-- **MicroKit's rendezvous**: the receiver's `protected` answers, when the
    receiver is ready. -/
instance : Rendezvous MicroKit where
  body := protectedOf
  ready prog gs r := gs.ready prog r

@[simp] theorem Rendezvous.body_microkit (prog : Program) (r : PDId) :
    Rendezvous.body (π := MicroKit) prog r = protectedOf prog r := rfl

@[simp] theorem Rendezvous.ready_microkit (prog : Program) (gs : GlobalState) (r : PDId) :
    Rendezvous.ready (π := MicroKit) prog gs r = gs.ready prog r := rfl

end CoreFi
