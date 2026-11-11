import CoreFi.Syntax

/-!
# MicroKit's entry points

What the seL4 MicroKit contract fixes about a protection domain beyond the
language: its three entry points and the environment's channels. The facts
about `notified` and the channels are fields of `WellFormed`
(`WellFormed.lean`), by construction, not checked conditions; the facts about
`init` stay with the boot (`InitWf`, `BootSound.lean`), which alone concerns them.

* `init` runs once at boot, before any notification, so it never receives;
  no PD is in `notified` to meet it, so it never synchronises; and it
  returns, so it is straight-line (`Proc.straight`): no recursion, no Ω.
  The constructors define the initial configuration (MK-Init, `Scheduler.lean`).
* `notified` is the kernel's dispatch: its body is receive-headed, and the
  kernel re-invokes it once an invocation has ended (MK-Restart,
  `GlobalState.invocation` in `Scheduler.lean`).
* `protected` answers a protected procedure call: a send on a sync channel
  invokes the receiver's `protected`, and the sender waits until it returns
  (`Microkit/Call.lean`). Its body is `Skip`, or receive-headed with no
  receive after its head (`recvAtHead`): it runs to completion, as its
  caller waits while it runs. A sync channel is received there and nowhere
  else.
* A channel whose sender is not a PD is the environment's, an interrupt;
  every receiver is a PD.
-/

namespace CoreFi

/-- Environment-sourced channel: its sender is not a declared PD. Interrupts
    arrive this way, and the environment may fire at any time. -/
def Program.envChan (prog : Program) (c : ChanId) : Prop :=
  ∃ ch, prog.channels.lookup c = some ch ∧ ch.sender ∉ prog.pds

/-- Every receiver is a declared PD. A sender need not be (`Program.envChan`). -/
def ChanEndpointsWf (prog : Program) : Prop :=
  ∀ c : ChanId, ∀ ch : Chan, prog.channels.lookup c = some ch →
    ch.receiver ∈ prog.pds

/-- Straight-line: no recursion and no Ω — a constructor runs once to
    completion, every run bounded by the term's size (`straight_mtr_length`). -/
def Proc.straight : Proc → Prop
  | .skip                       => True
  | .div                        => False
  | .rvar _                     => False
  | .evtPfx _ k                 => k.straight
  | .guard _ ρ                  => ρ.straight
  | .extChoice ρ₁ ρ₂            => ρ₁.straight ∧ ρ₂.straight
  | .extChoiceDefault ρ₁ ρ₂ ρ_d => ρ₁.straight ∧ ρ₂.straight ∧ ρ_d.straight
  | .seq ρ₁ ρ₂                  => ρ₁.straight ∧ ρ₂.straight
  | .mu _ _                     => False

/-- Receive-headed: the top level, through `;`-left and μ, is an external
    choice of receive prefixes, one per channel dispatched on. An invocation
    exists because a channel fired and first consumes that message: no
    top-level guard (the wake-up is unconditional) and no top-level `default`
    (that would be polling). A quiet PD is therefore always waiting on a
    receive, which deadlock freedom relies on. -/
def recvHeaded : Proc → Prop
  | .evtPfx (.recv _ _) _ => True
  | .extChoice ρ₁ ρ₂      => recvHeaded ρ₁ ∧ recvHeaded ρ₂
  | .seq ρ₁ _             => recvHeaded ρ₁
  | .mu _ ρ               => recvHeaded ρ
  | _                     => False

/-- Receives at the head and nowhere else: receive-headed (`recvHeaded`), and
    no receive after the head's. A `protected` body runs to completion. -/
def recvAtHead : Proc → Prop
  | .evtPfx (.recv _ _) k => ∀ c, ¬ mentionsRecv c k
  | .extChoice ρ₁ ρ₂      => recvAtHead ρ₁ ∧ recvAtHead ρ₂
  | .seq ρ₁ ρ₂            => recvAtHead ρ₁ ∧ ∀ c, ¬ mentionsRecv c ρ₂
  | .mu _ ρ               => recvAtHead ρ
  | _                     => False

end CoreFi
