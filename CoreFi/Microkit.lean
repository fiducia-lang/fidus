import CoreFi.Syntax

/-!
# MicroKit platform structure

What the seL4 MicroKit contract fixes about a protection domain beyond the
language: its two entry points and the environment's channels. `WellFormed`
(`WellFormed.lean`) carries these as by-construction fields, not checked
conditions.

* `init` runs once at boot, before any notification, so it never receives.
* `notified` is the kernel's dispatch: its body is receive-headed, and the
  kernel re-invokes it once an invocation has ended (MK-Restart,
  `GlobalState.invocation` in `Glts.lean`).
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

end CoreFi
