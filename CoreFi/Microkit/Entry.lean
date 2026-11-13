module

public import CoreFi.Syntax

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
  The constructors define the initial configuration (Init, `Scheduler.lean`).
* `notified` is the kernel's dispatch for a message: its body receives at
  its head and nowhere else (`recvAtHead`), so an invocation takes its
  message and runs to its end without waiting for another. The scheduler
  invokes it afresh, for the next message, once that run is over
  (HandlerLoop, `Scheduler.lean`).
* `protected` answers a protected procedure call: a send on a sync channel
  invokes the receiver's `protected`, and the sender waits until it returns
  (`Microkit/PPCall.lean`). Its body is `Skip`, or receive-headed with no
  receive after its head (`recvAtHead`): it runs to completion, as its
  caller waits while it runs. A sync channel is received there and nowhere
  else.
* A channel whose sender is not a PD is the environment's, an interrupt;
  every receiver is a PD.

The bodies of a PD's entry points are `initOf`, `bodyOf` (its `notified`) and
`protectedOf`. `MicroKit` is the platform: the type that picks MicroKit's
implementations of the glts's interfaces (`Platform.lean`).
-/

@[expose] public section

namespace CoreFi

/-- **MicroKit, as a platform.** It picks MicroKit's implementations of the
    glts's interfaces: `HandlerLoop MicroKit` (`Scheduler.lean`) and
    `Rendezvous MicroKit` (`PPCall.lean`). -/
structure MicroKit : Type

/-- The notified body of PD `p`, or `Skip` if undeclared. -/
def bodyOf (prog : Program) (p : PDId) : Proc :=
  (prog.orchestrations.lookup p).map (·.notifiedBody) |>.getD .skip

/-- The protected body of PD `p`, or `Skip` if undeclared. -/
def protectedOf (prog : Program) (p : PDId) : Proc :=
  (prog.orchestrations.lookup p).map (·.protectedBody) |>.getD .skip

/-- The constructor body of PD `p`, or `Skip` if undeclared. -/
def initOf (prog : Program) (p : PDId) : Proc :=
  (prog.orchestrations.lookup p).map (·.init) |>.getD .skip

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
  | .seq ρ₁ ρ₂                  => ρ₁.straight ∧ ρ₂.straight
  | .mu _ _                     => False

/-- Receive-headed: the top level, through `;`-left and μ, is an external
    choice of receive prefixes, one per channel dispatched on. An invocation
    exists because a channel fired and first consumes that message: no
    top-level guard (the wake-up is unconditional). A quiet PD is therefore always waiting on a
    receive, which deadlock freedom relies on. -/
def recvHeaded : Proc → Prop
  | .evtPfx (.recv _ _) _ => True
  | .extChoice ρ₁ ρ₂      => recvHeaded ρ₁ ∧ recvHeaded ρ₂
  | .seq ρ₁ _             => recvHeaded ρ₁
  | .mu _ ρ               => recvHeaded ρ
  | _                     => False

/-- Receives at the head and nowhere else: receive-headed (`recvHeaded`), and
    no receive after the head's. An entry point runs to completion. -/
def recvAtHead : Proc → Prop
  | .evtPfx (.recv _ _) k => ∀ c, ¬ mentionsRecv c k
  | .extChoice ρ₁ ρ₂      => recvAtHead ρ₁ ∧ recvAtHead ρ₂
  | .seq ρ₁ ρ₂            => recvAtHead ρ₁ ∧ ∀ c, ¬ mentionsRecv c ρ₂
  | .mu _ ρ               => recvAtHead ρ
  | _                     => False

/-- Receiving at the head only is being receive-headed. -/
theorem recvHeaded_of_recvAtHead : ∀ ρ : Proc, recvAtHead ρ → recvHeaded ρ
  | .evtPfx (.recv _ _) _, _ => trivial
  | .extChoice ρ₁ ρ₂, h => ⟨recvHeaded_of_recvAtHead ρ₁ h.1, recvHeaded_of_recvAtHead ρ₂ h.2⟩
  | .seq ρ₁ _, h => recvHeaded_of_recvAtHead ρ₁ h.1
  | .mu _ ρ, h => recvHeaded_of_recvAtHead ρ h
  | .skip, h | .div, h | .rvar _, h => h.elim
  | .evtPfx (.comp _ _) _, h => h.elim
  | .evtPfx (.send _ _) _, h => h.elim
  | .guard _ _, h => h.elim

/-- A receive-headed term performs an event before it can finish. -/
theorem recvHeaded_acts : ∀ ρ : Proc, recvHeaded ρ → ρ.acts
  | .evtPfx (.recv _ _) _, _ => trivial
  | .extChoice ρ₁ ρ₂, h => ⟨recvHeaded_acts ρ₁ h.1, recvHeaded_acts ρ₂ h.2⟩
  | .seq ρ₁ _, h => Or.inl (recvHeaded_acts ρ₁ h)
  | .mu _ ρ, h => recvHeaded_acts ρ h
  | .skip, h | .div, h | .rvar _, h | .evtPfx (.comp _ _) _, h | .evtPfx (.send _ _) _, h
  | .guard _ _, h => h.elim

-- ── The bodies of a declared and of an undeclared PD ──

theorem bodyOf_eq {prog : Program} {p : PDId} {pd : Orchestration}
    (hpd : prog.orchestrations.lookup p = some pd) :
    bodyOf prog p = pd.notifiedBody := by
  simp [bodyOf, hpd]

theorem exists_orchestration_of_mem_pds {prog : Program} {p : PDId} (hp : p ∈ prog.pds) :
    ∃ pd, prog.orchestrations.lookup p = some pd :=
  Finmap.mem_iff.mp (Finmap.mem_keys.mp hp)

theorem protectedOf_eq {prog : Program} {p : PDId} {pd : Orchestration}
    (hpd : prog.orchestrations.lookup p = some pd) : protectedOf prog p = pd.protectedBody := by
  simp [protectedOf, hpd]

/-- An undeclared PD has the body `Skip`. -/
theorem bodyOf_undeclared {prog : Program} {p : PDId} (hp : p ∉ prog.pds) :
    bodyOf prog p = .skip := by
  simp [bodyOf, Finmap.lookup_eq_none.mpr (fun h => hp (Finmap.mem_keys.mpr h))]

end CoreFi
