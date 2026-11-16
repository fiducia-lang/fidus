module

public import CoreFi.Glts
public import CoreFi.Microkit.HandlerLoop
public import CoreFi.Microkit.PPCall
public import CoreFi.Microkit.Notify
public import Cslib.Foundations.Semantics.LTS.HasTau

/-!
# MicroKit's machine: Park, Wake and Reply

The glts lets a quiet PD step as soon as a receive at its frontier has a
value. On MicroKit a PD that has returned to the kernel steps again only when
a notification is delivered; and a PD that calls another's `protected` waits
until it returns. The machine is the glts with both. These are the
definitions; what is proved of the machine is in `ParkSound.lean`,
`ParkInv.lean`, `ParkRefines.lean` and `ParkBisim.lean`.

**The state** is a `GlobalState`, and per PD `awake` (it runs; `false` when it
has returned to the kernel) and `waiting` (the PD whose `protected` it has
called and waits on), per channel `signalled` (`false`: the receiver requests
a signal) and `pend` (MicroKit's pending notification): the notification
state of `Notify.lean`, with what a send does to it.

A PD is `free` to run when it waits on no reply and, in its event loop, owes
none (`owes`: a caller waits on it): it replies before it takes anything new.

| Rule | Step | What it does |
|---|---|---|
| Ileave | the glts's | for a PD that is awake and free; a send that goes in sets `signalled`, and raises `pend` if a signal was requested; a run that is over is recorded, as in the glts (`settle`) |
| G-Sync | the glts's | the rendezvous, between a sender that is awake and free and a receiver that waits on no reply and owes none; the call wakes the receiver, raises no notification, and the caller waits on the receiver |
| **Park** | `τ` | an awake, free PD in its event loop with no step enabled returns to the kernel, and requests a signal on every channel it waits on |
| **Wake** | `τ` | a parked PD with a notification pending on a channel it is the receiver of runs again; the notification is cleared |
| **Reply** | `τ` | a callee back in its event loop, and waiting on no reply of its own, has returned: its caller waits no more |

Which PD runs next is not decided: the steps interleave freely, as in the
glts. `ParkTr.forget`: without the extra fields, a visible step is a step of
the glts and a `τ` step changes nothing. So the machine refines the glts:
MicroKit's caller waiting for its reply only removes behaviours of G-Sync
(`ParkRefines.lean`).
-/

@[expose] public section

namespace CoreFi

open Cslib

-- ───────────────────────────────────────────────────────────────────
-- Park and Wake: the machine with notifications
-- ───────────────────────────────────────────────────────────────────

/-- The glts's configuration with MicroKit's notification state, and the
    calls whose reply a PD waits on. -/
structure ParkState where
  gs : GlobalState
  /-- The PD runs; `false` when it has returned to the kernel. -/
  awake : PDId → Bool
  /-- `false`: the channel's receiver requests a signal. -/
  signalled : ChanId → Bool
  /-- MicroKit's pending notification on the channel. -/
  pend : ChanId → Bool
  /-- The PD whose `protected` the PD has called, and whose reply it waits
      on: MicroKit's caller waits until the call returns. -/
  waiting : PDId → Option PDId

/-- PD `r` owes a reply: a caller waits on it. -/
def ParkState.owes (m : ParkState) (r : PDId) : Prop :=
  ∃ p, m.waiting p = some r

/-- PD `p` is free to run: it waits on no reply, and in its event loop it owes
    none, as it replies before it takes anything new. -/
def ParkState.free (m : ParkState) (p : PDId) : Prop :=
  m.waiting p = none ∧ (m.gs.proc p = .skip → ¬ m.owes p)

/-- A label of the glts, or the internal step of a park, a wake or a reply. -/
inductive ParkLabel : Type where
  | vis (α : GlobalLabel)
  | τ

instance : HasTau ParkLabel := ⟨.τ⟩

/-- The glts with MicroKit's notifications. -/
inductive ParkTr (prog : Program) (env : FnEnv) : ParkState → ParkLabel → ParkState → Prop where
  /-- **Ileave**, for a PD that is awake and free. A send that goes in sets
      the signal word, and notifies if the receiver had requested a signal. -/
  | ileave {m : ParkState} {p : PDId} {l : LocalLabel} {sp' : LocalState}
      (hawake : m.awake p = true) (hfree : m.free p)
      (h : LocalTr env prog.capacity (m.gs.invocationState prog p) l sp') :
      ParkTr prog env m (.vis (liftLabel p l))
        { m with
          gs := (m.gs.setLocalFrom p sp').settle prog
          signalled := signalledAfter m.signalled (sendsIn prog.capacity m.gs.chan l.base)
          pend := pendAfter m.signalled m.pend (sendsIn prog.capacity m.gs.chan l.base) }
  /-- **G-Sync**, MicroKit's protected procedure call: the glts's rendezvous,
      between a sender that is awake and free and a receiver that waits on
      no reply and owes none. The call wakes the receiver, raises no
      notification, and the caller waits on the receiver. -/
  | gSync {m : ParkState} {c : ChanId} {ch : Chan} {v : Val} {ss' sr' : LocalState}
      (hch : prog.channels.lookup c = some ch) (hkind : ch.kind = .sync)
      (hΓ : m.gs.chan.lookup c = none) (hne : ch.sender ≠ ch.receiver)
      (hready : m.gs.ready prog ch.receiver)
      (hawake : m.awake ch.sender = true) (hfree : m.free ch.sender)
      (hidle : m.waiting ch.receiver = none ∧ ¬ m.owes ch.receiver)
      (hs : SendOffer env prog.capacity (m.gs.invocationState prog ch.sender) c v ss')
      (hr : RecvOffer env prog.capacity
        ⟨protectedOf prog ch.receiver, m.gs.store ch.receiver, m.gs.chan⟩ c v sr') :
      ParkTr prog env m (.vis (.sync c v))
        { m with
          gs := ((m.gs.setLocalFrom ch.sender ss').setLocalFrom ch.receiver sr').settle prog
          awake := Function.update m.awake ch.receiver true
          waiting := Function.update m.waiting ch.sender (some ch.receiver) }
  /-- **Park.** An awake, free PD in its event loop with no step enabled
      returns to the kernel, and requests a signal on every channel it waits
      on (`net_request_signal`). -/
  | park {m : ParkState} {p : PDId} {signalled' : ChanId → Bool}
      (hawake : m.awake p = true) (hfree : m.free p) (hskip : m.gs.proc p = .skip)
      (hquiet : m.gs.quiet prog p)
      (hreq : ∀ c, m.gs.waits prog p c → signalled' c = false)
      (hkeep : ∀ c, ¬ m.gs.waits prog p c → signalled' c = m.signalled c) :
      ParkTr prog env m .τ
        { m with awake := Function.update m.awake p false, signalled := signalled' }
  /-- **Wake.** A parked PD with a notification pending on a channel it is
      the receiver of runs again; the notification is cleared. -/
  | wake {m : ParkState} {p : PDId} {c : ChanId} {ch : Chan}
      (hawake : m.awake p = false) (hpend : m.pend c = true)
      (hch : prog.channels.lookup c = some ch) (hrecv : ch.receiver = p) :
      ParkTr prog env m .τ
        { m with awake := Function.update m.awake p true, pend := Function.update m.pend c false }
  /-- **Reply.** A callee back in its event loop, and waiting on no reply of
      its own, has returned: its caller waits no more. -/
  | reply {m : ParkState} {p r : PDId}
      (hw : m.waiting p = some r) (hskip : m.gs.proc r = .skip) (hr : m.waiting r = none) :
      ParkTr prog env m .τ { m with waiting := Function.update m.waiting p none }

/-- The machine as an LTS. -/
def parkLTS (prog : Program) (env : FnEnv) : LTS ParkState ParkLabel :=
  ⟨ParkTr prog env⟩

/-- The glts on MicroKit, its labels read as the machine's visible ones. -/
def globalVisLTS (prog : Program) (env : FnEnv) : LTS GlobalState ParkLabel where
  Tr
    | gs, .vis α, gs' => GlobalTr MicroKit prog env gs α gs'
    | _, .τ, _ => False

/-- **Forgetting the notifications and the waits.** A visible step is a step
    of the glts on MicroKit, and a `τ` step changes nothing of the glts's
    configuration. -/
theorem ParkTr.forget {prog : Program} {env : FnEnv} {m m' : ParkState} {μ : ParkLabel}
    (h : ParkTr prog env m μ m') :
    (∃ α, μ = .vis α ∧ GlobalTr MicroKit prog env m.gs α m'.gs) ∨ (μ = .τ ∧ m'.gs = m.gs) := by
  cases h with
  | ileave _ _ h => exact .inl ⟨_, rfl, .ileave h⟩
  | gSync hch hkind hΓ hne hready _ _ _ hs hr =>
    exact .inl ⟨_, rfl, .gSync hch hkind hΓ hne hready hs hr⟩
  | park => exact .inr ⟨rfl, rfl⟩
  | wake => exact .inr ⟨rfl, rfl⟩
  | reply => exact .inr ⟨rfl, rfl⟩

/-- **The machine after the boot.** Every PD is parked, and none waits on a
    reply. A zeroed ring requests a signal, so a constructor's first send
    into a channel notifies: a channel that holds a value has its
    notification pending and its request taken, and an empty one has its
    request standing. -/
def ParkState.boot (gs₀ : GlobalState) : ParkState where
  gs := gs₀
  awake := fun _ => false
  signalled := chanReady gs₀.chan
  pend := chanReady gs₀.chan
  waiting := fun _ => none

end CoreFi
