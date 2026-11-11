import CoreFi.Metatheory.DeadlockFree

/-!
# MK-Park and MK-Wake: the glts with MicroKit's notifications

The glts lets a quiet PD step as soon as a receive at its frontier has a
value. On MicroKit a PD that has returned to the kernel steps again only when
a notification is delivered. This is the glts with that.

**The state** is a `GlobalState`, and per PD `awake` (it runs; `false` when it
has returned to the kernel), per channel `signalled` (`false`: the receiver
requests a signal) and `pend` (MicroKit's pending notification). The names
are those of `Ring/Ends.lean`, which are sDDF's.

| Rule | Step | What it does |
|---|---|---|
| Ileave | the glts's | for a PD that is awake; a send that goes in sets `signalled`, and raises `pend` if a signal was requested; a run that is over is recorded, as in the glts (`settle`) |
| **MK-Park** | `τ` | an awake PD with no step enabled returns to the kernel, and requests a signal on every channel it waits on |
| **MK-Wake** | `τ` | a parked PD with a notification pending on a channel it is the receiver of runs again; the notification is cleared |

Which PD runs next is not decided: the steps interleave freely, as in the
glts. `ParkTr.forget`: without the three fields, a visible step is a step of
the glts and a `τ` step changes nothing, where no call is in progress.

**G-Sync is not here.** A rendezvous is answered by the receiver's
`protected` entry point, which this formalisation does not have yet; the
rule waits for it.

That no wake-up is lost is in `ParkSound.lean`, under the hypothesis of
`ParkWf.lean`.
-/

namespace CoreFi

open Cslib

/-- The glts's configuration with MicroKit's notification state. -/
structure ParkState where
  gs : GlobalState
  /-- The PD runs; `false` when it has returned to the kernel. -/
  awake : PDId → Bool
  /-- `false`: the channel's receiver requests a signal. -/
  signalled : ChanId → Bool
  /-- MicroKit's pending notification on the channel. -/
  pend : ChanId → Bool

/-- A label of the glts, or the internal step of a park or a wake. -/
inductive ParkLabel : Type where
  | vis (α : GlobalLabel)
  | τ

instance : HasTau ParkLabel := ⟨.τ⟩

/-- The buffer of `c` holds a value. -/
def hasValue (Γ : ChanState) (c : ChanId) : Prop :=
  ∃ v q', Γ.lookup c = some (v :: q')

/-- PD `p` has no local step enabled. -/
def GlobalState.quiet (prog : Program) (gs : GlobalState) (p : PDId) : Prop :=
  ¬ canStep prog.capacity (gs.store p) gs.chan (gs.invocation prog p)

/-- PD `p` offers a receive on `c` at its frontier. -/
def GlobalState.waits (prog : Program) (gs : GlobalState) (p : PDId) (c : ChanId) : Prop :=
  waitsOn prog.capacity (gs.store p) gs.chan (gs.invocation prog p) c

/-- The channel an event sends into, when there is room (Send, not Loss). -/
def sendsIn (N : ChanId → ℕ) (Γ : ChanState) : PrimEvent → Option ChanId
  | .send c _ =>
    match Γ.lookup c with
    | some q => if q.length < N c then some c else none
    | none => none
  | _ => none

/-- The signal word after a step: a send that went in on `c` has set it
    (`net_require_signal`, `net_cancel_signal`). -/
def signalledAfter (signalled : ChanId → Bool) (sent : Option ChanId) (c : ChanId) : Bool :=
  signalled c || decide (sent = some c)

/-- The pending notifications after a step: a send that went in on `c`
    notifies if a signal was requested. -/
def pendAfter (signalled pend : ChanId → Bool) (sent : Option ChanId) (c : ChanId) : Bool :=
  pend c || (decide (sent = some c) && !signalled c)

/-- The glts with MicroKit's notifications. -/
inductive ParkTr (prog : Program) (env : FnEnv) : ParkState → ParkLabel → ParkState → Prop where
  /-- **Ileave**, for a PD that is awake. A send that goes in sets the signal
      word, and notifies if the receiver had requested a signal. -/
  | ileave {m : ParkState} {p : PDId} {l : LocalLabel} {sp' : LocalState}
      (hawake : m.awake p = true)
      (h : LocalTr env prog.capacity (m.gs.invocationState prog p) l sp') :
      ParkTr prog env m (.vis (liftLabel p l))
        { m with
          gs := (m.gs.setLocalFrom p sp').settle prog
          signalled := signalledAfter m.signalled (sendsIn prog.capacity m.gs.chan l.base)
          pend := pendAfter m.signalled m.pend (sendsIn prog.capacity m.gs.chan l.base) }
  /-- **MK-Park.** An awake PD with no step enabled returns to the kernel,
      and requests a signal on every channel it waits on
      (`net_request_signal`). -/
  | park {m : ParkState} {p : PDId} {signalled' : ChanId → Bool}
      (hawake : m.awake p = true)
      (hquiet : m.gs.quiet prog p)
      (hreq : ∀ c, m.gs.waits prog p c → signalled' c = false)
      (hkeep : ∀ c, ¬ m.gs.waits prog p c → signalled' c = m.signalled c) :
      ParkTr prog env m .τ
        { m with awake := Function.update m.awake p false, signalled := signalled' }
  /-- **MK-Wake.** A parked PD with a notification pending on a channel it is
      the receiver of runs again; the notification is cleared. -/
  | wake {m : ParkState} {p : PDId} {c : ChanId} {ch : Chan}
      (hawake : m.awake p = false) (hpend : m.pend c = true)
      (hch : prog.channels.lookup c = some ch) (hrecv : ch.receiver = p) :
      ParkTr prog env m .τ
        { m with awake := Function.update m.awake p true, pend := Function.update m.pend c false }

/-- The machine as an LTS. -/
def parkLTS (prog : Program) (env : FnEnv) : LTS ParkState ParkLabel :=
  ⟨ParkTr prog env⟩

/-- **Forgetting the notifications.** A visible step is a step of the glts,
    and a `τ` step changes nothing of the glts's configuration. The machine
    has no G-Sync, so this is for a configuration with no call in progress. -/
theorem ParkTr.forget {prog : Program} {env : FnEnv} {m m' : ParkState} {μ : ParkLabel}
    (hcalls : ∀ p, m.gs.calls p = []) (h : ParkTr prog env m μ m') :
    (∃ α, μ = .vis α ∧ GlobalTr prog env m.gs α m'.gs) ∨ (μ = .τ ∧ m'.gs = m.gs) := by
  cases h with
  | ileave _ h => exact .inl ⟨_, rfl, .of_invocation hcalls h⟩
  | park => exact .inr ⟨rfl, rfl⟩
  | wake => exact .inr ⟨rfl, rfl⟩

/-- The buffer of `c` holds a value, as a Boolean. -/
def chanReady (Γ : ChanState) (c : ChanId) : Bool :=
  match Γ.lookup c with
  | some (_ :: _) => true
  | _ => false

/-- **The machine after the boot.** Every PD is parked. A zeroed ring
    requests a signal, so a constructor's first send into a channel notifies:
    a channel that holds a value has its notification pending and its request
    taken, and an empty one has its request standing. -/
def ParkState.boot (gs₀ : GlobalState) : ParkState where
  gs := gs₀
  awake := fun _ => false
  signalled := chanReady gs₀.chan
  pend := chanReady gs₀.chan

end CoreFi
