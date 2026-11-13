module

public import CoreFi.Glts
public import CoreFi.WaitsOn
public import CoreFi.Microkit.PPCall
public import CoreFi.Microkit.Notify
public import Cslib.Foundations.Semantics.LTS.HasTau
public import Mathlib.Data.List.Sort

/-!
# MicroKit's scheduler: HandlerLoop, Init, Park, Wake and Reply

MicroKit's scheduling rules, as definitions: the handler loop, which the
glts reads through its `HandlerLoop` interface (MicroKit's implementation is
here), the boot, and the park and wake of the machine with notifications.
What is proved of them is elsewhere: of the boot in `BootSound.lean`, of the
machine in `ParkWf.lean`, `ParkSound.lean`, `ParkInv.lean`,
`ParkRefines.lean` and `ParkBisim.lean`.

## HandlerLoop

The name is libmicrokit's: `handler_loop` is the loop in which a PD waits
for its next message and runs the entry point for it.

The scheduler invokes `notified` for a message, and an invocation that is
done is done. A PD in its event loop has the residual `Skip`, and its next
step is the first step of a fresh run of its body (`GlobalState.invocation`):
the kernel's invocation, folded into that step as Σ_g has no silent label.
The body is receive-headed, so a fresh run starts by taking a message.

A run is over (`returned`) when its residual has terminated, or is back at a
receive: a body that loops back to its head has returned to the kernel. The
end is recorded when it happens: every step of the glts resets a residual
whose run is over to `Skip` (`GlobalState.settle`). It is not tested again,
so a later change of the store or of a buffer cannot bring a finished run
back. The same holds of a `protected` run after a rendezvous
(`PPCall.lean`). Initially every PD is in its event loop.

## Init

`Boot prog env gs₀` runs each declared PD's constructor, in priority order
(`bootOrder`), from the empty store over the buffers the previous
constructors left, starting from empty buffers (`emptyBuffers`); the result
parks every PD (`initGlobalState`). A constructor run (`InitRun`) is an llts
run of `init` to a terminated residual.

## Park and Wake, and the protected procedure call

The glts lets a quiet PD step as soon as a receive at its frontier has a
value. On MicroKit a PD that has returned to the kernel steps again only when
a notification is delivered; and a PD that calls another's `protected` waits
until it returns. The machine is the glts with both.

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
-- HandlerLoop: when a run is over, the invocation a PD is in, settling
-- ───────────────────────────────────────────────────────────────────

/-- **A run of an entry point is over** when its residual has terminated, or
    is back at a receive: a loop back to the head returns to the kernel. -/
def returned (N : ChanId → ℕ) (σ : LocalStore) (γ : ChanView) (ρ : Proc) : Prop :=
  terminated N σ γ ρ ∨ ∃ c, waitsOn N σ γ ρ c

/-- Whether a run is over does not read the buffers. -/
theorem returned_view {N : ChanId → ℕ} {σ : LocalStore} (γ γ' : ChanView) (ρ : Proc) :
    returned N σ γ ρ ↔ returned N σ γ' ρ :=
  or_congr (terminated_view γ γ' ρ) (exists_congr fun c => waitsOn_view γ γ' c ρ)

/-- **HandlerLoop.** The invocation PD `p` is in: its residual, or — in its
    event loop, the residual `Skip` — a fresh run of its notified body. The
    invocation is no step of its own (Σ_g has no silent label): it is folded
    into the first step of the fresh body, which takes a message. -/
def GlobalState.invocation (prog : Program) (gs : GlobalState) (p : PDId) : Proc :=
  match gs.proc p with
  | .skip => bodyOf prog p
  | ρ => ρ

/-- The local state of `p`'s invocation, with `Γ` as its channel view. -/
def GlobalState.invocationState (prog : Program) (gs : GlobalState) (p : PDId) :
    LocalState :=
  ⟨gs.invocation prog p, gs.store p, gs.chan⟩

/-- A PD in its event loop is in a fresh run of its body. -/
theorem GlobalState.invocation_of_skip {prog : Program} {gs : GlobalState} {p : PDId}
    (h : gs.proc p = .skip) : gs.invocation prog p = bodyOf prog p := by
  simp [GlobalState.invocation, h]

/-- A PD in a run is in that run. -/
theorem GlobalState.invocation_of_ne_skip {prog : Program} {gs : GlobalState} {p : PDId}
    (h : gs.proc p ≠ .skip) : gs.invocation prog p = gs.proc p := by
  unfold GlobalState.invocation
  split
  · next heq => exact absurd heq h
  · rfl

/-- The two shapes of an invocation. -/
theorem GlobalState.invocation_cases (prog : Program) (gs : GlobalState) (p : PDId) :
    (gs.proc p = .skip ∧ gs.invocation prog p = bodyOf prog p) ∨
    (gs.proc p ≠ .skip ∧ gs.invocation prog p = gs.proc p) := by
  by_cases h : gs.proc p = .skip
  · exact Or.inl ⟨h, gs.invocation_of_skip h⟩
  · exact Or.inr ⟨h, gs.invocation_of_ne_skip h⟩

@[simp] theorem GlobalState.invocationState_view (prog : Program) (gs : GlobalState) (p : PDId) :
    (gs.invocationState prog p).view = gs.chan := rfl

open Classical in
/-- **Settle.** Record the runs that are over: a residual whose run is over
    is reset to `Skip`, and the PD is back in its event loop. -/
noncomputable def GlobalState.settle (prog : Program) (gs : GlobalState) : GlobalState :=
  { gs with
    proc := fun p =>
      if returned prog.capacity (gs.store p) gs.chan (gs.proc p) then .skip else gs.proc p }

/-- Settling leaves a residual as it is, or resets it to `Skip`. -/
theorem GlobalState.settle_proc_cases (prog : Program) (gs : GlobalState) (p : PDId) :
    (gs.settle prog).proc p = .skip ∨ (gs.settle prog).proc p = gs.proc p := by
  simp only [GlobalState.settle]
  split
  · exact .inl rfl
  · exact .inr rfl

/-- A PD in its event loop stays there. -/
theorem GlobalState.settle_proc_of_skip {prog : Program} {gs : GlobalState} {p : PDId}
    (h : gs.proc p = .skip) : (gs.settle prog).proc p = .skip := by
  rcases GlobalState.settle_proc_cases prog gs p with h' | h'
  · exact h'
  · rw [h', h]

/-- **After settling, a residual is `Skip` or its run is not over.** -/
theorem GlobalState.settle_proc_settled (prog : Program) (gs : GlobalState) (p : PDId) :
    (gs.settle prog).proc p = .skip ∨
      ¬ returned prog.capacity (gs.store p) gs.chan ((gs.settle prog).proc p) := by
  simp only [GlobalState.settle]
  split
  · exact .inl rfl
  · next h => exact .inr h

@[simp] theorem GlobalState.settle_store (prog : Program) (gs : GlobalState) :
    (gs.settle prog).store = gs.store := rfl

/-- Another PD's step leaves `p`'s process: in its event loop it stays there,
    and a run that is not over stays not over, whatever the buffers. -/
theorem proc_settle_ne {prog : Program} {gs : GlobalState} {p q : PDId} {sp' : LocalState} (hqp : p ≠ q)
    (hset : gs.proc p = .skip ∨ ¬ returned prog.capacity (gs.store p) gs.chan (gs.proc p)) :
    ((gs.setLocalFrom q sp').settle prog).proc p = gs.proc p := by
  have hproc : (gs.setLocalFrom q sp').proc p = gs.proc p := gs.setLocalFrom_proc_ne sp' hqp
  have hstore : (gs.setLocalFrom q sp').store p = gs.store p := by
    simp [GlobalState.setLocalFrom, hqp]
  simp only [GlobalState.settle]
  rw [hproc, hstore]
  split
  · rename_i hret
    rcases hset with h | h
    · exact h.symm
    · exact absurd ((returned_view _ _ _).mp hret) h
  · rfl

theorem store_settle_ne {prog : Program} {gs : GlobalState} {p q : PDId} {sp' : LocalState} (hqp : p ≠ q) :
    ((gs.setLocalFrom q sp').settle prog).store p = gs.store p := by
  simp [GlobalState.setLocalFrom, hqp]
@[simp] theorem GlobalState.settle_chan (prog : Program) (gs : GlobalState) :
    (gs.settle prog).chan = gs.chan := rfl

/-- **MicroKit's handler loop**, the glts's `HandlerLoop` on MicroKit. -/
noncomputable instance : HandlerLoop MicroKit where
  invocation prog gs p := gs.invocation prog p
  settle := GlobalState.settle

@[simp] theorem HandlerLoop.settle_microkit (prog : Program) (gs : GlobalState) :
    HandlerLoop.settle (π := MicroKit) prog gs = gs.settle prog := rfl
@[simp] theorem GlobalState.runState_microkit (prog : Program) (gs : GlobalState) (p : PDId) :
    gs.runState MicroKit prog p = gs.invocationState prog p := rfl

-- ───────────────────────────────────────────────────────────────────
-- Init: the boot
-- ───────────────────────────────────────────────────────────────────

/-- Every async channel holds `[]`; nothing else is in the domain. -/
noncomputable def emptyBuffers (prog : Program) : ChanState :=
  prog.asyncChans.toList.foldr (fun c Γ => Γ.insert c []) ∅

/-- The priority of PD `p`, `0` if undeclared. -/
def priorityOf (prog : Program) (p : PDId) : Priority :=
  (prog.orchestrations.lookup p).map (·.priority) |>.getD 0

/-- One constructor run: from the empty store over `Γ`, the llts runs `ρ` to a
    terminated residual, leaving the store `σ'` and the buffers `Γ'`. -/
def InitRun (env : FnEnv) (N : ChanId → ℕ) (ρ : Proc) (Γ : ChanState)
    (σ' : LocalStore) (Γ' : ChanState) : Prop :=
  ∃ (μs : List LocalLabel) (ρ' : Proc),
    (localLTS env N).MTr ⟨ρ, LocalStore.empty, Γ⟩ μs ⟨ρ', σ', Γ'⟩ ∧ terminated N σ' Γ' ρ'

/-- Higher priority first. -/
def bootLE (prog : Program) (p q : PDId) : Prop := priorityOf prog q ≤ priorityOf prog p

instance (prog : Program) : DecidableRel (bootLE prog) :=
  fun _ _ => inferInstanceAs (Decidable (_ ≤ _))
instance (prog : Program) : Std.Total (bootLE prog) := ⟨fun _ _ => le_total _ _⟩
instance (prog : Program) : IsTrans PDId (bootLE prog) := ⟨fun _ _ _ h₁ h₂ => le_trans h₂ h₁⟩

/-- The boot order: the declared PDs by priority, highest first — MicroKit
    runs a PD's constructor when the PD first runs. -/
noncomputable def bootOrder (prog : Program) : List PDId :=
  prog.pds.toList.insertionSort (bootLE prog)

/-- **Init.** The constructors of `ps` run in order, each from the empty
    store over the buffers the previous ones left; when all have run, every
    PD is parked over its constructor's store (`initGlobalState`). -/
inductive BootFrom (prog : Program) (env : FnEnv) :
    List PDId → InitStoreFn → ChanState → GlobalState → Prop
  | nil {store : InitStoreFn} {Γ : ChanState} :
      BootFrom prog env [] store Γ (initGlobalState store Γ)
  | cons {p : PDId} {ps : List PDId} {store : InitStoreFn} {Γ : ChanState}
      {σ' : LocalStore} {Γ' : ChanState} {gs : GlobalState}
      (hrun : InitRun env prog.capacity (initOf prog p) Γ σ' Γ')
      (hrest : BootFrom prog env ps (Function.update store p σ') Γ' gs) :
      BootFrom prog env (p :: ps) store Γ gs

/-- The booted configuration: every declared constructor has run, in boot
    order, from the empty stores and empty buffers. -/
def Boot (prog : Program) (env : FnEnv) (gs₀ : GlobalState) : Prop :=
  BootFrom prog env (bootOrder prog) (fun _ => LocalStore.empty) (emptyBuffers prog) gs₀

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

/-- PD `p` has no local step enabled. -/
def GlobalState.quiet (prog : Program) (gs : GlobalState) (p : PDId) : Prop :=
  ¬ canStep prog.capacity (gs.store p) gs.chan (gs.invocation prog p)

/-- PD `p` offers a receive on `c` at its frontier. -/
def GlobalState.waits (prog : Program) (gs : GlobalState) (p : PDId) (c : ChanId) : Prop :=
  waitsOn prog.capacity (gs.store p) gs.chan (gs.invocation prog p) c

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
