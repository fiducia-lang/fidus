module

public import CoreFi.Ring.Ends
public import CoreFi.Microkit.Scheduler

/-!
# The rings under MicroKit's machine

MicroKit's machine (`Microkit/Scheduler.lean`) takes a send, a receive and the
signalling of a channel as one step each. Here every asynchronous channel
runs as fic's runtime ring does (`Ring/Ends.lean`), one step per access to the
memory the channel's two ends share, interleaved with every other PD's steps
and every other ring's: the machine with rings (`Machine`, `MachineTr`).

* A PD's computation events are steps of its llts, as in the glts.
* A send is the ring's sender steps, taken by the channel's sender: it
  decides there is room, writes the slot, stores the advanced `tail` (the
  value is in: **Send**, the glts's step), swaps the signal word and
  notifies; or it finds the ring full (**Loss**, the glts's step).
* A receive is the ring's receiver steps, taken by the channel's receiver:
  it loads `tail`, reads the slot and stores the advanced `head` (**Recv**,
  the glts's step); or it finds nothing, requests a signal and re-checks.
* **Park**: a PD in its event loop returns to the kernel once a receive on
  every channel it waits on has found nothing, its request for a signal
  standing (`ghost.requested`), as MicroKit's park requests a signal on
  every channel the PD waits on (`ParkTr.park`). **Wake**: a pending
  notification on one of its channels runs it again.

Every other step of a ring is internal. A PD is in one channel operation at a
time (`Machine.freeToSend`, `Machine.freeToRecv`). Sync channels have no ring
and no rule here: the machine is for programs whose channels are all
asynchronous.

`MachineTr.ring_run`: each ring of the machine, taken alone, runs as the
ring's two ends (`EndsTr`), so what is proved of the two ends holds of every
ring of the machine. `MachineRefines.lean` proves the machine refines the
glts on MicroKit.
-/

@[expose] public section

namespace CoreFi

/-- PD `p` is the sender of the asynchronous channel `c`. -/
def Program.ringSender (prog : Program) (c : ChanId) (p : PDId) : Prop :=
  ∃ ch, prog.channels.lookup c = some ch ∧ ch.kind = .async ∧ ch.sender = p

/-- PD `p` is the receiver of the asynchronous channel `c`. -/
def Program.ringReceiver (prog : Program) (c : ChanId) (p : PDId) : Prop :=
  ∃ ch, prog.channels.lookup c = some ch ∧ ch.kind = .async ∧ ch.receiver = p

/-- The receiver of an async channel is the PD that is its receiver. -/
theorem Program.ringReceiver.eq {prog : Program} {c : ChanId} {p q : PDId} (hr : prog.ringReceiver c p)
    (hq : ∃ ch, prog.channels.lookup c = some ch ∧ ch.receiver = q) : p = q := by
  obtain ⟨ch, hch, -, rfl⟩ := hr
  obtain ⟨ch', hch', rfl⟩ := hq
  rw [hch] at hch'
  cases hch'
  rfl

/-- A channel has one receiver. -/
theorem Program.ringReceiver_unique {prog : Program} {c : ChanId} {p q : PDId}
    (hp : prog.ringReceiver c p) (hq : prog.ringReceiver c q) : p = q :=
  let ⟨ch, hch, _, h⟩ := hq; hp.eq ⟨ch, hch, h⟩

theorem Program.ringSender_unique {prog : Program} {c : ChanId} {p q : PDId} (hp : prog.ringSender c p)
    (hq : prog.ringSender c q) : p = q := by
  obtain ⟨ch, hch, -, rfl⟩ := hp
  obtain ⟨ch', hch', -, rfl⟩ := hq
  rw [hch] at hch'
  cases hch'
  rfl

theorem Program.ringSender.async {prog : Program} {c : ChanId} {p : PDId} (h : prog.ringSender c p) :
    c ∈ prog.asyncChans :=
  let ⟨_, hch, hk, _⟩ := h; Program.mem_asyncChans_of_lookup hch hk

theorem Program.ringReceiver.async {prog : Program} {c : ChanId} {p : PDId} (h : prog.ringReceiver c p) :
    c ∈ prog.asyncChans :=
  let ⟨_, hch, hk, _⟩ := h; Program.mem_asyncChans_of_lookup hch hk

namespace Ring

open Cslib Classical

/-- The machine with rings: the glts's configuration, a ring per channel, and
    which PDs run. -/
structure Machine where
  gs    : GlobalState
  rings : ChanId → Ends Val
  /-- The PD runs; `false` when it has returned to the kernel. -/
  awake : PDId → Bool

namespace Machine

variable (prog : Program) (m : Machine)

/-- PD `p` is in an operation on the ring of `c`, sending or receiving. -/
def busyOn (p : PDId) (c : ChanId) : Prop :=
  (prog.ringSender c p ∧ (m.rings c).spc ≠ .idle) ∨
    (prog.ringReceiver c p ∧ (m.rings c).rpc ≠ .idle)

/-- PD `p` is in no channel operation. -/
def idle (p : PDId) : Prop := ∀ c, ¬ m.busyOn prog p c

/-- PD `p` is in no channel operation but, maybe, a send on `c`. -/
def freeToSend (p : PDId) (c : ChanId) : Prop :=
  (∀ c', c' ≠ c → ¬ m.busyOn prog p c') ∧ (prog.ringReceiver c p → (m.rings c).rpc = .idle)

/-- PD `p` is in no channel operation but, maybe, a receive on `c`. -/
def freeToRecv (p : PDId) (c : ChanId) : Prop :=
  (∀ c', c' ≠ c → ¬ m.busyOn prog p c') ∧ (prog.ringSender c p → (m.rings c).spc = .idle)

/-- The ring of `c`, replaced. -/
def setRing (c : ChanId) (r : Ends Val) : Machine :=
  { m with rings := Function.update m.rings c r }

/-- PD `p` returns to the kernel: it and the rings it receives on sleep. -/
noncomputable def parkPD (p : PDId) : Machine :=
  { m with
    awake := Function.update m.awake p false
    rings := fun c =>
      if prog.ringReceiver c p then { (m.rings c) with awake := false } else m.rings c }

/-- The notification on `c` runs PD `p` again, and is cleared: the ring of `c`
    is woken, the other rings `p` receives on run. -/
noncomputable def wakePD (p : PDId) (c : ChanId) : Machine :=
  { m with
    awake := Function.update m.awake p true
    rings := fun c' =>
      if c' = c then
        let r := m.rings c
        { r with awake := true, pend := false, ghost := { r.ghost with requested := false } }
      else if prog.ringReceiver c' p then { (m.rings c') with awake := true }
      else m.rings c' }

-- What these do to a ring's pcs and request, stated once: the invariants'
-- preservation proofs read them.

/-- Replacing a ring by one with the same sender's pc leaves every sender's pc. -/
theorem setRing_spc {m : Machine} {c₀ : ChanId} {r : Ends Val} (h : r.spc = (m.rings c₀).spc)
    (c : ChanId) : ((m.setRing c₀ r).rings c).spc = (m.rings c).spc := by
  by_cases hc : c = c₀
  · subst hc; simpa [setRing] using h
  · simp [setRing, hc]

/-- Replacing a ring by one with the same receiver's pc leaves every receiver's pc. -/
theorem setRing_rpc {m : Machine} {c₀ : ChanId} {r : Ends Val} (h : r.rpc = (m.rings c₀).rpc)
    (c : ChanId) : ((m.setRing c₀ r).rings c).rpc = (m.rings c).rpc := by
  by_cases hc : c = c₀
  · subst hc; simpa [setRing] using h
  · simp [setRing, hc]

@[simp] theorem parkPD_spc (p : PDId) (c : ChanId) :
    ((m.parkPD prog p).rings c).spc = (m.rings c).spc := by
  by_cases hcp : prog.ringReceiver c p <;> simp [parkPD, hcp]

@[simp] theorem parkPD_rpc (p : PDId) (c : ChanId) :
    ((m.parkPD prog p).rings c).rpc = (m.rings c).rpc := by
  by_cases hcp : prog.ringReceiver c p <;> simp [parkPD, hcp]

@[simp] theorem parkPD_requested (p : PDId) (c : ChanId) :
    ((m.parkPD prog p).rings c).ghost.requested = (m.rings c).ghost.requested := by
  by_cases hcp : prog.ringReceiver c p <;> simp [parkPD, hcp]

@[simp] theorem wakePD_spc (p : PDId) (c₀ c : ChanId) :
    ((m.wakePD prog p c₀).rings c).spc = (m.rings c).spc := by
  by_cases hc : c = c₀
  · subst hc; simp [wakePD]
  · by_cases hcp : prog.ringReceiver c p <;> simp [wakePD, hc, hcp]

@[simp] theorem wakePD_rpc (p : PDId) (c₀ c : ChanId) :
    ((m.wakePD prog p c₀).rings c).rpc = (m.rings c).rpc := by
  by_cases hc : c = c₀
  · subst hc; simp [wakePD]
  · by_cases hcp : prog.ringReceiver c p <;> simp [wakePD, hc, hcp]

/-- A wake withdraws the request on the ring of its notification only. -/
theorem wakePD_requested (p : PDId) {c₀ c : ChanId} (hc : c ≠ c₀) :
    ((m.wakePD prog p c₀).rings c).ghost.requested = (m.rings c).ghost.requested := by
  by_cases hcp : prog.ringReceiver c p <;> simp [wakePD, hc, hcp]

end Machine

/-- **The machine with rings.** -/
inductive MachineTr (prog : Program) (env : FnEnv) : Machine → ParkLabel → Machine → Prop where
  /-- A computation event of a PD that runs and is in no channel operation. -/
  | comp {m : Machine} {p : PDId} {l : LocalLabel} {sp' : LocalState}
      (hawake : m.awake p = true) (hidle : m.idle prog p) (hcomp : ∃ a, l.base = .comp a)
      (h : LocalTr env prog.capacity (m.gs.invocationState prog p) l sp') :
      MachineTr prog env m (.vis (liftLabel p l))
        { m with gs := (m.gs.setLocalFrom p sp').settle prog }
  /-- A step of `fi_send` the glts does not see: deciding there is room,
      writing the slot, swapping the signal word, notifying. The sender
      starts a send it offers. -/
  | send {m : Machine} {p : PDId} {c : ChanId} {r : Ends Val}
      (hs : prog.ringSender c p) (hawake : m.awake p = true) (hfree : m.freeToSend prog p c)
      (h : EndsTr (prog.capacity c) (m.rings c) .τ r)
      (hrpc : r.rpc = (m.rings c).rpc) (hring : r.awake = (m.rings c).awake)
      (hstart : (m.rings c).spc = .idle →
        ∃ v l sp', r.spc = .write v ∧ l.base = .send c v ∧
          LocalTr env prog.capacity (m.gs.invocationState prog p) l sp') :
      MachineTr prog env m .τ (m.setRing c r)
  /-- **Loss**: `fi_send` finds the ring full. -/
  | loss {m : Machine} {p : PDId} {c : ChanId} {v : Val} {r : Ends Val} {l : LocalLabel}
      {sp' : LocalState}
      (hs : prog.ringSender c p) (hawake : m.awake p = true) (hidle : m.idle prog p)
      (h : EndsTr (prog.capacity c) (m.rings c) (.loss v) r) (hl : l.base = .send c v)
      (hstep : LocalTr env prog.capacity (m.gs.invocationState prog p) l sp') :
      MachineTr prog env m (.vis (liftLabel p l))
        { m.setRing c r with gs := (m.gs.setLocalFrom p sp').settle prog }
  /-- **Send**: `fi_send` stores the advanced `tail`; the value is in. -/
  | publish {m : Machine} {p : PDId} {c : ChanId} {v : Val} {r : Ends Val} {l : LocalLabel}
      {sp' : LocalState}
      (hs : prog.ringSender c p) (hawake : m.awake p = true) (hfree : m.freeToSend prog p c)
      (h : EndsTr (prog.capacity c) (m.rings c) (.send v) r) (hl : l.base = .send c v)
      (hstep : LocalTr env prog.capacity (m.gs.invocationState prog p) l sp') :
      MachineTr prog env m (.vis (liftLabel p l))
        { m.setRing c r with gs := (m.gs.setLocalFrom p sp').settle prog }
  /-- A step of `fi_recv` the glts does not see: the loads of `tail`, the
      request and its cancelling, the re-check, the read of the slot; or
      finding nothing. The receiver starts a receive it waits on. -/
  | recv {m : Machine} {p : PDId} {c : ChanId} {μ : Op Val} {r : Ends Val}
      (hr : prog.ringReceiver c p) (hawake : m.awake p = true) (hfree : m.freeToRecv prog p c)
      (h : EndsTr (prog.capacity c) (m.rings c) μ r) (hμ : μ = .τ ∨ μ = .empty)
      (hspc : r.spc = (m.rings c).spc) (hring : r.awake = (m.rings c).awake)
      (hstart : (m.rings c).rpc = .idle → m.gs.waits prog p c) :
      MachineTr prog env m .τ (m.setRing c r)
  /-- **Recv**: `fi_recv` stores the advanced `head`; the value is taken. -/
  | take {m : Machine} {p : PDId} {c : ChanId} {v : Val} {r : Ends Val} {l : LocalLabel}
      {sp' : LocalState}
      (hr : prog.ringReceiver c p) (hawake : m.awake p = true) (hfree : m.freeToRecv prog p c)
      (h : EndsTr (prog.capacity c) (m.rings c) (.recv v) r) (hl : l.base = .recv c v)
      (hstep : LocalTr env prog.capacity (m.gs.invocationState prog p) l sp') :
      MachineTr prog env m (.vis (liftLabel p l))
        { m.setRing c r with gs := (m.gs.setLocalFrom p sp').settle prog }
  /-- **Park**: a PD that runs, in no channel operation and in its event loop,
      whose last receive on every channel it waits on found nothing,
      returns to the kernel. -/
  | park {m : Machine} {p : PDId}
      (hawake : m.awake p = true) (hidle : m.idle prog p) (hskip : m.gs.proc p = .skip)
      (hdrained : ∀ c, m.gs.waits prog p c → (m.rings c).ghost.requested = true) :
      MachineTr prog env m .τ (m.parkPD prog p)
  /-- **Wake**: a pending notification on a channel a parked PD receives on
      runs it again. -/
  | wake {m : Machine} {p : PDId} {c : ChanId}
      (hawake : m.awake p = false) (hr : prog.ringReceiver c p)
      (hpend : (m.rings c).pend = true) :
      MachineTr prog env m .τ (m.wakePD prog p c)

/-- The machine with rings as an LTS. -/
def machineLTS (prog : Program) (env : FnEnv) : LTS Machine ParkLabel :=
  ⟨MachineTr prog env⟩

-- ───────────────────────────────────────────────────────────────────
-- Each ring runs as the two ends
-- ───────────────────────────────────────────────────────────────────

/-- A ring sleeps exactly when its receiver does. -/
def Machine.Coherent (prog : Program) (m : Machine) : Prop :=
  ∀ c p, prog.ringReceiver c p → (m.rings c).awake = m.awake p

variable {prog : Program} {env : FnEnv}

/-- Every step keeps the rings' sleep the receivers'. -/
theorem MachineTr.coherent {m m' : Machine} {μ : ParkLabel} (h : MachineTr prog env m μ m')
    (hc : m.Coherent prog) : m'.Coherent prog := by
  intro c q hq
  cases h with
  | comp => exact hc c q hq
  | @send p c₀ r _ _ _ _ _ hring _ | @recv p c₀ _ r _ _ _ _ _ _ hring _ =>
    by_cases hc₀ : c = c₀
    · subst hc₀; simp [Machine.setRing, hring, hc c q hq]
    · simp [Machine.setRing, hc₀, hc c q hq]
  | @loss p c₀ _ r _ _ _ _ _ h _ _ | @publish p c₀ _ r _ _ _ _ _ h _ _
  | @take p c₀ _ r _ _ _ _ _ h _ _ =>
    by_cases hc₀ : c = c₀
    · subst hc₀
      have : r.awake = (m.rings c).awake := by cases h; rfl
      simp [Machine.setRing, this, hc c q hq]
    · simp [Machine.setRing, hc₀, hc c q hq]
  | @park p _ _ _ _ =>
    by_cases hq' : q = p
    · subst hq'; simp [Machine.parkPD, hq]
    · have : ¬ prog.ringReceiver c p := fun hp => hq' (Program.ringReceiver_unique hq hp)
      simp [Machine.parkPD, this, Function.update_of_ne hq', hc c q hq]
  | @wake p c₀ _ hr _ =>
    by_cases hq' : q = p
    · subst hq'
      by_cases hc₀ : c = c₀
      · subst hc₀; simp [Machine.wakePD]
      · simp [Machine.wakePD, hc₀, hq]
    · have hcp : ¬ prog.ringReceiver c p := fun hp => hq' (Program.ringReceiver_unique hq hp)
      have hc₀ : c ≠ c₀ := fun h => hcp (h ▸ hr)
      simp [Machine.wakePD, hc₀, hcp, Function.update_of_ne hq', hc c q hq]

/-- A park moves each ring by its receiver's park, or leaves it. -/
theorem Machine.parkPD_ring {m : Machine} {p : PDId} (hc : m.Coherent prog)
    (hawake : m.awake p = true) (hidle : m.idle prog p) (c : ChanId) :
    (m.parkPD prog p).rings c = m.rings c ∨
      EndsTr (prog.capacity c) (m.rings c) .τ ((m.parkPD prog p).rings c) := by
  by_cases hcp : prog.ringReceiver c p
  · right
    simp only [Machine.parkPD, hcp, ite_true]
    exact .park (by
      by_contra hne
      exact hidle c (.inr ⟨hcp, hne⟩)) (by rw [hc c p hcp, hawake])
  · left; simp [Machine.parkPD, hcp]

/-- A wake moves the ring of its notification by the receiver's wake, each
    other ring its PD receives on by the receiver's run, and leaves the rest. -/
theorem Machine.wakePD_ring {m : Machine} {p : PDId} {c₀ : ChanId} (hc : m.Coherent prog)
    (hawake : m.awake p = false) (hr : prog.ringReceiver c₀ p)
    (hpend : (m.rings c₀).pend = true) (c : ChanId) :
    (m.wakePD prog p c₀).rings c = m.rings c ∨
      EndsTr (prog.capacity c) (m.rings c) .τ ((m.wakePD prog p c₀).rings c) := by
  by_cases hc₀ : c = c₀
  · subst hc₀
    right
    simpa [Machine.wakePD] using
      EndsTr.wake (N := prog.capacity c) (s := m.rings c) (by rw [hc c p hr, hawake]) hpend
  · by_cases hcp : prog.ringReceiver c p
    · right
      simpa [Machine.wakePD, hc₀, hcp] using
        EndsTr.run (N := prog.capacity c) (s := m.rings c) (by rw [hc c p hcp, hawake])
    · left; simp [Machine.wakePD, hc₀, hcp]

/-- **Each ring of the machine runs as the two ends.** A step of the machine
    moves the ring of each channel by a run of `EndsTr`: a step of its sender
    or receiver, a park or a wake of its receiver, or nothing. -/
theorem MachineTr.ring_run {m m' : Machine} {μ : ParkLabel} (h : MachineTr prog env m μ m')
    (hc : m.Coherent prog) (c : ChanId) :
    ∃ μs, (endsLTS Val (prog.capacity c)).MTr (m.rings c) μs (m'.rings c) := by
  cases h with
  | comp => exact ⟨[], .refl⟩
  | @send p c₀ r _ _ _ hstep _ _ _ | @recv p c₀ _ r _ _ _ hstep _ _ _ _ =>
    by_cases hc₀ : c = c₀
    · subst hc₀; exact ⟨[_], .single _ (show EndsTr _ _ _ _ by simpa [Machine.setRing] using hstep)⟩
    · exact ⟨[], by simp [Machine.setRing, hc₀]⟩
  | @loss p c₀ _ r _ _ _ _ _ hstep _ _ | @publish p c₀ _ r _ _ _ _ _ hstep _ _
  | @take p c₀ _ r _ _ _ _ _ hstep _ _ =>
    by_cases hc₀ : c = c₀
    · subst hc₀; exact ⟨[_], .single _ (show EndsTr _ _ _ _ by simpa [Machine.setRing] using hstep)⟩
    · exact ⟨[], by simp [Machine.setRing, hc₀]⟩
  | @park p hawake hidle _ _ =>
    rcases Machine.parkPD_ring hc hawake hidle c with h | h
    · exact ⟨[], by rw [h]; exact .refl⟩
    · exact ⟨[.τ], .single _ h⟩
  | @wake p c₀ hawake hr hpend =>
    rcases Machine.wakePD_ring hc hawake hr hpend c with h | h
    · exact ⟨[], by rw [h]; exact .refl⟩
    · exact ⟨[.τ], .single _ h⟩

end Ring

end CoreFi
