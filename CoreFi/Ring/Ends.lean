import CoreFi.Ring.Arithmetic
import CoreFi.Ring.Queue

/-!
# The ring's two ends

fic's runtime ring as its sender and its receiver run it (`filib/src/ring.rs`,
`chan.rs`): one step of this system is one access to the memory the two
share, taken in the order `fi_send` and `fi_recv` make them, and the steps of
the two ends interleave freely. That is a single core preempted anywhere,
under sequential consistency; the weaker orderings the code asks for are a
separate matter (Lê et al., SBAC-PAD 2013).

## The shared words

`head` and `tail` (indices mod `2N`, `Arithmetic.lean`), the slots, the signal
word (`signalled = false`: the receiver asks to be notified, so a zeroed ring
starts out asking), and Microkit's pending notification `pend`.

## The sender, `fi_send v`

1. Load `head`. On a full ring return: **Loss** (`full`). Else go on (`room`).
2. Write the value to the slot of `tail` (`write`).
3. Store the advanced `tail` (`publish`): the value is in, **Send**.
4. Swap the signal word to `true` (`claimAsked`, `claimQuiet`), and if it was
   `false`, notify (`notify`).

## The receiver, `fi_recv`

1. Load `tail`. If the ring holds a value (`loadFound`), read the slot of
   `head` (`copy`) and store the advanced `head` (`take`): **Recv**.
2. Else (`loadEmpty`) ask: store `false` to the signal word (`ask`), and
   re-check, loading `tail` again. Still empty (`recheckEmpty`): return,
   having found nothing. A value arrived meanwhile (`recheckFound`): withdraw
   the request (`retract`) and reprocess, receiving as in 1
   (`reprocessFound`).

The receiver also returns to the kernel (`park`), where a pending
notification wakes it (`wake`). `fi_ready` is step 1's load alone and changes
nothing, so it has no step here.

## The scheduler

Which end runs next is not decided here: the steps interleave freely, and
the kernel may run a parked receiver for a reason this ring does not show
(`run`), as when another of its channels is notified. Every scheduler's runs
are among these, so what holds of every run here holds under any scheduler.

## What the receiver owes

The protocol notifies a receiver only if its last receive on this ring found
nothing. One that takes a value and returns to the kernel, or returns without
trying, leaves no request standing: the signal word stays set and later sends
do not notify. So a receiver must receive until it finds nothing before it
parks, and `no_lost_wakeup` is stated for one that has (`asked`).

## The echo server's protocol

This is the signalling protocol of sDDF's queues, as the echo server runs it,
and the names here follow it:

| Echo server (sDDF) | `ring.rs` | Here |
|---|---|---|
| the drain loop ends: the queue is empty | the first `deq` returns `false` | `loadEmpty` |
| `net_request_signal_active` | `signalled = 0` | `ask` |
| the re-check, `net_queue_empty_active` | `is_empty()` in `request_signal` | `recheckEmpty`, `recheckFound` |
| `net_cancel_signal_active`, `reprocess = true` | `signalled = 1`, then `deq` again | `retract`, `reprocessFound` |
| sender: `net_require_signal`, cancel, notify | `take_signal`, a swap | `claimAsked`, `claimQuiet`, `notify` |

The re-check closes one gap: a value that arrives after the receiver last
found the ring empty and before it stores its request meets no request, so
its sender does not notify. `Recheck.lean` shows that without the re-check
that value's wake-up is lost.

## Ghost state

`enqs` and `deqs` count the values ever sent and received: Lamport's
unbounded counters, which the indices are the residues of. `asked` records
that the receiver's last receive found nothing and that it has neither tried
again nor been woken since. No step reads them.

## Results

* `Tracks`, `EndsTr.tracks`: the indices are the counters mod `2N` and the
  counters stay `N` apart at most; the sender writes a slot only with room,
  the receiver reads one only when a value is there.
* `EndsTr.empty_asked`: a receive that finds nothing leaves the receiver
  asking, as reprocessing never finds the ring empty
  (`Tracks.reprocess_found`).
* `Asking`, `EndsTr.asking`: the signalling protocol's invariant.
* `Asking.owes`, `no_lost_wakeup`: a receiver that found nothing is owed a
  notification for any value that arrives after: it is pending, or the sender
  is about to raise it; once the sender is done, it is pending.
* `reachable_tracks`, `reachable_no_lost_wakeup`: both hold of every state
  reached from a zeroed ring.
-/

namespace CoreFi.Ring

open Cslib

variable {α : Type}

/-- Where the sender is in `fi_send`. -/
inductive SendPc (α : Type) where
  | idle
  /-- About to write `v` to the slot of `tail`. -/
  | write (v : α)
  /-- About to store the advanced `tail`. -/
  | publish (v : α)
  /-- About to swap the signal word. -/
  | claim
  /-- About to notify the receiver. -/
  | notify

/-- Where the receiver is in `fi_recv`. -/
inductive RecvPc (α : Type) where
  | idle
  /-- Found nothing: about to store its request. -/
  | ask
  /-- Asked: about to re-check, loading `tail` again. -/
  | recheck
  /-- A value arrived: about to withdraw the request. -/
  | retract
  /-- Withdrew: about to reprocess, receiving again. -/
  | reprocess
  /-- About to read the slot of `head`. -/
  | copy
  /-- Read `v`: about to store the advanced `head`. -/
  | take (v : α)

/-- The sender has decided there is room and not yet published. -/
@[simp] def SendPc.writing : SendPc α → Prop
  | .write _ | .publish _ => True
  | _ => False

/-- The receiver has seen a value and not yet taken it. -/
@[simp] def RecvPc.taking : RecvPc α → Prop
  | .retract | .reprocess | .copy | .take _ => True
  | _ => False

/-- The ring and its two ends. -/
structure Ends (α : Type) where
  /-- The receiver's index. -/
  head : ℕ
  /-- The sender's index. -/
  tail : ℕ
  slots : ℕ → α
  /-- `false`: the receiver asks to be notified. -/
  signalled : Bool
  /-- Microkit's pending notification. -/
  pend : Bool
  spc : SendPc α
  rpc : RecvPc α
  /-- The receiver runs; `false` when it has returned to the kernel. -/
  awake : Bool
  /-- Ghost: the values ever received. -/
  deqs : ℕ
  /-- Ghost: the values ever sent. -/
  enqs : ℕ
  /-- Ghost: the last receive found nothing, with no receive or wake since. -/
  asked : Bool

/-- A zeroed ring, the sender idle, the receiver waiting in the kernel. -/
def Ends.init (slots : ℕ → α) : Ends α where
  head := 0
  tail := 0
  slots := slots
  signalled := false
  pend := false
  spc := .idle
  rpc := .idle
  awake := false
  deqs := 0
  enqs := 0
  asked := true

/-- The steps of the two ends over a ring of `N` slots. -/
inductive EndsTr (N : ℕ) : Ends α → Op α → Ends α → Prop where
  /-- The sender loads `head`: full, the send is lost. -/
  | full {s : Ends α} {v : α} (hpc : s.spc = .idle) (hfull : N ≤ len N s.tail s.head) :
      EndsTr N s (.loss v) s
  /-- The sender loads `head`: room. -/
  | room {s : Ends α} {v : α} (hpc : s.spc = .idle) (hroom : len N s.tail s.head < N) :
      EndsTr N s .τ { s with spc := .write v }
  /-- The sender writes the slot of `tail`. -/
  | write {s : Ends α} {v : α} (hpc : s.spc = .write v) :
      EndsTr N s .τ
        { s with slots := Function.update s.slots (slotIdx N s.tail) v, spc := .publish v }
  /-- The sender stores the advanced `tail`: the value is in. -/
  | publish {s : Ends α} {v : α} (hpc : s.spc = .publish v) :
      EndsTr N s (.send v)
        { s with tail := advance N s.tail, enqs := s.enqs + 1, spc := .claim }
  /-- The sender swaps the signal word and finds a request. -/
  | claimAsked {s : Ends α} (hpc : s.spc = .claim) (hsig : s.signalled = false) :
      EndsTr N s .τ { s with signalled := true, spc := .notify }
  /-- The sender swaps the signal word and finds none. -/
  | claimQuiet {s : Ends α} (hpc : s.spc = .claim) (hsig : s.signalled = true) :
      EndsTr N s .τ { s with spc := .idle }
  /-- The sender notifies. -/
  | notify {s : Ends α} (hpc : s.spc = .notify) :
      EndsTr N s .τ { s with pend := true, spc := .idle }
  /-- The receiver loads `tail`: nothing there. -/
  | loadEmpty {s : Ends α} (hpc : s.rpc = .idle) (hawake : s.awake = true)
      (hempty : len N s.tail s.head = 0) :
      EndsTr N s .τ { s with rpc := .ask, asked := false }
  /-- The receiver loads `tail`: a value is there. -/
  | loadFound {s : Ends α} (hpc : s.rpc = .idle) (hawake : s.awake = true)
      (hfound : len N s.tail s.head ≠ 0) :
      EndsTr N s .τ { s with rpc := .copy, asked := false }
  /-- The receiver stores its request. -/
  | ask {s : Ends α} (hpc : s.rpc = .ask) :
      EndsTr N s .τ { s with signalled := false, rpc := .recheck }
  /-- The receiver re-checks, loading `tail` again: still nothing. It found
      nothing. -/
  | recheckEmpty {s : Ends α} (hpc : s.rpc = .recheck)
      (hempty : len N s.tail s.head = 0) :
      EndsTr N s .empty { s with rpc := .idle, asked := true }
  /-- The receiver re-checks, loading `tail` again: a value arrived. -/
  | recheckFound {s : Ends α} (hpc : s.rpc = .recheck)
      (hfound : len N s.tail s.head ≠ 0) :
      EndsTr N s .τ { s with rpc := .retract }
  /-- The receiver withdraws its request. -/
  | retract {s : Ends α} (hpc : s.rpc = .retract) :
      EndsTr N s .τ { s with signalled := true, rpc := .reprocess }
  /-- The receiver reprocesses and loads `tail`: nothing there. -/
  | reprocessEmpty {s : Ends α} (hpc : s.rpc = .reprocess)
      (hempty : len N s.tail s.head = 0) :
      EndsTr N s .empty { s with rpc := .idle }
  /-- The receiver reprocesses and loads `tail`: a value is there. -/
  | reprocessFound {s : Ends α} (hpc : s.rpc = .reprocess)
      (hfound : len N s.tail s.head ≠ 0) :
      EndsTr N s .τ { s with rpc := .copy }
  /-- The receiver reads the slot of `head`. -/
  | copy {s : Ends α} (hpc : s.rpc = .copy) :
      EndsTr N s .τ { s with rpc := .take (s.slots (slotIdx N s.head)) }
  /-- The receiver stores the advanced `head`: the value is taken. -/
  | take {s : Ends α} {v : α} (hpc : s.rpc = .take v) :
      EndsTr N s (.recv v)
        { s with head := advance N s.head, deqs := s.deqs + 1, rpc := .idle }
  /-- The receiver returns to the kernel. -/
  | park {s : Ends α} (hpc : s.rpc = .idle) (hawake : s.awake = true) :
      EndsTr N s .τ { s with awake := false }
  /-- The kernel delivers the pending notification. -/
  | wake {s : Ends α} (hawake : s.awake = false) (hpend : s.pend = true) :
      EndsTr N s .τ { s with awake := true, pend := false, asked := false }
  /-- The kernel runs the receiver for a reason this ring does not show, as
      when another of its channels is notified. -/
  | run {s : Ends α} (hawake : s.awake = false) :
      EndsTr N s .τ { s with awake := true }

/-- The ring's two ends as an LTS. -/
def endsLTS (α : Type) (N : ℕ) : LTS (Ends α) (Op α) :=
  ⟨EndsTr N⟩

-- ───────────────────────────────────────────────────────────────────
-- The indices track Lamport's counters
-- ───────────────────────────────────────────────────────────────────

/-- The indices are the counters mod `2N`, the counters at most `N` apart;
    a sender that decided there is room has room, a receiver that has seen
    a value has one. -/
structure Tracks (N : ℕ) (s : Ends α) : Prop where
  head : s.head = s.deqs % (2 * N)
  tail : s.tail = s.enqs % (2 * N)
  le : s.deqs ≤ s.enqs
  bound : s.enqs ≤ s.deqs + N
  room : s.spc.writing → s.enqs < s.deqs + N
  some : s.rpc.taking → s.deqs < s.enqs

/-- The code's count is the counters' difference. -/
theorem Tracks.len_eq {N : ℕ} {s : Ends α} (hN : 0 < N) (inv : Tracks N s) :
    len N s.tail s.head = s.enqs - s.deqs := by
  rw [inv.head, inv.tail]
  exact len_mod hN inv.le inv.bound

theorem Tracks.init {N : ℕ} (slots : ℕ → α) : Tracks N (Ends.init slots) := by
  constructor <;> simp [Ends.init]

/-- Every step keeps the indices on the counters. -/
theorem EndsTr.tracks {N : ℕ} (hN : 0 < N) {s s' : Ends α} {μ : Op α}
    (h : EndsTr N s μ s') (inv : Tracks N s) : Tracks N s' := by
  have hlen := inv.len_eq hN
  have hT : advance N s.tail = (s.enqs + 1) % (2 * N) := by
    rw [inv.tail]; exact advance_mod hN _
  have hH : advance N s.head = (s.deqs + 1) % (2 * N) := by
    rw [inv.head]; exact advance_mod hN _
  obtain ⟨hh, ht, hle, hb, hroom, hsome⟩ := inv
  cases h <;> constructor <;> simp_all <;> omega

/-- Reprocessing, the receiver finds the value its re-check saw. -/
theorem Tracks.reprocess_found {N : ℕ} {s : Ends α} (hN : 0 < N) (inv : Tracks N s)
    (hpc : s.rpc = .reprocess) : len N s.tail s.head ≠ 0 := by
  have := inv.some (by simp [hpc])
  rw [inv.len_eq hN]
  omega

/-- A receive that finds nothing leaves the receiver asking: it is the
    re-check that found nothing (`recheckEmpty`), never the reprocessing
    (`reprocessEmpty`). -/
theorem EndsTr.empty_asked {N : ℕ} (hN : 0 < N) {s s' : Ends α}
    (h : EndsTr N s .empty s') (inv : Tracks N s) : s'.asked = true := by
  cases h with
  | recheckEmpty => rfl
  | reprocessEmpty hpc hempty => exact absurd hempty (inv.reprocess_found hN hpc)

-- ───────────────────────────────────────────────────────────────────
-- The signalling protocol
-- ───────────────────────────────────────────────────────────────────

/-- The signalling protocol's invariant.

* `busy`: a receiver inside `fi_recv` is running.
* `idle`: `asked` is of a receiver outside `fi_recv`.
* `owed`: once the request is stored, it stands, or the sender has claimed
  it and is about to notify, or the notification is pending.
* `seen`: while the request stands, a value in the ring has a sender that
  has yet to look at the signal word. -/
structure Asking (s : Ends α) : Prop where
  busy : s.rpc ≠ .idle → s.awake = true
  idle : s.asked = true → s.rpc = .idle
  owed : s.asked = true ∨ s.rpc = .recheck →
    s.signalled = false ∨ s.spc = .notify ∨ s.pend = true
  seen : s.asked = true → s.signalled = false → s.deqs < s.enqs → s.spc = .claim

theorem Asking.init (slots : ℕ → α) : Asking (Ends.init slots) := by
  constructor <;> simp [Ends.init]

/-- Every step keeps the protocol's invariant. -/
theorem EndsTr.asking {N : ℕ} (hN : 0 < N) {s s' : Ends α} {μ : Op α}
    (h : EndsTr N s μ s') (trk : Tracks N s) (inv : Asking s) : Asking s' := by
  have hlen := trk.len_eq hN
  have hle := trk.le
  obtain ⟨hbusy, hidle, howed, hseen⟩ := inv
  cases h <;> constructor
  all_goals simp_all
  all_goals omega

/-- **No lost wake-up.** A receiver that found nothing, and has neither
    tried again nor been woken, is owed a notification for a value in the
    ring: it is pending, or the sender is on its way to raising it. -/
theorem Asking.owes {s : Ends α} (inv : Asking s) (hasked : s.asked = true)
    (hvalue : s.deqs < s.enqs) :
    s.pend = true ∨ s.spc = .notify ∨ (s.spc = .claim ∧ s.signalled = false) := by
  rcases inv.owed (.inl hasked) with hsig | hnotify | hpend
  · exact .inr (.inr ⟨inv.seen hasked hsig hvalue, hsig⟩)
  · exact .inr (.inl hnotify)
  · exact .inl hpend

/-- **No lost wake-up**, with the sender done: the notification is pending. -/
theorem no_lost_wakeup {s : Ends α} (inv : Asking s) (hasked : s.asked = true)
    (hvalue : s.deqs < s.enqs) (hdone : s.spc = .idle) : s.pend = true := by
  rcases inv.owes hasked hvalue with h | h | ⟨h, _⟩
  · exact h
  · rw [hdone] at h; cases h
  · rw [hdone] at h; cases h

-- ───────────────────────────────────────────────────────────────────
-- From a zeroed ring
-- ───────────────────────────────────────────────────────────────────

/-- Both invariants hold along every run. -/
theorem run_invariants {N : ℕ} (hN : 0 < N) {s₀ s : Ends α} {μs : List (Op α)}
    (h : (endsLTS α N).MTr s₀ μs s) (trk : Tracks N s₀) (ask : Asking s₀) :
    Tracks N s ∧ Asking s := by
  induction h with
  | refl => exact ⟨trk, ask⟩
  | stepL hstep _ ih => exact ih (EndsTr.tracks hN hstep trk) (EndsTr.asking hN hstep trk ask)

/-- The indices track the counters in every state reached from a zeroed ring. -/
theorem reachable_tracks {N : ℕ} (hN : 0 < N) {slots : ℕ → α} {s : Ends α}
    {μs : List (Op α)} (h : (endsLTS α N).MTr (Ends.init slots) μs s) : Tracks N s :=
  (run_invariants hN h (Tracks.init slots) (Asking.init slots)).1

/-- **No lost wake-up**, in every state reached from a zeroed ring: a
    receiver that found nothing (or has not run yet) and is not woken, a
    value in the ring, the sender done; then the notification is pending. -/
theorem reachable_no_lost_wakeup {N : ℕ} (hN : 0 < N) {slots : ℕ → α} {s : Ends α}
    {μs : List (Op α)} (h : (endsLTS α N).MTr (Ends.init slots) μs s)
    (hasked : s.asked = true) (hvalue : s.deqs < s.enqs) (hdone : s.spc = .idle) :
    s.pend = true :=
  no_lost_wakeup (run_invariants hN h (Tracks.init slots) (Asking.init slots)).2
    hasked hvalue hdone

/-- The theorem's hypotheses are met: the first value sent to a receiver that
    has not run yet leaves it owed a notification, the sender done. -/
example {N : ℕ} (hN : 0 < N) (slots : ℕ → α) (v : α) :
    ∃ s μs, (endsLTS α N).MTr (Ends.init slots) μs s ∧
      s.asked = true ∧ s.deqs < s.enqs ∧ s.spc = .idle := by
  have h₁ : EndsTr N (Ends.init slots) .τ { Ends.init slots with spc := .write v } :=
    .room rfl (by simpa [Ends.init, len] using hN)
  exact ⟨_, _,
    .stepL h₁ (.stepL (EndsTr.write rfl) (.stepL (EndsTr.publish rfl)
      (.stepL (EndsTr.claimAsked rfl rfl) (.stepL (EndsTr.notify rfl) .refl)))),
    rfl, Nat.zero_lt_one, rfl⟩

end CoreFi.Ring
