module

public import CoreFi.Ring.Ends

/-!
# The receiver's re-check is needed

`Ends.lean` proves that the ring loses no wake-up. This module shows the
proof is about something: take away the receiver's re-check, its load of
`tail` after it stores its request, and a wake-up is lost. It is the re-check
of the echo server's queues, after `net_request_signal_active`.

`BlindTr` is the two ends with one more step, `blind`: a receiver that found
nothing stores its request and returns at once, without the re-check.
`blind_loses_a_wakeup` is a run of it, on a ring of any size, that ends
with the receiver parked, a value in the ring, the sender done, and no
notification pending: the state `no_lost_wakeup` rules out.

The run: the first value is sent, notified and taken. The receiver loads
`tail` and finds nothing. Before it stores its request, the sender sends a
second value and swaps the signal word, which holds no request yet, so it
does not notify. The receiver then stores its request, returns and parks.
With the re-check it would have seen the value.

The value then waits for as long as the sender sends nothing more: the
request stands, so the next send would notify, and nothing else on this ring
will.
-/

@[expose] public section

namespace CoreFi.Ring

open Cslib

variable {α : Type}

/-- The two ends, and a receiver that may skip its re-check. -/
inductive BlindTr (N : ℕ) : Ends α → Op α → Ends α → Prop where
  /-- A step of the two ends. -/
  | ends {s s' : Ends α} {μ : Op α} (h : EndsTr N s μ s') : BlindTr N s μ s'
  /-- The receiver stores its request and returns without the re-check. -/
  | blind {s : Ends α} (hpc : s.rpc = .request) :
      BlindTr N s .empty { s with signalled := false, rpc := .idle, ghost.requested := true }

/-- The two ends with the blind receiver as an LTS. -/
def blindLTS (α : Type) (N : ℕ) : LTS (Ends α) (Op α) :=
  ⟨BlindTr N⟩

/-- A step of the two ends, then the rest of a run. -/
private theorem step {N : ℕ} {s s' s'' : Ends α} {μ : Op α} {μs : List (Op α)}
    (h : EndsTr N s μ s') (rest : (blindLTS α N).MTr s' μs s'') :
    (blindLTS α N).MTr s (μ :: μs) s'' :=
  .stepL (BlindTr.ends h) rest

/-- **Without the re-check a wake-up is lost.** On a ring of any size,
    from a zeroed ring: the receiver found nothing and has parked, a value
    is in the ring, the sender is done, and no notification is pending. -/
theorem blind_loses_a_wakeup {N : ℕ} (hN : 0 < N) (slots : ℕ → α) (v w : α) :
    ∃ s μs, (blindLTS α N).MTr (Ends.init slots) μs s ∧
      s.ghost.requested = true ∧ s.awake = false ∧ s.ghost.deqs < s.ghost.enqs ∧ s.spc = .idle ∧
      s.pend = false := by
  -- After one value each way, both indices are `advance N 0`, which is not 0.
  have hne : advance N 0 ≠ 0 := by unfold advance; split <;> omega
  have hlen : len N (advance N 0) (advance N 0) = 0 := by simp [len]
  apply Exists.intro
  apply Exists.intro
  refine And.intro ?_ ?_
  · -- The first value: sent, notified, the receiver woken, the value taken.
    apply step
    · exact EndsTr.room (v := v) rfl (by simpa [Ends.init, len] using hN)
    apply step
    · exact EndsTr.write rfl
    apply step
    · exact EndsTr.publish rfl
    apply step
    · exact EndsTr.required rfl rfl
    apply step
    · exact EndsTr.notify rfl
    apply step
    · exact EndsTr.wake rfl rfl
    apply step
    · exact EndsTr.loadFound rfl rfl (by simpa [Ends.init, len] using hne)
    apply step
    · exact EndsTr.copy rfl
    apply step
    · exact EndsTr.take rfl
    -- The receiver finds nothing.
    apply step
    · exact EndsTr.loadEmpty rfl rfl (by simpa [Ends.init] using hlen)
    -- The second value goes in; the signal word holds no request.
    apply step
    · exact EndsTr.room (v := w) rfl (by simpa [Ends.init, hlen] using hN)
    apply step
    · exact EndsTr.write rfl
    apply step
    · exact EndsTr.publish rfl
    apply step
    · exact EndsTr.notRequired rfl rfl
    -- The receiver requests a signal without the re-check, and parks.
    apply LTS.MTr.stepL
    · exact BlindTr.blind rfl
    apply step
    · exact EndsTr.park rfl rfl
    exact .refl
  · exact ⟨rfl, rfl, by simp [Ends.init], rfl, rfl⟩

end CoreFi.Ring
