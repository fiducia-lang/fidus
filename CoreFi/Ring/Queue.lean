module

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.HasTau

/-!
# The queue a ring implements

What a buffered channel's ring is to its two ends: a FIFO queue of at most
`N` values, with CoreFi's three channel rules as its steps (the llts's, in
`Llts.lean`):

* **Send** (`evtSend`): with room, the value joins the back.
* **Loss** (`evtLoss`): on a full queue the value is dropped and nothing
  changes.
* **Recv** (`evtRecv`): the front value leaves.

and a fourth, `empty`, for a receive that finds nothing, which the llts has
no step for (the receive is not enabled) but the runtime's `fi_recv` reports.

The queue has no signal word, no pending notification and no parked
receiver. Those belong to the implementation, where a notification can be
pending with nothing to receive, so they are stated there (`Ends.lean`), not
on this machine.

## Contents

* `Op`, `QueueTr`, `queueLTS`: the labels and the machine. `Op.τ` is for the
  implementation's internal steps; the queue has none.
* `QueueTr.det`, `send_or_loss`, `not_send_and_loss`: a label has one
  outcome, and a send is Send or Loss by the room, never both.
* `send_iff`, `loss_iff`, `recv_iff`, `empty_iff`: each step read off its
  outcome. A receive takes the front value and only that, and finds nothing
  exactly on the empty queue.
* `QueueTr.length_le`, `queue_bounded`: a step, and so a run, from a queue
  within `N` stays within `N`.
* `fifo`, `fifo_empty`: along a run, the values that went in are those taken
  out, in order, followed by those still held. Nothing is duplicated,
  reordered or invented; a value is missing only by Loss.
-/

@[expose] public section

namespace CoreFi.Ring

open Cslib

variable {α : Type}

/-- What a ring's ends do to it. -/
inductive Op (α : Type) where
  /-- A send that went in. -/
  | send (v : α)
  /-- A send on a full ring. -/
  | loss (v : α)
  /-- A receive that took `v`. -/
  | recv (v : α)
  /-- A receive that found nothing. -/
  | empty
  /-- An internal step of the implementation. -/
  | τ

instance : HasTau (Op α) := ⟨.τ⟩

/-- The steps of a queue of at most `N` values. -/
inductive QueueTr (N : ℕ) : List α → Op α → List α → Prop where
  /-- **Send.** -/
  | send {q : List α} {v : α} (hroom : q.length < N) : QueueTr N q (.send v) (q ++ [v])
  /-- **Loss.** -/
  | loss {q : List α} {v : α} (hfull : q.length = N) : QueueTr N q (.loss v) q
  /-- **Recv.** -/
  | recv {q : List α} {v : α} : QueueTr N (v :: q) (.recv v) q
  /-- A receive on an empty queue. -/
  | empty : QueueTr N [] .empty []

/-- The queue of at most `N` values as an LTS. -/
def queueLTS (α : Type) (N : ℕ) : LTS (List α) (Op α) :=
  ⟨QueueTr N⟩

-- ───────────────────────────────────────────────────────────────────
-- One step
-- ───────────────────────────────────────────────────────────────────

/-- A label has one outcome. -/
theorem QueueTr.det {N : ℕ} {q q₁ q₂ : List α} {μ : Op α}
    (h₁ : QueueTr N q μ q₁) (h₂ : QueueTr N q μ q₂) : q₁ = q₂ := by
  cases h₁ <;> cases h₂ <;> rfl

/-- A step keeps the queue within `N`. -/
theorem QueueTr.length_le {N : ℕ} {q q' : List α} {μ : Op α}
    (h : QueueTr N q μ q') (hq : q.length ≤ N) : q'.length ≤ N := by
  cases h with
  | send hroom => simp only [List.length_append, List.length_cons, List.length_nil]; omega
  | loss => exact hq
  | recv => simp only [List.length_cons] at hq; omega
  | empty => exact hq

/-- A send on a queue within `N` is Send or Loss. -/
theorem send_or_loss {N : ℕ} {q : List α} (hq : q.length ≤ N) (v : α) :
    QueueTr N q (.send v) (q ++ [v]) ∨ QueueTr N q (.loss v) q := by
  rcases Nat.lt_or_eq_of_le hq with h | h
  · exact .inl (.send h)
  · exact .inr (.loss h)

/-- Send and Loss exclude each other: the room decides. -/
theorem not_send_and_loss {N : ℕ} {q q₁ q₂ : List α} {v w : α}
    (h₁ : QueueTr N q (.send v) q₁) (h₂ : QueueTr N q (.loss w) q₂) : False := by
  cases h₁ with
  | send hroom => cases h₂ with
    | loss hfull => omega

/-- Send, read off its outcome. -/
theorem send_iff {N : ℕ} {q q' : List α} {v : α} :
    QueueTr N q (.send v) q' ↔ q.length < N ∧ q' = q ++ [v] :=
  ⟨fun h => by cases h with | send hroom => exact ⟨hroom, rfl⟩,
   by rintro ⟨hroom, rfl⟩; exact .send hroom⟩

/-- Loss, read off its outcome. -/
theorem loss_iff {N : ℕ} {q q' : List α} {v : α} :
    QueueTr N q (.loss v) q' ↔ q.length = N ∧ q' = q :=
  ⟨fun h => by cases h with | loss hfull => exact ⟨hfull, rfl⟩,
   by rintro ⟨hfull, rfl⟩; exact .loss hfull⟩

/-- A receive takes the front value, and only that. -/
theorem recv_iff {N : ℕ} {q q' : List α} {v : α} :
    QueueTr N q (.recv v) q' ↔ q = v :: q' :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .recv⟩

/-- A receive finds nothing exactly on the empty queue. -/
theorem empty_iff {N : ℕ} {q q' : List α} :
    QueueTr N q .empty q' ↔ q = [] ∧ q' = [] :=
  ⟨fun h => by cases h; exact ⟨rfl, rfl⟩, by rintro ⟨rfl, rfl⟩; exact .empty⟩

-- ───────────────────────────────────────────────────────────────────
-- Runs
-- ───────────────────────────────────────────────────────────────────

/-- A run from a queue within `N` stays within `N`. -/
theorem queue_bounded {N : ℕ} {q₀ q : List α} {μs : List (Op α)}
    (h : (queueLTS α N).MTr q₀ μs q) (hq : q₀.length ≤ N) : q.length ≤ N :=
  LTS.mtrInv_of_trInv (lts := queueLTS α N) (p := fun q => q.length ≤ N)
    (fun _ _ _ htr h => QueueTr.length_le htr h) _ _ _ h hq

/-- The values a run's sends put in, in order. A lost send puts in none. -/
def sent : List (Op α) → List α
  | [] => []
  | .send v :: μs => v :: sent μs
  | _ :: μs => sent μs

/-- The values a run's receives took, in order. -/
def received : List (Op α) → List α
  | [] => []
  | .recv v :: μs => v :: received μs
  | _ :: μs => received μs

/-- **FIFO.** Along a run, what was held and then sent is what was received
    and then what is still held, in that order. -/
theorem fifo {N : ℕ} {q₀ q : List α} {μs : List (Op α)}
    (h : (queueLTS α N).MTr q₀ μs q) : q₀ ++ sent μs = received μs ++ q := by
  induction h with
  | refl => simp [sent, received]
  | stepL hstep _ ih =>
    have hstep' : QueueTr N _ _ _ := hstep
    cases hstep' with
    | send hroom => simpa [sent, received] using ih
    | loss hfull => simpa [sent, received] using ih
    | recv => simpa [sent, received] using ih
    | empty => simpa [sent, received] using ih

/-- From the empty queue: the values sent are those received, then those
    still held. -/
theorem fifo_empty {N : ℕ} {q : List α} {μs : List (Op α)}
    (h : (queueLTS α N).MTr [] μs q) : sent μs = received μs ++ q := by
  simpa using fifo h

end CoreFi.Ring
