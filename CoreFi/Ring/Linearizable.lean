import CoreFi.Ring.Ends

/-!
# The ring's two ends implement the queue

Every step of the two ends (`Ends.lean`) is a step of the queue of at most
`N` values (`Queue.lean`) or leaves the queue as it is: the ring is
linearizable. The queue an implementation state stands for is Lamport's
state function, the slots from the oldest value to the newest (`contents`).

Each call of `fi_send` and `fi_recv` has one step that is the queue's, its
linearization point; every other step is internal (`Op.τ`):

| Call | Its step on the queue | Taken at |
|---|---|---|
| a send that goes in | Send | the store of `tail` (`publish`) |
| a send on a full ring | Loss | the load of `head` (`full`) |
| a receive | Recv | the store of `head` (`take`) |
| a receive that finds nothing | `empty` | the second load of `tail` (`recheckEmpty`) |

So the model of a system may take each of them as one atomic step.

## Contents

* `contents`: the queue a state stands for.
* `Linked`: the indices track the counters (`Tracks`), and a value in flight
  is in its slot: the one the sender is about to publish, the one the
  receiver has read.
* `EndsTr.refines`: one step of the ends is one step of the queue, or none.
  The sender's write does not touch a held value, and the receiver's read is
  of the front.
* `run_refines`, `linearizable`: a run of the ends, its internal steps
  dropped (`visible`), is a run of the queue; from a zeroed ring, one from
  the empty queue.
* `ends_fifo`: so the values the ends received are those sent, in order,
  then those still in the ring.
-/

namespace CoreFi.Ring

open Cslib

variable {α : Type}

-- ───────────────────────────────────────────────────────────────────
-- The slots from the oldest value to the newest
-- ───────────────────────────────────────────────────────────────────

/-- The `k` values from counter `H` on. -/
def window (slots : ℕ → α) (N H k : ℕ) : List α :=
  (List.range k).map fun i => slots ((H + i) % N)

/-- The queue a state stands for: the slots from `deqs` to `enqs`. -/
def contents (N : ℕ) (s : Ends α) : List α :=
  window s.slots N s.deqs (s.enqs - s.deqs)

@[simp] theorem window_length (slots : ℕ → α) (N H k : ℕ) :
    (window slots N H k).length = k := by
  simp [window]

/-- Counters less than `N` apart have different slots. -/
private theorem mod_ne {N a b : ℕ} (hab : a < b) (hlt : b - a < N) : a % N ≠ b % N := by
  intro h
  have := Nat.le_of_dvd (by omega)
    (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h.symm))
  omega

/-- A write outside the window leaves it. -/
theorem window_update (slots : ℕ → α) {N H k j : ℕ} (v : α)
    (hout : ∀ i < k, (H + i) % N ≠ j) :
    window (Function.update slots j v) N H k = window slots N H k := by
  unfold window
  apply List.map_congr_left
  intro i hi
  exact Function.update_of_ne (hout i (List.mem_range.mp hi)) _ _

/-- The window grows at the back. -/
theorem window_succ (slots : ℕ → α) (N H k : ℕ) :
    window slots N H (k + 1) = window slots N H k ++ [slots ((H + k) % N)] := by
  simp [window, List.range_succ]

/-- The window shrinks at the front. -/
theorem window_cons (slots : ℕ → α) (N H k : ℕ) :
    window slots N H (k + 1) = slots (H % N) :: window slots N (H + 1) k := by
  simp only [window, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  congr 2
  omega

-- ───────────────────────────────────────────────────────────────────
-- One step
-- ───────────────────────────────────────────────────────────────────

/-- The indices track the counters, and a value in flight is in its slot. -/
structure Linked (N : ℕ) (s : Ends α) : Prop where
  tracks : Tracks N s
  /-- The value the sender is about to publish is in the slot of `tail`. -/
  written : ∀ v, s.spc = .publish v → s.slots (s.enqs % N) = v
  /-- The value the receiver read is the one in the slot of `head`. -/
  read : ∀ v, s.rpc = .take v → s.slots (s.deqs % N) = v

theorem Linked.init {N : ℕ} (slots : ℕ → α) : Linked N (Ends.init slots) :=
  ⟨Tracks.init slots, by simp [Ends.init], by simp [Ends.init]⟩

/-- **One step of the ends is one step of the queue, or none.** -/
theorem EndsTr.refines {N : ℕ} (hN : 0 < N) {s s' : Ends α} {μ : Op α}
    (h : EndsTr N s μ s') (inv : Linked N s) :
    Linked N s' ∧
      ((μ = .τ ∧ contents N s' = contents N s) ∨
        QueueTr N (contents N s) μ (contents N s')) := by
  have htr := EndsTr.tracks hN h inv.tracks
  have hlen := inv.tracks.len_eq hN
  obtain ⟨trk, hw, hr⟩ := inv
  have hle := trk.le
  have hb := trk.bound
  cases h with
  | full hpc hfull =>
    refine ⟨⟨htr, hw, hr⟩, .inr (.loss ?_)⟩
    simp only [contents, window_length]
    omega
  | room hpc hroom =>
    exact ⟨⟨htr, by simp_all, by simp_all⟩, .inl ⟨rfl, rfl⟩⟩
  | @write v hpc =>
    have hroom := trk.room (by simp [hpc])
    have hslot : slotIdx N s.tail = s.enqs % N := by rw [trk.tail]; exact slotIdx_mod N _
    refine ⟨⟨htr, ?_, ?_⟩, .inl ⟨rfl, ?_⟩⟩
    · intro w hw'
      have hvw : v = w := SendPc.publish.inj hw'
      subst hvw
      show Function.update s.slots (slotIdx N s.tail) v (s.enqs % N) = v
      rw [hslot, Function.update_self]
    · intro w hw'
      have hsome := trk.some (by simp [show s.rpc = .take w from hw'])
      show Function.update s.slots (slotIdx N s.tail) v (s.deqs % N) = w
      rw [hslot, Function.update_of_ne (mod_ne hsome (by omega))]
      exact hr w hw'
    · show window (Function.update s.slots (slotIdx N s.tail) v) N s.deqs (s.enqs - s.deqs) = _
      rw [hslot]
      exact window_update _ _ fun i hi => mod_ne (by omega) (by omega)
  | @publish v hpc =>
    have hroom := trk.room (by simp [hpc])
    refine ⟨⟨htr, by simp, by simp_all⟩, .inr ?_⟩
    have hk : s.enqs + 1 - s.deqs = (s.enqs - s.deqs) + 1 := by omega
    have hat : s.deqs + (s.enqs - s.deqs) = s.enqs := by omega
    show QueueTr N (contents N s) (.send v) (window s.slots N s.deqs (s.enqs + 1 - s.deqs))
    rw [hk, window_succ, hat, hw v hpc]
    exact .send (by simp only [contents, window_length]; omega)
  | claimAsked hpc hsig =>
    exact ⟨⟨htr, by simp_all, by simp_all⟩, .inl ⟨rfl, rfl⟩⟩
  | claimQuiet hpc hsig =>
    exact ⟨⟨htr, by simp_all, by simp_all⟩, .inl ⟨rfl, rfl⟩⟩
  | notify hpc =>
    exact ⟨⟨htr, by simp_all, by simp_all⟩, .inl ⟨rfl, rfl⟩⟩
  | loadEmpty hpc hawake hempty =>
    exact ⟨⟨htr, by simp_all, by simp_all⟩, .inl ⟨rfl, rfl⟩⟩
  | loadFound hpc hawake hfound =>
    exact ⟨⟨htr, by simp_all, by simp_all⟩, .inl ⟨rfl, rfl⟩⟩
  | ask hpc =>
    exact ⟨⟨htr, by simp_all, by simp_all⟩, .inl ⟨rfl, rfl⟩⟩
  | recheckEmpty hpc hempty =>
    refine ⟨⟨htr, by simp_all, by simp_all⟩, .inr ?_⟩
    have hk : s.enqs - s.deqs = 0 := by omega
    show QueueTr N (window s.slots N s.deqs (s.enqs - s.deqs)) .empty
      (window s.slots N s.deqs (s.enqs - s.deqs))
    rw [hk]
    exact .empty
  | recheckFound hpc hfound =>
    exact ⟨⟨htr, by simp_all, by simp_all⟩, .inl ⟨rfl, rfl⟩⟩
  | retract hpc =>
    exact ⟨⟨htr, by simp_all, by simp_all⟩, .inl ⟨rfl, rfl⟩⟩
  | secondEmpty hpc hempty =>
    refine ⟨⟨htr, by simp_all, by simp_all⟩, .inr ?_⟩
    have hk : s.enqs - s.deqs = 0 := by omega
    show QueueTr N (window s.slots N s.deqs (s.enqs - s.deqs)) .empty
      (window s.slots N s.deqs (s.enqs - s.deqs))
    rw [hk]
    exact .empty
  | secondFound hpc hfound =>
    exact ⟨⟨htr, by simp_all, by simp_all⟩, .inl ⟨rfl, rfl⟩⟩
  | copy hpc =>
    have hslot : slotIdx N s.head = s.deqs % N := by rw [trk.head]; exact slotIdx_mod N _
    exact ⟨⟨htr, by simp_all, by simp [hslot]⟩, .inl ⟨rfl, rfl⟩⟩
  | @take v hpc =>
    have hsome := trk.some (by simp [hpc])
    refine ⟨⟨htr, ?_, by simp⟩, .inr ?_⟩
    · intro w hw'
      have hroom := trk.room (by simp [show s.spc = .publish w from hw'])
      exact hw w hw'
    · obtain ⟨k, hk⟩ : ∃ k, s.enqs - s.deqs = k + 1 := ⟨s.enqs - s.deqs - 1, by omega⟩
      have hk' : s.enqs - (s.deqs + 1) = k := by omega
      show QueueTr N (window s.slots N s.deqs (s.enqs - s.deqs)) (.recv v)
        (window s.slots N (s.deqs + 1) (s.enqs - (s.deqs + 1)))
      rw [hk, hk', window_cons, hr v hpc]
      exact .recv
  | park hpc hawake =>
    exact ⟨⟨htr, by simp_all, by simp_all⟩, .inl ⟨rfl, rfl⟩⟩
  | wake hawake hpend =>
    exact ⟨⟨htr, by simp_all, by simp_all⟩, .inl ⟨rfl, rfl⟩⟩
  | run hawake =>
    exact ⟨⟨htr, by simp_all, by simp_all⟩, .inl ⟨rfl, rfl⟩⟩

-- ───────────────────────────────────────────────────────────────────
-- Runs
-- ───────────────────────────────────────────────────────────────────

/-- A run's labels without the internal steps. -/
def visible : List (Op α) → List (Op α)
  | [] => []
  | .τ :: μs => visible μs
  | μ :: μs => μ :: visible μs

/-- A step of the queue is visible. -/
private theorem visible_cons {N : ℕ} {q q' : List α} {μ : Op α} (h : QueueTr N q μ q')
    (μs : List (Op α)) : visible (μ :: μs) = μ :: visible μs := by
  cases h <;> rfl

/-- **Linearizability.** A run of the ends, its internal steps dropped, is a
    run of the queue between the queues its states stand for. -/
theorem run_refines {N : ℕ} (hN : 0 < N) {s₀ s : Ends α} {μs : List (Op α)}
    (h : (endsLTS α N).MTr s₀ μs s) (inv : Linked N s₀) :
    Linked N s ∧ (queueLTS α N).MTr (contents N s₀) (visible μs) (contents N s) := by
  induction h with
  | refl => exact ⟨inv, .refl⟩
  | stepL hstep _ ih =>
    obtain ⟨inv', hcase⟩ := EndsTr.refines hN hstep inv
    obtain ⟨hinv, hrun⟩ := ih inv'
    refine ⟨hinv, ?_⟩
    rcases hcase with ⟨rfl, heq⟩ | hq
    · rw [← heq]
      exact hrun
    · rw [visible_cons hq]
      exact .stepL hq hrun

/-- **Linearizability, from a zeroed ring.** -/
theorem linearizable {N : ℕ} (hN : 0 < N) {slots : ℕ → α} {s : Ends α} {μs : List (Op α)}
    (h : (endsLTS α N).MTr (Ends.init slots) μs s) :
    (queueLTS α N).MTr [] (visible μs) (contents N s) :=
  (run_refines hN h (Linked.init slots)).2

private theorem sent_visible (μs : List (Op α)) : sent (visible μs) = sent μs := by
  induction μs with
  | nil => rfl
  | cons μ μs ih => cases μ <;> simp [visible, sent, ih]

private theorem received_visible (μs : List (Op α)) :
    received (visible μs) = received μs := by
  induction μs with
  | nil => rfl
  | cons μ μs ih => cases μ <;> simp [visible, received, ih]

/-- **The ring is FIFO.** From a zeroed ring, the values its sends put in are
    those its receives took, in order, then those still in the ring. -/
theorem ends_fifo {N : ℕ} (hN : 0 < N) {slots : ℕ → α} {s : Ends α} {μs : List (Op α)}
    (h : (endsLTS α N).MTr (Ends.init slots) μs s) :
    sent μs = received μs ++ contents N s := by
  have := fifo_empty (linearizable hN h)
  rwa [sent_visible, received_visible] at this

end CoreFi.Ring
