module

public import CoreFi.Ring.C11

/-!
# Sequentially consistent executions are consistent

`Ring/C11.lean` proves its theorems of every execution that meets the axioms
of the memory model (`Consistent`). This module shows that the axioms can be
met, in two steps.

* `Sched.consistent`: an execution with a schedule is consistent. A schedule
  (`Sched`) gives every access a time, in the order of each end's accesses,
  such that every load reads the last store to its location before it. This
  is sequential consistency: the executions `Ring/Ends.lean` interleaves are
  of this kind.
* `handover`: one such execution, for a ring of any size `N ≥ 1`. The sender
  and the receiver take turns, call by call, so every send finds the ring
  empty and every receive finds one value. It is well-formed, runs the code's
  two tests and has a schedule (`handover_wellFormed`, `handover_runs`,
  `handover_sched`), hence is consistent (`handover_consistent`).
-/

@[expose] public section

namespace CoreFi.Ring.C11

/-- A schedule of an execution: a time for every access, in the order of each
    end's accesses, at which every load reads the last store to its location. -/
structure Sched (X : Exec) (t : Ev → ℕ) : Prop where
  sb_lt : ∀ a b, sb a b → t a < t b
  rf_lt : ∀ a c, rf X a c → t a < t c
  latest : ∀ a b c, rf X a c → StoreTo X b c → t a < t b → t b < t c → False
  init : ∀ b c, ReadsInit X c → StoreTo X b c → t b < t c → False

variable {X : Exec} {t : Ev → ℕ}

/-- Happens-before follows the schedule. -/
theorem Sched.hb_lt (hs : Sched X t) {a b : Ev} (h : hb X a b) : t a < t b := by
  induction h with
  | single h =>
    rcases h with h | h
    · exact hs.sb_lt _ _ h
    · exact hs.rf_lt _ _ (.inl h)
  | tail _ h ih =>
    rcases h with h | h
    · exact Nat.lt_trans ih (hs.sb_lt _ _ h)
    · exact Nat.lt_trans ih (hs.rf_lt _ _ (.inl h))

/-- **An execution with a schedule meets the axioms.** -/
theorem Sched.consistent (hs : Sched X t) : Consistent X where
  acyclic _ h := Nat.lt_irrefl _ (hs.hb_lt h)
  coh a b c hrf hst hab hbc := hs.latest a b c hrf hst (hs.hb_lt hab) (hs.hb_lt hbc)
  coh_init b c hinit hst hbc := hs.init b c hinit hst (hs.hb_lt hbc)
  no_future a c hrf hca := Nat.lt_asymm (hs.rf_lt a c hrf) (hs.hb_lt hca)

/-- The store of the call before `k`, or the initial value. -/
def prev : ℕ → Option ℕ
  | 0 => none
  | k + 1 => some k

/-- The two ends taking turns: send `k`, receive `k`, send `k + 1`, … -/
def handover : Exec
  | .snd => { ok := fun _ => True, own := id, peer := id, ownSrc := prev, peerSrc := prev }
  | .rcv => { ok := fun _ => True, own := id, peer := (· + 1), ownSrc := prev, peerSrc := some }

/-- The time of an access in `handover`: eight ticks per round, the send's
    four accesses, then the receive's. -/
def handoverTime (e : Ev) : ℕ :=
  match e.side with
  | .snd => 8 * e.call + e.step.pos
  | .rcv => 8 * e.call + 4 + e.step.pos

theorem prev_eq_some {k k' : ℕ} : prev k = some k' ↔ k = k' + 1 := by
  cases k <;> simp [prev]

theorem prev_eq_none {k : ℕ} : prev k = none ↔ k = 0 := by
  cases k <;> simp [prev]

theorem handover_wellFormed : WellFormed handover where
  own_none p k h := by cases p <;> simpa [handover, prev_eq_none] using h
  own_some p k k' h := by
    cases p <;> simp only [handover, prev_eq_some] at h <;> simp [handover, h]
  peer_none p k h := by cases p <;> simp_all [handover, prev_eq_none]
  peer_some p k j h := by
    cases p <;> simp [handover, prev_eq_some, Side.other] at h ⊢ <;> omega

theorem handover_runs {N : ℕ} (hN : 0 < N) : Runs N handover where
  snd_ok k := by simp [handover]; omega
  rcv_ok j := by simp [handover]

theorem handover_sched : Sched handover handoverTime where
  sb_lt := by
    rintro ⟨p, k, s⟩ ⟨p', k', s'⟩ ⟨hp, h⟩
    simp only at hp h
    subst hp
    cases p <;> cases s <;> cases s' <;> simp only [handoverTime, Step.pos] at h ⊢ <;> omega
  rf_lt := by
    rintro ⟨p, k, s⟩ ⟨p', k', s'⟩ (⟨hs, hs', hp, h⟩ | ⟨hs, hs', hp, h⟩) <;>
      simp only at hs hs' hp h <;> subst hs hs' <;>
      cases p <;> cases p' <;>
      simp_all [handover, prev_eq_some, handoverTime, Step.pos, Side.other] <;>
      omega
  latest := by
    rintro ⟨p, k, s⟩ ⟨q, m, u⟩ ⟨p', k', s'⟩ hrf ⟨hu, -, hloc⟩ h₁ h₂
    simp only at hu hloc
    subst hu
    rcases hrf with ⟨hs, hs', hp, h⟩ | ⟨hs, hs', hp, h⟩ <;>
      simp only at hs hs' hp h <;> subst hs hs' <;>
      cases p <;> cases p' <;> cases q <;>
      simp_all [handover, prev_eq_some, handoverTime, Step.pos, Side.other] <;>
      omega
  init := by
    rintro ⟨q, m, u⟩ ⟨p', k', s'⟩ hinit ⟨hu, -, hloc⟩ h₂
    simp only at hu hloc
    subst hu
    rcases hinit with ⟨hs', h⟩ | ⟨hs', h⟩ <;> simp only at hs' h <;> subst hs' <;>
      cases p' <;> cases q <;>
      simp_all [handover, prev_eq_none, handoverTime, Step.pos, Side.other]
    omega

/-- **The axioms can be met**, with the ring running. -/
theorem handover_consistent : Consistent handover :=
  handover_sched.consistent

end CoreFi.Ring.C11
