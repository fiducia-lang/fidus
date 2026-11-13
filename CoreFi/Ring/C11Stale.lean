module

public import CoreFi.Ring.C11Sc

/-!
# A consistent execution that no interleaving gives

`stale`, on a ring of two slots. The sender makes two sends and then finds
the ring full for ever: it reads the initial `head` in every call, though the
receiver has taken a value. The receiver takes one value and then finds the
ring empty for ever: it reads the first send's `tail` in every call, though
there was a second send.

* It meets the axioms of `Ring/C11.lean` (`stale_consistent`), is
  well-formed and runs the code's two tests (`stale_wellFormed`,
  `stale_runs`): nothing orders the receiver's store before the sender's
  later loads, nor the second send's store before the receiver's later
  loads.
* It has no schedule that gives its accesses different times
  (`stale_not_sched`): the third send is lost only before
  the first receive, and the second receive finds nothing only before the
  second send, which is before the third.

So an execution under acquire and release is not, in general, an
interleaving of the two ends when a receive that finds nothing counts as a
step. `Ring/C11Queue.lean` proves what does hold.

`consistent_of_rel` is the way the axioms are checked here: by a transitive,
irreflexive relation that contains happens-before.
-/

@[expose] public section

namespace CoreFi.Ring.C11

variable {X : Exec}

/-- An execution meets the axioms if they hold of a transitive relation that
    contains sequenced-before and every release store read by an acquire
    load. -/
theorem consistent_of_rel (R : Ev → Ev → Prop)
    (hsb : ∀ a b, sb a b → R a b) (hrf : ∀ a b, rfAcq X a b → R a b)
    (htrans : ∀ a b c, R a b → R b c → R a c) (hirr : ∀ e, ¬ R e e)
    (hcoh : ∀ a b c, rf X a c → StoreTo X b c → R a b → R b c → False)
    (hinit : ∀ b c, ReadsInit X c → StoreTo X b c → R b c → False)
    (hfut : ∀ a c, rf X a c → ¬ R c a) : Consistent X := by
  have hR : ∀ {a b}, hb X a b → R a b := by
    intro a b h
    induction h with
    | single h => exact h.elim (hsb _ _) (hrf _ _)
    | tail _ h ih => exact htrans _ _ _ ih (h.elim (hsb _ _) (hrf _ _))
  exact ⟨fun e h => hirr e (hR h), fun a b c h₁ h₂ h₃ h₄ => hcoh a b c h₁ h₂ (hR h₃) (hR h₄),
    fun b c h₁ h₂ h₃ => hinit b c h₁ h₂ (hR h₃), fun a c h₁ h₂ => hfut a c h₁ (hR h₂)⟩

/-- Two sends, then a full ring for ever; one receive, then an empty ring
    for ever. -/
def stale : Exec
  | .snd =>
    { ok := fun k => k < 2
      own := fun k => min k 2
      peer := fun _ => 0
      ownSrc := fun k => if k = 0 then none else some (min (k - 1) 1)
      peerSrc := fun _ => none }
  | .rcv =>
    { ok := fun j => j = 0
      own := fun j => min j 1
      peer := fun _ => 1
      ownSrc := fun j => if j = 0 then none else some 0
      peerSrc := fun _ => some 0 }

theorem stale_wellFormed : WellFormed stale where
  own_none p k h := by cases p <;> simp_all [stale]
  own_some p k k' h := by
    cases p <;> simp only [stale] at h ⊢ <;> split at h <;> simp_all <;> omega
  peer_none p k h := by cases p <;> simp_all [stale]
  peer_some p k j h := by
    cases p <;> simp only [stale, Side.other] at h ⊢
    · simp at h
    · obtain rfl : 0 = j := by simpa using h
      simp

theorem stale_runs : Runs 2 stale where
  snd_ok k := by simp only [stale]; omega
  rcv_ok j := by simp only [stale]; omega

/-- What happens before what in `stale`, and more: an end's accesses in
    order, and the sender's first call before everything of the receiver. -/
def staleRel (a b : Ev) : Prop :=
  sb a b ∨ (a.side = .snd ∧ a.call = 0 ∧ b.side = .rcv)

theorem stale_consistent : Consistent stale := by
  refine consistent_of_rel staleRel (fun _ _ h => .inl h) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨p, k, s⟩ ⟨p', k', s'⟩ ⟨-, -, hp, h⟩
    cases p' <;> simp_all [stale, Side.other, staleRel]
  · rintro ⟨p, k, s⟩ ⟨p', k', s'⟩ ⟨p'', k'', s''⟩ (⟨h₁, h₁'⟩ | h₁) (⟨h₂, h₂'⟩ | h₂)
    · exact .inl ⟨h₁.trans h₂, by simp only at h₁' h₂' ⊢; omega⟩
    · exact .inr (by simp_all)
    · exact .inr (by simp_all)
    · simp_all
  · rintro ⟨p, k, s⟩ (⟨-, h⟩ | h)
    · simp at h
    · obtain ⟨rfl, -, h⟩ := h
      cases h
  · rintro ⟨p, k, s⟩ ⟨q, m, u⟩ ⟨p', k', s'⟩ hrf ⟨hu, hok, hloc⟩ h₁ h₂
    simp only at hu hok hloc
    subst hu
    rcases hrf with ⟨hs, hs', hp, h⟩ | ⟨hs, hs', hp, h⟩ <;>
      simp only at hs hs' hp h <;> subst hs hs' <;>
      cases p <;> cases p' <;> cases q <;>
      simp_all [stale, staleRel, sb, Step.pos, Side.other]
    omega
  · rintro ⟨q, m, u⟩ ⟨p', k', s'⟩ hinit ⟨hu, hok, hloc⟩ h₂
    simp only at hu hok hloc
    subst hu
    rcases hinit with ⟨hs', h⟩ | ⟨hs', h⟩ <;> simp only at hs' h <;> subst hs' <;>
      cases p' <;> cases q <;>
      simp_all [stale, staleRel, sb, Step.pos, Side.other]
  · rintro ⟨p, k, s⟩ ⟨p', k', s'⟩ (⟨hs, hs', hp, h⟩ | ⟨hs, hs', hp, h⟩) hR <;>
      simp only at hs hs' hp h <;> subst hs hs' <;>
      cases p <;> cases p' <;>
      simp_all [stale, staleRel, sb, Step.pos, Side.other] <;>
      omega

/-- **No interleaving gives `stale`**: it has no schedule that gives its
    accesses different times. -/
theorem stale_not_sched : ¬ ∃ t, Function.Injective t ∧ Sched stale t := by
  rintro ⟨t, hinj, hs⟩
  -- The second receive reads the first send's `tail`: it is before the second send's store.
  have h₁ : t ⟨.rcv, 1, .peer⟩ < t ⟨.snd, 1, .pub⟩ := by
    by_contra hge
    have hne : t ⟨.snd, 1, .pub⟩ ≠ t ⟨.rcv, 1, .peer⟩ := fun h => by cases hinj h
    exact hs.latest ⟨.snd, 0, .pub⟩ ⟨.snd, 1, .pub⟩ ⟨.rcv, 1, .peer⟩
      (.inl ⟨rfl, rfl, rfl, rfl⟩) ⟨rfl, by simp [stale], .inr ⟨rfl, rfl⟩⟩
      (hs.sb_lt _ _ ⟨rfl, .inl (by simp)⟩) (by omega)
  -- The third send reads the initial `head`: it is before the first receive's store.
  have h₂ : t ⟨.snd, 2, .peer⟩ < t ⟨.rcv, 0, .pub⟩ := by
    by_contra hge
    have hne : t ⟨.rcv, 0, .pub⟩ ≠ t ⟨.snd, 2, .peer⟩ := fun h => by cases hinj h
    exact hs.init ⟨.rcv, 0, .pub⟩ ⟨.snd, 2, .peer⟩ (.inr ⟨rfl, rfl⟩)
      ⟨rfl, by simp [stale], .inr ⟨rfl, rfl⟩⟩ (by omega)
  have h₃ : t ⟨.snd, 1, .pub⟩ < t ⟨.snd, 2, .peer⟩ := hs.sb_lt _ _ ⟨rfl, .inl (by simp)⟩
  have h₄ : t ⟨.rcv, 0, .pub⟩ < t ⟨.rcv, 1, .peer⟩ := hs.sb_lt _ _ ⟨rfl, .inl (by simp)⟩
  omega

end CoreFi.Ring.C11
