module

public import CoreFi.Metatheory.SubjectReduction

/-!
# Event-headed choices: what the flattening is proved for, for now

The flattening's correctness (`Ccfg/Correct.lean`) and determinism
(`Ccfg/Det.lean`) are proved for terms whose choices are *event-headed*:
every branch, under its guards, begins with an event or is `Ω`, a guard
does not stand alone, and branches with the same head event have disjoint
guards (`branchesDisjoint`), the whole choice exhaustive. This was Wf3
before fic's guard rule replaced it (`WellFormed.lean`); a branch that does
not begin with an event (`[b] Skip`, `[b] X`) is a silent edge of the graph,
which the proofs do not yet handle. They are re-proved under the guard rule
with the rewrite of the flattening (#53), and this module goes.

`headedChoices` and `headedBranch` are the former `choicesWf` and
`branchWf`; with them, what the proofs use of them: substitution
(`headedChoices_subst`) and preservation by a step (`headedChoices_localTr`).
-/

@[expose] public section

namespace CoreFi

/-- Two branches with the same head event have mutually exclusive firing
    conditions. Symmetric, so `Pairwise` suffices. -/
def branchesDisjoint (bs : List (BExpr × Proc)) : Prop :=
  bs.Pairwise (fun p q => evtHead p.2 = evtHead q.2 →
    ∀ (σ : LocalStore) (γ : ChanView),
      ¬ (p.1.eval σ γ = true ∧ q.1.eval σ γ = true))

mutual

/-- Event-headed choices: a standalone guard is excluded, and a choice is
    disjoint and exhaustive over its ⊤-convention branches, each of which
    begins with an event (`headedBranch`). -/
def headedChoices : Proc → Prop
  | .skip | .div | .rvar _       => True
  | .seq ρ₁ ρ₂                   => headedChoices ρ₁ ∧ headedChoices ρ₂
  | .evtPfx _ k                  => headedChoices k
  | .guard _ _                   => False
  | .extChoice ρ₁ ρ₂             =>
      headedBranch ρ₁ ∧ headedBranch ρ₂ ∧
      branchesDisjoint (branchesOf ρ₁ ++ branchesOf ρ₂) ∧
      branchesExhaustive (branchesOf ρ₁ ++ branchesOf ρ₂)
  | .mu _ ρ                      => headedChoices ρ

/-- A branch: guards and nested choices over event-prefix or `Ω` leaves,
    whose continuations satisfy `headedChoices`. -/
def headedBranch : Proc → Prop
  | .evtPfx _ k      => headedChoices k
  | .div             => True
  | .guard _ ρ       => headedBranch ρ
  | .extChoice ρ₁ ρ₂ => headedBranch ρ₁ ∧ headedBranch ρ₂
  | _                => False

end

-- ── Under substitution ──────────────────────────────────────────────

/-- In a `headedBranch` tree, substitution maps the collected branches
    pointwise: guards are untouched, leaves are substituted. -/
theorem headed_branchesOf_subst {x : Var} {A : Proc} :
    ∀ ρ : Proc, headedBranch ρ →
      branchesOf (substProc x A ρ) =
        (branchesOf ρ).map (fun p => (p.1, substProc x A p.2))
  | .evtPfx _ _, _ => rfl
  | .div, _ => rfl
  | .guard b ρ, h => by
      show branchesOf (.guard b (substProc x A ρ)) = _
      rw [branchesOf, headed_branchesOf_subst ρ h, branchesOf]
      simp [List.map_map, Function.comp_def]
  | .extChoice ρ₁ ρ₂, h => by
      show branchesOf (.extChoice (substProc x A ρ₁) (substProc x A ρ₂)) = _
      rw [branchesOf, headed_branchesOf_subst ρ₁ h.1, headed_branchesOf_subst ρ₂ h.2, branchesOf]
      simp
  | .skip, h => h.elim
  | .seq _ _, h => h.elim
  | .mu _ _, h => h.elim
  | .rvar _, h => h.elim

/-- In a `headedBranch` tree, every collected leaf is an event prefix or `Ω`. -/
theorem headed_branchesOf_shape :
    ∀ ρ : Proc, headedBranch ρ → ∀ p ∈ branchesOf ρ,
      (∃ e k, p.2 = Proc.evtPfx e k) ∨ p.2 = Proc.div
  | .evtPfx e k, _, p, hp => by
      simp only [branchesOf, List.mem_singleton] at hp
      exact Or.inl ⟨e, k, by rw [hp]⟩
  | .div, _, p, hp => by
      simp only [branchesOf, List.mem_singleton] at hp
      exact Or.inr (by rw [hp])
  | .guard b ρ, h, p, hp => by
      simp only [branchesOf, List.mem_map] at hp
      obtain ⟨q, hq, hqe⟩ := hp
      have hshape := headed_branchesOf_shape ρ h q hq
      have : p.2 = q.2 := by rw [← hqe]
      rw [this]
      exact hshape
  | .extChoice ρ₁ ρ₂, h, p, hp => by
      simp only [branchesOf, List.mem_append] at hp
      rcases hp with hp | hp
      · exact headed_branchesOf_shape ρ₁ h.1 p hp
      · exact headed_branchesOf_shape ρ₂ h.2 p hp
  | .skip, h, _, _ => h.elim
  | .seq _ _, h, _, _ => h.elim
  | .mu _ _, h, _, _ => h.elim
  | .rvar _, h, _, _ => h.elim

/-- Substitution rewrites a branch leaf only under its head event. -/
theorem evtHead_subst_leaf {x : Var} {A : Proc} {ρ : Proc}
    (h : (∃ e k, ρ = Proc.evtPfx e k) ∨ ρ = Proc.div) :
    evtHead (substProc x A ρ) = evtHead ρ := by
  rcases h with ⟨e, k, rfl⟩ | rfl
  · cases e <;> rfl
  · rfl

/-- Disjointness of substituted branches, from disjointness of the originals
    (guards and head events are unchanged). -/
theorem branchesDisjoint_subst {x : Var} {A : Proc} {bs : List (BExpr × Proc)}
    (hshape : ∀ p ∈ bs, (∃ e k, p.2 = Proc.evtPfx e k) ∨ p.2 = Proc.div)
    (h : branchesDisjoint bs) :
    branchesDisjoint (bs.map (fun p => (p.1, substProc x A p.2))) := by
  rw [branchesDisjoint, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ h
  intro p q hp hq himp hheads
  refine himp ?_
  rwa [evtHead_subst_leaf (hshape p hp), evtHead_subst_leaf (hshape q hq)] at hheads

mutual

/-- Event-headed choices survive substitution of an event-headed,
    `musClosed` term. -/
theorem headedChoices_subst {x : Var} {A : Proc} (hA : headedChoices A) (hmA : A.musClosed) :
    ∀ ρ : Proc, ρ.musClosed → headedChoices ρ → headedChoices (substProc x A ρ)
  | .skip, _, _ | .div, _, _ => trivial
  | .rvar y, _, _ => by
      by_cases hxy : x == y
      · simp only [substProc, ite_eq_left hxy]; exact hA
      · simp only [substProc, ite_eq_right hxy]; trivial
  | .seq ρ₁ ρ₂, hm, hw =>
      ⟨headedChoices_subst hA hmA ρ₁ hm.1 hw.1, headedChoices_subst hA hmA ρ₂ hm.2 hw.2⟩
  | .evtPfx _ k, hm, hw => headedChoices_subst hA hmA k hm hw
  | .guard _ _, _, hw => hw.elim
  | .extChoice ρ₁ ρ₂, hm, hw => by
      obtain ⟨hb₁, hb₂, hdisj, hexh⟩ := hw
      refine ⟨headedBranch_subst hA hmA ρ₁ hm.1 hb₁, headedBranch_subst hA hmA ρ₂ hm.2 hb₂, ?_, ?_⟩
      · show branchesDisjoint (branchesOf (substProc x A ρ₁) ++ branchesOf (substProc x A ρ₂))
        rw [headed_branchesOf_subst ρ₁ hb₁, headed_branchesOf_subst ρ₂ hb₂, ← List.map_append]
        exact branchesDisjoint_subst
          (fun p hp => (List.mem_append.mp hp).elim
            (headed_branchesOf_shape ρ₁ hb₁ p) (headed_branchesOf_shape ρ₂ hb₂ p)) hdisj
      · show branchesExhaustive (branchesOf (substProc x A ρ₁) ++ branchesOf (substProc x A ρ₂))
        rw [headed_branchesOf_subst ρ₁ hb₁, headed_branchesOf_subst ρ₂ hb₂, ← List.map_append]
        exact branchesExhaustive_subst hexh
  | .mu y ρ, hm, hw => by
      rw [substProc_closed_id (show (Proc.mu y ρ).closed from hm.1)]
      exact hw

/-- Event-headed branches survive substitution (leaves rewritten only under
    their head events). -/
theorem headedBranch_subst {x : Var} {A : Proc} (hA : headedChoices A) (hmA : A.musClosed) :
    ∀ ρ : Proc, ρ.musClosed → headedBranch ρ → headedBranch (substProc x A ρ)
  | .evtPfx _ k, hm, hb => headedChoices_subst hA hmA k hm hb
  | .div, _, _ => trivial
  | .guard _ ρ, hm, hb => headedBranch_subst hA hmA ρ hm hb
  | .extChoice ρ₁ ρ₂, hm, hb =>
      ⟨headedBranch_subst hA hmA ρ₁ hm.1 hb.1, headedBranch_subst hA hmA ρ₂ hm.2 hb.2⟩
  | .skip, _, hb => hb.elim
  | .seq _ _, _, hb => hb.elim
  | .mu _ _, _, hb => hb.elim
  | .rvar _, _, hb => hb.elim

end

-- ── Along a step ────────────────────────────────────────────────────

/-- A step from event-headed choices (or an event-headed branch), closed,
    μ-guarded and μ-closed, leads to event-headed choices. -/
theorem headedChoices_localTr {env : FnEnv} {N : ChanId → ℕ}
    {s : LocalState} {l : LocalLabel} {s' : LocalState}
    (h : LocalTr env N s l s') :
    s.proc.closed → s.proc.allMuGuarded → s.proc.musClosed →
    (headedChoices s.proc ∨ headedBranch s.proc) → headedChoices s'.proc := by
  induction h with
  | divStep => intro _ _ _ _; trivial
  | evtComp | evtSend _ _ | evtLoss _ _ | evtRecv _ => intro _ _ _ hw; exact hw.elim id id
  | guardT _ _ ih =>
      intro hc hg hm hw
      exact ih hc hg hm (Or.inr (hw.elim (fun h => h.elim) id))
  | extL _ ih =>
      intro hc hg hm hw
      exact ih hc.1 hg.1 hm.1 (Or.inr (hw.elim (fun h => h.1) (fun h => h.1)))
  | extR _ ih =>
      intro hc hg hm hw
      exact ih hc.2 hg.2 hm.2 (Or.inr (hw.elim (fun h => h.2.1) (fun h => h.2)))
  | seqStep _ ih =>
      intro hc hg hm hw
      have hw' := hw.elim id (fun h => h.elim)
      exact ⟨ih hc.1 hg.1 hm.1 (Or.inl hw'.1), hw'.2⟩
  | seqTerm _ _ ih =>
      intro hc hg hm hw
      have hw' := hw.elim id (fun h => h.elim)
      exact ih hc.2 hg.2 hm.2 (Or.inl hw'.2)
  | @muUnfold y ρ _ _ _ _ _ _ _ ih =>
      intro hc hg hm hw
      have hw' : headedChoices (Proc.mu y ρ) := hw.elim id (fun h => h.elim)
      exact ih (Proc.closed_substProc hc hc) (allMuGuarded_subst hg ρ hm.2 hg.2)
        (musClosed_subst hm ρ hm.2) (Or.inl (headedChoices_subst hw' hm ρ hm.2 hw'))

/-- An event-headed branch is never terminated: its leaves are events or `Ω`. -/
theorem headedBranch_not_terminated {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView} :
    ∀ ρ : Proc, headedBranch ρ → ¬ terminated N σ γ ρ
  | .evtPfx _ _, _, ht => ht
  | .div, _, ht => ht
  | .guard _ ρ, h, ht => by rw [terminated] at ht; exact headedBranch_not_terminated ρ h ht.2
  | .extChoice ρ₁ ρ₂, h, ht => by
      rw [terminated] at ht
      exact ht.elim (headedBranch_not_terminated ρ₁ h.1) (headedBranch_not_terminated ρ₂ h.2)
  | .skip, h, _ | .seq _ _, h, _ | .mu _ _, h, _ | .rvar _, h, _ => h.elim

/-- An event-headed choice is never terminated. -/
theorem headedChoices_extChoice_not_terminated {N : ChanId → ℕ} {σ : LocalStore}
    {γ : ChanView} {ρ₁ ρ₂ : Proc}
    (h : headedChoices (.extChoice ρ₁ ρ₂) ∨ headedBranch (.extChoice ρ₁ ρ₂)) :
    ¬ terminated N σ γ (.extChoice ρ₁ ρ₂) :=
  headedBranch_not_terminated _ (h.elim (fun h => ⟨h.1, h.2.1⟩) id)

end CoreFi
