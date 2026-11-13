module

public import CoreFi.Llts
public import CoreFi.WellFormed

/-!
# §6 Subject Reduction — the local well-formedness bundle is preserved

Every local step preserves the structural facts the metatheory needs at each
reachable state (`localWf_preserved`):

* `closed` — no free recursion variables;
* `allMuGuarded` — every μ-binder's body is guarded;
* `musClosed` — every μ-subterm is closed under its own binder;
* `choicesWf` — Wf3's per-node choice discipline (event-headed branches,
  disjointness, exhaustiveness for plain choices).

The bundle is what the Deadlock-Freedom trichotomy consumes at every
reachable local state. Shallow `recGuarded` — which is *not* preserved by
steps on its own (`recGuarded (evt → k) = ⊤` says nothing about `k`) — is
*derived* at each state from `closed ∧ allMuGuarded`
(`recGuarded_of_closed_allMuGuarded`).

Steps enter choice **branches**, whose grammar (`branchWf`) differs from
plain `choicesWf` (a branch may be guard-headed; a standalone guard is
otherwise ill-formed), so the induction threads `choicesWf ρ ∨ branchWf ρ`
and always *produces* `choicesWf` (targets are continuations).

The μ-unfold case needs each bundle component to survive substitution of the
μ-term for its variable; under `musClosed`, μ-subterms are closed and hence
untouched by substitution (`substProc_closed_id`), which makes all four
substitution lemmas structural. `choicesWf_subst` additionally uses
`branchesOf_subst`: substitution rewrites branch leaves only *under* their
head event, so collected guards and head events — everything disjointness
and exhaustiveness inspect — are unchanged.
-/

@[expose] public section

namespace CoreFi

-- ───────────────────────────────────────────────────────────────────
-- Deriving shallow guardedness at reachable states
-- ───────────────────────────────────────────────────────────────────

/-- A closed term with guarded μ-binders is shallowly guarded: a shallow
    `rvar` would be either free (contradicting `closed`) or exposed at the
    top of a μ-body (contradicting that binder's `recGuarded`). -/
theorem recGuarded_of_closed_allMuGuarded :
    ∀ ρ : Proc, ρ.closed → ρ.allMuGuarded → ρ.recGuarded
  | .skip, _, _ | .div, _, _ => trivial
  | .rvar _, hc, _ => hc.elim
  | .evtPfx _ _, _, _ => trivial
  | .guard _ ρ, hc, hg => recGuarded_of_closed_allMuGuarded ρ hc hg
  | .seq ρ₁ ρ₂, hc, hg =>
      ⟨recGuarded_of_closed_allMuGuarded ρ₁ hc.1 hg.1,
       recGuarded_of_closed_allMuGuarded ρ₂ hc.2 hg.2⟩
  | .extChoice ρ₁ ρ₂, hc, hg =>
      ⟨recGuarded_of_closed_allMuGuarded ρ₁ hc.1 hg.1,
       recGuarded_of_closed_allMuGuarded ρ₂ hc.2 hg.2⟩
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, hc, hg =>
      ⟨recGuarded_of_closed_allMuGuarded ρ₁ hc.1 hg.1,
       recGuarded_of_closed_allMuGuarded ρ₂ hc.2.1 hg.2.1,
       recGuarded_of_closed_allMuGuarded ρ_d hc.2.2 hg.2.2⟩
  | .mu _ _, _, hg => hg.1

-- ───────────────────────────────────────────────────────────────────
-- Substitution lemmas for the bundle components
-- ───────────────────────────────────────────────────────────────────

/-- Substituting a closed term preserves `closedIn`, discharging the
    substituted variable from the allowed set. -/
theorem Proc.closedIn_substProc {x : Var} {A : Proc} (hA : A.closed) :
    ∀ (ρ : Proc) (P : Var → Prop), ρ.closedIn (fun z => P z ∨ z = x) →
      (substProc x A ρ).closedIn P
  | .skip, _, _ | .div, _, _ => trivial
  | .rvar y, P, hc => by
      by_cases hxy : x == y
      · simp only [substProc, ite_eq_left hxy]
        exact Proc.closedIn_mono (fun z h => h.elim) A
          ((Proc.closed_iff_closedIn A).mp hA)
      · simp only [substProc, ite_eq_right hxy]
        exact hc.resolve_right fun h =>
          hxy (by simpa [beq_iff_eq] using h.symm)
  | .seq ρ₁ ρ₂, P, hc =>
      ⟨Proc.closedIn_substProc hA ρ₁ P hc.1, Proc.closedIn_substProc hA ρ₂ P hc.2⟩
  | .evtPfx _ k, P, hc => Proc.closedIn_substProc hA k P hc
  | .guard _ ρ, P, hc => Proc.closedIn_substProc hA ρ P hc
  | .extChoice ρ₁ ρ₂, P, hc =>
      ⟨Proc.closedIn_substProc hA ρ₁ P hc.1, Proc.closedIn_substProc hA ρ₂ P hc.2⟩
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, P, hc =>
      ⟨Proc.closedIn_substProc hA ρ₁ P hc.1, Proc.closedIn_substProc hA ρ₂ P hc.2.1,
       Proc.closedIn_substProc hA ρ_d P hc.2.2⟩
  | .mu y ρ, P, hc => by
      by_cases hxy : x == y
      · have hxy' : x = y := by simpa [beq_iff_eq] using hxy
        simp only [substProc, ite_eq_left hxy]
        exact Proc.closedIn_mono
          (fun z h => h.elim (fun h' => h'.elim Or.inl (fun h'' => Or.inr (hxy' ▸ h''))) Or.inr)
          ρ hc
      · simp only [substProc, ite_eq_right hxy]
        exact Proc.closedIn_substProc hA ρ (fun z => P z ∨ z = y)
          (Proc.closedIn_mono
            (fun z h => h.elim (fun h' => h'.elim (fun p => Or.inl (Or.inl p)) Or.inr)
              (fun h' => Or.inl (Or.inr h')))
            ρ hc)

/-- Substituting a closed term for the sole free variable yields a closed
    term. -/
theorem Proc.closed_substProc {x : Var} {A ρ : Proc}
    (hρ : ρ.closedUnder x) (hA : A.closed) : (substProc x A ρ).closed := by
  rw [Proc.closed_iff_closedIn]
  exact Proc.closedIn_substProc hA ρ (fun _ => False)
    (Proc.closedIn_mono (fun z hz => Or.inr hz) ρ
      ((Proc.closedUnder_iff_closedIn x ρ).mp hρ))

/-- `musClosed` survives substitution of a `musClosed` term: μ-subterms are
    closed, so substitution never rewrites them. -/
theorem musClosed_subst {x : Var} {A : Proc} (hA : A.musClosed) :
    ∀ ρ : Proc, ρ.musClosed → (substProc x A ρ).musClosed
  | .skip, _ | .div, _ => trivial
  | .rvar y, _ => by
      by_cases hxy : x == y
      · simp only [substProc, ite_eq_left hxy]; exact hA
      · simp only [substProc, ite_eq_right hxy]; trivial
  | .seq ρ₁ ρ₂, h => ⟨musClosed_subst hA ρ₁ h.1, musClosed_subst hA ρ₂ h.2⟩
  | .evtPfx _ k, h => musClosed_subst hA k h
  | .guard _ ρ, h => musClosed_subst hA ρ h
  | .extChoice ρ₁ ρ₂, h => ⟨musClosed_subst hA ρ₁ h.1, musClosed_subst hA ρ₂ h.2⟩
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, h =>
      ⟨musClosed_subst hA ρ₁ h.1, musClosed_subst hA ρ₂ h.2.1,
       musClosed_subst hA ρ_d h.2.2⟩
  | .mu y ρ, h => by
      rw [substProc_closed_id (show (Proc.mu y ρ).closed from h.1)]
      exact h

/-- `allMuGuarded` survives substitution of an `allMuGuarded`, `musClosed`
    term. -/
theorem allMuGuarded_subst {x : Var} {A : Proc} (hA : A.allMuGuarded) :
    ∀ ρ : Proc, ρ.musClosed → ρ.allMuGuarded → (substProc x A ρ).allMuGuarded
  | .skip, _, _ | .div, _, _ => trivial
  | .rvar y, _, _ => by
      by_cases hxy : x == y
      · simp only [substProc, ite_eq_left hxy]; exact hA
      · simp only [substProc, ite_eq_right hxy]; trivial
  | .seq ρ₁ ρ₂, hm, hg =>
      ⟨allMuGuarded_subst hA ρ₁ hm.1 hg.1, allMuGuarded_subst hA ρ₂ hm.2 hg.2⟩
  | .evtPfx _ k, hm, hg => allMuGuarded_subst hA k hm hg
  | .guard _ ρ, hm, hg => allMuGuarded_subst hA ρ hm hg
  | .extChoice ρ₁ ρ₂, hm, hg =>
      ⟨allMuGuarded_subst hA ρ₁ hm.1 hg.1, allMuGuarded_subst hA ρ₂ hm.2 hg.2⟩
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, hm, hg =>
      ⟨allMuGuarded_subst hA ρ₁ hm.1 hg.1, allMuGuarded_subst hA ρ₂ hm.2.1 hg.2.1,
       allMuGuarded_subst hA ρ_d hm.2.2 hg.2.2⟩
  | .mu y ρ, hm, hg => by
      rw [substProc_closed_id (show (Proc.mu y ρ).closed from hm.1)]
      exact hg

-- ── choicesWf under substitution ─────────────────────────────────────

/-- Under `branchWf`, substitution maps the collected branches pointwise:
    guards are untouched, leaves are substituted. -/
theorem branchesOf_subst {x : Var} {A : Proc} :
    ∀ ρ : Proc, branchWf ρ →
      branchesOf (substProc x A ρ) =
        (branchesOf ρ).map (fun p => (p.1, substProc x A p.2))
  | .evtPfx _ _, _ => rfl
  | .div, _ => rfl
  | .guard b ρ, h => by
      show branchesOf (.guard b (substProc x A ρ)) = _
      rw [branchesOf, branchesOf_subst ρ h, branchesOf]
      simp [List.map_map, Function.comp_def]
  | .extChoice ρ₁ ρ₂, h => by
      show branchesOf (.extChoice (substProc x A ρ₁) (substProc x A ρ₂)) = _
      rw [branchesOf, branchesOf_subst ρ₁ h.1, branchesOf_subst ρ₂ h.2, branchesOf]
      simp
  | .skip, h => h.elim
  | .seq _ _, h => h.elim
  | .mu _ _, h => h.elim
  | .rvar _, h => h.elim
  | .extChoiceDefault _ _ _, h => h.elim

/-- Under `branchWf`, every collected leaf is an event prefix or `Ω`. -/
theorem branchesOf_shape :
    ∀ ρ : Proc, branchWf ρ → ∀ p ∈ branchesOf ρ,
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
      have hshape := branchesOf_shape ρ h q hq
      have : p.2 = q.2 := by rw [← hqe]
      rw [this]
      exact hshape
  | .extChoice ρ₁ ρ₂, h, p, hp => by
      simp only [branchesOf, List.mem_append] at hp
      rcases hp with hp | hp
      · exact branchesOf_shape ρ₁ h.1 p hp
      · exact branchesOf_shape ρ₂ h.2 p hp
  | .skip, h, _, _ => h.elim
  | .seq _ _, h, _, _ => h.elim
  | .mu _ _, h, _, _ => h.elim
  | .rvar _, h, _, _ => h.elim
  | .extChoiceDefault _ _ _, h, _, _ => h.elim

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

/-- Exhaustiveness of substituted branches (guards unchanged). -/
theorem branchesExhaustive_subst {x : Var} {A : Proc} {bs : List (BExpr × Proc)}
    (h : branchesExhaustive bs) :
    branchesExhaustive (bs.map (fun p => (p.1, substProc x A p.2))) := by
  intro σ γ
  obtain ⟨p, hp, hb⟩ := h σ γ
  exact ⟨(p.1, substProc x A p.2), List.mem_map.mpr ⟨p, hp, rfl⟩, hb⟩

mutual

/-- Wf3's choice discipline survives substitution of a `choicesWf`,
    `musClosed` term. -/
theorem choicesWf_subst {x : Var} {A : Proc} (hA : choicesWf A) (hmA : A.musClosed) :
    ∀ ρ : Proc, ρ.musClosed → choicesWf ρ → choicesWf (substProc x A ρ)
  | .skip, _, _ | .div, _, _ => trivial
  | .rvar y, _, _ => by
      by_cases hxy : x == y
      · simp only [substProc, ite_eq_left hxy]; exact hA
      · simp only [substProc, ite_eq_right hxy]; trivial
  | .seq ρ₁ ρ₂, hm, hw =>
      ⟨choicesWf_subst hA hmA ρ₁ hm.1 hw.1, choicesWf_subst hA hmA ρ₂ hm.2 hw.2⟩
  | .evtPfx _ k, hm, hw => choicesWf_subst hA hmA k hm hw
  | .guard _ _, _, hw => hw.elim
  | .extChoice ρ₁ ρ₂, hm, hw => by
      obtain ⟨hb₁, hb₂, hdisj, hexh⟩ := hw
      refine ⟨branchWf_subst hA hmA ρ₁ hm.1 hb₁, branchWf_subst hA hmA ρ₂ hm.2 hb₂, ?_, ?_⟩
      · show branchesDisjoint (branchesOf (substProc x A ρ₁) ++ branchesOf (substProc x A ρ₂))
        rw [branchesOf_subst ρ₁ hb₁, branchesOf_subst ρ₂ hb₂, ← List.map_append]
        exact branchesDisjoint_subst
          (fun p hp => (List.mem_append.mp hp).elim
            (branchesOf_shape ρ₁ hb₁ p) (branchesOf_shape ρ₂ hb₂ p)) hdisj
      · show branchesExhaustive (branchesOf (substProc x A ρ₁) ++ branchesOf (substProc x A ρ₂))
        rw [branchesOf_subst ρ₁ hb₁, branchesOf_subst ρ₂ hb₂, ← List.map_append]
        exact branchesExhaustive_subst hexh
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, hm, hw => by
      obtain ⟨hb₁, hb₂, hdisj, hwd⟩ := hw
      refine ⟨branchWf_subst hA hmA ρ₁ hm.1 hb₁, branchWf_subst hA hmA ρ₂ hm.2.1 hb₂, ?_,
        choicesWf_subst hA hmA ρ_d hm.2.2 hwd⟩
      show branchesDisjoint (branchesOf (substProc x A ρ₁) ++ branchesOf (substProc x A ρ₂))
      rw [branchesOf_subst ρ₁ hb₁, branchesOf_subst ρ₂ hb₂, ← List.map_append]
      exact branchesDisjoint_subst
        (fun p hp => (List.mem_append.mp hp).elim
          (branchesOf_shape ρ₁ hb₁ p) (branchesOf_shape ρ₂ hb₂ p)) hdisj
  | .mu y ρ, hm, hw => by
      rw [substProc_closed_id (show (Proc.mu y ρ).closed from hm.1)]
      exact hw

/-- Branch grammar survives substitution (leaves rewritten only under their
    head events; continuations by `choicesWf_subst`). -/
theorem branchWf_subst {x : Var} {A : Proc} (hA : choicesWf A) (hmA : A.musClosed) :
    ∀ ρ : Proc, ρ.musClosed → branchWf ρ → branchWf (substProc x A ρ)
  | .evtPfx _ k, hm, hb => choicesWf_subst hA hmA k hm hb
  | .div, _, _ => trivial
  | .guard _ ρ, hm, hb => branchWf_subst hA hmA ρ hm hb
  | .extChoice ρ₁ ρ₂, hm, hb =>
      ⟨branchWf_subst hA hmA ρ₁ hm.1 hb.1, branchWf_subst hA hmA ρ₂ hm.2 hb.2⟩
  | .skip, _, hb => hb.elim
  | .seq _ _, _, hb => hb.elim
  | .mu _ _, _, hb => hb.elim
  | .rvar _, _, hb => hb.elim
  | .extChoiceDefault _ _ _, _, hb => hb.elim

end

-- ───────────────────────────────────────────────────────────────────
-- Subject reduction: the bundle is preserved by every local step
-- ───────────────────────────────────────────────────────────────────

/-- The local well-formedness bundle at a state: closed, μ-guarded, μ-closed,
    with Wf3's choice discipline. Established at the body by well-formedness
    and preserved by every step (`localWf_preserved`). -/
def LocalWf (ρ : Proc) : Prop :=
  ρ.closed ∧ ρ.allMuGuarded ∧ ρ.musClosed ∧ choicesWf ρ

/-- **Subject reduction.** A step from a closed, μ-guarded, μ-closed source
    with well-formed choices (or from a well-formed choice *branch*) yields a
    target satisfying the full bundle. -/
theorem localWf_preserved {env : FnEnv} {N : ChanId → ℕ}
    {s : LocalState} {l : LocalLabel} {s' : LocalState}
    (h : LocalTr env N s l s') :
    s.proc.closed → s.proc.allMuGuarded → s.proc.musClosed →
    (choicesWf s.proc ∨ branchWf s.proc) →
    LocalWf s'.proc := by
  induction h with
  | divStep => intro _ _ _ _; exact ⟨trivial, trivial, trivial, trivial⟩
  | evtComp =>
      intro hc hg hm hw
      exact ⟨hc, hg, hm, hw.elim id id⟩
  | evtSend _ _ =>
      intro hc hg hm hw
      exact ⟨hc, hg, hm, hw.elim id id⟩
  | evtLoss _ _ =>
      intro hc hg hm hw
      exact ⟨hc, hg, hm, hw.elim id id⟩
  | evtRecv _ =>
      intro hc hg hm hw
      exact ⟨hc, hg, hm, hw.elim id id⟩
  | guardT _ _ ih =>
      intro hc hg hm hw
      exact ih hc hg hm (Or.inr (hw.elim (fun h => h.elim) id))
  | extL _ ih =>
      intro hc hg hm hw
      exact ih hc.1 hg.1 hm.1 (Or.inr (hw.elim (fun h => h.1) (fun h => h.1)))
  | extR _ ih =>
      intro hc hg hm hw
      exact ih hc.2 hg.2 hm.2 (Or.inr (hw.elim (fun h => h.2.1) (fun h => h.2)))
  | extDefaultL _ ih =>
      intro hc hg hm hw
      exact ih hc.1 hg.1 hm.1 (Or.inr (hw.elim (fun h => h.1) (fun h => h.elim)))
  | extDefaultR _ ih =>
      intro hc hg hm hw
      exact ih hc.2.1 hg.2.1 hm.2.1 (Or.inr (hw.elim (fun h => h.2.1) (fun h => h.elim)))
  | extDefault _ _ _ ih =>
      intro hc hg hm hw
      exact ih hc.2.2 hg.2.2 hm.2.2 (Or.inl (hw.elim (fun h => h.2.2.2) (fun h => h.elim)))
  | seqStep _ ih =>
      intro hc hg hm hw
      have hw' := hw.elim id (fun h => h.elim)
      obtain ⟨hc', hg', hm', hcw'⟩ := ih hc.1 hg.1 hm.1 (Or.inl hw'.1)
      exact ⟨⟨hc', hc.2⟩, ⟨hg', hg.2⟩, ⟨hm', hm.2⟩, ⟨hcw', hw'.2⟩⟩
  | seqTerm _ _ ih =>
      intro hc hg hm hw
      have hw' := hw.elim id (fun h => h.elim)
      exact ih hc.2 hg.2 hm.2 (Or.inl hw'.2)
  | @muUnfold y ρ _ _ _ _ _ _ _ ih =>
      intro hc hg hm hw
      have hw' : choicesWf (Proc.mu y ρ) := hw.elim id (fun h => h.elim)
      exact ih
        (Proc.closed_substProc hc hc)
        (allMuGuarded_subst hg ρ hm.2 hg.2)
        (musClosed_subst hm ρ hm.2)
        (Or.inl (choicesWf_subst hw' hm ρ hm.2 hw'))

/-- Bundle form of subject reduction, for chaining along executions. -/
theorem localWf_step {env : FnEnv} {N : ChanId → ℕ}
    {s : LocalState} {l : LocalLabel} {s' : LocalState}
    (h : LocalTr env N s l s') (hwf : LocalWf s.proc) : LocalWf s'.proc :=
  localWf_preserved h hwf.1 hwf.2.1 hwf.2.2.1 (Or.inl hwf.2.2.2)

end CoreFi
