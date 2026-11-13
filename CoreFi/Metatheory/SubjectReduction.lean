module

public import CoreFi.Llts
public import CoreFi.WellFormed

/-!
# Subject reduction: the local well-formedness bundle is preserved

Every local step preserves the structural facts the metatheory needs at each
reachable state (`localWf_preserved`):

* `closed` — no free recursion variables;
* `allMuGuarded` — every μ-binder's body is guarded;
* `musClosed` — every μ-subterm is closed under its own binder;
* `choicesWf` — Wf3, the guard rule, at every choice (branches apart and
  exhaustive).

The bundle is what the Deadlock-Freedom trichotomy consumes at every
reachable local state. Shallow `recGuarded` — which is *not* preserved by
steps on its own (`recGuarded (evt → k) = ⊤` says nothing about `k`) — is
*derived* at each state from `closed ∧ allMuGuarded`
(`recGuarded_of_closed_allMuGuarded`).

Steps enter choice **branches**, where the rule is checked at the top of the
tree and not again below it (`branchWf`), so the induction threads
`choicesWf ρ ∨ branchWf ρ` and always *produces* `choicesWf` (targets are
continuations).

The μ-unfold case needs each bundle component to survive substitution of the
μ-term for its variable; under `musClosed`, μ-subterms are closed and hence
untouched by substitution (`substProc_closed_id`), which makes all four
substitution lemmas structural. `choicesWf_subst` additionally uses
`branchesOf_subst`: the μ-term substituted for a loop variable is a single
branch, so substitution rewrites branch leaves only, and collected guards
and receive heads — everything apartness and exhaustiveness inspect — are
unchanged.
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
       .inl (recGuarded_of_closed_allMuGuarded ρ₂ hc.2 hg.2)⟩
  | .extChoice ρ₁ ρ₂, hc, hg =>
      ⟨recGuarded_of_closed_allMuGuarded ρ₁ hc.1 hg.1,
       recGuarded_of_closed_allMuGuarded ρ₂ hc.2 hg.2⟩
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
  | .mu y ρ, hm, hg => by
      rw [substProc_closed_id (show (Proc.mu y ρ).closed from hm.1)]
      exact hg

-- ── choicesWf under substitution ─────────────────────────────────────

/-- Substituting a μ-term, a single branch, maps the collected branches
    pointwise: guards are untouched, leaves are substituted (a loop variable
    becomes the loop). -/
theorem branchesOf_subst {x z : Var} {ρ₀ : Proc} :
    ∀ ρ : Proc, branchesOf (substProc x (.mu z ρ₀) ρ) =
      (branchesOf ρ).map (fun p => (p.1, substProc x (.mu z ρ₀) p.2))
  | .guard b ρ => by
      show branchesOf (.guard b (substProc x (.mu z ρ₀) ρ)) = _
      rw [branchesOf, branchesOf_subst ρ, branchesOf]
      simp [List.map_map, Function.comp_def]
  | .extChoice ρ₁ ρ₂ => by
      show branchesOf (.extChoice (substProc x (.mu z ρ₀) ρ₁) (substProc x (.mu z ρ₀) ρ₂)) = _
      rw [branchesOf, branchesOf_subst ρ₁, branchesOf_subst ρ₂, branchesOf]
      simp
  | .rvar y => by by_cases h : x == y <;> simp [substProc, branchesOf, h]
  | .mu y ρ => by by_cases h : x == y <;> simp [substProc, branchesOf, h]
  | .skip | .div | .evtPfx _ _ | .seq _ _ => rfl

/-- Substitution keeps a head event a term has. -/
theorem evtHead_subst {x : Var} {A : Proc} :
    ∀ {ρ : Proc} {h : EvtHead}, evtHead ρ = some h → evtHead (substProc x A ρ) = some h
  | .evtPfx e _, _, hh => by rw [evtHead_evtPfx] at hh; rw [substProc, evtHead_evtPfx, hh]
  | .div, _, hh => hh
  | .skip, _, hh | .rvar _, _, hh | .guard _ _, _, hh | .extChoice _ _, _, hh
  | .seq _ _, _, hh | .mu _ _, _, hh => by simp [evtHead] at hh

/-- Apartness of substituted branches (guards and receive heads unchanged). -/
theorem branchesApart_subst {x : Var} {A : Proc} {bs : List (BExpr × Proc)}
    (h : branchesApart bs) :
    branchesApart (bs.map (fun p => (p.1, substProc x A p.2))) := by
  intro σ γ
  rw [List.pairwise_map]
  refine (h σ γ).imp fun hpq => hpq.imp id ?_
  rintro ⟨c, d, hcd, hp, hq⟩
  exact ⟨c, d, hcd, evtHead_subst hp, evtHead_subst hq⟩

/-- Exhaustiveness of substituted branches (guards unchanged). -/
theorem branchesExhaustive_subst {x : Var} {A : Proc} {bs : List (BExpr × Proc)}
    (h : branchesExhaustive bs) :
    branchesExhaustive (bs.map (fun p => (p.1, substProc x A p.2))) := by
  intro σ γ
  obtain ⟨p, hp, hb⟩ := h σ γ
  exact ⟨(p.1, substProc x A p.2), List.mem_map.mpr ⟨p, hp, rfl⟩, hb⟩

mutual

/-- Wf3 survives unfolding: substituting a μ-term that meets it, `musClosed`,
    for its variable. -/
theorem choicesWf_subst {x z : Var} {ρ₀ : Proc} (hA : choicesWf (.mu z ρ₀))
    (hmA : (Proc.mu z ρ₀).musClosed) :
    ∀ ρ : Proc, ρ.musClosed → choicesWf ρ → choicesWf (substProc x (.mu z ρ₀) ρ)
  | .skip, _, _ | .div, _, _ => trivial
  | .rvar y, _, _ => by
      by_cases hxy : x == y
      · simp only [substProc, ite_eq_left hxy]; exact hA
      · simp only [substProc, ite_eq_right hxy]; trivial
  | .seq ρ₁ ρ₂, hm, hw =>
      ⟨choicesWf_subst hA hmA ρ₁ hm.1 hw.1, choicesWf_subst hA hmA ρ₂ hm.2 hw.2⟩
  | .evtPfx _ k, hm, hw => choicesWf_subst hA hmA k hm hw
  | .guard b ρ, hm, hw => by
      obtain ⟨hb, hap, hexh⟩ := hw
      have e := branchesOf_subst (x := x) (z := z) (ρ₀ := ρ₀) (.guard b ρ)
      refine ⟨branchWf_subst hA hmA ρ hm hb, ?_, ?_⟩
      · show branchesApart (branchesOf (substProc x _ (.guard b ρ)))
        rw [e]; exact branchesApart_subst hap
      · show branchesExhaustive (branchesOf (substProc x _ (.guard b ρ)))
        rw [e]; exact branchesExhaustive_subst hexh
  | .extChoice ρ₁ ρ₂, hm, hw => by
      obtain ⟨hb₁, hb₂, hap, hexh⟩ := hw
      refine ⟨branchWf_subst hA hmA ρ₁ hm.1 hb₁, branchWf_subst hA hmA ρ₂ hm.2 hb₂, ?_, ?_⟩
      · show branchesApart (branchesOf (substProc x _ ρ₁) ++ branchesOf (substProc x _ ρ₂))
        rw [branchesOf_subst ρ₁, branchesOf_subst ρ₂, ← List.map_append]
        exact branchesApart_subst hap
      · show branchesExhaustive (branchesOf (substProc x _ ρ₁) ++ branchesOf (substProc x _ ρ₂))
        rw [branchesOf_subst ρ₁, branchesOf_subst ρ₂, ← List.map_append]
        exact branchesExhaustive_subst hexh
  | .mu y ρ, hm, hw => by
      rw [substProc_closed_id (show (Proc.mu y ρ).closed from hm.1)]
      exact hw

/-- Below a choice, likewise. -/
theorem branchWf_subst {x z : Var} {ρ₀ : Proc} (hA : choicesWf (.mu z ρ₀))
    (hmA : (Proc.mu z ρ₀).musClosed) :
    ∀ ρ : Proc, ρ.musClosed → branchWf ρ → branchWf (substProc x (.mu z ρ₀) ρ)
  | .guard _ ρ, hm, hb => branchWf_subst hA hmA ρ hm hb
  | .extChoice ρ₁ ρ₂, hm, hb =>
      ⟨branchWf_subst hA hmA ρ₁ hm.1 hb.1, branchWf_subst hA hmA ρ₂ hm.2 hb.2⟩
  | .skip, _, _ | .div, _, _ => trivial
  | .rvar y, _, _ => by
      by_cases hxy : x == y
      · simp only [substProc, ite_eq_left hxy]; exact hA
      · simp only [substProc, ite_eq_right hxy]; trivial
  | .seq ρ₁ ρ₂, hm, hw =>
      ⟨choicesWf_subst hA hmA ρ₁ hm.1 hw.1, choicesWf_subst hA hmA ρ₂ hm.2 hw.2⟩
  | .evtPfx _ k, hm, hw => choicesWf_subst hA hmA k hm hw
  | .mu y ρ, hm, hw => by
      rw [substProc_closed_id (show (Proc.mu y ρ).closed from hm.1)]
      exact hw

end

-- ───────────────────────────────────────────────────────────────────
-- Subject reduction: the bundle is preserved by every local step
-- ───────────────────────────────────────────────────────────────────

/-- The structural part of the bundle — closed, μ-guarded, μ-closed — is
    preserved by every local step, whatever the choices. -/
theorem localTr_structure {env : FnEnv} {N : ChanId → ℕ}
    {s : LocalState} {l : LocalLabel} {s' : LocalState}
    (h : LocalTr env N s l s') :
    s.proc.closed → s.proc.allMuGuarded → s.proc.musClosed →
    s'.proc.closed ∧ s'.proc.allMuGuarded ∧ s'.proc.musClosed := by
  induction h with
  | divStep => intro _ _ _; exact ⟨trivial, trivial, trivial⟩
  | evtComp | evtSend _ _ | evtLoss _ _ | evtRecv _ => intro hc hg hm; exact ⟨hc, hg, hm⟩
  | guardT _ _ ih => intro hc hg hm; exact ih hc hg hm
  | extL _ ih => intro hc hg hm; exact ih hc.1 hg.1 hm.1
  | extR _ ih => intro hc hg hm; exact ih hc.2 hg.2 hm.2
  | seqStep _ ih =>
      intro hc hg hm
      obtain ⟨hc', hg', hm'⟩ := ih hc.1 hg.1 hm.1
      exact ⟨⟨hc', hc.2⟩, ⟨hg', hg.2⟩, ⟨hm', hm.2⟩⟩
  | seqTerm _ _ ih => intro hc hg hm; exact ih hc.2 hg.2 hm.2
  | @muUnfold y ρ _ _ _ _ _ _ _ ih =>
      intro hc hg hm
      exact ih (Proc.closed_substProc hc hc) (allMuGuarded_subst hg ρ hm.2 hg.2)
        (musClosed_subst hm ρ hm.2)

/-- The local well-formedness bundle at a state: closed, μ-guarded, μ-closed,
    with Wf3 at every choice. Established at the body by well-formedness
    and preserved by every step (`localWf_preserved`). -/
def LocalWf (ρ : Proc) : Prop :=
  ρ.closed ∧ ρ.allMuGuarded ∧ ρ.musClosed ∧ choicesWf ρ

/-- The bundle gives shallow guardedness. -/
theorem LocalWf.recGuarded {ρ : Proc} (h : LocalWf ρ) : ρ.recGuarded :=
  recGuarded_of_closed_allMuGuarded ρ h.1 h.2.1

/-- `Skip` satisfies the bundle. -/
theorem localWf_skip : LocalWf .skip := ⟨trivial, trivial, trivial, trivial⟩

/-- **Subject reduction.** A step from a closed, μ-guarded, μ-closed source
    whose choices meet Wf3 (or from a branch below a choice that does)
    yields a target satisfying the full bundle. -/
theorem localWf_preserved {env : FnEnv} {N : ChanId → ℕ}
    {s : LocalState} {l : LocalLabel} {s' : LocalState}
    (h : LocalTr env N s l s') :
    s.proc.closed → s.proc.allMuGuarded → s.proc.musClosed →
    (choicesWf s.proc ∨ branchWf s.proc) →
    LocalWf s'.proc := by
  induction h with
  | divStep => intro _ _ _ _; exact ⟨trivial, trivial, trivial, trivial⟩
  | evtComp | evtSend _ _ | evtLoss _ _ | evtRecv _ =>
      intro hc hg hm hw
      exact ⟨hc, hg, hm, hw.elim id id⟩
  | guardT _ _ ih =>
      intro hc hg hm hw
      exact ih hc hg hm (Or.inr (hw.elim (fun h => h.1) id))
  | extL _ ih =>
      intro hc hg hm hw
      exact ih hc.1 hg.1 hm.1 (Or.inr (hw.elim (fun h => h.1) (fun h => h.1)))
  | extR _ ih =>
      intro hc hg hm hw
      exact ih hc.2 hg.2 hm.2 (Or.inr (hw.elim (fun h => h.2.1) (fun h => h.2)))
  | seqStep _ ih =>
      intro hc hg hm hw
      have hw' := hw.elim id id
      obtain ⟨hc', hg', hm', hcw'⟩ := ih hc.1 hg.1 hm.1 (Or.inl hw'.1)
      exact ⟨⟨hc', hc.2⟩, ⟨hg', hg.2⟩, ⟨hm', hm.2⟩, ⟨hcw', hw'.2⟩⟩
  | seqTerm _ _ ih =>
      intro hc hg hm hw
      exact ih hc.2 hg.2 hm.2 (Or.inl (hw.elim id id).2)
  | @muUnfold y ρ _ _ _ _ _ _ _ ih =>
      intro hc hg hm hw
      have hw' : choicesWf (Proc.mu y ρ) := hw.elim id id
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


-- ───────────────────────────────────────────────────────────────────
-- The guard rule's syntactic half under substitution and steps
-- ───────────────────────────────────────────────────────────────────

/-- Substituting a loop for its variable keeps whether a term leads. -/
theorem leads_subst {x z : Var} {ρ₀ : Proc} :
    ∀ ρ : Proc, (substProc x (.mu z ρ₀) ρ).leads ↔ ρ.leads
  | .evtPfx _ _ | .div | .guard _ _ | .skip => Iff.rfl
  | .extChoice ρ₁ ρ₂ => and_congr (leads_subst ρ₁) (leads_subst ρ₂)
  | .seq ρ₁ _ => leads_subst ρ₁
  | .rvar y => by by_cases h : x == y <;> simp [substProc, Proc.leads, h]
  | .mu y ρ => by by_cases h : x == y <;> simp [substProc, Proc.leads, h]

/-- Every side of every choice leads, after unfolding a loop that meets it. -/
theorem choicesLead_subst {x z : Var} {ρ₀ : Proc} (hA : (Proc.mu z ρ₀).choicesLead) :
    ∀ ρ : Proc, ρ.musClosed → ρ.choicesLead → (substProc x (.mu z ρ₀) ρ).choicesLead
  | .skip, _, _ | .div, _, _ => trivial
  | .rvar y, _, _ => by
      by_cases hxy : x == y
      · simp only [substProc, ite_eq_left hxy]; exact hA
      · simp only [substProc, ite_eq_right hxy]; trivial
  | .seq ρ₁ ρ₂, hm, h => ⟨choicesLead_subst hA ρ₁ hm.1 h.1, choicesLead_subst hA ρ₂ hm.2 h.2⟩
  | .evtPfx _ k, hm, h => choicesLead_subst hA k hm h
  | .guard _ ρ, hm, h => choicesLead_subst hA ρ hm h
  | .extChoice ρ₁ ρ₂, hm, h =>
      ⟨(leads_subst ρ₁).mpr h.1, (leads_subst ρ₂).mpr h.2.1,
        choicesLead_subst hA ρ₁ hm.1 h.2.2.1, choicesLead_subst hA ρ₂ hm.2 h.2.2.2⟩
  | .mu y ρ, hm, h => by
      rw [substProc_closed_id (show (Proc.mu y ρ).closed from hm.1)]
      exact h

/-- Every side of every choice leads, along a step. -/
theorem choicesLead_localTr {env : FnEnv} {N : ChanId → ℕ}
    {s : LocalState} {l : LocalLabel} {s' : LocalState}
    (h : LocalTr env N s l s') :
    s.proc.closed → s.proc.allMuGuarded → s.proc.musClosed →
    s.proc.choicesLead → s'.proc.choicesLead := by
  induction h with
  | divStep => intros; trivial
  | evtComp | evtSend _ _ | evtLoss _ _ | evtRecv _ => intro _ _ _ hw; exact hw
  | guardT _ _ ih => intro hc hg hm hw; exact ih hc hg hm hw
  | extL _ ih => intro hc hg hm hw; exact ih hc.1 hg.1 hm.1 hw.2.2.1
  | extR _ ih => intro hc hg hm hw; exact ih hc.2 hg.2 hm.2 hw.2.2.2
  | seqStep _ ih => intro hc hg hm hw; exact ⟨ih hc.1 hg.1 hm.1 hw.1, hw.2⟩
  | seqTerm _ _ ih => intro hc hg hm hw; exact ih hc.2 hg.2 hm.2 hw.2
  | @muUnfold y ρ _ _ _ _ _ _ _ ih =>
      intro hc hg hm hw
      exact ih (Proc.closed_substProc hc hc) (allMuGuarded_subst hg ρ hm.2 hg.2)
        (musClosed_subst hm ρ hm.2) (choicesLead_subst hw ρ hm.2 hw)

end CoreFi
