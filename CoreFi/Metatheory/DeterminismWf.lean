module

public import CoreFi.Glts
public import CoreFi.WellFormed
public import CoreFi.Metatheory.SubjectReduction
public import CoreFi.Metatheory.DeadlockFree

/-!
# Local determinism from well-formedness (the Wf3 bridge)

Per-base-label determinism of local steps, proved from the *syntactic*
well-formedness bundle `LocalWf` — closed,
μ-guarded, μ-closed, `choicesWf` (Wf3) — which is what `WellFormed` gives of
every notified body and what subject reduction (`localWf_step`) carries along
every run.

The link is the **branch-tree lemma** `branchWf_step`: a step from an
event-headed branch tree (`branchWf`) fires exactly one collected branch
(`branchesOf`, guards merged along the path), whose merged guard holds at the
current state and whose head event is the step's base event, and the step is
that leaf's own event step. Two same-base steps from one choice therefore hit
either the same leaf — where the event rules are deterministic (`leaf_det`) —
or two distinct collected branches with the same head and both guards true,
which Wf3's `branchesDisjoint` forbids (`branchTree_det`).

Nested choices under guards are handled at the *top* of the tree, where
`branchesDisjoint` is stated over the flattened branches: a nested node may
be non-disjoint in states its enclosing guard excludes, so a per-node
semantic disjointness predicate does not follow from Wf3, and determinism is
derived from the syntax directly.

At a reachable configuration a declared PD's invocation — its residual, or
the fresh body when the PD is in its event loop (`GlobalState.invocation`) —
satisfies `LocalWf` (`DFInv.invocation_localWf`, `Metatheory/DeadlockFree.lean`),
so `local_det_wf` applies to it directly.
-/

@[expose] public section

namespace CoreFi

variable {env : FnEnv} {N : ChanId → ℕ}

/-- The head shape of a primitive event, values erased — what `evtHead` reads
    off a branch leaf. -/
def PrimEvent.head : PrimEvent → EvtHead
  | .comp a   => .comp a
  | .send c _ => .send c
  | .recv c _ => .recv c

/-- An event-headed branch tree is `recGuarded`: both predicates stop at event
    prefixes, and `branchWf` excludes the only failing case (`rvar`). -/
theorem branchWf_recGuarded : ∀ (ρ : Proc), branchWf ρ → ρ.recGuarded
  | .evtPfx _ _, _ => trivial
  | .div, _ => trivial
  | .guard _ ρ, h => branchWf_recGuarded ρ h
  | .extChoice ρ₁ ρ₂, h => ⟨branchWf_recGuarded ρ₁ h.1, branchWf_recGuarded ρ₂ h.2⟩
  | .skip, h => h.elim
  | .seq _ _, h => h.elim
  | .mu _ _, h => h.elim
  | .rvar _, h => h.elim
  | .extChoiceDefault _ _ _, h => h.elim

-- ───────────────────────────────────────────────────────────────────
-- The branch-tree lemma
-- ───────────────────────────────────────────────────────────────────

/-- **A branch tree steps at exactly one collected branch.** A step from an
    event-headed tree `ρ` at `(σ, γ)` selects an index `i` into
    `branchesOf ρ` such that the merged guard of branch `i` holds at
    `(σ, γ)`, its head event is the step's base event, and the step is the
    leaf's own event step (same base label, same successor). -/
theorem branchWf_step :
    ∀ {ρ : Proc}, branchWf ρ →
      ∀ {σ : LocalStore} {γ : ChanView} {l : LocalLabel} {s' : LocalState},
        LocalTr env N ⟨ρ, σ, γ⟩ l s' →
        ∃ i, ∃ hi : i < (branchesOf ρ).length,
          ((branchesOf ρ)[i]).1.eval σ γ = true ∧
          evtHead ((branchesOf ρ)[i]).2 = some l.base.head ∧
          ∃ l' : LocalLabel, l'.base = l.base ∧
            LocalTr env N ⟨((branchesOf ρ)[i]).2, σ, γ⟩ l' s'
  | .evtPfx e k, _, σ, γ, l, s', h => by
      refine ⟨0, by simp [branchesOf], ?_, ?_, l, rfl, h⟩
      · rfl
      · cases h <;> rfl
  | .div, _, σ, γ, l, s', h => by
      refine ⟨0, by simp [branchesOf], ?_, ?_, l, rfl, h⟩
      · rfl
      · cases h; rfl
  | .guard b ρ, hb, σ, γ, l, s', h => by
      cases h with
      | guardT hbt hstep =>
          obtain ⟨i, hi, hg, hh, l', hl', hstep'⟩ := branchWf_step (ρ := ρ) hb hstep
          refine ⟨i, by simpa [branchesOf] using hi, ?_, ?_, l', ?_, ?_⟩
          · simp only [branchesOf, List.getElem_map, BExpr.eval]
            rw [hbt, hg]; rfl
          · simp only [branchesOf, List.getElem_map]
            rw [hh, gmerge_base]
          · rw [hl', gmerge_base]
          · simpa only [branchesOf, List.getElem_map] using hstep'
  | .extChoice ρ₁ ρ₂, hb, σ, γ, l, s', h => by
      cases h with
      | extL hstep =>
          obtain ⟨i, hi, hg, hh, l', hl', hstep'⟩ := branchWf_step hb.1 hstep
          refine ⟨i, ?_, ?_, ?_, l', hl', ?_⟩
          · simp only [branchesOf, List.length_append]; omega
          · simpa only [branchesOf, List.getElem_append_left hi] using hg
          · simpa only [branchesOf, List.getElem_append_left hi] using hh
          · simpa only [branchesOf, List.getElem_append_left hi] using hstep'
      | extR hstep =>
          obtain ⟨i, hi, hg, hh, l', hl', hstep'⟩ := branchWf_step hb.2 hstep
          refine ⟨i + (branchesOf ρ₁).length, ?_, ?_, ?_, l', hl', ?_⟩
          · simp only [branchesOf, List.length_append]; omega
          · simpa only [branchesOf, List.getElem_append_right' (branchesOf ρ₁) hi] using hg
          · simpa only [branchesOf, List.getElem_append_right' (branchesOf ρ₁) hi] using hh
          · simpa only [branchesOf, List.getElem_append_right' (branchesOf ρ₁) hi] using hstep'
  | .skip, h, _, _, _, _, _ => h.elim
  | .seq _ _, h, _, _, _, _, _ => h.elim
  | .mu _ _, h, _, _, _, _, _ => h.elim
  | .rvar _, h, _, _, _, _, _ => h.elim
  | .extChoiceDefault _ _ _, h, _, _, _, _, _ => h.elim

-- ───────────────────────────────────────────────────────────────────
-- Leaf determinism
-- ───────────────────────────────────────────────────────────────────

/-- Two same-base steps from a branch leaf (an event prefix or `Ω`) coincide:
    the event rules are deterministic given the state — `Send`/`Loss` are
    separated by the buffer length, `Recv` reads the buffer head. -/
theorem leaf_det {ρ : Proc} {σ : LocalStore} {γ : ChanView} {l₁ l₂ : LocalLabel}
    {s₁ s₂ : LocalState}
    (hleaf : (∃ e k, ρ = Proc.evtPfx e k) ∨ ρ = Proc.div)
    (hbase : l₁.base = l₂.base)
    (h₁ : LocalTr env N ⟨ρ, σ, γ⟩ l₁ s₁) (h₂ : LocalTr env N ⟨ρ, σ, γ⟩ l₂ s₂) :
    s₁ = s₂ := by
  rcases hleaf with ⟨e, k, rfl⟩ | rfl
  · cases h₁ with
    | evtComp => cases h₂ with | evtComp => rfl
    | evtSend hq hlt =>
        cases h₂ with
        | evtSend hq' _ => rw [hq] at hq'; injection hq' with hq'; rw [hq']
        | evtLoss hq' hfull => rw [hq] at hq'; injection hq' with hq'; subst hq'; omega
    | evtLoss hq hfull =>
        cases h₂ with
        | evtSend hq' hlt' => rw [hq] at hq'; injection hq' with hq'; subst hq'; omega
        | evtLoss _ _ => rfl
    | evtRecv hq =>
        cases h₂ with
        | evtRecv hq₂ =>
            rw [hq] at hq₂
            injection hq₂ with hq₂
            injection hq₂ with hv hq₂
            rw [hv, hq₂]
  · cases h₁ with
    | divStep => cases h₂ with | divStep => rfl

-- ───────────────────────────────────────────────────────────────────
-- Branch-tree determinism from Wf3's disjointness
-- ───────────────────────────────────────────────────────────────────

/-- **Determinism of a well-formed choice.** Two same-base steps from an
    event-headed tree whose flattened branches are pairwise disjoint (Wf3)
    coincide: they hit the same leaf (then `leaf_det`), or two distinct
    branches with the same head event and both guards true, which
    `branchesDisjoint` forbids. -/
theorem branchTree_det {ρ : Proc} (hb : branchWf ρ) (hd : branchesDisjoint (branchesOf ρ))
    {σ : LocalStore} {γ : ChanView} {l₁ l₂ : LocalLabel} {s₁ s₂ : LocalState}
    (hbase : l₁.base = l₂.base)
    (h₁ : LocalTr env N ⟨ρ, σ, γ⟩ l₁ s₁) (h₂ : LocalTr env N ⟨ρ, σ, γ⟩ l₂ s₂) :
    s₁ = s₂ := by
  obtain ⟨i, hi, hg₁, hh₁, l₁', hb₁, hs₁⟩ := branchWf_step hb h₁
  obtain ⟨j, hj, hg₂, hh₂, l₂', hb₂, hs₂⟩ := branchWf_step hb h₂
  by_cases hij : i = j
  · subst hij
    exact leaf_det (branchesOf_shape ρ hb _ (List.getElem_mem hi))
      (hb₁.trans (hbase.trans hb₂.symm)) hs₁ hs₂
  · exfalso
    have hR := List.pairwise_iff_getElem.mp hd
    have hheads : evtHead ((branchesOf ρ)[i]).2 = evtHead ((branchesOf ρ)[j]).2 := by
      rw [hh₁, hh₂, hbase]
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · exact hR i j hi hj hlt hheads σ γ ⟨hg₁, hg₂⟩
    · exact hR j i hj hi hgt hheads.symm σ γ ⟨hg₂, hg₁⟩

-- ───────────────────────────────────────────────────────────────────
-- Local determinism from `LocalWf`
-- ───────────────────────────────────────────────────────────────────

/-- `LocalWf` of a `seq` yields `LocalWf` of both components. -/
theorem LocalWf.seq_left {ρ₁ ρ₂ : Proc} (h : LocalWf (.seq ρ₁ ρ₂)) : LocalWf ρ₁ :=
  ⟨h.1.1, h.2.1.1, h.2.2.1.1, h.2.2.2.1⟩
theorem LocalWf.seq_right {ρ₁ ρ₂ : Proc} (h : LocalWf (.seq ρ₁ ρ₂)) : LocalWf ρ₂ :=
  ⟨h.1.2, h.2.1.2, h.2.2.1.2, h.2.2.2.2⟩
/-- `LocalWf` of a default choice yields `LocalWf` of the default arm. -/
theorem LocalWf.default_arm {ρ₁ ρ₂ ρ_d : Proc} (h : LocalWf (.extChoiceDefault ρ₁ ρ₂ ρ_d)) :
    LocalWf ρ_d :=
  ⟨h.1.2.2, h.2.1.2.2, h.2.2.1.2.2, h.2.2.2.2.2.2⟩
/-- `LocalWf` passes through μ-unfolding (the components of `localWf_preserved`'s
    `muUnfold` case). -/
theorem LocalWf.unfold {x : Var} {ρ : Proc} (h : LocalWf (.mu x ρ)) :
    LocalWf (substProc x (.mu x ρ) ρ) :=
  ⟨Proc.closed_substProc h.1 h.1,
   allMuGuarded_subst h.2.1 ρ h.2.2.1.2 h.2.1.2,
   musClosed_subst h.2.2.1 ρ h.2.2.1.2,
   choicesWf_subst h.2.2.2 h.2.2.1 ρ h.2.2.1.2 h.2.2.2⟩
theorem LocalWf.recGuarded {ρ : Proc} (h : LocalWf ρ) : ρ.recGuarded :=
  recGuarded_of_closed_allMuGuarded ρ h.1 h.2.1

/-- **Local determinism from well-formedness** (`thm:determinism`, local
    ingredient): from a `LocalWf` state, two steps with the same base label
    have the same successor. Choice nodes are closed by `branchTree_det`
    (Wf3's flattened disjointness), a branch never fires alongside the default
    escape (`canStep_of_localTr` against Ext-Default's negative premises),
    `Seq`/`Seq-Term` never clash (`terminated_no_localTr`), and μ-unfolding
    preserves the bundle (`LocalWf.unfold`). -/
theorem local_det_wf {s s₁ s₂ : LocalState} {l₁ l₂ : LocalLabel}
    (hwf : LocalWf s.proc) (hbase : l₁.base = l₂.base)
    (h₁ : LocalTr env N s l₁ s₁) (h₂ : LocalTr env N s l₂ s₂) : s₁ = s₂ := by
  induction h₁ generalizing l₂ s₂ with
  | divStep => cases h₂ with | divStep => rfl
  | evtComp => cases h₂ with | evtComp => rfl
  | @evtSend c e k σ γ q hq hlt =>
      cases h₂ with
      | evtSend hq' _ => rw [hq] at hq'; injection hq' with hq'; rw [hq']
      | evtLoss hq' hfull => rw [hq] at hq'; injection hq' with hq'; subst hq'; omega
  | @evtLoss c e k σ γ q hq hfull =>
      cases h₂ with
      | evtSend hq' hlt' => rw [hq] at hq'; injection hq' with hq'; subst hq'; omega
      | evtLoss _ _ => rfl
  | @evtRecv c x k σ γ v q' hq =>
      cases h₂ with
      | evtRecv hq₂ =>
          rw [hq] at hq₂
          injection hq₂ with hq₂
          injection hq₂ with hv hq₂
          rw [hv, hq₂]
  | guardT _ _ _ =>
      -- A standalone guard is not `choicesWf` (Wf3 forbids it).
      exact (hwf.2.2.2 : choicesWf (.guard _ _)).elim
  | @extL ρ₁ ρ₁' ρ₂ σ σ' γ γ' l hstep _ =>
      obtain ⟨hb₁, hb₂, hd, -⟩ : choicesWf (.extChoice ρ₁ ρ₂) := hwf.2.2.2
      exact branchTree_det (ρ := .extChoice ρ₁ ρ₂) ⟨hb₁, hb₂⟩ hd hbase (.extL hstep) h₂
  | @extR ρ₁ ρ₂ ρ₂' σ σ' γ γ' l hstep _ =>
      obtain ⟨hb₁, hb₂, hd, -⟩ : choicesWf (.extChoice ρ₁ ρ₂) := hwf.2.2.2
      exact branchTree_det (ρ := .extChoice ρ₁ ρ₂) ⟨hb₁, hb₂⟩ hd hbase (.extR hstep) h₂
  | @extDefaultL ρ₁ ρ₁' ρ₂ ρ_d σ σ' γ γ' l hstep _ =>
      obtain ⟨hb₁, hb₂, hd, -⟩ : choicesWf (.extChoiceDefault ρ₁ ρ₂ ρ_d) := hwf.2.2.2
      cases h₂ with
      | extDefaultL hstep₂ =>
          exact branchTree_det (ρ := .extChoice ρ₁ ρ₂) ⟨hb₁, hb₂⟩ hd hbase
            (.extL hstep) (.extL hstep₂)
      | extDefaultR hstep₂ =>
          exact branchTree_det (ρ := .extChoice ρ₁ ρ₂) ⟨hb₁, hb₂⟩ hd hbase
            (.extL hstep) (.extR hstep₂)
      | extDefault hn₁ _ _ =>
          exact (hn₁ (canStep_of_localTr hstep (branchWf_recGuarded _ hb₁))).elim
  | @extDefaultR ρ₁ ρ₂ ρ₂' ρ_d σ σ' γ γ' l hstep _ =>
      obtain ⟨hb₁, hb₂, hd, -⟩ : choicesWf (.extChoiceDefault ρ₁ ρ₂ ρ_d) := hwf.2.2.2
      cases h₂ with
      | extDefaultL hstep₂ =>
          exact branchTree_det (ρ := .extChoice ρ₁ ρ₂) ⟨hb₁, hb₂⟩ hd hbase
            (.extR hstep) (.extL hstep₂)
      | extDefaultR hstep₂ =>
          exact branchTree_det (ρ := .extChoice ρ₁ ρ₂) ⟨hb₁, hb₂⟩ hd hbase
            (.extR hstep) (.extR hstep₂)
      | extDefault _ hn₂ _ =>
          exact (hn₂ (canStep_of_localTr hstep (branchWf_recGuarded _ hb₂))).elim
  | @extDefault ρ₁ ρ₂ ρ_d ρ_d' σ σ' γ γ' l hn₁ hn₂ hd ih =>
      obtain ⟨hb₁, hb₂, -, -⟩ : choicesWf (.extChoiceDefault ρ₁ ρ₂ ρ_d) := hwf.2.2.2
      cases h₂ with
      | extDefaultL hstep₂ =>
          exact (hn₁ (canStep_of_localTr hstep₂ (branchWf_recGuarded _ hb₁))).elim
      | extDefaultR hstep₂ =>
          exact (hn₂ (canStep_of_localTr hstep₂ (branchWf_recGuarded _ hb₂))).elim
      | extDefault _ _ hd₂ => exact ih (LocalWf.default_arm hwf) hbase hd₂
  | @seqStep ρ₁ ρ₁' ρ₂ σ σ' γ γ' l hstep ih =>
      cases h₂ with
      | seqStep hstep₂ =>
          have hs := ih (LocalWf.seq_left hwf) hbase hstep₂
          injection hs with e₁ e₂ e₃
          subst e₁; subst e₂; subst e₃
          rfl
      | seqTerm hterm₂ _ =>
          exact (terminated_no_localTr hterm₂ (LocalWf.seq_left hwf).recGuarded hstep).elim
  | @seqTerm ρ₁ ρ₂ ρ₂' σ σ' γ γ' l hterm hstep ih =>
      cases h₂ with
      | seqStep hstep₂ =>
          exact (terminated_no_localTr hterm (LocalWf.seq_left hwf).recGuarded hstep₂).elim
      | seqTerm _ hstep₂ => exact ih (LocalWf.seq_right hwf) hbase hstep₂
  | @muUnfold x ρ ρ' σ σ' γ γ' l hstep ih =>
      cases h₂ with
      | muUnfold hstep₂ => exact ih (LocalWf.unfold hwf) hbase hstep₂

end CoreFi
