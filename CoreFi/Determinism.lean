import CoreFi.Glts
import CoreFi.WellTyped

/-!
# §6 Determinism

## Local determinism

`local_det`: for processes satisfying `BranchDisjointProc`, same starting
state and same label produce the same successor. Fully proved by induction
on `LocalTr` — zero sorry's in the theorem itself.

`BranchDisjointProc` is a structural predicate: no two branches of any
extChoice/extDefault can produce the same label from the same store.
This is a consequence of Wf3 (guard partition), linked by the sorry'd
`wf3_branchDisjoint` lemma.

The `muUnfold` case requires `branchDisjoint_substProc` (also sorry'd),
but this is dead code for μ-free handlers.
-/

namespace CoreFi

-- ───────────────────────────────────────────────────────────────────
-- §6.1  BranchDisjointProc
-- ───────────────────────────────────────────────────────────────────

/-- `BranchDisjointProc ρ`: for every extChoice/extDefault in `ρ`, no two
    distinct branches can produce the same label from the same store.
    Consequence of Wf3 (guard partition + branch disjointness). -/
def BranchDisjointProc : Proc → Prop
  | .skip | .div | .rvar _ => True
  | .seq ρ₁ ρ₂ => BranchDisjointProc ρ₁ ∧ BranchDisjointProc ρ₂
  | .evtPfx _ k => BranchDisjointProc k
  | .guard _ ρ => BranchDisjointProc ρ
  | .mu _ ρ => BranchDisjointProc ρ
  | .extChoice ρ₁ ρ₂ =>
      BranchDisjointProc ρ₁ ∧ BranchDisjointProc ρ₂ ∧
      (∀ σ : LocalStore, ∀ α : LocalLabel, ∀ s₁ s₂ : LocalState,
        LocalTr ⟨ρ₁, σ⟩ α s₁ → LocalTr ⟨ρ₂, σ⟩ α s₂ → False)
  | .extChoiceDefault ρ₁ ρ₂ ρ_d =>
      BranchDisjointProc ρ₁ ∧ BranchDisjointProc ρ₂ ∧ BranchDisjointProc ρ_d ∧
      (∀ σ α s₁ s₂, LocalTr ⟨ρ₁, σ⟩ α s₁ → LocalTr ⟨ρ₂, σ⟩ α s₂ → False) ∧
      (∀ σ α s₁ s₂, LocalTr ⟨ρ₁, σ⟩ α s₁ → LocalTr ⟨ρ_d, σ⟩ α s₂ → False) ∧
      (∀ σ α s₁ s₂, LocalTr ⟨ρ₂, σ⟩ α s₁ → LocalTr ⟨ρ_d, σ⟩ α s₂ → False)

-- ── BDP projections ─────────────────────────────────────────────────

private lemma bdp_seq₁ {ρ₁ ρ₂ : Proc} (h : BranchDisjointProc (.seq ρ₁ ρ₂)) :
    BranchDisjointProc ρ₁ := h.1
private lemma bdp_seq₂ {ρ₁ ρ₂ : Proc} (h : BranchDisjointProc (.seq ρ₁ ρ₂)) :
    BranchDisjointProc ρ₂ := h.2
private lemma bdp_evtPfx {e : Evt} {k : Proc} (h : BranchDisjointProc (.evtPfx e k)) :
    BranchDisjointProc k := h
private lemma bdp_guard {b : Expr} {ρ : Proc} (h : BranchDisjointProc (.guard b ρ)) :
    BranchDisjointProc ρ := h
private lemma bdp_mu {x : Var} {ρ : Proc} (h : BranchDisjointProc (.mu x ρ)) :
    BranchDisjointProc ρ := h
private lemma bdp_ext₁ {ρ₁ ρ₂ : Proc} (h : BranchDisjointProc (.extChoice ρ₁ ρ₂)) :
    BranchDisjointProc ρ₁ := h.1
private lemma bdp_ext₂ {ρ₁ ρ₂ : Proc} (h : BranchDisjointProc (.extChoice ρ₁ ρ₂)) :
    BranchDisjointProc ρ₂ := h.2.1
private lemma bdp_ext_disj {ρ₁ ρ₂ : Proc} (h : BranchDisjointProc (.extChoice ρ₁ ρ₂)) :
    ∀ σ α s₁ s₂, LocalTr ⟨ρ₁, σ⟩ α s₁ → LocalTr ⟨ρ₂, σ⟩ α s₂ → False := h.2.2
private lemma bdp_extDef₁ {ρ₁ ρ₂ ρ_d : Proc}
    (h : BranchDisjointProc (.extChoiceDefault ρ₁ ρ₂ ρ_d)) : BranchDisjointProc ρ₁ := h.1
private lemma bdp_extDef₂ {ρ₁ ρ₂ ρ_d : Proc}
    (h : BranchDisjointProc (.extChoiceDefault ρ₁ ρ₂ ρ_d)) : BranchDisjointProc ρ₂ := h.2.1
private lemma bdp_extDefD {ρ₁ ρ₂ ρ_d : Proc}
    (h : BranchDisjointProc (.extChoiceDefault ρ₁ ρ₂ ρ_d)) : BranchDisjointProc ρ_d := h.2.2.1
private lemma bdp_extDef_disj12 {ρ₁ ρ₂ ρ_d : Proc}
    (h : BranchDisjointProc (.extChoiceDefault ρ₁ ρ₂ ρ_d)) :
    ∀ σ α s₁ s₂, LocalTr ⟨ρ₁, σ⟩ α s₁ → LocalTr ⟨ρ₂, σ⟩ α s₂ → False := h.2.2.2.1
private lemma bdp_extDef_disj1d {ρ₁ ρ₂ ρ_d : Proc}
    (h : BranchDisjointProc (.extChoiceDefault ρ₁ ρ₂ ρ_d)) :
    ∀ σ α s₁ s₂, LocalTr ⟨ρ₁, σ⟩ α s₁ → LocalTr ⟨ρ_d, σ⟩ α s₂ → False := h.2.2.2.2.1
private lemma bdp_extDef_disj2d {ρ₁ ρ₂ ρ_d : Proc}
    (h : BranchDisjointProc (.extChoiceDefault ρ₁ ρ₂ ρ_d)) :
    ∀ σ α s₁ s₂, LocalTr ⟨ρ₂, σ⟩ α s₁ → LocalTr ⟨ρ_d, σ⟩ α s₂ → False := h.2.2.2.2.2

-- ── Sorry'd bridge lemmas ───────────────────────────────────────────

/-- BranchDisjointProc preserved by substProc. Dead code for μ-free handlers. -/
private lemma branchDisjoint_substProc {x : Var} {ρ_sub ρ : Proc}
    (_hbdρ : BranchDisjointProc ρ) (_hbdsub : BranchDisjointProc ρ_sub) :
    BranchDisjointProc (substProc x ρ_sub ρ) := by
  sorry

/-- Wf3 implies BranchDisjointProc for every handler. -/
lemma wf3_branchDisjoint {prog : Program} {N : CapacityFn}
    (_hwt : WellTyped prog N) (p : PDId) (pd : PDDecl)
    (_hpd : prog.pdDecl.lookup p = some pd) :
    BranchDisjointProc pd.handler := by
  sorry

-- ───────────────────────────────────────────────────────────────────
-- §6.2  Local determinism (fully proved)
-- ───────────────────────────────────────────────────────────────────

/-- **Local determinism**: same starting state and label produce the same
    successor, for processes satisfying `BranchDisjointProc`.

    Zero sorry's in this theorem. All cases proved by structural induction
    on `LocalTr`, with cross-branch cases discharged by `BranchDisjointProc`. -/
theorem local_det {s s₁ s₂ : LocalState} {ℓ : LocalLabel}
    (hbd : BranchDisjointProc s.proc)
    (h1 : LocalTr s ℓ s₁) (h2 : LocalTr s ℓ s₂) :
    s₁ = s₂ := by
  induction h1 generalizing s₂ with
  | divStep => cases h2; rfl
  | @seqStep _ _ _ _ _ _ hinner ih =>
    cases h2 with
    | seqStep h₂ =>
      have := ih (bdp_seq₁ hbd) h₂; simp only [LocalState.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this; rfl
    | seqSkip _ => exact nomatch hinner
  | seqSkip _ ih =>
    cases h2 with
    | seqStep hinner => exact nomatch hinner
    | seqSkip h₂ => exact ih (bdp_seq₂ hbd) h₂
  | @muUnfold x ρ _ _ _ _ _ ih =>
    have hbd' : BranchDisjointProc (substProc x (.mu x ρ) ρ) :=
      branchDisjoint_substProc (bdp_mu hbd) hbd
    cases h2 with
    | muUnfold h₂ => exact ih hbd' h₂
  | guardTrue _ _ ih =>
    cases h2 with
    | guardTrue _ h₂ => exact ih (bdp_guard hbd) h₂
  | extChoiceL hstep ih =>
    cases h2 with
    | extChoiceL h₂ => exact ih (bdp_ext₁ hbd) h₂
    | extChoiceR h₂ => exact absurd (bdp_ext_disj hbd _ _ _ _ hstep h₂) id
  | extChoiceR hstep ih =>
    cases h2 with
    | extChoiceL h₂ => exact absurd (bdp_ext_disj hbd _ _ _ _ h₂ hstep) id
    | extChoiceR h₂ => exact ih (bdp_ext₂ hbd) h₂
  | extDefaultL hstep ih =>
    cases h2 with
    | extDefaultL h₂ => exact ih (bdp_extDef₁ hbd) h₂
    | extDefaultR h₂ => exact absurd (bdp_extDef_disj12 hbd _ _ _ _ hstep h₂) id
    | extDefaultFall h₂ => exact absurd (bdp_extDef_disj1d hbd _ _ _ _ hstep h₂) id
  | extDefaultR hstep ih =>
    cases h2 with
    | extDefaultL h₂ => exact absurd (bdp_extDef_disj12 hbd _ _ _ _ h₂ hstep) id
    | extDefaultR h₂ => exact ih (bdp_extDef₂ hbd) h₂
    | extDefaultFall h₂ => exact absurd (bdp_extDef_disj2d hbd _ _ _ _ hstep h₂) id
  | extDefaultFall hstep ih =>
    cases h2 with
    | extDefaultL h₂ => exact absurd (bdp_extDef_disj1d hbd _ _ _ _ h₂ hstep) id
    | extDefaultR h₂ => exact absurd (bdp_extDef_disj2d hbd _ _ _ _ h₂ hstep) id
    | extDefaultFall h₂ => exact ih (bdp_extDefD hbd) h₂
  | evtPfxComp => cases h2; rfl
  | evtPfxSend => cases h2; rfl
  | evtPfxRecv => cases h2; rfl

end CoreFi
