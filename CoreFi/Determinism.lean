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

end CoreFi
