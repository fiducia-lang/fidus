import CoreFi.Alts
import CoreFi.WellTyped

/-!
# Subject Reduction — Process predicate preservation

Preservation lemmas for structural process predicates (`Proc.closed`,
`noStandaloneGuard`) through:
1. `substProc` (recursion unfolding)
2. `LocalTr` steps (local LTS)
3. `GlobalTr` steps (global LTS)
4. `Reachable` (multi-step reachability)

## Design notes

- `substProc_preserves_closed` requires that `ρ` has no free variables other than `x`.
  This is captured by the `closedUnder` predicate: every `rvar` in `ρ` is `x`.
  For `muUnfold`, the body of `μ x. ρ` satisfies `closedUnder x ρ` by construction.

- `noStandaloneGuard` is `True` for `extChoice` and `extChoiceDefault`, so it carries
  no information about the branches.  The `extChoiceL/R` and `extDefaultL/R` cases
  (where the choice resolves and exposes a branch) require additional hypotheses about
  the branch structure.  These cases are left as `sorry` — they would need a strengthened
  predicate that recurses into extChoice branches.
-/

namespace CoreFi

-- closedUnder is now defined in Syntax.lean (before Proc.closed)

-- ═══════════════════════════════════════════════════════════════════
-- §1  substProc preservation
-- ═══════════════════════════════════════════════════════════════════

/-- Substitution preserves closedIn: if every rvar in ρ is allowed by P ∨ (· = x),
    and sub satisfies closedIn P, then the substitution result satisfies closedIn P. -/
theorem substProc_preserves_closedIn (x : Var) (sub : Proc) (ρ : Proc) (P : Var → Prop)
    (hsub : sub.closedIn P) (hρ : ρ.closedIn (fun z => P z ∨ z = x)) :
    (substProc x sub ρ).closedIn P := by
  induction ρ generalizing P with
  | skip | div => trivial
  | rvar z =>
    simp [substProc]
    split
    · exact hsub
    · rename_i hne
      have hne' : z ≠ x := by intro h; subst h; simp at hne
      exact (hρ : P z ∨ z = x).elim id (absurd · hne')
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁ P hsub hρ.1, ih₂ P hsub hρ.2⟩
  | evtPfx _ _ ih => exact ih P hsub hρ
  | guard _ _ ih => exact ih P hsub hρ
  | extChoice _ _ ih₁ ih₂ => exact ⟨ih₁ P hsub hρ.1, ih₂ P hsub hρ.2⟩
  | extChoiceDefault _ _ _ ih₁ ih₂ ih₃ =>
    exact ⟨ih₁ P hsub hρ.1, ih₂ P hsub hρ.2.1, ih₃ P hsub hρ.2.2⟩
  | mu y _ ih =>
    -- hρ : (.mu y ρ').closedIn (fun z => P z ∨ z = x)
    -- which unfolds to ρ'.closedIn (fun z => (P z ∨ z = x) ∨ z = y)
    change Proc.closedIn (fun z => (P z ∨ z = x) ∨ z = y) _ at hρ
    simp [substProc]
    split
    · -- x = y: substitution is identity, goal is ρ'.closedIn (fun z => P z ∨ z = y)
      rename_i heq
      have heq' : x = y := by simpa [BEq.beq] using heq
      exact Proc.closedIn_mono (fun z (hz : (P z ∨ z = x) ∨ z = y) =>
        hz.elim (fun h => h.elim Or.inl (fun hx => Or.inr (heq' ▸ hx))) Or.inr) _ hρ
    · -- x ≠ y: substitution recurses
      exact ih (fun z => P z ∨ z = y)
        (Proc.closedIn_mono (fun z hp => Or.inl hp) _ hsub)
        (Proc.closedIn_mono (fun z (hz : (P z ∨ z = x) ∨ z = y) =>
          hz.elim (fun h => h.elim (fun hp => Or.inl (Or.inl hp)) Or.inr)
                  (fun hy => Or.inl (Or.inr hy))) _ hρ)

theorem substProc_preserves_closed (x : Var) (sub : Proc) (ρ : Proc)
    (hsub : sub.closed) (hρ : ρ.closedUnder x) :
    (substProc x sub ρ).closed := by
  rw [Proc.closed_iff_closedIn]
  exact substProc_preserves_closedIn x sub ρ (fun _ => False)
    ((Proc.closed_iff_closedIn sub).mp hsub)
    (Proc.closedIn_mono (fun z hz => Or.inr hz) _
      ((Proc.closedUnder_iff_closedIn x ρ).mp hρ))

theorem substProc_preserves_nsg (x : Var) (sub : Proc) (ρ : Proc)
    (hsub : noStandaloneGuard sub) (hρ : noStandaloneGuard ρ) :
    noStandaloneGuard (substProc x sub ρ) := by
  induction ρ with
  | skip => simp [substProc, noStandaloneGuard]
  | div => simp [substProc, noStandaloneGuard]
  | rvar y =>
    simp [substProc]
    split
    · exact hsub
    · simp [noStandaloneGuard]
  | seq ρ₁ ρ₂ ih₁ ih₂ =>
    simp [noStandaloneGuard] at hρ
    simp [substProc, noStandaloneGuard]
    exact ⟨ih₁ hρ.1, ih₂ hρ.2⟩
  | evtPfx e k ih =>
    simp [noStandaloneGuard] at hρ
    simp [substProc, noStandaloneGuard]
    exact ih hρ
  | guard _ _ =>
    simp [noStandaloneGuard] at hρ
  | extChoice _ _ _ _ =>
    simp [substProc, noStandaloneGuard]
  | extChoiceDefault _ _ _ _ _ _ =>
    simp [substProc, noStandaloneGuard]
  | mu y ρ' ih =>
    simp [noStandaloneGuard] at hρ
    simp [substProc]
    split
    · simp [noStandaloneGuard]; exact hρ
    · simp [noStandaloneGuard]; exact ih hρ

-- ═══════════════════════════════════════════════════════════════════
-- §1b  closedUnder lemma for mu bodies
-- ═══════════════════════════════════════════════════════════════════

/-- The body of a well-formed `μ x. ρ` satisfies `closedUnder x`.
    With the strengthened `Proc.closed` definition, `closed (.mu x ρ) = ρ.closedUnder x`,
    so this is immediate. -/
theorem mu_body_closedUnder {x : Var} {ρ : Proc}
    (h : (Proc.mu x ρ).closed) : ρ.closedUnder x := h

-- ═══════════════════════════════════════════════════════════════════
-- §2  LocalTr preservation
-- ═══════════════════════════════════════════════════════════════════

/-- `Proc.closed` is preserved by every local transition step,
    assuming mu bodies are well-formed (closedUnder). -/
theorem localTr_preserves_closed {s s' : LocalState} {α : LocalLabel}
    (hstep : LocalTr s α s') (h : s.proc.closed) :
    s'.proc.closed := by
  induction hstep with
  | divStep => simp [Proc.closed]
  | seqStep _ ih =>
    simp [Proc.closed] at h ⊢
    exact ⟨ih h.1, h.2⟩
  | seqSkip _ ih =>
    simp [Proc.closed] at h
    exact ih h
  | muUnfold _ ih =>
    exact ih (substProc_preserves_closed _ _ _ h (mu_body_closedUnder h))
  | guardTrue _ _ ih =>
    simp [Proc.closed] at h
    exact ih h
  | extChoiceL _ ih =>
    simp [Proc.closed] at h
    exact ih h.1
  | extChoiceR _ ih =>
    simp [Proc.closed] at h
    exact ih h.2
  | extDefaultL _ ih =>
    simp [Proc.closed] at h
    exact ih h.1
  | extDefaultR _ ih =>
    simp [Proc.closed] at h
    exact ih h.2.1
  | extDefaultFall _ ih =>
    simp [Proc.closed] at h
    exact ih h.2.2
  | evtPfxComp =>
    simp [Proc.closed] at h
    exact h
  | evtPfxSend =>
    simp [Proc.closed] at h
    exact h
  | evtPfxRecv =>
    simp [Proc.closed] at h
    exact h

-- ═══════════════════════════════════════════════════════════════════
-- §3  HideTr / altsLTS preservation (lifting LocalTr to alts)
-- ═══════════════════════════════════════════════════════════════════

/-- `Proc.closed` is preserved through a single HideTr step. -/
theorem hideTr_preserves_closed {s s' : LocalState} {ℓ : LocalLabel}
    (hstep : HideTr s ℓ s') (h : s.proc.closed) :
    s'.proc.closed := by
  obtain ⟨ℓ', hloc, _⟩ := hstep
  exact localTr_preserves_closed hloc h

end CoreFi
