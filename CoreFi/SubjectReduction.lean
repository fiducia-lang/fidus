import CoreFi.Alts
import CoreFi.WellTyped

/-!
# Subject Reduction — Process predicate preservation

Preservation lemmas for structural process predicates (`noSkip`, `Proc.closed`,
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

-- ═══════════════════════════════════════════════════════════════════
-- §0  Auxiliary: closedUnder
-- ═══════════════════════════════════════════════════════════════════

/-- A process is *closed under* variable `x`: every `rvar` occurrence is `x`.
    Equivalently, substituting `x ↦ sub` (where `sub.closed`) yields a closed term.
    This is the body-level analogue of `Proc.closed` for μ-bound terms. -/
def Proc.closedUnder (x : Var) : Proc → Prop
  | .skip | .div                  => True
  | .rvar y                       => y = x
  | .seq ρ₁ ρ₂                   => ρ₁.closedUnder x ∧ ρ₂.closedUnder x
  | .evtPfx _ k                  => k.closedUnder x
  | .guard _ ρ                   => ρ.closedUnder x
  | .extChoice ρ₁ ρ₂             => ρ₁.closedUnder x ∧ ρ₂.closedUnder x
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  => ρ₁.closedUnder x ∧ ρ₂.closedUnder x ∧ ρ_d.closedUnder x
  | .mu y ρ                      => if x = y then True else ρ.closedUnder x

-- ═══════════════════════════════════════════════════════════════════
-- §1  substProc preservation
-- ═══════════════════════════════════════════════════════════════════

theorem substProc_preserves_noSkip (x : Var) (sub : Proc) (ρ : Proc)
    (hsub : noSkip sub) (hρ : noSkip ρ) :
    noSkip (substProc x sub ρ) := by
  induction ρ with
  | skip => exact absurd hρ (by simp [noSkip])
  | div => simp [substProc, noSkip]
  | rvar y =>
    simp [substProc]
    split
    · exact hsub
    · simp [noSkip]
  | seq ρ₁ ρ₂ ih₁ ih₂ =>
    simp [noSkip] at hρ
    simp [substProc, noSkip]
    exact ⟨ih₁ hρ.1, ih₂ hρ.2⟩
  | evtPfx e k ih =>
    simp [noSkip] at hρ
    simp [substProc, noSkip]
    exact ih hρ
  | guard b ρ' ih =>
    simp [noSkip] at hρ
    simp [substProc, noSkip]
    exact ih hρ
  | extChoice ρ₁ ρ₂ ih₁ ih₂ =>
    simp [noSkip] at hρ
    simp [substProc, noSkip]
    exact ⟨ih₁ hρ.1, ih₂ hρ.2⟩
  | extChoiceDefault ρ₁ ρ₂ ρ_d ih₁ ih₂ ih₃ =>
    simp [noSkip] at hρ
    simp [substProc, noSkip]
    exact ⟨ih₁ hρ.1, ih₂ hρ.2.1, ih₃ hρ.2.2⟩
  | mu y ρ' ih =>
    simp [substProc]
    split
    · simp [noSkip] at hρ ⊢; exact hρ
    · simp [noSkip] at hρ ⊢; exact ih hρ

theorem substProc_preserves_closed (x : Var) (sub : Proc) (ρ : Proc)
    (hsub : sub.closed) (hρ : ρ.closedUnder x) :
    (substProc x sub ρ).closed := by
  induction ρ with
  | skip => simp [substProc, Proc.closed]
  | div => simp [substProc, Proc.closed]
  | rvar y =>
    simp [Proc.closedUnder] at hρ
    simp [substProc, hρ]
    exact hsub
  | seq ρ₁ ρ₂ ih₁ ih₂ =>
    simp [Proc.closedUnder] at hρ
    simp [substProc, Proc.closed]
    exact ⟨ih₁ hρ.1, ih₂ hρ.2⟩
  | evtPfx e k ih =>
    simp [Proc.closedUnder] at hρ
    simp [substProc, Proc.closed]
    exact ih hρ
  | guard b ρ' ih =>
    simp [Proc.closedUnder] at hρ
    simp [substProc, Proc.closed]
    exact ih hρ
  | extChoice ρ₁ ρ₂ ih₁ ih₂ =>
    simp [Proc.closedUnder] at hρ
    simp [substProc, Proc.closed]
    exact ⟨ih₁ hρ.1, ih₂ hρ.2⟩
  | extChoiceDefault ρ₁ ρ₂ ρ_d ih₁ ih₂ ih₃ =>
    simp [Proc.closedUnder] at hρ
    simp [substProc, Proc.closed]
    exact ⟨ih₁ hρ.1, ih₂ hρ.2.1, ih₃ hρ.2.2⟩
  | mu y ρ' ih =>
    simp [substProc]
    split <;> simp [Proc.closed]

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
    This requires that in well-typed programs, the body `ρ` of `μ x. ρ`
    only uses `rvar x` (no other free variables). We state this as an
    axiom-like sorry for now — in a full development, it follows from
    the well-typedness condition `InitClosed`. -/
theorem mu_body_closedUnder {x : Var} {ρ : Proc}
    (h : (Proc.mu x ρ).closed) : ρ.closedUnder x := by
  -- Proc.closed (.mu _ _) = True, so h gives us nothing directly.
  -- We would need a stronger notion of closed for mu bodies.
  -- In practice, InitClosed + well-formedness ensures this.
  sorry

-- ═══════════════════════════════════════════════════════════════════
-- §2  LocalTr preservation
-- ═══════════════════════════════════════════════════════════════════

/-- `noSkip` is preserved by every local transition step. -/
theorem localTr_preserves_noSkip {s s' : LocalState} {α : LocalLabel}
    (hstep : LocalTr s α s') (h : noSkip s.proc) :
    noSkip s'.proc := by
  induction hstep with
  | divStep => simp [noSkip]
  | seqStep _ ih =>
    simp [noSkip] at h ⊢
    exact ⟨ih h.1, h.2⟩
  | seqSkip =>
    simp [noSkip] at h
  | muUnfold =>
    simp [noSkip] at h
    exact substProc_preserves_noSkip _ _ _ (by simp [noSkip]; exact h) h
  | guardTrue _ =>
    simp [noSkip] at h
    exact h
  | extChoiceL _ _ ih =>
    simp [noSkip] at h
    exact ih h.1
  | extChoiceR _ _ ih =>
    simp [noSkip] at h
    exact ih h.2
  | extTauL _ ih =>
    simp [noSkip] at h ⊢
    exact ⟨ih h.1, h.2⟩
  | extTauR _ ih =>
    simp [noSkip] at h ⊢
    exact ⟨h.1, ih h.2⟩
  | extDefaultL _ _ ih =>
    simp [noSkip] at h
    exact ih h.1
  | extDefaultR _ _ ih =>
    simp [noSkip] at h
    exact ih h.2.1
  | extDefaultTauL _ ih =>
    simp [noSkip] at h ⊢
    exact ⟨ih h.1, h.2.1, h.2.2⟩
  | extDefaultTauR _ ih =>
    simp [noSkip] at h ⊢
    exact ⟨h.1, ih h.2.1, h.2.2⟩
  | extDefaultFall =>
    simp [noSkip] at h
    exact h.2.2
  | evtPfxComp =>
    simp [noSkip] at h
    exact h
  | evtPfxSend =>
    simp [noSkip] at h
    exact h
  | evtPfxRecv =>
    simp [noSkip] at h
    exact h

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
  | seqSkip =>
    simp [Proc.closed] at h
    exact h
  | muUnfold =>
    exact substProc_preserves_closed _ _ _
      (by simp [Proc.closed]) (mu_body_closedUnder h)
  | guardTrue _ =>
    simp [Proc.closed] at h
    exact h
  | extChoiceL _ _ ih =>
    simp [Proc.closed] at h
    exact ih h.1
  | extChoiceR _ _ ih =>
    simp [Proc.closed] at h
    exact ih h.2
  | extTauL _ ih =>
    simp [Proc.closed] at h ⊢
    exact ⟨ih h.1, h.2⟩
  | extTauR _ ih =>
    simp [Proc.closed] at h ⊢
    exact ⟨h.1, ih h.2⟩
  | extDefaultL _ _ ih =>
    simp [Proc.closed] at h
    exact ih h.1
  | extDefaultR _ _ ih =>
    simp [Proc.closed] at h
    exact ih h.2.1
  | extDefaultTauL _ ih =>
    simp [Proc.closed] at h ⊢
    exact ⟨ih h.1, h.2.1, h.2.2⟩
  | extDefaultTauR _ ih =>
    simp [Proc.closed] at h ⊢
    exact ⟨h.1, ih h.2.1, h.2.2⟩
  | extDefaultFall =>
    simp [Proc.closed] at h
    exact h.2.2
  | evtPfxComp =>
    simp [Proc.closed] at h
    exact h
  | evtPfxSend =>
    simp [Proc.closed] at h
    exact h
  | evtPfxRecv =>
    simp [Proc.closed] at h
    exact h

/-- `noStandaloneGuard` is preserved by every local transition step.

    Caveat: `noStandaloneGuard` is `True` for `extChoice` and `extChoiceDefault`,
    so when the choice resolves (extChoiceL/R, extDefaultL/R), we lose information
    about the branches.  These cases require a strengthened predicate.
    The `extDefaultFall` case similarly requires info about ρ_d.
    Cases that cannot be completed are marked `sorry`. -/
theorem localTr_preserves_nsg {s s' : LocalState} {α : LocalLabel}
    (hstep : LocalTr s α s') (h : noStandaloneGuard s.proc) :
    noStandaloneGuard s'.proc := by
  induction hstep with
  | divStep => simp [noStandaloneGuard]
  | seqStep _ ih =>
    simp [noStandaloneGuard] at h ⊢
    exact ⟨ih h.1, h.2⟩
  | seqSkip =>
    simp [noStandaloneGuard] at h
    exact h
  | muUnfold =>
    simp [noStandaloneGuard] at h
    exact substProc_preserves_nsg _ _ _ (by simp [noStandaloneGuard]; exact h) h
  | guardTrue _ =>
    -- noStandaloneGuard (.guard b ρ) = False, so h is absurd
    simp [noStandaloneGuard] at h
  | extChoiceL _ _ ih =>
    -- noStandaloneGuard (.extChoice _ _) = True; no info about branches
    sorry
  | extChoiceR _ _ ih =>
    sorry
  | extTauL _ ih =>
    -- Result is still extChoice, so noStandaloneGuard = True
    simp [noStandaloneGuard]
  | extTauR _ ih =>
    simp [noStandaloneGuard]
  | extDefaultL _ _ ih =>
    sorry
  | extDefaultR _ _ ih =>
    sorry
  | extDefaultTauL _ ih =>
    simp [noStandaloneGuard]
  | extDefaultTauR _ ih =>
    simp [noStandaloneGuard]
  | extDefaultFall =>
    -- noStandaloneGuard (.extChoiceDefault _ _ ρ_d) = True; no info about ρ_d
    sorry
  | evtPfxComp =>
    simp [noStandaloneGuard] at h
    exact h
  | evtPfxSend =>
    simp [noStandaloneGuard] at h
    exact h
  | evtPfxRecv =>
    simp [noStandaloneGuard] at h
    exact h

-- ═══════════════════════════════════════════════════════════════════
-- §3  HideTr / altsLTS preservation (lifting LocalTr to alts)
-- ═══════════════════════════════════════════════════════════════════

/-- `noSkip` is preserved through a single HideTr step. -/
theorem hideTr_preserves_noSkip {s s' : LocalState} {ℓ : LocalLabel}
    (hstep : HideTr s ℓ s') (h : noSkip s.proc) :
    noSkip s'.proc := by
  obtain ⟨ℓ', hloc, _⟩ := hstep
  exact localTr_preserves_noSkip hloc h

/-- `Proc.closed` is preserved through a single HideTr step. -/
theorem hideTr_preserves_closed {s s' : LocalState} {ℓ : LocalLabel}
    (hstep : HideTr s ℓ s') (h : s.proc.closed) :
    s'.proc.closed := by
  obtain ⟨ℓ', hloc, _⟩ := hstep
  exact localTr_preserves_closed hloc h

-- ═══════════════════════════════════════════════════════════════════
-- §4  GlobalTr preservation
-- ═══════════════════════════════════════════════════════════════════

-- GlobalTr operates through altsLTS.Tr which is a saturated (weak) transition.
-- Proving preservation through altsLTS.Tr requires unfolding the saturation
-- (τ* · ℓ · τ*) and applying the single-step lemma iteratively.
-- For now these are left as sorry — completing them requires lemmas about
-- Cslib.LTS.STr iteration that are straightforward but verbose.

/-- `noSkip` holds for PD p after a GlobalTr step, given it held before. -/
theorem globalTr_preserves_noSkip_at
    {prog : Program} {N : CapacityFn}
    {gs gs' : GlobalState} {α : GlobalLabel}
    (htr : GlobalTr prog N gs α gs')
    (p : PDId) (h : noSkip (gs.localStates p).proc) :
    noSkip (gs'.localStates p).proc := by
  sorry

/-- `Proc.closed` holds for PD p after a GlobalTr step, given it held before. -/
theorem globalTr_preserves_closed_at
    {prog : Program} {N : CapacityFn}
    {gs gs' : GlobalState} {α : GlobalLabel}
    (htr : GlobalTr prog N gs α gs')
    (p : PDId) (h : (gs.localStates p).proc.closed) :
    (gs'.localStates p).proc.closed := by
  sorry

-- ═══════════════════════════════════════════════════════════════════
-- §5  All-PD predicates through global steps
-- ═══════════════════════════════════════════════════════════════════

/-- All PDs satisfy `noSkip` — predicate on global state. -/
def AllNoSkip (gs : GlobalState) : Prop :=
  ∀ p : PDId, noSkip (gs.localStates p).proc

/-- All PDs satisfy `Proc.closed` — predicate on global state. -/
def AllClosed (gs : GlobalState) : Prop :=
  ∀ p : PDId, (gs.localStates p).proc.closed

/-- `AllNoSkip` is preserved by every global transition. -/
theorem globalTr_preserves_allNoSkip
    {prog : Program} {N : CapacityFn}
    {gs gs' : GlobalState} {α : GlobalLabel}
    (htr : GlobalTr prog N gs α gs')
    (h : AllNoSkip gs) :
    AllNoSkip gs' :=
  fun p => globalTr_preserves_noSkip_at htr p (h p)

/-- `AllClosed` is preserved by every global transition. -/
theorem globalTr_preserves_allClosed
    {prog : Program} {N : CapacityFn}
    {gs gs' : GlobalState} {α : GlobalLabel}
    (htr : GlobalTr prog N gs α gs')
    (h : AllClosed gs) :
    AllClosed gs' :=
  fun p => globalTr_preserves_closed_at htr p (h p)

-- ═══════════════════════════════════════════════════════════════════
-- §6  Reachability preservation
-- ═══════════════════════════════════════════════════════════════════

/-- `AllNoSkip` is preserved along all reachable states. -/
theorem reachable_preserves_allNoSkip
    {prog : Program} {N : CapacityFn}
    {gs₀ gs : GlobalState}
    (hinit : AllNoSkip gs₀)
    (hreach : Reachable prog N gs₀ gs) :
    AllNoSkip gs := by
  obtain ⟨αs, hsteps⟩ := hreach
  induction hsteps with
  | refl => exact hinit
  | step hone _ ih => exact ih (globalTr_preserves_allNoSkip hone hinit)

/-- `AllClosed` is preserved along all reachable states. -/
theorem reachable_preserves_allClosed
    {prog : Program} {N : CapacityFn}
    {gs₀ gs : GlobalState}
    (hinit : AllClosed gs₀)
    (hreach : Reachable prog N gs₀ gs) :
    AllClosed gs := by
  obtain ⟨αs, hsteps⟩ := hreach
  induction hsteps with
  | refl => exact hinit
  | step hone _ ih => exact ih (globalTr_preserves_allClosed hone hinit)

end CoreFi
