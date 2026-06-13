import CoreFi.Alts

/-!
# §5.4 Trace refinement: `p ⊑_T A_p` and completeness

The local LTS (`p`) and its abstracted local LTS (`A_p`) have the **same**
Σ_c-trace set. Two inclusions, matching the paper:

* **`thm:refinement`** — `p ⊑_T A_p`: every Σ_c-trace of `A_p` is a Σ_c-trace
  of `p` (the abstraction adds no observable behaviour). Here `altsObsTraces ⊆
  llObsTraces`.
* **`lem:alts-completeness`** (paper PR #21 / issue #19) — every Σ_c-trace of
  `p` is a Σ_c-trace of `A_p` (the abstraction loses none). Here `llObsTraces ⊆
  altsObsTraces`.

Together (`refinement_trace_eq`) the two Σ_c-trace sets coincide, so a safety
property verified on `A_p` transfers to `p` and vice versa.

The common ground between the two LTSs is the Σ_c-projection `obsC` (guards
erased, computation events dropped — §5.4.2 trace remark): the llts label set
`Λ^p` and the alts label set `AltsLabel` differ, but both project into
`Option PrimEvent`.

The completeness direction is the multi-step lift of `localTr_to_alts`
(Alts.lean). The refinement direction unfolds each `AltsTr` big-step back into
an llts run: τ̂-chains are `.comp` steps (projecting to nothing), and channel
labels are preserved by `hideLabel`.
-/

namespace CoreFi

open Cslib

-- ───────────────────────────────────────────────────────────────────
-- Label-projection algebra
-- ───────────────────────────────────────────────────────────────────

/-- Hiding does not change a label's Σ_c-projection: computation events project
    to `none` whether hidden or not, and channel events pass through. -/
@[simp] theorem hideLabel_obsC (l : LocalLabel) :
    (hideLabel l).obsC = l.obsC := by
  rcases l with ℓ | ⟨b, ℓ⟩ <;> rcases ℓ with a | c | c <;>
    simp [hideLabel, AltsLabel.obsC, LocalLabel.obsC, LocalLabel.base]

/-- The guard merge does not change an alts label's Σ_c-projection. -/
@[simp] theorem agmerge_obsC (b : BExpr) (lab : AltsLabel) :
    (agmerge b lab).obsC = lab.obsC := by
  rcases lab with _ | _ | ℓ | ⟨b', ℓ⟩ <;> simp [agmerge, AltsLabel.obsC]

@[simp] theorem obsTraceL_nil : obsTraceL [] = [] := rfl
@[simp] theorem obsTraceA_nil : obsTraceA [] = [] := rfl

@[simp] theorem obsTraceL_cons (l : LocalLabel) (ls : List LocalLabel) :
    obsTraceL (l :: ls) = (l.obsC).toList ++ obsTraceL ls := by
  simp [obsTraceL, List.filterMap_cons]; cases l.obsC <;> simp

@[simp] theorem obsTraceA_cons (lab : AltsLabel) (ls : List AltsLabel) :
    obsTraceA (lab :: ls) = (lab.obsC).toList ++ obsTraceA ls := by
  simp [obsTraceA, List.filterMap_cons]; cases lab.obsC <;> simp

@[simp] theorem obsTraceL_append (xs ys : List LocalLabel) :
    obsTraceL (xs ++ ys) = obsTraceL xs ++ obsTraceL ys := by
  simp [obsTraceL, List.filterMap_append]

-- ───────────────────────────────────────────────────────────────────
-- τ-chains unfold to llts runs that project to nothing
-- ───────────────────────────────────────────────────────────────────

section Unfold
variable {env : FnEnv} {N : ChanId → ℕ}

set_option linter.unnecessarySeqFocus false in
/-- A single hidden τ-step is backed by a computation-event llts step. -/
theorem tauStep_to_localTr {s s' : LocalState}
    (h : TauStep env N s s') :
    ∃ a, LocalTr env N s (.ev (.comp a)) s' := by
  obtain ⟨l, hl, heq⟩ := h
  rcases l with ℓ | ⟨b, ℓ⟩ <;> rcases ℓ with a | c | c <;>
    simp_all [hideLabel] <;> exact ⟨a, hl⟩

/-- A hidden step whose label projects out (an `hideLabel`-of-`gtau` head) has a
    backing llts step with empty Σ_c-projection. -/
theorem hideGtau_obsC_none {lh : LocalLabel} {b : BExpr}
    (heq : AltsLabel.gtau b = hideLabel lh) : lh.obsC = none := by
  rcases lh with ℓ | ⟨b', ℓ⟩ <;> rcases ℓ with a | c | c <;>
    simp_all [hideLabel, LocalLabel.obsC, LocalLabel.base]

/-- A (possibly empty) τ-chain unfolds to an llts run whose Σ_c-trace is empty. -/
theorem tauChain_to_localMTr {s s' : LocalState}
    (h : Relation.ReflTransGen (TauStep env N) s s') :
    ∃ μs, (localLTS env N).MTr s μs s' ∧ obsTraceL μs = [] := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], .refl, rfl⟩
  | head hstep _ ih =>
      obtain ⟨a, hloc⟩ := tauStep_to_localTr hstep
      obtain ⟨μs, hmtr, hobs⟩ := ih
      exact ⟨(.ev (.comp a)) :: μs, .stepL hloc hmtr,
        by simp [hobs, LocalLabel.obsC, LocalLabel.base]⟩

end Unfold

-- ───────────────────────────────────────────────────────────────────
-- Each AltsTr big-step unfolds to an llts run with matching projection
-- ───────────────────────────────────────────────────────────────────

section AltsToLocal
variable {env : FnEnv} {N : ChanId → ℕ}

/-- A hidden step backed by an llts step with the same Σ_c-projection. -/
theorem hideStep_to_localTr {s s' : LocalState} {lab : AltsLabel}
    (h : HideTr env N s lab s') :
    ∃ l, LocalTr env N s l s' ∧ l.obsC = lab.obsC := by
  obtain ⟨l, hl, heq⟩ := h
  exact ⟨l, hl, by rw [heq, hideLabel_obsC]⟩

/-- **Refinement kernel.** Every `AltsTr` big-step `s --lab--> s'` is realised by
    an llts run `s -->* s'` with the same Σ_c-projection. -/
theorem altsTr_to_localMTr {s s' : LocalState} {lab : AltsLabel}
    (h : AltsTr env N s lab s') :
    ∃ μs, (localLTS env N).MTr s μs s' ∧ obsTraceL μs = (lab.obsC).toList := by
  cases h with
  | collapse chain =>
      obtain ⟨μs, hmtr, hobs⟩ := tauChain_to_localMTr chain.to_reflTransGen
      exact ⟨μs, hmtr, by simp [hobs, AltsLabel.obsC]⟩
  | collapseG head chain =>
      obtain ⟨lh, hlh, heqh⟩ := head
      obtain ⟨μs, hmtr, hobs⟩ := tauChain_to_localMTr chain
      exact ⟨lh :: μs, .stepL hlh hmtr,
        by simp [hobs, hideGtau_obsC_none heqh, AltsLabel.obsC]⟩
  | seqPre chain step _ =>
      obtain ⟨μs, hmtr, hobs⟩ := tauChain_to_localMTr chain
      obtain ⟨l, hl, hlobs⟩ := hideStep_to_localTr step
      exact ⟨μs ++ [l], LTS.MTr.comp _ hmtr (.stepL hl .refl),
        by simp [hobs, hlobs]⟩
  | seqPost step _ chain =>
      obtain ⟨l, hl, hlobs⟩ := hideStep_to_localTr step
      obtain ⟨μs, hmtr, hobs⟩ := tauChain_to_localMTr chain
      exact ⟨l :: μs, .stepL hl hmtr, by simp [hobs, hlobs]⟩
  | seqG head step _ =>
      obtain ⟨lh, hlh, heqh⟩ := head
      obtain ⟨l, hl, hlobs⟩ := hideStep_to_localTr step
      exact ⟨lh :: [l], .stepL hlh (.stepL hl .refl),
        by simp [hideGtau_obsC_none heqh, hlobs, agmerge_obsC]⟩

end AltsToLocal

-- ───────────────────────────────────────────────────────────────────
-- Multi-step lifts (both directions)
-- ───────────────────────────────────────────────────────────────────

section MultiStep
variable {env : FnEnv} {N : ChanId → ℕ}

/-- Refinement, multi-step: every alts run is realised by an llts run with the
    same Σ_c-trace. -/
theorem altsMTr_to_localMTr {s s' : LocalState} {labs : List AltsLabel}
    (h : (altsLTS env N).MTr s labs s') :
    ∃ μs, (localLTS env N).MTr s μs s' ∧ obsTraceL μs = obsTraceA labs := by
  induction h with
  | refl => exact ⟨[], .refl, rfl⟩
  | stepL hstep _ ih =>
      obtain ⟨μs₁, hmtr₁, hobs₁⟩ := altsTr_to_localMTr hstep
      obtain ⟨μs₂, hmtr₂, hobs₂⟩ := ih
      exact ⟨μs₁ ++ μs₂, LTS.MTr.comp _ hmtr₁ hmtr₂, by simp [hobs₁, hobs₂]⟩

/-- Completeness, multi-step: every llts run is realised by an alts run with the
    same Σ_c-trace (the multi-step lift of `localTr_to_alts`). -/
theorem localMTr_to_altsMTr {s s' : LocalState} {μs : List LocalLabel}
    (h : (localLTS env N).MTr s μs s') :
    ∃ labs, (altsLTS env N).MTr s labs s' ∧ obsTraceA labs = obsTraceL μs := by
  induction h with
  | refl => exact ⟨[], .refl, rfl⟩
  | stepL hstep _ ih =>
      obtain ⟨lab, halts, hlabobs⟩ := localTr_to_alts hstep
      obtain ⟨labs, hmtr, hobs⟩ := ih
      exact ⟨lab :: labs, .stepL halts hmtr, by simp [hlabobs, hobs]⟩

end MultiStep

-- ───────────────────────────────────────────────────────────────────
-- Trace sets and the refinement theorems
-- ───────────────────────────────────────────────────────────────────

variable {env : FnEnv} {N : ChanId → ℕ}

/-- Σ_c-traces of the llts from state `s`. -/
def llObsTraces (env : FnEnv) (N : ChanId → ℕ) (s : LocalState) : Set (List PrimEvent) :=
  { t | ∃ μs s', (localLTS env N).MTr s μs s' ∧ obsTraceL μs = t }

/-- Σ_c-traces of the alts from state `s`. -/
def altsObsTraces (env : FnEnv) (N : ChanId → ℕ) (s : LocalState) : Set (List PrimEvent) :=
  { t | ∃ labs s', (altsLTS env N).MTr s labs s' ∧ obsTraceA labs = t }

/-- **thm:refinement** — `p ⊑_T A_p`: every Σ_c-trace of the alts is a Σ_c-trace
    of the llts (the abstraction adds no observable behaviour). -/
theorem refinement (s : LocalState) :
    altsObsTraces env N s ⊆ llObsTraces env N s := by
  rintro t ⟨labs, s', hmtr, rfl⟩
  obtain ⟨μs, hmtr', hobs⟩ := altsMTr_to_localMTr hmtr
  exact ⟨μs, s', hmtr', hobs⟩

/-- **lem:alts-completeness** — every Σ_c-trace of the llts is a Σ_c-trace of the
    alts (the abstraction loses no observable behaviour). -/
theorem alts_completeness (s : LocalState) :
    llObsTraces env N s ⊆ altsObsTraces env N s := by
  rintro t ⟨μs, s', hmtr, rfl⟩
  obtain ⟨labs, hmtr', hobs⟩ := localMTr_to_altsMTr hmtr
  exact ⟨labs, s', hmtr', hobs⟩

/-- The llts and its alts have the **same** Σ_c-trace set: refinement and
    completeness together. -/
theorem refinement_trace_eq (s : LocalState) :
    llObsTraces env N s = altsObsTraces env N s :=
  Set.Subset.antisymm (alts_completeness s) (refinement s)

end CoreFi
