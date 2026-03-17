import CoreFi.Alts
import Cslib.Foundations.Semantics.LTS.Basic

/-!
# §5.4 Trace Refinement: llts ⊑_T alts  (thm:refinement)

The local LTS (llts) *trace-refines* the abstracted local LTS (alts):
  `localObsTraces s ⊆ altsObsTraces s`

## Why this direction?
The alts is obtained from the llts by the Hide / Collapse / Seq abstraction rules,
which hide internal events (τ) and annotate choices with guards.  The alts therefore
serves as an **abstract specification**: it expresses only the observable (channel-event)
behaviour, suppressing internal computation steps.

When `llts ⊑_T alts` holds, any safety property proved on the alts automatically
transfers to the llts: if no bad observable trace appears in `altsObsTraces s`, then
none appears in `localObsTraces s` either (because `localObsTraces s ⊆ altsObsTraces s`).

## Formalisation
The alts is modelled as `hideLTS.saturate` (CSLib's `LTS.saturate` applied to the hidden llts):
  - **Hide**: `hideLTS` re-labels `.comp α` as `.tau`; all other steps pass through.
  - **Saturate**: `altsLTS = hideLTS.saturate` collapses τ-chains around channel events.

## Proof structure
1. **`local_tr_to_hide_tr`**: every llts step lifts to a hideLTS step (same label, or
   `.comp α` becomes `.tau`); observables (filterObs) are preserved.
2. **`hide_tr_to_alts_tr`**: every hideLTS step embeds into an altsLTS saturated step.
3. **`local_mtr_to_alts_obs`**: by induction, every llts multi-step path has a corresponding
   alts path with the same observable trace.
4. **`llts_refines_alts`**: the observable-trace inclusion follows.
-/

namespace CoreFi

open Cslib

-- ── Step 1: llts → hideLTS ────────────────────────────────────────────

/-- Every llts step lifts to a hideLTS step.
    `.comp α` steps are re-labelled to `.tau`; all other labels are preserved. -/
private lemma local_tr_to_hide_tr {s s' : LocalState} {ℓ : LocalLabel}
    (h : localLTS.Tr s ℓ s') :
    ∃ ℓ', hideLTS.Tr s ℓ' s' ∧ filterObs [ℓ'] = filterObs [ℓ] := by
  cases ℓ with
  | comp α => exact ⟨.tau, ⟨.comp α, h, Or.inr ⟨rfl, α, rfl⟩⟩, by simp [filterObs]⟩
  | _     => exact ⟨_, ⟨_, h, Or.inl rfl⟩, rfl⟩

-- ── Step 2: hideLTS → altsLTS ─────────────────────────────────────────

/-- Every hideLTS step embeds into an altsLTS saturated step. -/
private lemma hide_tr_to_alts_tr {s s' : LocalState} {ℓ : LocalLabel}
    (h : hideLTS.Tr s ℓ s') : altsLTS.Tr s ℓ s' :=
  LTS.STr.tr LTS.STr.refl h LTS.STr.refl

-- ── Step 3: lift llts multi-step to alts, preserving observable trace ─

/-- Every llts multi-step path has a corresponding alts multi-step path
    with the same observable trace. -/
lemma local_mtr_to_alts_obs {s s' : LocalState} {αs : List LocalLabel}
    (h : localLTS.MTr s αs s') :
    ∃ αs', altsLTS.MTr s αs' s' ∧ filterObs αs' = filterObs αs := by
  induction h with
  | refl => exact ⟨[], LTS.MTr.refl, rfl⟩
  | stepL hfirst _ ih =>
    obtain ⟨ℓ', hhide, hobs⟩ := local_tr_to_hide_tr hfirst
    obtain ⟨rest', hmtr, hrestobs⟩ := ih
    refine ⟨ℓ' :: rest', LTS.MTr.stepL (hide_tr_to_alts_tr hhide) hmtr, ?_⟩
    rw [show ℓ' :: rest' = [ℓ'] ++ rest' from rfl, filterObs_append,
        hobs, hrestobs, ← filterObs_append]
    rfl

-- ── Main refinement theorem ───────────────────────────────────────────

/-- **thm:refinement** (§5.4): the llts trace-refines the alts.
      `localObsTraces s ⊆ altsObsTraces s`

    Every observable trace achievable in the llts is also achievable in the alts.
    Properties proved on the alts carry down to the llts. -/
theorem llts_refines_alts (s : LocalState) :
    localObsTraces s ⊆ altsObsTraces s := by
  intro μs ⟨αs, s', hmtr_local, hμs⟩
  obtain ⟨αs', hmtr_alts, hobs⟩ := local_mtr_to_alts_obs hmtr_local
  exact ⟨αs', s', hmtr_alts, hobs ▸ hμs⟩

end CoreFi
