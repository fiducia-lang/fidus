import CoreFi.LocalSem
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
The alts is modelled as `localLTS.saturate` (CSLib's `LTS.saturate`):
  `altsLTS.Tr s ℓ s'  ≡  localLTS.STr s ℓ s'`
  (weak / saturated transition: τ-chain · ℓ-step · τ-chain)
This captures the effect of the Hide + Collapse + Seq rules:
any llts step `localLTS.Tr s ℓ s'` embeds into a saturated step
via `STr.tr STr.refl h STr.refl`, so every llts path lifts to an alts path
with the same observable labels.

## Proof structure
1. **`tr_to_str`**: every single llts step lifts to a saturated (alts) step.
2. **`local_mtr_to_alts_mtr`**: by induction on MTr, the full llts path lifts
   to an alts path with the same label list.
3. **`llts_refines_alts`**: the observable-trace inclusion follows directly.
-/

namespace CoreFi

open Cslib

-- ── Observable-label filtering ────────────────────────────────────────

/-- Remove τ from a label list; keep send and recv (observable channel events). -/
def filterObs : List LocalLabel → List LocalLabel
  | []             => []
  | .tau   :: rest => filterObs rest
  | ℓ      :: rest => ℓ :: filterObs rest

@[simp] theorem filterObs_nil  : filterObs [] = [] := rfl
@[simp] theorem filterObs_tau  {rest} : filterObs (.tau :: rest) = filterObs rest := rfl
@[simp] theorem filterObs_send {c v rest} :
    filterObs (.send c v :: rest) = .send c v :: filterObs rest := rfl
@[simp] theorem filterObs_recv {c v rest} :
    filterObs (.recv c v :: rest) = .recv c v :: filterObs rest := rfl

@[simp] theorem filterObs_append (xs ys : List LocalLabel) :
    filterObs (xs ++ ys) = filterObs xs ++ filterObs ys := by
  induction xs with
  | nil => simp
  | cons h t ih => cases h <;> simp [filterObs, ih]

-- ── Alts LTS = τ-saturated llts ───────────────────────────────────────

/-- The alts LTS: τ-saturation of the llts.
    `altsLTS.Tr s ℓ s'`  ≡  `localLTS.STr s ℓ s'`
    i.e. a weak transition: (zero or more τ-steps) · ℓ-step · (zero or more τ-steps). -/
def altsLTS : LTS LocalState LocalLabel := localLTS.saturate

-- ── Observable trace sets ─────────────────────────────────────────────

/-- Observable traces of `s` under the llts: τ-filtered label sequences reachable from `s`. -/
def localObsTraces (s : LocalState) : Set (List LocalLabel) :=
  { μs | ∃ αs s', localLTS.MTr s αs s' ∧ filterObs αs = μs }

/-- Observable traces of `s` under the alts: τ-filtered label sequences reachable from `s`. -/
def altsObsTraces (s : LocalState) : Set (List LocalLabel) :=
  { μs | ∃ αs s', altsLTS.MTr s αs s' ∧ filterObs αs = μs }

-- ── Key lifting lemma: every llts step becomes a saturated step ────────

/-- **tr_to_str**: every single llts step embeds into a saturated (alts) step.

    `localLTS.Tr s ℓ s'`
      ↓  `STr.tr STr.refl h STr.refl`
    `localLTS.STr s ℓ s'`  =  `altsLTS.Tr s ℓ s'`

    The two `STr.refl` provide the empty τ-chains before and after the step. -/
private lemma tr_to_str {s s' : LocalState} {ℓ : LocalLabel}
    (h : localLTS.Tr s ℓ s') : altsLTS.Tr s ℓ s' :=
  LTS.STr.tr LTS.STr.refl h LTS.STr.refl

-- ── Lifting llts multi-step paths to alts ─────────────────────────────

/-- **local_mtr_to_alts_mtr**: every llts multi-step path can be lifted to an alts
    multi-step path with the *same* label list (and same terminal state).

    Proof by induction on `MTr`:
    - `MTr.refl`: the empty path is trivially an alts path.
    - `MTr.stepL hfirst hrest`: lift the first step via `tr_to_str`, IH for the rest. -/
lemma local_mtr_to_alts_mtr {s s' : LocalState} {αs : List LocalLabel}
    (h : localLTS.MTr s αs s') :
    altsLTS.MTr s αs s' := by
  induction h with
  | refl      => exact LTS.MTr.refl
  | stepL hfirst _ ih => exact LTS.MTr.stepL (tr_to_str hfirst) ih

-- ── Main refinement theorem ───────────────────────────────────────────

/-- **thm:refinement** (§5.4): the llts trace-refines the alts.
      `localObsTraces s ⊆ altsObsTraces s`

    Every observable trace achievable in the llts is also achievable in the alts.
    Since the alts is an abstract specification (it hides internal computation steps
    and makes channel behaviour explicit), properties proved on the alts carry down
    to the llts: if a safety property holds for `altsObsTraces s`, it holds for
    `localObsTraces s` too. -/
theorem llts_refines_alts (s : LocalState) :
    localObsTraces s ⊆ altsObsTraces s := by
  intro μs ⟨αs, s', hmtr_local, hμs⟩
  exact ⟨αs, s', local_mtr_to_alts_mtr hmtr_local, hμs⟩

end CoreFi
