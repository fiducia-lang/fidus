import CoreFi.Llts
import Cslib.Foundations.Semantics.LTS.Basic

/-!
# §5.4.2 Abstracted Local LTS (alts)

The *abstracted local LTS* (alts) for a single protection domain is obtained
from the llts by the Hide / Collapse / Seq abstraction pipeline:

| Rule        | Effect                                                   |
|-------------|----------------------------------------------------------|
| Hide        | Re-label computation events (α ∈ Σ_α) as τ              |
| Hide-G      | Same, preserving a guard annotation [b]                  |
| Collapse    | Collapse one or more τ-steps into a big-step τ̂           |
| Collapse-G  | Same, for a guarded τ-chain (Guard-T + body τ⁺)         |
| Seq-Pre     | Absorb a leading τ-chain into a channel event ℓ ∈ Σ_c  |
| Seq-Post    | Absorb a trailing τ-chain into a channel event ℓ ∈ Σ_c |
| Seq-G       | Merge a guard annotation into a channel event [b]ℓ      |

The combined effect is τ-saturation: `altsLTS = localLTS.saturate`.
A weak transition `altsLTS.Tr s ℓ s'` ≡ `localLTS.STr s ℓ s'`
(zero-or-more τ-steps · one ℓ-step · zero-or-more τ-steps).

The alts is the per-PD component from which the glts is composed (§5.4.3).
-/

namespace CoreFi

open Cslib

-- ── Observable-label filtering ────────────────────────────────────────

/-- Remove silent labels (τ and computation events α ∈ Σ_α) from a label list;
    keep only observable channel events ℓ ∈ Σ_c (send and recv). -/
def filterObs : List LocalLabel → List LocalLabel
  | []              => []
  | .tau    :: rest => filterObs rest
  | .comp _  :: rest => filterObs rest
  | ℓ       :: rest => ℓ :: filterObs rest

@[simp] theorem filterObs_nil  : filterObs [] = [] := rfl
@[simp] theorem filterObs_tau  {rest} : filterObs (.tau :: rest) = filterObs rest := rfl
@[simp] theorem filterObs_comp {α rest} : filterObs (.comp α :: rest) = filterObs rest := rfl
@[simp] theorem filterObs_send {c v rest} :
    filterObs (.send c v :: rest) = .send c v :: filterObs rest := rfl
@[simp] theorem filterObs_recv {c v rest} :
    filterObs (.recv c v :: rest) = .recv c v :: filterObs rest := rfl

-- ── Hide LTS ──────────────────────────────────────────────────────────

/-- The Hide rule: re-label computation events (α ∈ Σ_α) as τ, pass everything else through.
    `HideTr s ℓ s'` iff there exists a local step `LocalTr s ℓ' s'` where either
    `ℓ = ℓ'` (non-comp step preserved) or `ℓ' = .comp α` and `ℓ = .tau` (comp hidden). -/
def HideTr (s : LocalState) (ℓ : LocalLabel) (s' : LocalState) : Prop :=
  ∃ ℓ', LocalTr s ℓ' s' ∧ (ℓ = ℓ' ∨ (ℓ = .tau ∧ ∃ α, ℓ' = .comp α))

/-- The hidden llts: llts with Σ_α re-labelled as τ (the Hide rule). -/
def hideLTS : LTS LocalState LocalLabel := ⟨HideTr⟩

-- ── Alts LTS ──────────────────────────────────────────────────────────

/-- The abstracted local LTS (alts): τ-saturation of the hidden llts.

    Pipeline: llts --[Hide]--> hideLTS --[Collapse+Seq]--> altsLTS
    - Hide: re-labels α ∈ Σ_α as τ
    - Saturation: collapses τ-chains around channel events ℓ ∈ Σ_c -/
def altsLTS : LTS LocalState LocalLabel := hideLTS.saturate

@[simp] theorem filterObs_append (xs ys : List LocalLabel) :
    filterObs (xs ++ ys) = filterObs xs ++ filterObs ys := by
  induction xs with
  | nil => simp
  | cons h t ih => cases h <;> simp [filterObs, ih]

-- ── Lifting lemmas: llts steps → alts steps ──────────────────────────

/-- A channel send in the llts lifts directly to the alts (label preserved). -/
lemma localTr_send_to_alts {s s' : LocalState} {c : ChanId} {v : Val}
    (h : LocalTr s (.send c v) s') : altsLTS.Tr s (.send c v) s' :=
  Cslib.LTS.STr.tr Cslib.LTS.STr.refl ⟨.send c v, h, Or.inl rfl⟩ Cslib.LTS.STr.refl

/-- A channel recv in the llts lifts directly to the alts (label preserved). -/
lemma localTr_recv_to_alts {s s' : LocalState} {c : ChanId} {v : Val}
    (h : LocalTr s (.recv c v) s') : altsLTS.Tr s (.recv c v) s' :=
  Cslib.LTS.STr.tr Cslib.LTS.STr.refl ⟨.recv c v, h, Or.inl rfl⟩ Cslib.LTS.STr.refl

/-- A τ-step in the llts lifts to a τ-step in the alts. -/
lemma localTr_tau_to_alts {s s' : LocalState}
    (h : LocalTr s .tau s') : altsLTS.Tr s .tau s' :=
  Cslib.LTS.STr.tr Cslib.LTS.STr.refl ⟨.tau, h, Or.inl rfl⟩ Cslib.LTS.STr.refl

/-- A computation-event step in the llts lifts to a τ-step in the alts (Hide rule). -/
lemma localTr_comp_to_alts {s s' : LocalState} {α : Var}
    (h : LocalTr s (.comp α) s') : altsLTS.Tr s .tau s' :=
  Cslib.LTS.STr.tr Cslib.LTS.STr.refl ⟨.comp α, h, Or.inr ⟨rfl, α, rfl⟩⟩ Cslib.LTS.STr.refl

-- ── Observable trace sets ─────────────────────────────────────────────

/-- Observable traces of `s` under the llts: τ-filtered label sequences reachable from `s`. -/
def localObsTraces (s : LocalState) : Set (List LocalLabel) :=
  { μs | ∃ αs s', localLTS.MTr s αs s' ∧ filterObs αs = μs }

/-- Observable traces of `s` under the alts: τ-filtered label sequences reachable from `s`. -/
def altsObsTraces (s : LocalState) : Set (List LocalLabel) :=
  { μs | ∃ αs s', altsLTS.MTr s αs s' ∧ filterObs αs = μs }

end CoreFi
