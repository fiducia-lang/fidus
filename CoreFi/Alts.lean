import CoreFi.Llts
import Mathlib.Logic.Relation

/-!
# §5.4.2 Abstracted Local LTS (alts)

The *abstracted local LTS* (alts) of a protection domain is obtained from its
llts by the Hide/Collapse/Seq abstraction pipeline (paper Table
`tab:hide-collapse`), rebuilt here on the reconstructed local layer
(✓-free, guarded labels — re-alignment PR #9).

## Labels

The alts label set is the paper's `{τ, [b]τ} ∪ {ℓ, [b]ℓ | ℓ ∈ Σ_c}`:

```
λ̂ ::= τ | [b]τ | ℓ | [b]ℓ
```

`Hide`/`Hide-G` become the *total label translation* `hideLabel`: computation
events re-label as τ with their guard preserved; channel events pass through.
The intermediate "hidden llts" `p^τ` of lem:hide-refinement is `HideTr`.

## Big-step relation

`AltsTr` implements the big-step rules over `HideTr`. **Absorption is
leading-only** (Seq-Post removed, 2026-07-08): a trailing τ-chain is instead
absorbed as the *leading* chain of the next event's big-step, so the
packaging of silent progress with an event is canonical. With bidirectional
absorption, one channel event admits several big-steps differing only in
bundled trailing silent progress, which falsifies per-label determinism of
the composed glts (`DeterminismGlobal.lean`).

| Rule       | Shape                          | Conclusion |
|------------|--------------------------------|------------|
| Collapse   | τ⁺                             | ⇒ τ        |
| Collapse-G | [b]τ · τ*                      | ⇒ [b]τ     |
| Seq-Pre    | committed-τ* · λ  (λ channel)  | ⇒ λ        |
| Seq-G      | committed-[b]τ · λ (λ channel) | ⇒ [b]·λ    |

Absorbed hidden steps must moreover be **committed** (`CommittedTau`): the
step is its state's only enabled move, so absorption never resolves a
choice — choice-resolving hidden steps remain explicit Collapse/Collapse-G
big-steps. Committedness is semantic; when choice guards partition (every
paper example), all hidden steps are committed and nothing is lost.

Two generalisations relative to the paper's table, closing audit findings
A1/A2 (proposed paper-side in the corresponding manuscripts issue):

* **A1**: the channel label λ in the Seq rules is *possibly guarded*
  (`AltsLabel.isChan`), so a guarded channel event `[b]ℓ` emitted directly by
  Guard-T is a first-class alts transition; Seq-G merges guards with the
  guard merge (`agmerge`).
* **A2**: Collapse-G takes τ\* (zero-or-more) after the `[b]τ` head, so a bare
  guarded τ-step has a big-step form.

Finding A3 (leading+trailing absorption is two transitions, not one) is
superseded by the Seq-Post removal: only leading absorption exists.

The γ→Γ replacement in the paper's conclusions is presentation via (G-Coh):
the mechanised alts keeps `LocalState`; the glts equates `γ_p = Γ|_{C_p}` at
composition.
-/

namespace CoreFi

open Cslib

-- ───────────────────────────────────────────────────────────────────
-- Alts labels
-- ───────────────────────────────────────────────────────────────────

/-- Alts label set: `τ | [b]τ | ℓ | [b]ℓ`. The `ev`/`gev` constructors carry
    channel events only in derivable transitions (Hide removes computation
    events); `isChan` states it. -/
inductive AltsLabel : Type where
  | tau                              : AltsLabel
  | gtau (b : BExpr)                 : AltsLabel
  | ev   (ℓ : PrimEvent)             : AltsLabel
  | gev  (b : BExpr) (ℓ : PrimEvent) : AltsLabel
  deriving DecidableEq, Repr

/-- λ is a (possibly guarded) channel event — the `Λ_c` side-condition of the
    Seq rules (audit A1: guarded channel labels included). -/
def AltsLabel.isChan : AltsLabel → Prop
  | .ev  (.send _ _) | .ev  (.recv _ _) => True
  | .gev _ (.send _ _) | .gev _ (.recv _ _) => True
  | _ => False

/-- λ̂ is *silent* (`τ̂` / `[b]τ̂`): it carries no observable event. Silent
    labels lift to a global `τ` via `G-Tau` (`Glts.lean`). -/
def AltsLabel.silent : AltsLabel → Prop
  | .tau    => True
  | .gtau _ => True
  | _       => False

/-- Hide / Hide-G as a total label translation: computation events become τ
    (guard preserved); channel events pass through unchanged. -/
def hideLabel : LocalLabel → AltsLabel
  | .ev    (.comp _) => .tau
  | .gev b (.comp _) => .gtau b
  | .ev  ℓ           => .ev ℓ
  | .gev b ℓ         => .gev b ℓ

/-- Every hidden label is silent or a channel event. -/
theorem hideLabel_silent_or_chan (l : LocalLabel) :
    (hideLabel l).silent ∨ (hideLabel l).isChan := by
  rcases l with ℓ | ⟨b, ℓ⟩ <;> rcases ℓ with a | ⟨c, v⟩ | ⟨c, v⟩ <;>
    simp [hideLabel, AltsLabel.silent, AltsLabel.isChan]

/-- Guard merge on alts labels (Seq-G conclusion `[b]·λ`), flattening nested
    guards by conjunction — the `gmerge` of §5.3 extended to big-step labels. -/
def agmerge (b : BExpr) : AltsLabel → AltsLabel
  | .tau      => .gtau b
  | .gtau b'  => .gtau (.and b b')
  | .ev ℓ     => .gev b ℓ
  | .gev b' ℓ => .gev (.and b b') ℓ

-- ───────────────────────────────────────────────────────────────────
-- The hidden llts p^τ (lem:hide-refinement)
-- ───────────────────────────────────────────────────────────────────

/-- The hidden llts `p^τ`: every llts step, with its label pushed through
    `hideLabel`. Channel-event steps are untouched; computation events appear
    as (guarded) τ-steps. -/
def HideTr (env : FnEnv) (N : ChanId → ℕ)
    (s : LocalState) (lab : AltsLabel) (s' : LocalState) : Prop :=
  ∃ l, LocalTr env N s l s' ∧ lab = hideLabel l

/-- A single τ-step of the hidden llts. -/
def TauStep (env : FnEnv) (N : ChanId → ℕ) (s s' : LocalState) : Prop :=
  HideTr env N s .tau s'

/-- A *committed* hidden step: a τ-step from a state whose every enabled
    move is silent with the same target — taking it decides nothing.
    Absorption is restricted to committed steps, so **absorbing a hidden
    step never resolves a choice**: a choice-resolving τ must be taken as
    an explicit big-step τ̂ (Collapse), which is where the choice visibly
    resolves at the alts level. In well-formed programs whose choice guards
    partition the state space (at most one branch enabled per state — all
    paper examples), every hidden step is committed and absorption is as
    aggressive as the unrestricted rules. -/
def CommittedTau (env : FnEnv) (N : ChanId → ℕ) (s s' : LocalState) : Prop :=
  TauStep env N s s' ∧
  ∀ l t, LocalTr env N s l t → (hideLabel l).silent ∧ t = s'

-- ───────────────────────────────────────────────────────────────────
-- Big-step abstraction rules (Collapse / Collapse-G / Seq-Pre / Seq-G)
-- ───────────────────────────────────────────────────────────────────

/-- The alts transition relation: big-step transitions of paper Table
    `tab:hide-collapse` over the hidden llts (see module header for the
    A1/A2 generalisations). -/
inductive AltsTr (env : FnEnv) (N : ChanId → ℕ) :
    LocalState → AltsLabel → LocalState → Prop where

  /-- Collapse: a non-empty τ-chain contracts to one big-step τ̂. -/
  | collapse {s s'}
      (chain : Relation.TransGen (TauStep env N) s s') :
      AltsTr env N s .tau s'

  /-- Collapse-G: a guarded τ-step followed by a (possibly empty) τ-chain
      contracts to one big-step `[b]τ̂` (audit A2: τ*, not τ⁺). -/
  | collapseG {s s₁ s' b}
      (head  : HideTr env N s (.gtau b) s₁)
      (chain : Relation.ReflTransGen (TauStep env N) s₁ s') :
      AltsTr env N s (.gtau b) s'

  /-- Seq-Pre: absorb a leading chain of *committed* hidden steps into a
      channel event (zero-step case covers a bare channel event).
      Committedness makes the absorbed chain canonical: it deterministically
      extends to the first state offering an alternative. -/
  | seqPre {s s₁ s' lab}
      (chain : Relation.ReflTransGen (CommittedTau env N) s s₁)
      (step  : HideTr env N s₁ lab s')
      (hchan : lab.isChan) :
      AltsTr env N s lab s'

  /-- Seq-G: merge a *committed* guarded τ-step into the immediately
      following channel event, producing `[b]·λ` (guard merge). The
      committedness premise plays the same role as in Seq-Pre: a guarded
      hidden step may be merged only when it is its state's sole enabled
      move (true whenever the choice's guards partition, e.g. Wf3-style
      exclusive branches); otherwise it stays an explicit `[b]τ̂`
      (Collapse-G). -/
  | seqG {s s₁ s' b lab}
      (head  : HideTr env N s (.gtau b) s₁)
      (hcom  : ∀ l t, LocalTr env N s l t → (hideLabel l).silent ∧ t = s₁)
      (step  : HideTr env N s₁ lab s')
      (hchan : lab.isChan) :
      AltsTr env N s (agmerge b lab) s'

open Cslib in
/-- The alts as a CSLib `LTS`. -/
def altsLTS (env : FnEnv) (N : ChanId → ℕ) : LTS LocalState AltsLabel :=
  ⟨AltsTr env N⟩

open Cslib in
/-- τ̂ is the silent label of the alts (weak machinery enters here, not at
    the llts — the llts has no unobservable events at all). -/
instance : HasTau AltsLabel := ⟨.tau⟩

-- ───────────────────────────────────────────────────────────────────
-- Observable (Σ_c) projection — feeds thm:refinement / cor:composition
-- ───────────────────────────────────────────────────────────────────

/-- Σ_c-projection of an llts label: the underlying channel event, with the
    guard erased (paper §5.4.2 remark: `[b]ℓ` and `ℓ` are indistinguishable
    in traces); `none` for computation events. -/
def LocalLabel.obsC (l : LocalLabel) : Option PrimEvent :=
  match l.base with
  | .comp _ => none
  | ℓ       => some ℓ

/-- Σ_c-projection of an alts label: `none` for τ̂/[b]τ̂, the guard-erased
    channel event otherwise. -/
def AltsLabel.obsC : AltsLabel → Option PrimEvent
  | .tau     => none
  | .gtau _  => none
  | .ev ℓ    => some ℓ
  | .gev _ ℓ => some ℓ

/-- Σ_c-trace of a label sequence (drops silent/computation labels, erases
    guards). -/
def obsTraceL (ls : List LocalLabel) : List PrimEvent := ls.filterMap LocalLabel.obsC
def obsTraceA (ls : List AltsLabel)  : List PrimEvent := ls.filterMap AltsLabel.obsC

/-- Hiding does not change a label's Σ_c-projection: computation events project
    to `none` whether hidden or not, and channel events pass through. -/
@[simp] theorem hideLabel_obsC (l : LocalLabel) :
    (hideLabel l).obsC = l.obsC := by
  rcases l with ℓ | ⟨b, ℓ⟩ <;> rcases ℓ with a | c | c <;>
    simp [hideLabel, AltsLabel.obsC, LocalLabel.obsC, LocalLabel.base]

-- ───────────────────────────────────────────────────────────────────
-- Lifting lemmas: llts steps → alts big-steps
-- ───────────────────────────────────────────────────────────────────

section Lifting
variable {env : FnEnv} {N : ChanId → ℕ} {s s' : LocalState}

/-- A channel-labelled llts step lifts directly, guard and all (Seq-Pre,
    zero-step case; audit A1: covers the guarded shapes too). -/
theorem localTr_chan_to_alts {l}
    (h : LocalTr env N s l s') (hchan : (hideLabel l).isChan) :
    AltsTr env N s (hideLabel l) s' :=
  .seqPre .refl ⟨_, h, rfl⟩ hchan

/-- A computation event becomes a big-step τ̂ (Hide then Collapse). -/
theorem localTr_comp_to_alts {a}
    (h : LocalTr env N s (.ev (.comp a)) s') :
    AltsTr env N s .tau s' :=
  .collapse (.single ⟨_, h, rfl⟩)

/-- A guarded computation event becomes a big-step `[b]τ̂`
    (Hide-G then Collapse-G, zero-step body — audit A2). -/
theorem localTr_gcomp_to_alts {b a}
    (h : LocalTr env N s (.gev b (.comp a)) s') :
    AltsTr env N s (.gtau b) s' :=
  .collapseG ⟨_, h, rfl⟩ .refl

/-- A single llts step is an alts big-step at exactly `hideLabel l`. -/
theorem altsTr_of_localTr {l}
    (h : LocalTr env N s l s') :
    AltsTr env N s (hideLabel l) s' := by
  match l with
  | .ev (.comp a)      => exact localTr_comp_to_alts h
  | .gev b (.comp a)   => exact localTr_gcomp_to_alts h
  | .ev (.send c v)    => exact localTr_chan_to_alts h trivial
  | .ev (.recv c v)    => exact localTr_chan_to_alts h trivial
  | .gev b (.send c v) => exact localTr_chan_to_alts h trivial
  | .gev b (.recv c v) => exact localTr_chan_to_alts h trivial

/-- Every llts step has an alts counterpart with the same Σ_c-projection:
    the alts loses no observable behaviour rule-by-rule. -/
theorem localTr_to_alts {l}
    (h : LocalTr env N s l s') :
    ∃ lab, AltsTr env N s lab s' ∧ lab.obsC = l.obsC :=
  ⟨hideLabel l, altsTr_of_localTr h, hideLabel_obsC l⟩

end Lifting

end CoreFi
