import CoreFi.Llts
import Mathlib.Logic.Relation

/-!
# The abstracted local LTS (alts)

The *abstracted local LTS* of a protection domain hides its computation
events and collapses the silent chains that result, keeping only channel
events and the guards that resolve external choices. It is a refinement of
the llts (`Refinement.lean`), and the composition of the alts of all domains
is a refinement of the glts (`CompositionRefinement.lean`); the glts itself
composes the llts directly (`Glts.lean`).

## Labels

```
λ̂ ::= τ | [b]τ | ℓ | [b]ℓ        ℓ ∈ Σ_c
```

`hideLabel` is the total label translation of Hide and Hide-G: a
computation event becomes τ, its guard preserved; a channel event passes
through. The hidden llts, every llts step with its label translated, is
`HideTr`.

## Big-step relation

`AltsTr` gives the big-step rules over `HideTr`. Absorption is leading only:
a trailing silent chain is absorbed as the leading chain of the next event's
big-step, so the packaging of silent progress with an event is canonical,
which per-label determinism of a composition needs.

| Rule       | Shape                          | Conclusion |
|------------|--------------------------------|------------|
| Collapse   | τ⁺                             | ⇒ τ        |
| Collapse-G | [b]τ · τ*                      | ⇒ [b]τ     |
| Seq-Pre    | committed-τ* · λ  (λ channel)  | ⇒ λ        |
| Seq-G      | committed-[b]τ · λ (λ channel) | ⇒ [b]·λ    |

An absorbed hidden step must be **committed** (`CommittedTau`): it is its
state's only enabled move, so absorbing it never resolves a choice; a
choice-resolving hidden step stays an explicit Collapse or Collapse-G
big-step. When the guards of every choice partition the state space, as
(Wf2) makes them, every hidden step is committed.

The channel label λ of the Seq rules may itself be guarded
(`AltsLabel.isChan`), so a guarded channel event emitted by Guard-T is a
first-class alts transition and Seq-G merges guards with `agmerge`;
Collapse-G takes τ* after its head, so a bare guarded hidden step has a
big-step form.
-/

namespace CoreFi

open Cslib

-- ───────────────────────────────────────────────────────────────────
-- Alts labels
-- ───────────────────────────────────────────────────────────────────

/-- Alts label set: `τ | [b]τ | ℓ | [b]ℓ`. The `evt`/`gevt` constructors carry
    channel events only in derivable transitions (Hide removes computation
    events); `isChan` states it. -/
inductive AltsLabel : Type where
  | tau                              : AltsLabel
  | gtau (b : BExpr)                 : AltsLabel
  | evt   (ℓ : PrimEvent)             : AltsLabel
  | gevt  (b : BExpr) (ℓ : PrimEvent) : AltsLabel
  deriving DecidableEq, Repr

/-- λ is a (possibly guarded) channel event — the `Λ_c` side-condition of the
    Seq rules, guarded channel labels included. -/
def AltsLabel.isChan : AltsLabel → Prop
  | .evt  (.send _ _) | .evt  (.recv _ _) => True
  | .gevt _ (.send _ _) | .gevt _ (.recv _ _) => True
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
  | .evt    (.comp _) => .tau
  | .gevt b (.comp _) => .gtau b
  | .evt  ℓ           => .evt ℓ
  | .gevt b ℓ         => .gevt b ℓ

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
  | .evt ℓ     => .gevt b ℓ
  | .gevt b' ℓ => .gevt (.and b b') ℓ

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
    resolves at the alts level. In well-typed programs whose choice guards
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
    the guarded shapes). -/
inductive AltsTr (env : FnEnv) (N : ChanId → ℕ) :
    LocalState → AltsLabel → LocalState → Prop where

  /-- Collapse: a non-empty τ-chain contracts to one big-step τ̂. -/
  | collapse {s s'}
      (chain : Relation.TransGen (TauStep env N) s s') :
      AltsTr env N s .tau s'

  /-- Collapse-G: a guarded τ-step followed by a (possibly empty) τ-chain
      contracts to one big-step `[b]τ̂`. -/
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
      move (true whenever the choice's guards partition, e.g. Wf2-style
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
  | .evt ℓ    => some ℓ
  | .gevt _ ℓ => some ℓ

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
    zero-step case, guarded shapes included). -/
theorem localTr_chan_to_alts {l}
    (h : LocalTr env N s l s') (hchan : (hideLabel l).isChan) :
    AltsTr env N s (hideLabel l) s' :=
  .seqPre .refl ⟨_, h, rfl⟩ hchan

/-- A computation event becomes a big-step τ̂ (Hide then Collapse). -/
theorem localTr_comp_to_alts {a}
    (h : LocalTr env N s (.evt (.comp a)) s') :
    AltsTr env N s .tau s' :=
  .collapse (.single ⟨_, h, rfl⟩)

/-- A guarded computation event becomes a big-step `[b]τ̂`
    (Hide-G then Collapse-G, zero-step body). -/
theorem localTr_gcomp_to_alts {b a}
    (h : LocalTr env N s (.gevt b (.comp a)) s') :
    AltsTr env N s (.gtau b) s' :=
  .collapseG ⟨_, h, rfl⟩ .refl

/-- A single llts step is an alts big-step at exactly `hideLabel l`. -/
theorem altsTr_of_localTr {l}
    (h : LocalTr env N s l s') :
    AltsTr env N s (hideLabel l) s' := by
  match l with
  | .evt (.comp a)      => exact localTr_comp_to_alts h
  | .gevt b (.comp a)   => exact localTr_gcomp_to_alts h
  | .evt (.send c v)    => exact localTr_chan_to_alts h trivial
  | .evt (.recv c v)    => exact localTr_chan_to_alts h trivial
  | .gevt b (.send c v) => exact localTr_chan_to_alts h trivial
  | .gevt b (.recv c v) => exact localTr_chan_to_alts h trivial

/-- Every llts step has an alts counterpart with the same Σ_c-projection:
    the alts loses no observable behaviour rule-by-rule. -/
theorem localTr_to_alts {l}
    (h : LocalTr env N s l s') :
    ∃ lab, AltsTr env N s lab s' ∧ lab.obsC = l.obsC :=
  ⟨hideLabel l, altsTr_of_localTr h, hideLabel_obsC l⟩

end Lifting

end CoreFi
