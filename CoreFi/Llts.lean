import CoreFi.Syntax
import Cslib.Foundations.Semantics.LTS.Basic

/-!
# §5.3 Local Labelled Transition System (llts)

Paper-faithful local LTS for a single protection domain (def:local-automaton,
def:local-store, Tables 1–2). Reconstruction per `llts-alignment-audit.md`.

## Local state (def:local-store)

`s_p = ⟨ρ, σ, γ⟩` — process term, local store, and channel-buffer view γ.
γ is *part of the local state*: Send/Loss/Recv are **local** rules over γ
(lifted to the global level by Ileave-L/R; G-Coh keeps γ_p = Γ|_{C_p}).

## Labels (Λ^p = Σ^p ∪ { [b]ℓ }) — τ ∉ Λ^p

```
ℓ  ::= α | c!v | c?v | ✓        (PrimEvent, the paper's Σ^p)
λ  ::= ℓ | [b]ℓ                  (LocalLabel, the paper's Λ^p)
```

There is **no τ constructor at all**: the paper's alphabet excludes τ by
definition (§5.3), and every structural reduction (Seq-Skip, Rec, Guard-T,
Ext-Default) folds into the first event of its continuation. τ first appears
at the alts level, where the Hide rule re-labels computation events — the alts
will use its own label type.

Guard-T produces the *guarded label* `[b]·ℓ`; nested guards flatten by
conjunction via the guard merge (`gmerge`): `[b]·([b']ℓ) = [b∧b']ℓ`.

## Rules (paper Table 2)

Skip (✓ → Stop), Div, Evt, Send, Loss, Recv, Guard-T,
ExtL, ExtR, ExtDefault-L, ExtDefault-R, Ext-Default,
Seq (ℓ ≠ ✓), Seq-Skip, Rec.

Sync channels have **no local rule** (paper: deferred to G-Sync, which matches
both endpoints' terms at the rendezvous). The local Send/Loss/Recv rules require
`c ∈ dom(γ)`, and γ ranges over async channels only, so sync events are locally
blocked by construction.

## Parameters

The transition relation is parameterised by:
* `env : FnEnv` — meaning of external functions (`⟦g⟧` in Evt-Call, opaque);
* `N : ChanId → ℕ` — buffer bounds N_c (single source of truth:
  `Program.capacity`).

## Negative premises (Ext-Default)

`Ext-Default` requires both branches stuck (`⟨ρᵢ⟩ -̸→`). A direct negative
occurrence of `LocalTr` in its own constructor is not a valid inductive, so —
exactly as the paper argues via Bol–Groote stratification — stuck-ness is
decided by structural descent: `canStep` computes enabledness by recursion on
the term (guardedness of recursion makes the `mu` case sound). The agreement
lemma `canStep ↔ ∃ λ s', LocalTr …` (under `recGuarded`/`userWritable`) is a
proof obligation for the metatheory PR.

## Paper questions surfaced by this reconstruction (to raise on the paper's repository)

* **Q1 (Seq-Skip shape)**: Seq-Skip handles a *syntactically* `Skip` left
  component only. A left component that merely *terminates* without being the
  literal `Skip` — e.g. the residual `(Skip; Skip); ρ`, or `[b] Skip; ρ` — emits
  ✓-shaped labels that Seq's `ℓ ≠ ✓` side-condition blocks, leaving a stuck
  state the paper presumably does not intend. Mirrored faithfully here;
  `canStep` follows the same reading.
* **Q2 (Seq side-condition vs guarded ✓)**: with guarded labels, `[b]✓` (from
  `[b] Skip`) is syntactically ≠ ✓ but semantically a termination signal. We
  read the side-condition as "the *base* of ℓ is not ✓" (`¬ℓ.isTick`); the
  paper should say so explicitly.
-/

namespace CoreFi

-- ───────────────────────────────────────────────────────────────────
-- §5.3.1  Local state  s_p = ⟨ρ_p, σ_p, γ_p⟩
-- ───────────────────────────────────────────────────────────────────

/-- Local state of PD p (paper def:local-store): process term, local store,
    and channel-buffer view γ over the PD's async channels. -/
structure LocalState where
  proc  : Proc       -- current process term ρ_p
  store : LocalStore -- local store σ_p
  view  : ChanView   -- channel-buffer view γ_p : C_p ⇀ Val*

/-- Initial local state s₀ = ⟨handler, σ₀, γ₀⟩ (def:local-automaton). -/
def LocalState.init (ρ₀ : Proc) (σ₀ : LocalStore) (γ₀ : ChanView) : LocalState :=
  ⟨ρ₀, σ₀, γ₀⟩

-- ───────────────────────────────────────────────────────────────────
-- §5.3.2  Labels:  Σ^p (PrimEvent) and Λ^p (LocalLabel)
-- ───────────────────────────────────────────────────────────────────

/-- The paper's event alphabet Σ^p: computation events, channel events,
    and termination ✓. No τ — by definition (§5.3). -/
inductive PrimEvent : Type where
  | comp (name : Var)           : PrimEvent
  | send (c : ChanId) (v : Val) : PrimEvent
  | recv (c : ChanId) (v : Val) : PrimEvent
  | tick                        : PrimEvent   -- ✓
  deriving DecidableEq, Repr

/-- The paper's label set Λ^p = Σ^p ∪ { [b]ℓ }: plain or guard-annotated events.
    The guard is an execution-time constraint, not a distinct observable
    (§5.3.2): `[b]ℓ` and `ℓ` are trace-indistinguishable at the alts level. -/
inductive LocalLabel : Type where
  | ev  (ℓ : PrimEvent)             : LocalLabel
  | gev (b : BExpr) (ℓ : PrimEvent) : LocalLabel
  deriving DecidableEq, Repr

/-- The underlying event of a label. -/
def LocalLabel.base : LocalLabel → PrimEvent
  | .ev ℓ    => ℓ
  | .gev _ ℓ => ℓ

/-- Whether the label's base event is termination ✓ (see header Q2). -/
def LocalLabel.isTick (l : LocalLabel) : Prop := l.base = .tick

instance : DecidablePred LocalLabel.isTick := fun l =>
  inferInstanceAs (Decidable (l.base = .tick))

/-- Guard merge `[b]·ℓ` (paper §5.3 ¶Notation): annotate, flattening nested
    guards by conjunction — `[b]·ℓ = [b]ℓ`, `[b]·([b']ℓ₀) = [b∧b']ℓ₀`. -/
def gmerge (b : BExpr) : LocalLabel → LocalLabel
  | .ev ℓ     => .gev b ℓ
  | .gev b' ℓ => .gev (.and b b') ℓ

-- ───────────────────────────────────────────────────────────────────
-- §5.3.3  Computation event semantics (paper Table 1: effect)
-- ───────────────────────────────────────────────────────────────────

/-- Meaning of external functions: `⟦g⟧(args, σ)` (Evt-Call). Opaque parameter
    of the semantics — `g` names code in the external implementation. The
    paper's frame condition ("may update only the referenced locations") is a
    property to be assumed of `env` where needed, not enforced by the type. -/
abbrev FnEnv := Var → List ℕ → LocalStore → LocalStore

/-- Effect of one statement (Evt-Assign, Evt-Call). γ is read-only. -/
def Stmt.effect (env : FnEnv) (σ : LocalStore) (γ : ChanView) : Stmt → LocalStore
  | .assign x e  => storeUpdate σ x (e.eval σ γ)
  | .call g args => env g args σ

/-- Effect of an event block: statements threaded left-to-right (Evt-Seq). -/
def Block.effect (env : FnEnv) (blk : Block) (σ : LocalStore) (γ : ChanView) :
    LocalStore :=
  blk.foldl (fun σ' s => s.effect env σ' γ) σ

-- ───────────────────────────────────────────────────────────────────
-- §5.3.4  Process substitution (for recursion)
-- ───────────────────────────────────────────────────────────────────

/-- Substitute `X ↦ ρ_sub` in `ρ`. -/
def substProc (x : Var) (ρ_sub : Proc) : Proc → Proc
  | .skip                       => .skip
  | .stop                       => .stop
  | .div                        => .div
  | .seq ρ₁ ρ₂                  => .seq (substProc x ρ_sub ρ₁) (substProc x ρ_sub ρ₂)
  | .evtPfx e k                 => .evtPfx e (substProc x ρ_sub k)
  | .guard b ρ                  => .guard b (substProc x ρ_sub ρ)
  | .extChoice ρ₁ ρ₂            => .extChoice (substProc x ρ_sub ρ₁)
                                               (substProc x ρ_sub ρ₂)
  | .extChoiceDefault ρ₁ ρ₂ ρ_d =>
      .extChoiceDefault (substProc x ρ_sub ρ₁)
                        (substProc x ρ_sub ρ₂)
                        (substProc x ρ_sub ρ_d)
  | .mu y ρ                     => if x == y then .mu y ρ
                                   else .mu y (substProc x ρ_sub ρ)
  | .rvar y                     => if x == y then ρ_sub else .rvar y

-- ───────────────────────────────────────────────────────────────────
-- §5.3.5  Enabledness (stratified stuck-ness for Ext-Default)
-- ───────────────────────────────────────────────────────────────────

/-- `canStep N σ γ tickOK ρ`: ρ has an enabled transition in `(σ, γ)`;
    when `tickOK = false`, only transitions whose base label is not ✓ count
    (Seq's side-condition). Structural-descent rendering of the paper's
    `⟨ρ, σ, γ⟩ -̸→` (Bol–Groote stratification): the `mu` case descends into
    the body without unfolding, which is sound for guarded recursion
    (`recGuarded`: no `rvar` at a branch head). Agreement with `LocalTr` is a
    stated obligation for the metatheory PR (see module header). -/
def canStep (N : ChanId → ℕ) (σ : LocalStore) (γ : ChanView) :
    (tickOK : Bool) → Proc → Prop
  | tickOK, .skip => tickOK = true
  | _, .stop      => False
  | _, .div       => True
  | _, .rvar _    => False
  | _, .evtPfx (.comp _ _) _ => True
  | _, .evtPfx (.send c _) _ => ∃ q, γ.lookup c = some q ∧ q.length ≤ N c
  | _, .evtPfx (.recv c _) _ => ∃ v q', γ.lookup c = some (v :: q')
  | tickOK, .guard b ρ => b.eval σ γ = true ∧ canStep N σ γ tickOK ρ
  | tickOK, .extChoice ρ₁ ρ₂ =>
      canStep N σ γ tickOK ρ₁ ∨ canStep N σ γ tickOK ρ₂
  | tickOK, .extChoiceDefault ρ₁ ρ₂ ρ_d =>
      canStep N σ γ tickOK ρ₁ ∨ canStep N σ γ tickOK ρ₂ ∨ canStep N σ γ tickOK ρ_d
  | tickOK, .seq ρ₁ ρ₂ =>
      match ρ₁ with
      | .skip => canStep N σ γ tickOK ρ₂   -- Seq-Skip: label comes from ρ₂
      | ρ₁'   => canStep N σ γ false ρ₁'   -- Seq: ℓ ≠ ✓
  | tickOK, .mu _ ρ => canStep N σ γ tickOK ρ

-- ───────────────────────────────────────────────────────────────────
-- §5.3.6  Local transition relation (paper Table 2)
-- ───────────────────────────────────────────────────────────────────

/-- Local transition relation (paper Table 2).
    `LocalTr env N s λ s'` asserts that local state `s` steps to `s'` under
    label `λ ∈ Λ^p`. No rule produces a τ — there is no τ in `LocalLabel`. -/
inductive LocalTr (env : FnEnv) (N : ChanId → ℕ) :
    LocalState → LocalLabel → LocalState → Prop where

  -- ── Termination ───────────────────────────────────────────────
  /-- Skip: `⟨Skip, σ, γ⟩ —✓→ ⟨Stop, σ, γ⟩`. -/
  | skipTick {σ γ} :
      LocalTr env N ⟨.skip, σ, γ⟩ (.ev .tick) ⟨.stop, σ, γ⟩

  -- ── Divergence ────────────────────────────────────────────────
  /-- Div: Ω emits the designated computation event `hang ∈ Σ_α` and spins. -/
  | divStep {σ γ} :
      LocalTr env N ⟨.div, σ, γ⟩ (.ev (.comp "hang")) ⟨.div, σ, γ⟩

  -- ── Event prefixing ───────────────────────────────────────────
  /-- Evt: execute the event block atomically; `effect(α, σ, γ) = σ'`. -/
  | evtComp {a blk k σ γ} :
      LocalTr env N ⟨.evtPfx (.comp a blk) k, σ, γ⟩ (.ev (.comp a))
        ⟨k, Block.effect env blk σ γ, γ⟩

  /-- Send (async, `|γ(c)| < N_c`): evaluate `e` and enqueue. -/
  | evtSend {c e k σ γ q} (hq : γ.lookup c = some q) (hlt : q.length < N c) :
      LocalTr env N ⟨.evtPfx (.send c e) k, σ, γ⟩ (.ev (.send c (e.eval σ γ)))
        ⟨k, σ, γ.insert c (q ++ [e.eval σ γ])⟩

  /-- Loss (async, `|γ(c)| = N_c`): the value is dropped silently and the
      sender advances — same label as Send, buffer unchanged (MicroKit lossy). -/
  | evtLoss {c e k σ γ q} (hq : γ.lookup c = some q) (hfull : q.length = N c) :
      LocalTr env N ⟨.evtPfx (.send c e) k, σ, γ⟩ (.ev (.send c (e.eval σ γ)))
        ⟨k, σ, γ⟩

  /-- Recv (async, `γ(c) = v · q'`): dequeue the head and bind it to slot `x`.
      An empty buffer has no enabled transition — receive genuinely blocks. -/
  | evtRecv {c x k σ γ v q'} (hq : γ.lookup c = some (v :: q')) :
      LocalTr env N ⟨.evtPfx (.recv c x) k, σ, γ⟩ (.ev (.recv c v))
        ⟨k, storeUpdate σ x v, γ.insert c q'⟩

  -- (Sync channels: no local rule — deferred to G-Sync at the global level.
  --  γ ranges over async channels only, so sync events are locally blocked.)

  -- ── Guard ────────────────────────────────────────────────────
  /-- Guard-T: evaluate the guard and fire the first event of ρ in a single
      atomic step, producing the guarded label `[b]·ℓ` (guard merge flattens
      nesting). A false guard blocks (no Guard-F rule). -/
  | guardT {b ρ ρ' σ σ' γ γ'} {l : LocalLabel}
      (hb : b.eval σ γ = true)
      (hstep : LocalTr env N ⟨ρ, σ, γ⟩ l ⟨ρ', σ', γ'⟩) :
      LocalTr env N ⟨.guard b ρ, σ, γ⟩ (gmerge b l) ⟨ρ', σ', γ'⟩

  -- ── External choice ──────────────────────────────────────────
  /-- ExtL: the first event from the left branch resolves the choice.
      No `ℓ ≠ τ` side-condition — τ does not exist in Λ^p. -/
  | extL {ρ₁ ρ₁' ρ₂ σ σ' γ γ'} {l} :
      LocalTr env N ⟨ρ₁, σ, γ⟩ l ⟨ρ₁', σ', γ'⟩ →
      LocalTr env N ⟨.extChoice ρ₁ ρ₂, σ, γ⟩ l ⟨ρ₁', σ', γ'⟩

  /-- ExtR: the first event from the right branch resolves the choice. -/
  | extR {ρ₁ ρ₂ ρ₂' σ σ' γ γ'} {l} :
      LocalTr env N ⟨ρ₂, σ, γ⟩ l ⟨ρ₂', σ', γ'⟩ →
      LocalTr env N ⟨.extChoice ρ₁ ρ₂, σ, γ⟩ l ⟨ρ₂', σ', γ'⟩

  /-- ExtDefault-L: an enabled left branch resolves a default choice exactly
      as in plain external choice. -/
  | extDefaultL {ρ₁ ρ₁' ρ₂ ρ_d σ σ' γ γ'} {l} :
      LocalTr env N ⟨ρ₁, σ, γ⟩ l ⟨ρ₁', σ', γ'⟩ →
      LocalTr env N ⟨.extChoiceDefault ρ₁ ρ₂ ρ_d, σ, γ⟩ l ⟨ρ₁', σ', γ'⟩

  /-- ExtDefault-R. -/
  | extDefaultR {ρ₁ ρ₂ ρ₂' ρ_d σ σ' γ γ'} {l} :
      LocalTr env N ⟨ρ₂, σ, γ⟩ l ⟨ρ₂', σ', γ'⟩ →
      LocalTr env N ⟨.extChoiceDefault ρ₁ ρ₂ ρ_d, σ, γ⟩ l ⟨ρ₂', σ', γ'⟩

  /-- Ext-Default: when *neither* branch has any enabled transition, fire the
      first event of the default process ρ_d. Negative premises rendered by the
      stratified `canStep` (see module header). -/
  | extDefault {ρ₁ ρ₂ ρ_d ρ_d' σ σ' γ γ'} {l}
      (h₁ : ¬ canStep N σ γ true ρ₁)
      (h₂ : ¬ canStep N σ γ true ρ₂)
      (hd : LocalTr env N ⟨ρ_d, σ, γ⟩ l ⟨ρ_d', σ', γ'⟩) :
      LocalTr env N ⟨.extChoiceDefault ρ₁ ρ₂ ρ_d, σ, γ⟩ l ⟨ρ_d', σ', γ'⟩

  -- ── Sequential composition ────────────────────────────────────
  /-- Seq: run the left process; its label must not be ✓-based (Q2). -/
  | seqStep {ρ₁ ρ₁' ρ₂ σ σ' γ γ'} {l}
      (hnt : ¬ l.isTick)
      (hstep : LocalTr env N ⟨ρ₁, σ, γ⟩ l ⟨ρ₁', σ', γ'⟩) :
      LocalTr env N ⟨.seq ρ₁ ρ₂, σ, γ⟩ l ⟨.seq ρ₁' ρ₂, σ', γ'⟩

  /-- Seq-Skip: `Skip; ρ₂` fires the first event of ρ₂ directly —
      structural reduction, no intermediate step. -/
  | seqSkip {ρ₂ ρ₂' σ σ' γ γ'} {l} :
      LocalTr env N ⟨ρ₂, σ, γ⟩ l ⟨ρ₂', σ', γ'⟩ →
      LocalTr env N ⟨.seq .skip ρ₂, σ, γ⟩ l ⟨ρ₂', σ', γ'⟩

  -- ── Recursion ────────────────────────────────────────────────
  /-- Rec: substitute the body and fire the first event of the unfolded
      process in a single step — no intermediate step. -/
  | muUnfold {x ρ ρ' σ σ' γ γ'} {l} :
      LocalTr env N ⟨substProc x (.mu x ρ) ρ, σ, γ⟩ l ⟨ρ', σ', γ'⟩ →
      LocalTr env N ⟨.mu x ρ, σ, γ⟩ l ⟨ρ', σ', γ'⟩

-- ───────────────────────────────────────────────────────────────────
-- §5.3.7  CSLib LTS wrapper
-- ───────────────────────────────────────────────────────────────────

open Cslib in
/-- The llts as a CSLib `LTS`. No `HasTau` instance: τ ∉ Λ^p by definition;
    τ (and weak transitions) enter only at the alts level with its own
    label type. -/
def localLTS (env : FnEnv) (N : ChanId → ℕ) : LTS LocalState LocalLabel :=
  ⟨LocalTr env N⟩

end CoreFi
