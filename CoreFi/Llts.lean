import CoreFi.Syntax
import Cslib.Foundations.Semantics.LTS.Basic

/-!
# §5.3 Local Labelled Transition System (llts)

Paper-faithful local LTS for a single protection domain (def:local-automaton,
def:local-store, Tables 1–2), reconstructed per `llts-alignment-audit.md` and
the ✓-removal decision (Yan, 2026-06-12; see below).

## Local state (def:local-store)

`s_p = ⟨ρ, σ, γ⟩` — process term, local store, and channel-buffer view γ.
γ is *part of the local state*: Send/Loss/Recv are **local** rules over γ
(lifted to the global level by Ileave-L/R; G-Coh keeps γ_p = Γ|_{C_p}).

## Labels (Λ^p = Σ^p ∪ { [b]ℓ }) — no unobservable events at all

```
ℓ  ::= α | c!v | c?v             (PrimEvent, the paper's Σ^p)
λ  ::= ℓ | [b]ℓ                  (LocalLabel, the paper's Λ^p)
```

Neither τ **nor ✓** exists in the label set (✓-removal decided Yan,
2026-06-12, superseding audit items B2/C6/D1 and questions Q1/Q2):

* τ ∉ Λ^p — every structural reduction (Seq-Term, Rec, Guard-T, Ext-Default)
  folds into the first event of its continuation; τ first appears at the alts
  level (Hide rule, own label type).
* ✓ ∉ Λ^p — **termination is a predicate, not an event** (`terminated`).
  `Skip` is simply a terminal term with no transitions. Sequential composition
  detects left-termination by the predicate (Seq-Term), so Seq needs no
  `ℓ ≠ ✓` side-condition, and no `Stop` term exists.

Guard-T produces the *guarded label* `[b]·ℓ`; nested guards flatten by
conjunction via the guard merge (`gmerge`): `[b]·([b']ℓ) = [b∧b']ℓ`.

## Terminated vs stuck

Three disjoint classes of quiet-ness for a local state ⟨ρ, σ, γ⟩:

1. **can step** — `canStep` holds: some rule fires.
2. **terminated** — `terminated` holds: the process has *successfully
   finished*; no transition is expected. `terminated → ¬canStep`
   (`terminated_not_canStep`). A top-level `(ρ₁ □ ρ₂) default Skip` whose
   branches are stuck is *terminated*, not deadlocked — Deadlock Freedom
   quantifies over non-terminated configurations only.
3. **blocked** — neither: e.g. a recv on an empty buffer, or a send on a sync
   channel awaiting rendezvous. Locally quiet, resolved (or indicted) at the
   global level: a blocked recv is re-enabled when a sender fills the buffer;
   a configuration of non-terminated, permanently blocked PDs is exactly what
   thm:deadlock-freedom rules out for well-typed programs.

## Rules (paper Table 2, post ✓-removal)

Div, Evt, Send, Loss, Recv, Guard-T,
ExtL, ExtR, ExtDefault-L, ExtDefault-R, Ext-Default,
Seq, Seq-Term, Rec.   (No Skip rule — `Skip` is terminal.)

Sync channels have **no local rule** (paper: deferred to G-Sync, which matches
both endpoints' terms at the rendezvous). The local Send/Loss/Recv rules require
`c ∈ dom(γ)`, and γ ranges over async channels only, so sync events are locally
blocked by construction.

## Parameters

The transition relation is parameterised by:
* `env : FnEnv` — meaning of external functions (`⟦g⟧` in Evt-Call, opaque);
* `N : ChanId → ℕ` — buffer bounds N_c (single source of truth:
  `Program.capacity`).

## Stratified predicates (Ext-Default, Seq-Term)

`Ext-Default` requires both branches stuck (`⟨ρᵢ⟩ -̸→`); a direct negative
occurrence of `LocalTr` in its own constructor is not a valid inductive, so —
exactly as the paper argues via Bol–Groote stratification — enabledness
(`canStep`) and termination (`terminated`) are computed by mutual structural
descent on the term (guardedness of recursion makes the `mu` cases sound).
Per the design decision, termination *propagates through a default choice*:
`(ρ₁ □ ρ₂) default ρ_d` is terminated iff both branches are stuck and ρ_d is
terminated — the "nothing enabled → done" exit idiom. Plain `□` never
terminates: termination through a choice goes only via the default escape.

The agreement lemma `canStep ↔ ∃ λ s', LocalTr …` (under `recGuarded`) is a
proof obligation for the metatheory PR; `terminated_not_canStep` is proved
here.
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

/-- The paper's event alphabet Σ^p: computation and channel events only.
    No τ and no ✓ — the llts has no unobservable events (see header). -/
inductive PrimEvent : Type where
  | comp (name : Var)           : PrimEvent
  | send (c : ChanId) (v : Val) : PrimEvent
  | recv (c : ChanId) (v : Val) : PrimEvent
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

-- ── Substitution is the identity on closed terms ────────────────────

/-- Substitution for a variable outside the allowed set is the identity. -/
theorem substProc_id_of_closedIn {x : Var} {A : Proc} :
    ∀ (ρ : Proc) (P : Var → Prop), ρ.closedIn P → ¬ P x → substProc x A ρ = ρ
  | .skip, _, _, _ | .div, _, _, _ => rfl
  | .rvar y, P, hc, hnx => by
      have hxy : ¬ (x == y) := by
        intro h
        have hxy' : x = y := by simpa [beq_iff_eq] using h
        exact hnx (hxy' ▸ hc)
      simp [substProc, hxy]
  | .seq ρ₁ ρ₂, P, hc, hnx => by
      simp [substProc, substProc_id_of_closedIn ρ₁ P hc.1 hnx,
        substProc_id_of_closedIn ρ₂ P hc.2 hnx]
  | .evtPfx e k, P, hc, hnx => by
      simp [substProc, substProc_id_of_closedIn k P hc hnx]
  | .guard b ρ, P, hc, hnx => by
      simp [substProc, substProc_id_of_closedIn ρ P hc hnx]
  | .extChoice ρ₁ ρ₂, P, hc, hnx => by
      simp [substProc, substProc_id_of_closedIn ρ₁ P hc.1 hnx,
        substProc_id_of_closedIn ρ₂ P hc.2 hnx]
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, P, hc, hnx => by
      simp [substProc, substProc_id_of_closedIn ρ₁ P hc.1 hnx,
        substProc_id_of_closedIn ρ₂ P hc.2.1 hnx,
        substProc_id_of_closedIn ρ_d P hc.2.2 hnx]
  | .mu y ρ, P, hc, hnx => by
      by_cases hxy : x == y
      · simp [substProc, hxy]
      · have : substProc x A ρ = ρ :=
          substProc_id_of_closedIn ρ (fun z => P z ∨ z = y) hc
            (fun h => h.elim hnx (fun h' => hxy (by simpa [beq_iff_eq] using h')))
        simp [substProc, hxy, this]

/-- Substitution is the identity on closed terms. -/
theorem substProc_closed_id {x : Var} {A : Proc} {ρ : Proc} (hc : ρ.closed) :
    substProc x A ρ = ρ :=
  substProc_id_of_closedIn ρ (fun _ => False)
    ((Proc.closed_iff_closedIn ρ).mp hc) id

-- ── musClosed: every μ-subterm is self-contained ─────────────────────

/-- Every `μ`-subterm's body is closed under its own binder — inner loops
    recurse only to themselves, never to an enclosing loop's variable (the
    shape of all paper examples; `rvar` is not surface syntax). Consequently a
    `μ`-subterm is a *closed* term, so substitution never rewrites it
    (`substProc_closed_id`) — the fact that makes μ-unfolding commute with
    substitution without any capture analysis. -/
def Proc.musClosed : Proc → Prop
  | .skip | .div | .rvar _       => True
  | .seq ρ₁ ρ₂                   => ρ₁.musClosed ∧ ρ₂.musClosed
  | .evtPfx _ k                  => k.musClosed
  | .guard _ ρ                   => ρ.musClosed
  | .extChoice ρ₁ ρ₂             => ρ₁.musClosed ∧ ρ₂.musClosed
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  => ρ₁.musClosed ∧ ρ₂.musClosed ∧ ρ_d.musClosed
  | .mu x ρ                      => ρ.closedUnder x ∧ ρ.musClosed

-- ───────────────────────────────────────────────────────────────────
-- §5.3.5  Enabledness and termination (mutually stratified)
-- ───────────────────────────────────────────────────────────────────

mutual

/-- `canStep N σ γ ρ`: ρ has an enabled transition in `(σ, γ)`.
    Structural-descent rendering of the paper's `⟨ρ, σ, γ⟩ -̸→` negation
    (Bol–Groote stratification); the `mu` case descends into the body without
    unfolding, sound for guarded recursion (`recGuarded`). Agreement with
    `LocalTr` is a stated obligation for the metatheory PR. -/
def canStep (N : ChanId → ℕ) (σ : LocalStore) (γ : ChanView) : Proc → Prop
  | .skip     => False
  | .div      => True
  | .rvar _   => False
  | .evtPfx (.comp _ _) _ => True
  | .evtPfx (.send c _) _ => ∃ q, γ.lookup c = some q ∧ q.length ≤ N c
  | .evtPfx (.recv c _) _ => ∃ v q', γ.lookup c = some (v :: q')
  | .guard b ρ => b.eval σ γ = true ∧ canStep N σ γ ρ
  | .extChoice ρ₁ ρ₂ => canStep N σ γ ρ₁ ∨ canStep N σ γ ρ₂
  | .extChoiceDefault ρ₁ ρ₂ ρ_d =>
      canStep N σ γ ρ₁ ∨ canStep N σ γ ρ₂ ∨ canStep N σ γ ρ_d
  | .seq ρ₁ ρ₂ => canStep N σ γ ρ₁ ∨ (terminated N σ γ ρ₁ ∧ canStep N σ γ ρ₂)
  | .mu _ ρ => canStep N σ γ ρ

/-- `terminated N σ γ ρ`: ρ has *successfully finished* in `(σ, γ)` — the
    ✓-replacement (termination is a predicate, not an event). State-dependent:
    `[b] Skip` is terminated when b holds; `(ρ₁ □ ρ₂) default Skip` is
    terminated when both branches are stuck (stratified default — the
    "nothing enabled → done" exit idiom; decided Yan, 2026-06-12). Plain
    external choice never terminates: termination through a choice goes only
    via the default escape. -/
def terminated (N : ChanId → ℕ) (σ : LocalStore) (γ : ChanView) : Proc → Prop
  | .skip     => True
  | .div      => False
  | .rvar _   => False
  | .evtPfx _ _ => False
  | .guard b ρ => b.eval σ γ = true ∧ terminated N σ γ ρ
  | .extChoice _ _ => False
  | .extChoiceDefault ρ₁ ρ₂ ρ_d =>
      ¬ canStep N σ γ ρ₁ ∧ ¬ canStep N σ γ ρ₂ ∧ terminated N σ γ ρ_d
  | .seq ρ₁ ρ₂ => terminated N σ γ ρ₁ ∧ terminated N σ γ ρ₂
  | .mu _ ρ => terminated N σ γ ρ

end

/-- Termination and enabledness are disjoint: a successfully finished process
    has no transitions. (With the agreement lemma, this says terminated states
    are quiet by *success*, not by deadlock.) -/
theorem terminated_not_canStep {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView} :
    ∀ ρ : Proc, terminated N σ γ ρ → ¬ canStep N σ γ ρ := by
  intro ρ
  induction ρ with
  | skip => intro _ h; exact h
  | div => intro h; exact absurd h (by simp [terminated])
  | rvar _ => intro h; exact absurd h (by simp [terminated])
  | evtPfx _ _ _ => intro h; exact absurd h (by simp [terminated])
  | guard b ρ ih =>
    intro ht hc
    rw [terminated] at ht
    rw [canStep] at hc
    exact ih ht.2 hc.2
  | extChoice ρ₁ ρ₂ ih₁ ih₂ => intro h; exact absurd h (by simp [terminated])
  | extChoiceDefault ρ₁ ρ₂ ρ_d ih₁ ih₂ ih₃ =>
    intro ht hc
    rw [terminated] at ht
    rw [canStep] at hc
    rcases hc with h₁ | h₂ | hd
    · exact ht.1 h₁
    · exact ht.2.1 h₂
    · exact ih₃ ht.2.2 hd
  | seq ρ₁ ρ₂ ih₁ ih₂ =>
    intro ht hc
    rw [terminated] at ht
    rw [canStep] at hc
    rcases hc with h₁ | ⟨_, h₂⟩
    · exact ih₁ ht.1 h₁
    · exact ih₂ ht.2 h₂
  | mu _ ρ ih =>
    intro ht hc
    rw [terminated] at ht
    rw [canStep] at hc
    exact ih ht hc

-- ───────────────────────────────────────────────────────────────────
-- §5.3.6  Local transition relation (paper Table 2)
-- ───────────────────────────────────────────────────────────────────

/-- Local transition relation (paper Table 2, post ✓-removal).
    `LocalTr env N s λ s'` asserts that local state `s` steps to `s'` under
    label `λ ∈ Λ^p`. Every label is a meaningful event: no rule produces τ
    or ✓ — neither exists in `LocalLabel`. `Skip` has no rule (terminal;
    `terminated` holds of it). -/
inductive LocalTr (env : FnEnv) (N : ChanId → ℕ) :
    LocalState → LocalLabel → LocalState → Prop where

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
      (h₁ : ¬ canStep N σ γ ρ₁)
      (h₂ : ¬ canStep N σ γ ρ₂)
      (hd : LocalTr env N ⟨ρ_d, σ, γ⟩ l ⟨ρ_d', σ', γ'⟩) :
      LocalTr env N ⟨.extChoiceDefault ρ₁ ρ₂ ρ_d, σ, γ⟩ l ⟨ρ_d', σ', γ'⟩

  -- ── Sequential composition ────────────────────────────────────
  /-- Seq: run the left process. No side-condition: there is no ✓ to filter. -/
  | seqStep {ρ₁ ρ₁' ρ₂ σ σ' γ γ'} {l}
      (hstep : LocalTr env N ⟨ρ₁, σ, γ⟩ l ⟨ρ₁', σ', γ'⟩) :
      LocalTr env N ⟨.seq ρ₁ ρ₂, σ, γ⟩ l ⟨.seq ρ₁' ρ₂, σ', γ'⟩

  /-- Seq-Term: when the left process has successfully finished (`terminated`,
      not a syntactic `Skip` match), fire the first event of ρ₂ directly —
      structural reduction, no intermediate step. Disjoint from Seq by
      `terminated_not_canStep`. -/
  | seqTerm {ρ₁ ρ₂ ρ₂' σ σ' γ γ'} {l}
      (hterm : terminated N σ γ ρ₁)
      (hstep : LocalTr env N ⟨ρ₂, σ, γ⟩ l ⟨ρ₂', σ', γ'⟩) :
      LocalTr env N ⟨.seq ρ₁ ρ₂, σ, γ⟩ l ⟨ρ₂', σ', γ'⟩

  -- ── Recursion ────────────────────────────────────────────────
  /-- Rec: substitute the body and fire the first event of the unfolded
      process in a single step — no intermediate step. -/
  | muUnfold {x ρ ρ' σ σ' γ γ'} {l} :
      LocalTr env N ⟨substProc x (.mu x ρ) ρ, σ, γ⟩ l ⟨ρ', σ', γ'⟩ →
      LocalTr env N ⟨.mu x ρ, σ, γ⟩ l ⟨ρ', σ', γ'⟩

-- ───────────────────────────────────────────────────────────────────
-- §5.3.6b  Agreement: canStep/terminated are substitution-invariant
--          under recGuarded, and canStep agrees with LocalTr existence.
-- ───────────────────────────────────────────────────────────────────

/-- `recGuarded` is preserved by substitution: since `ρ.recGuarded` means no
    *shallow* (not-under-an-event-prefix) `rvar` occurs in `ρ` at all, the
    substitution never touches a shallow position, so the shallow structure —
    all `recGuarded` inspects — is unchanged. -/
theorem recGuarded_subst {x : Var} {ρsub : Proc} :
    ∀ ρ : Proc, ρ.recGuarded → (substProc x ρsub ρ).recGuarded := by
  intro ρ
  induction ρ with
  | skip => intro _; trivial
  | div => intro _; trivial
  | rvar y => intro hg; exact hg.elim
  | evtPfx e k _ => intro _; cases e <;> trivial
  | guard b ρ' ih => intro hg; exact ih hg
  | seq ρ1 ρ2 ih1 ih2 => intro hg; exact ⟨ih1 hg.1, ih2 hg.2⟩
  | extChoice ρ1 ρ2 ih1 ih2 => intro hg; exact ⟨ih1 hg.1, ih2 hg.2⟩
  | extChoiceDefault ρ1 ρ2 ρd ih1 ih2 ihd =>
      intro hg; exact ⟨ih1 hg.1, ih2 hg.2.1, ihd hg.2.2⟩
  | mu y ρ' ih =>
      intro hg
      by_cases hxy : x = y
      · subst hxy; simpa [substProc] using hg
      · have hbeq : ¬ (x == y) := by simpa [beq_iff_eq] using hxy
        show (substProc x ρsub (.mu y ρ')).recGuarded
        rw [substProc, if_neg hbeq]
        exact ih hg

/-- Under `recGuarded`, substituting a recursion variable does not change
    `canStep`/`terminated`: both predicates only ever inspect the *shallow*
    structure of a term (they stop at the first event prefix and never
    unfold `mu`), and guardedness guarantees no bare `rvar` is reachable at
    that shallow level. Proved together since `seq`'s `canStep` case reads
    `terminated` of its left component. -/
theorem canStep_terminated_subst {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView}
    {x : Var} {ρsub : Proc} :
    ∀ ρ : Proc, ρ.recGuarded →
      canStep N σ γ (substProc x ρsub ρ) = canStep N σ γ ρ ∧
      terminated N σ γ (substProc x ρsub ρ) = terminated N σ γ ρ := by
  intro ρ
  induction ρ with
  | skip => intro _; exact ⟨rfl, rfl⟩
  | div => intro _; exact ⟨rfl, rfl⟩
  | rvar y => intro hg; exact absurd hg (by simp [Proc.recGuarded])
  | evtPfx e k _ =>
      intro _
      cases e <;> exact ⟨rfl, rfl⟩
  | guard b ρ' ih =>
      intro hg
      obtain ⟨hc, ht⟩ := ih hg
      constructor
      · show (_ ∧ canStep N σ γ (substProc x ρsub ρ')) = (_ ∧ canStep N σ γ ρ')
        rw [hc]
      · show (_ ∧ terminated N σ γ (substProc x ρsub ρ')) = (_ ∧ terminated N σ γ ρ')
        rw [ht]
  | seq ρ1 ρ2 ih1 ih2 =>
      intro hg
      obtain ⟨hc1, ht1⟩ := ih1 hg.1
      obtain ⟨hc2, ht2⟩ := ih2 hg.2
      refine ⟨?_, ?_⟩
      · show (canStep N σ γ (substProc x ρsub ρ1) ∨
            (terminated N σ γ (substProc x ρsub ρ1) ∧ canStep N σ γ (substProc x ρsub ρ2)))
          = (canStep N σ γ ρ1 ∨ (terminated N σ γ ρ1 ∧ canStep N σ γ ρ2))
        rw [hc1, ht1, hc2]
      · show (terminated N σ γ (substProc x ρsub ρ1) ∧ terminated N σ γ (substProc x ρsub ρ2))
          = (terminated N σ γ ρ1 ∧ terminated N σ γ ρ2)
        rw [ht1, ht2]
  | extChoice ρ1 ρ2 ih1 ih2 =>
      intro hg
      obtain ⟨hc1, _⟩ := ih1 hg.1
      obtain ⟨hc2, _⟩ := ih2 hg.2
      refine ⟨?_, rfl⟩
      show (canStep N σ γ (substProc x ρsub ρ1) ∨ canStep N σ γ (substProc x ρsub ρ2))
        = (canStep N σ γ ρ1 ∨ canStep N σ γ ρ2)
      rw [hc1, hc2]
  | extChoiceDefault ρ1 ρ2 ρd ih1 ih2 ihd =>
      intro hg
      obtain ⟨hc1, _⟩ := ih1 hg.1
      obtain ⟨hc2, _⟩ := ih2 hg.2.1
      obtain ⟨hcd, htd⟩ := ihd hg.2.2
      refine ⟨?_, ?_⟩
      · show (canStep N σ γ (substProc x ρsub ρ1) ∨ canStep N σ γ (substProc x ρsub ρ2)
            ∨ canStep N σ γ (substProc x ρsub ρd))
          = (canStep N σ γ ρ1 ∨ canStep N σ γ ρ2 ∨ canStep N σ γ ρd)
        rw [hc1, hc2, hcd]
      · show (¬ canStep N σ γ (substProc x ρsub ρ1) ∧ ¬ canStep N σ γ (substProc x ρsub ρ2)
            ∧ terminated N σ γ (substProc x ρsub ρd))
          = (¬ canStep N σ γ ρ1 ∧ ¬ canStep N σ γ ρ2 ∧ terminated N σ γ ρd)
        rw [hc1, hc2, htd]
  | mu y ρ' ih =>
      intro hg
      by_cases hxy : x = y
      · subst hxy; simp [substProc]
      · have hbeq : ¬ (x == y) := by simpa [beq_iff_eq] using hxy
        obtain ⟨hc, ht⟩ := ih hg
        simp only [substProc, if_neg hbeq]
        exact ⟨hc, ht⟩

theorem canStep_subst {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView}
    {x : Var} {ρsub ρ : Proc} (hg : ρ.recGuarded) :
    canStep N σ γ (substProc x ρsub ρ) = canStep N σ γ ρ :=
  (canStep_terminated_subst ρ hg).1

theorem terminated_subst {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView}
    {x : Var} {ρsub ρ : Proc} (hg : ρ.recGuarded) :
    terminated N σ γ (substProc x ρsub ρ) = terminated N σ γ ρ :=
  (canStep_terminated_subst ρ hg).2

/-- **Agreement, existence direction**: an actual local step from `ρ` witnesses
    `canStep`. (The converse — enabledness yields a step — is the completeness
    direction, not needed by the metatheory results here.) The `mu` case uses
    `recGuarded` (via `canStep_subst`) to relate the unfolded body's `canStep`
    back to the un-unfolded `mu`-term's. -/
theorem canStep_of_localTr {env : FnEnv} {N : ChanId → ℕ} {s : LocalState} {l s'}
    (h : LocalTr env N s l s') : s.proc.recGuarded → canStep N s.store s.view s.proc := by
  induction h with
  | divStep => intro _; exact trivial
  | evtComp => intro _; exact trivial
  | evtSend hq hlt => intro _; exact ⟨_, hq, le_of_lt hlt⟩
  | evtLoss hq hfull => intro _; exact ⟨_, hq, le_of_eq hfull⟩
  | evtRecv hq => intro _; exact ⟨_, _, hq⟩
  | guardT hb _ ih => intro hg; exact ⟨hb, ih hg⟩
  | extL _ ih => intro hg; exact Or.inl (ih hg.1)
  | extR _ ih => intro hg; exact Or.inr (ih hg.2)
  | extDefaultL _ ih => intro hg; exact Or.inl (ih hg.1)
  | extDefaultR _ ih => intro hg; exact Or.inr (Or.inl (ih hg.2.1))
  | extDefault _ _ _ ih => intro hg; exact Or.inr (Or.inr (ih hg.2.2))
  | seqStep _ ih => intro hg; exact Or.inl (ih hg.1)
  | seqTerm hterm _ ih => intro hg; exact Or.inr ⟨hterm, ih hg.2⟩
  | @muUnfold x ρ ρ' σ σ' γ γ' l hstep ih =>
      intro hg
      have hg' : ρ.recGuarded := hg
      have := ih (recGuarded_subst ρ hg')
      rwa [canStep_subst hg'] at this

/-- A terminated (successfully finished) process has no actual transition —
    the direct, derivation-level form of `terminated_not_canStep`, via
    `canStep_of_localTr`. -/
theorem terminated_no_localTr {env : FnEnv} {N : ChanId → ℕ} {s : LocalState} {l s'}
    (hterm : terminated N s.store s.view s.proc) (hg : s.proc.recGuarded)
    (h : LocalTr env N s l s') : False :=
  terminated_not_canStep s.proc hterm (canStep_of_localTr h hg)

/-- **Forward substitution**: a step of ρ is matched, with the same label, by
    a step of the substituted term. μ-subterms are closed (`musClosed`), so
    substitution never rewrites them (`substProc_closed_id`) — the μ-unfold
    case returns the original derivation, and no capture analysis is needed. -/
theorem localTr_subst_fwd {env : FnEnv} {N : ChanId → ℕ} {x : Var} {A : Proc}
    {s : LocalState} {l : LocalLabel} {s' : LocalState}
    (h : LocalTr env N s l s') :
    s.proc.recGuarded → s.proc.musClosed →
    ∃ s'', LocalTr env N ⟨substProc x A s.proc, s.store, s.view⟩ l s'' := by
  induction h with
  | divStep => intro _ _; exact ⟨_, .divStep⟩
  | evtComp => intro _ _; exact ⟨_, .evtComp⟩
  | evtSend hq hlt => intro _ _; exact ⟨_, .evtSend hq hlt⟩
  | evtLoss hq hfull => intro _ _; exact ⟨_, .evtLoss hq hfull⟩
  | evtRecv hq => intro _ _; exact ⟨_, .evtRecv hq⟩
  | guardT hb _ ih =>
      intro hg hm
      obtain ⟨⟨ρ', σ', γ'⟩, hstep'⟩ := ih hg hm
      exact ⟨_, .guardT hb hstep'⟩
  | extL _ ih =>
      intro hg hm
      obtain ⟨⟨ρ', σ', γ'⟩, hstep'⟩ := ih hg.1 hm.1
      exact ⟨_, .extL hstep'⟩
  | extR _ ih =>
      intro hg hm
      obtain ⟨⟨ρ', σ', γ'⟩, hstep'⟩ := ih hg.2 hm.2
      exact ⟨_, .extR hstep'⟩
  | extDefaultL _ ih =>
      intro hg hm
      obtain ⟨⟨ρ', σ', γ'⟩, hstep'⟩ := ih hg.1 hm.1
      exact ⟨_, .extDefaultL hstep'⟩
  | extDefaultR _ ih =>
      intro hg hm
      obtain ⟨⟨ρ', σ', γ'⟩, hstep'⟩ := ih hg.2.1 hm.2.1
      exact ⟨_, .extDefaultR hstep'⟩
  | extDefault h₁ h₂ _ ih =>
      intro hg hm
      obtain ⟨⟨ρ', σ', γ'⟩, hstep'⟩ := ih hg.2.2 hm.2.2
      refine ⟨_, .extDefault ?_ ?_ hstep'⟩
      · rw [canStep_subst hg.1]; exact h₁
      · rw [canStep_subst hg.2.1]; exact h₂
  | seqStep _ ih =>
      intro hg hm
      obtain ⟨⟨ρ', σ', γ'⟩, hstep'⟩ := ih hg.1 hm.1
      exact ⟨_, .seqStep hstep'⟩
  | seqTerm hterm _ ih =>
      intro hg hm
      obtain ⟨⟨ρ', σ', γ'⟩, hstep'⟩ := ih hg.2 hm.2
      refine ⟨_, .seqTerm ?_ hstep'⟩
      rw [terminated_subst hg.1]; exact hterm
  | @muUnfold y ρ ρ' σ σ' γ γ' l hstep _ =>
      intro _ hm
      rw [show substProc x A (.mu y ρ) = .mu y ρ from
        substProc_closed_id (by exact hm.1)]
      exact ⟨_, .muUnfold hstep⟩

/-- **Agreement, completeness direction**: enabledness yields an actual step
    (for guarded, μ-closed terms). Together with `canStep_of_localTr` this
    discharges the agreement obligation stated in the module header. -/
theorem localTr_of_canStep {env : FnEnv} {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView} :
    ∀ ρ : Proc, ρ.recGuarded → ρ.musClosed → canStep N σ γ ρ →
      ∃ l s', LocalTr env N ⟨ρ, σ, γ⟩ l s'
  | .skip, _, _, hc => hc.elim
  | .div, _, _, _ => ⟨_, _, .divStep⟩
  | .rvar _, hg, _, _ => hg.elim
  | .evtPfx (.comp _ _) _, _, _, _ => ⟨_, _, .evtComp⟩
  | .evtPfx (.send c e) k, _, _, hc => by
      obtain ⟨q, hq, hle⟩ := hc
      rcases hle.lt_or_eq with hlt | heq
      · exact ⟨_, _, .evtSend hq hlt⟩
      · exact ⟨_, _, .evtLoss hq heq⟩
  | .evtPfx (.recv c y) k, _, _, hc => by
      obtain ⟨v, q', hq⟩ := hc
      exact ⟨_, _, .evtRecv hq⟩
  | .guard b ρ, hg, hm, hc => by
      obtain ⟨hb, hcρ⟩ := hc
      obtain ⟨l, ⟨ρ', σ', γ'⟩, hstep⟩ := localTr_of_canStep ρ hg hm hcρ
      exact ⟨_, _, .guardT hb hstep⟩
  | .extChoice ρ₁ ρ₂, hg, hm, hc => by
      rcases hc with hc₁ | hc₂
      · obtain ⟨l, ⟨ρ', σ', γ'⟩, hstep⟩ := localTr_of_canStep ρ₁ hg.1 hm.1 hc₁
        exact ⟨_, _, .extL hstep⟩
      · obtain ⟨l, ⟨ρ', σ', γ'⟩, hstep⟩ := localTr_of_canStep ρ₂ hg.2 hm.2 hc₂
        exact ⟨_, _, .extR hstep⟩
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, hg, hm, hc => by
      by_cases hc₁ : canStep N σ γ ρ₁
      · obtain ⟨l, ⟨ρ', σ', γ'⟩, hstep⟩ := localTr_of_canStep ρ₁ hg.1 hm.1 hc₁
        exact ⟨_, _, .extDefaultL hstep⟩
      · by_cases hc₂ : canStep N σ γ ρ₂
        · obtain ⟨l, ⟨ρ', σ', γ'⟩, hstep⟩ := localTr_of_canStep ρ₂ hg.2.1 hm.2.1 hc₂
          exact ⟨_, _, .extDefaultR hstep⟩
        · have hcd : canStep N σ γ ρ_d := by
            rcases hc with h | h | h
            exacts [absurd h hc₁, absurd h hc₂, h]
          obtain ⟨l, ⟨ρ', σ', γ'⟩, hstep⟩ := localTr_of_canStep ρ_d hg.2.2 hm.2.2 hcd
          exact ⟨_, _, .extDefault hc₁ hc₂ hstep⟩
  | .seq ρ₁ ρ₂, hg, hm, hc => by
      rcases hc with hc₁ | ⟨hterm, hc₂⟩
      · obtain ⟨l, ⟨ρ', σ', γ'⟩, hstep⟩ := localTr_of_canStep ρ₁ hg.1 hm.1 hc₁
        exact ⟨_, _, .seqStep hstep⟩
      · obtain ⟨l, ⟨ρ', σ', γ'⟩, hstep⟩ := localTr_of_canStep ρ₂ hg.2 hm.2 hc₂
        exact ⟨_, _, .seqTerm hterm hstep⟩
  | .mu y ρ, hg, hm, hc => by
      obtain ⟨l, ⟨ρ', σ', γ'⟩, hstep⟩ := localTr_of_canStep ρ hg hm.2 hc
      obtain ⟨⟨ρ'', σ'', γ''⟩, hstep'⟩ :=
        localTr_subst_fwd (x := y) (A := .mu y ρ) hstep hg hm.2
      exact ⟨_, _, .muUnfold hstep'⟩

-- ───────────────────────────────────────────────────────────────────
-- §5.3.7  CSLib LTS wrapper
-- ───────────────────────────────────────────────────────────────────

open Cslib in
/-- The llts as a CSLib `LTS`. No `HasTau` instance: the llts has no
    unobservable events at all; τ (and weak transitions) enter only at the
    alts level with its own label type. -/
def localLTS (env : FnEnv) (N : ChanId → ℕ) : LTS LocalState LocalLabel :=
  ⟨LocalTr env N⟩

end CoreFi
