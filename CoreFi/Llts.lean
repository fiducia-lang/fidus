module

public import CoreFi.Syntax
public import Cslib.Foundations.Semantics.LTS.Basic

/-!
# Local labelled transition system (llts)

The local LTS of one protection domain (paper def:local-automaton,
def:local-store, Tables 1–2).

## Local state

`s_p = ⟨ρ, σ, γ⟩`: process term, local store, channel-buffer view. γ is part
of the local state: Send/Loss/Recv are local rules over γ, lifted to the
global level by Ileave (G-Coh keeps γ_p = Γ|_{C_p}).

## Labels Λ^p = Σ^p ∪ { [b]ℓ }

```
ℓ  ::= α | c!v | c?v             (PrimEvent, the paper's Σ^p)
λ  ::= ℓ | [b]ℓ                  (LocalLabel, the paper's Λ^p)
```

There is no τ and no ✓. Every structural reduction (Seq-Term, Rec, Guard-T)
folds into the first event of its continuation, and termination
is the predicate `terminated`, not an event: `Skip` is a terminal term, Seq
needs no side-condition, and there is no `Stop`. Guard-T produces the guarded
label `[b]·ℓ`; nested guards flatten by conjunction (`gmerge`).

## Quiet states

A local state is exactly one of: it *can step* (`canStep`); it is
*terminated* (`terminated`, successful completion; never both, for a term
whose choices are well-formed, `Metatheory/DeterminismWf.lean`); or it is
*blocked* (a receive on an empty buffer, a send on a sync channel
awaiting its partner), which the global level resolves or, for well-formed
programs, rules out (thm:deadlock-freedom).

## Rules (paper Table 2)

Div, Evt, Send, Loss, Recv, Guard-T, ExtL, ExtR, Seq, Seq-Term, Rec. Sync
channels have no local rule: the local Send/Loss/Recv rules require
`c ∈ dom(γ)` and γ ranges over async channels only, so rendezvous is left to
G-Sync.

There is no `default` choice, and so no Ext-Default and its negative
premises: as fic desugars it, a `default` branch is the branch guarded by
the negation of the other branches' guards.

## Parameters

`env : FnEnv` gives meaning to external functions (Evt-Call); `N : ChanId → ℕ`
is the buffer bound (`Program.capacity`).

## Enabledness and termination

Enabledness (`canStep`) and termination (`terminated`) are computed by
structural descent on the term, sound under guarded recursion. A choice has
terminated when one of its branches has: a branch need not begin with an
event, and `[b] Skip` is the branch fic makes of a `default Skip`.
`canStep_of_localTr` and `localTr_of_canStep` relate `canStep` to `LocalTr`.
-/

@[expose] public section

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

/-- The name of Ω's designated computation event `hang ∈ Σ_α` (rule Div); the
    one spelling, which the head function and the Ccfg edge reuse. -/
abbrev hangName : Var := "hang"

/-- The paper's label set Λ^p = Σ^p ∪ { [b]ℓ }: plain or guard-annotated events.
    The guard is an execution-time constraint, not a distinct observable
    the global composition lifts `[b]ℓ` as `ℓ` (`liftLabel`, `Glts.lean`). -/
inductive LocalLabel : Type where
  | evt  (ℓ : PrimEvent)             : LocalLabel
  | gevt (b : BExpr) (ℓ : PrimEvent) : LocalLabel
  deriving DecidableEq, Repr

/-- The underlying event of a label. -/
def LocalLabel.base : LocalLabel → PrimEvent
  | .evt ℓ    => ℓ
  | .gevt _ ℓ => ℓ

/-- Guard merge `[b]·ℓ` (paper §5.3 ¶Notation): annotate, flattening nested
    guards by conjunction — `[b]·ℓ = [b]ℓ`, `[b]·([b']ℓ₀) = [b∧b']ℓ₀`. -/
def gmerge (b : BExpr) : LocalLabel → LocalLabel
  | .evt ℓ     => .gevt b ℓ
  | .gevt b' ℓ => .gevt (.and b b') ℓ

/-- Guard merge does not change the base event. -/
@[simp] theorem gmerge_base (b : BExpr) (l : LocalLabel) :
    (gmerge b l).base = l.base := by
  cases l <;> rfl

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
  | .mu x ρ                      => ρ.closedUnder x ∧ ρ.musClosed

-- ───────────────────────────────────────────────────────────────────
-- §5.3.5  Enabledness and termination (by structural descent)
-- ───────────────────────────────────────────────────────────────────

mutual

/-- `canStep N σ γ ρ`: ρ has an enabled transition in `(σ, γ)`.
    Computed by structural descent on the term; the `mu` case descends into
    the body without
    unfolding, sound for guarded recursion (`recGuarded`); see
    `canStep_of_localTr` and `localTr_of_canStep`. -/
def canStep (N : ChanId → ℕ) (σ : LocalStore) (γ : ChanView) : Proc → Prop
  | .skip     => False
  | .div      => True
  | .rvar _   => False
  | .evtPfx (.comp _ _) _ => True
  | .evtPfx (.send c _) _ => ∃ q, γ.lookup c = some q ∧ q.length ≤ N c
  | .evtPfx (.recv c _) _ => ∃ v q', γ.lookup c = some (v :: q')
  | .guard b ρ => b.eval σ γ = true ∧ canStep N σ γ ρ
  | .extChoice ρ₁ ρ₂ => canStep N σ γ ρ₁ ∨ canStep N σ γ ρ₂
  | .seq ρ₁ ρ₂ => canStep N σ γ ρ₁ ∨ (terminated N σ γ ρ₁ ∧ canStep N σ γ ρ₂)
  | .mu _ ρ => canStep N σ γ ρ

/-- `terminated N σ γ ρ`: ρ has *successfully finished* in `(σ, γ)`. It
    depends on the state: `[b] Skip` is terminated when `b` holds, and a
    choice when one of its branches is. -/
def terminated (N : ChanId → ℕ) (σ : LocalStore) (γ : ChanView) : Proc → Prop
  | .skip     => True
  | .div      => False
  | .rvar _   => False
  | .evtPfx _ _ => False
  | .guard b ρ => b.eval σ γ = true ∧ terminated N σ γ ρ
  | .extChoice ρ₁ ρ₂ => terminated N σ γ ρ₁ ∨ terminated N σ γ ρ₂
  | .seq ρ₁ ρ₂ => terminated N σ γ ρ₁ ∧ terminated N σ γ ρ₂
  | .mu _ ρ => terminated N σ γ ρ

end

/-- **A term that acts is never terminated**, in any store and buffers. -/
theorem Proc.acts.not_terminated {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView} :
    ∀ {ρ : Proc}, ρ.acts → ¬ terminated N σ γ ρ
  | .skip, h | .rvar _, h => h.elim
  | .div, _ | .evtPfx _ _, _ => fun h => h
  | .guard _ ρ, h => fun ht => Proc.acts.not_terminated (ρ := ρ) h ht.2
  | .seq ρ₁ ρ₂, h => fun ht =>
      h.elim (fun h₁ => Proc.acts.not_terminated (ρ := ρ₁) h₁ ht.1)
        (fun h₂ => Proc.acts.not_terminated (ρ := ρ₂) h₂ ht.2)
  | .extChoice ρ₁ ρ₂, h => fun ht =>
      ht.elim (Proc.acts.not_terminated (ρ := ρ₁) h.1) (Proc.acts.not_terminated (ρ := ρ₂) h.2)
  | .mu _ ρ, h => Proc.acts.not_terminated (ρ := ρ) h

/-- Termination reads the guards, which read the store alone. -/
theorem terminated_view {N : ChanId → ℕ} {σ : LocalStore} (γ γ' : ChanView) :
    ∀ ρ : Proc, terminated N σ γ ρ ↔ terminated N σ γ' ρ
  | .skip | .div | .rvar _ | .evtPfx _ _ => Iff.rfl
  | .guard b ρ => and_congr (by rw [BExpr.eval_view σ γ γ' b]) (terminated_view γ γ' ρ)
  | .extChoice ρ₁ ρ₂ => or_congr (terminated_view γ γ' ρ₁) (terminated_view γ γ' ρ₂)
  | .seq ρ₁ ρ₂ => and_congr (terminated_view γ γ' ρ₁) (terminated_view γ γ' ρ₂)
  | .mu _ ρ => terminated_view γ γ' ρ

/-- Once the left side of a `;` has finished, the right side is guarded. -/
theorem Proc.recGuarded.right {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView}
    {ρ₁ ρ₂ : Proc} (hg : (Proc.seq ρ₁ ρ₂).recGuarded) (ht : terminated N σ γ ρ₁) :
    ρ₂.recGuarded :=
  hg.2.resolve_right fun h => h.1.not_terminated ht

-- ───────────────────────────────────────────────────────────────────
-- §5.3.6  Local transition relation (paper Table 2)
-- ───────────────────────────────────────────────────────────────────

/-- Local transition relation (paper Table 2).
    `LocalTr env N s λ s'` asserts that local state `s` steps to `s'` under
    label `λ ∈ Λ^p`. `Skip` has no rule (terminal; `terminated` holds of
    it). -/
inductive LocalTr (env : FnEnv) (N : ChanId → ℕ) :
    LocalState → LocalLabel → LocalState → Prop where

  -- ── Divergence ────────────────────────────────────────────────
  /-- Div: Ω emits the designated computation event `hang ∈ Σ_α` and spins. -/
  | divStep {σ γ} :
      LocalTr env N ⟨.div, σ, γ⟩ (.evt (.comp hangName)) ⟨.div, σ, γ⟩

  -- ── Event prefixing ───────────────────────────────────────────
  /-- Evt: execute the event block atomically; `effect(α, σ, γ) = σ'`. -/
  | evtComp {a blk k σ γ} :
      LocalTr env N ⟨.evtPfx (.comp a blk) k, σ, γ⟩ (.evt (.comp a))
        ⟨k, Block.effect env blk σ γ, γ⟩

  /-- Send (async, `|γ(c)| < N_c`): evaluate `e` and enqueue. -/
  | evtSend {c e k σ γ q} (hq : γ.lookup c = some q) (hlt : q.length < N c) :
      LocalTr env N ⟨.evtPfx (.send c e) k, σ, γ⟩ (.evt (.send c (e.eval σ γ)))
        ⟨k, σ, γ.insert c (q ++ [e.eval σ γ])⟩

  /-- Loss (async, `|γ(c)| = N_c`): the value is dropped silently and the
      sender advances — same label as Send, buffer unchanged (MicroKit lossy). -/
  | evtLoss {c e k σ γ q} (hq : γ.lookup c = some q) (hfull : q.length = N c) :
      LocalTr env N ⟨.evtPfx (.send c e) k, σ, γ⟩ (.evt (.send c (e.eval σ γ)))
        ⟨k, σ, γ⟩

  /-- Recv (async, `γ(c) = v · q'`): dequeue the head and bind it to slot `x`.
      An empty buffer has no enabled transition — receive genuinely blocks. -/
  | evtRecv {c x k σ γ v q'} (hq : γ.lookup c = some (v :: q')) :
      LocalTr env N ⟨.evtPfx (.recv c x) k, σ, γ⟩ (.evt (.recv c v))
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
  /-- ExtL: the first event from the left branch resolves the choice. -/
  | extL {ρ₁ ρ₁' ρ₂ σ σ' γ γ'} {l} :
      LocalTr env N ⟨ρ₁, σ, γ⟩ l ⟨ρ₁', σ', γ'⟩ →
      LocalTr env N ⟨.extChoice ρ₁ ρ₂, σ, γ⟩ l ⟨ρ₁', σ', γ'⟩

  /-- ExtR: the first event from the right branch resolves the choice. -/
  | extR {ρ₁ ρ₂ ρ₂' σ σ' γ γ'} {l} :
      LocalTr env N ⟨ρ₂, σ, γ⟩ l ⟨ρ₂', σ', γ'⟩ →
      LocalTr env N ⟨.extChoice ρ₁ ρ₂, σ, γ⟩ l ⟨ρ₂', σ', γ'⟩

  -- ── Sequential composition ────────────────────────────────────
  /-- Seq: run the left process. -/
  | seqStep {ρ₁ ρ₁' ρ₂ σ σ' γ γ'} {l}
      (hstep : LocalTr env N ⟨ρ₁, σ, γ⟩ l ⟨ρ₁', σ', γ'⟩) :
      LocalTr env N ⟨.seq ρ₁ ρ₂, σ, γ⟩ l ⟨.seq ρ₁' ρ₂, σ', γ'⟩

  /-- Seq-Term: when the left process has successfully finished (`terminated`,
      not a syntactic `Skip` match), fire the first event of ρ₂ directly —
      structural reduction, no intermediate step. Disjoint from Seq for a
      term whose choices are well-formed (`terminated_no_localTr`). -/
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

/-- Substitution keeps a term acting: it replaces variables, which do not act. -/
theorem Proc.acts.subst {x : Var} {A : Proc} : ∀ {ρ : Proc}, ρ.acts → (substProc x A ρ).acts
  | .skip, h | .rvar _, h => h.elim
  | .div, _ | .evtPfx _ _, _ => trivial
  | .guard _ ρ, h => Proc.acts.subst (ρ := ρ) h
  | .seq ρ₁ ρ₂, h => h.imp (Proc.acts.subst (ρ := ρ₁)) (Proc.acts.subst (ρ := ρ₂))
  | .extChoice ρ₁ ρ₂, h => ⟨Proc.acts.subst (ρ := ρ₁) h.1, Proc.acts.subst (ρ := ρ₂) h.2⟩
  | .mu y ρ, h => by
      simp only [substProc]
      split
      · exact h
      · exact Proc.acts.subst (ρ := ρ) h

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
  | seq ρ1 ρ2 ih1 ih2 =>
      intro hg
      refine ⟨ih1 hg.1, hg.2.imp ih2 fun ⟨ha, hr⟩ => ⟨ha.subst, fun y => ?_⟩⟩
      cases ρ2 with
      | rvar z => exact absurd rfl (hr z)
      | mu z ρ => simp only [substProc]; split <;> simp
      | _ => simp [substProc]
  | extChoice ρ1 ρ2 ih1 ih2 => intro hg; exact ⟨ih1 hg.1, ih2 hg.2⟩
  | mu y ρ' ih =>
      intro hg
      by_cases hxy : x = y
      · subst hxy; simpa [substProc] using hg
      · have hbeq : ¬ (x == y) := by simpa [beq_iff_eq] using hxy
        show (substProc x ρsub (.mu y ρ')).recGuarded
        rw [substProc, ite_eq_right hbeq]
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
      rcases hg.2 with hg2 | ⟨hact, -⟩
      swap
      · -- The left side never finishes: the right side is never read.
        have h1 : ¬ terminated N σ γ ρ1 := hact.not_terminated
        refine ⟨?_, ?_⟩
        · show (canStep N σ γ (substProc x ρsub ρ1) ∨
              (terminated N σ γ (substProc x ρsub ρ1) ∧ canStep N σ γ (substProc x ρsub ρ2)))
            = (canStep N σ γ ρ1 ∨ (terminated N σ γ ρ1 ∧ canStep N σ γ ρ2))
          rw [hc1, ht1]
          simp [h1]
        · show (terminated N σ γ (substProc x ρsub ρ1) ∧ terminated N σ γ (substProc x ρsub ρ2))
            = (terminated N σ γ ρ1 ∧ terminated N σ γ ρ2)
          rw [ht1]
          simp [h1]
      obtain ⟨hc2, ht2⟩ := ih2 hg2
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
      obtain ⟨hc1, ht1⟩ := ih1 hg.1
      obtain ⟨hc2, ht2⟩ := ih2 hg.2
      refine ⟨?_, ?_⟩
      · show (canStep N σ γ (substProc x ρsub ρ1) ∨ canStep N σ γ (substProc x ρsub ρ2))
          = (canStep N σ γ ρ1 ∨ canStep N σ γ ρ2)
        rw [hc1, hc2]
      · show (terminated N σ γ (substProc x ρsub ρ1) ∨ terminated N σ γ (substProc x ρsub ρ2))
          = (terminated N σ γ ρ1 ∨ terminated N σ γ ρ2)
        rw [ht1, ht2]
  | mu y ρ' ih =>
      intro hg
      by_cases hxy : x = y
      · subst hxy; simp [substProc]
      · have hbeq : ¬ (x == y) := by simpa [beq_iff_eq] using hxy
        obtain ⟨hc, ht⟩ := ih hg
        simp only [substProc, ite_eq_right hbeq]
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
    `canStep`. (The converse, enabledness yields a step, is
    `localTr_of_canStep` below.) The `mu` case uses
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
  | seqStep _ ih => intro hg; exact Or.inl (ih hg.1)
  | seqTerm hterm _ ih => intro hg; exact Or.inr ⟨hterm, ih (hg.right hterm)⟩
  | @muUnfold x ρ ρ' σ σ' γ γ' l hstep ih =>
      intro hg
      have hg' : ρ.recGuarded := hg
      have := ih (recGuarded_subst ρ hg')
      rwa [canStep_subst hg'] at this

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
  | seqStep _ ih =>
      intro hg hm
      obtain ⟨⟨ρ', σ', γ'⟩, hstep'⟩ := ih hg.1 hm.1
      exact ⟨_, .seqStep hstep'⟩
  | seqTerm hterm _ ih =>
      intro hg hm
      obtain ⟨⟨ρ', σ', γ'⟩, hstep'⟩ := ih (hg.right hterm) hm.2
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
  | .seq ρ₁ ρ₂, hg, hm, hc => by
      rcases hc with hc₁ | ⟨hterm, hc₂⟩
      · obtain ⟨l, ⟨ρ', σ', γ'⟩, hstep⟩ := localTr_of_canStep ρ₁ hg.1 hm.1 hc₁
        exact ⟨_, _, .seqStep hstep⟩
      · obtain ⟨l, ⟨ρ', σ', γ'⟩, hstep⟩ := localTr_of_canStep ρ₂ (hg.right hterm) hm.2 hc₂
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
    unobservable events at all. -/
def localLTS (env : FnEnv) (N : ChanId → ℕ) : LTS LocalState LocalLabel :=
  ⟨LocalTr env N⟩

-- ───────────────────────────────────────────────────────────────────
-- What does not read the buffers; `Skip`
-- ───────────────────────────────────────────────────────────────────

/-- **A send keeps its step, whatever the buffers.** A term that sends `v` on
    `c` sends `v` on `c` over any buffers that hold `c`'s, its step a Send or
    a Loss as `c`'s buffer has room or not. -/
theorem localTr_send_view {env : FnEnv} {N : ChanId → ℕ} {s s' : LocalState} {l : LocalLabel} (h : LocalTr env N s l s')
    {c : ChanId} {v : Val} (hl : l.base = .send c v) {δ : ChanView} {q : List Val}
    (hq : δ.lookup c = some q) (hle : q.length ≤ N c) :
    ∃ l' s'', LocalTr env N ⟨s.proc, s.store, δ⟩ l' s'' ∧ l'.base = .send c v := by
  induction h with
  | divStep | evtComp | evtRecv _ => simp [LocalLabel.base] at hl
  | @evtSend c₀ e k σ γ q₀ _ _ | @evtLoss c₀ e k σ γ q₀ _ _ =>
    simp only [LocalLabel.base, PrimEvent.send.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    rw [Expr.eval_view σ γ δ]
    rcases hle.lt_or_eq with hlt | heq
    · exact ⟨_, _, .evtSend hq hlt, rfl⟩
    · exact ⟨_, _, .evtLoss hq heq, rfl⟩
  | @guardT b ρ ρ' σ σ' γ γ' l hb _ ih =>
    obtain ⟨l', ⟨_, _, _⟩, h', hl'⟩ := ih (by rwa [gmerge_base] at hl)
    exact ⟨_, _, .guardT (by rwa [BExpr.eval_view σ δ γ]) h', by rw [gmerge_base, hl']⟩
  | extL _ ih =>
    obtain ⟨l', ⟨_, _, _⟩, h', hl'⟩ := ih hl
    exact ⟨_, _, .extL h', hl'⟩
  | extR _ ih =>
    obtain ⟨l', ⟨_, _, _⟩, h', hl'⟩ := ih hl
    exact ⟨_, _, .extR h', hl'⟩
  | seqStep _ ih =>
    obtain ⟨l', ⟨_, _, _⟩, h', hl'⟩ := ih hl
    exact ⟨_, _, .seqStep h', hl'⟩
  | @seqTerm ρ₁ ρ₂ ρ₂' σ σ' γ γ' l hterm _ ih =>
    obtain ⟨l', ⟨_, _, _⟩, h', hl'⟩ := ih hl
    exact ⟨_, _, .seqTerm ((terminated_view γ δ ρ₁).mp hterm) h', hl'⟩
  | muUnfold _ ih =>
    obtain ⟨l', ⟨_, _, _⟩, h', hl'⟩ := ih hl
    exact ⟨_, _, .muUnfold h', hl'⟩

/-- `Skip` has no local transition (it is terminal — no rule matches it). -/
theorem skip_no_localTr {env : FnEnv} {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView}
    {l : LocalLabel} {s' : LocalState} (h : LocalTr env N ⟨.skip, σ, γ⟩ l s') : False := by
  cases h

-- ───────────────────────────────────────────────────────────────────
-- What a step does to the buffers
-- ───────────────────────────────────────────────────────────────────

/-- **What a local step does to the buffers, by its event**: a computation
    event leaves them; a send on `c` appends its value where `c`'s buffer has
    room and leaves them where it is full; a receive on `c` takes the first
    value of `c`'s buffer. The one induction on the llts's rules that reads
    the buffers: what `preservation`, the notifications and the ring say of
    a step are its cases. -/
theorem localTr_view {env : FnEnv} {N : ChanId → ℕ} {s s' : LocalState} {l : LocalLabel}
    (h : LocalTr env N s l s') :
    (∃ a, l.base = .comp a ∧ s'.view = s.view) ∨
    (∃ c v q, l.base = .send c v ∧ s.view.lookup c = some q ∧
      ((q.length < N c ∧ s'.view = s.view.insert c (q ++ [v])) ∨
       (q.length = N c ∧ s'.view = s.view))) ∨
    (∃ c v q', l.base = .recv c v ∧ s.view.lookup c = some (v :: q') ∧
      s'.view = s.view.insert c q') := by
  induction h with
  | divStep | evtComp => exact .inl ⟨_, rfl, rfl⟩
  | evtSend hq hlt => exact .inr (.inl ⟨_, _, _, rfl, hq, .inl ⟨hlt, rfl⟩⟩)
  | evtLoss hq hfull => exact .inr (.inl ⟨_, _, _, rfl, hq, .inr ⟨hfull, rfl⟩⟩)
  | evtRecv hq => exact .inr (.inr ⟨_, _, _, rfl, hq, rfl⟩)
  | guardT _ _ ih => rw [gmerge_base]; exact ih
  | extL _ ih | extR _ ih | seqStep _ ih | seqTerm _ _ ih | muUnfold _ ih => exact ih

end CoreFi
