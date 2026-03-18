import CoreFi.Syntax
import Cslib.Foundations.Semantics.LTS.Basic

/-!
# §5.3 Local LTS

Local labeled transition system for a single protection domain.

## Labels (Σ_p) — **τ ∉ Σ_p**

  α         — computation event α ∈ Σ_α (Prefix-Comp, Div; hidden to τ at alts level)
  send c v  — async or sync send of value v on channel c
  recv c v  — receive of value v from channel c

**No local rule produces τ.**  All structural reductions (Seq-Skip, Rec, Guard-T,
Ext-Default-Fall) combine the structural step with the first event of the continuation.
τ only appears at the alts level when comp events are hidden by the Hide rule.

## Rules (paper Table 2)

  Skip (no rule; terminal), Div, Seq, Seq-Skip, Rec, Guard-T,
  Ext-L, Ext-R,
  ExtDefault-L, ExtDefault-R, ExtDefault-Fall,
  Prefix-Comp, Prefix-Send, Prefix-Recv.
-/

namespace CoreFi

-- ───────────────────────────────────────────────────────────────────
-- §5.3.1  Local state  s_p = ⟨ρ_p, σ_p⟩
-- ───────────────────────────────────────────────────────────────────

/-- Local state of PD p at the global level (γ_p subsumed by Γ). -/
structure LocalState where
  proc  : Proc        -- current process term ρ_p
  store : LocalStore  -- local store σ_p : ℕ → Val

/-- Initial local state. -/
def LocalState.init (ρ₀ : Proc) (σ₀ : LocalStore) : LocalState := ⟨ρ₀, σ₀⟩

-- ───────────────────────────────────────────────────────────────────
-- §5.3.2  Local transition labels
-- ───────────────────────────────────────────────────────────────────

/-- Label for local transitions.
    - `tau`  — **not produced by any local rule** (τ ∉ Σ_p); retained in the type
              for alts-level compatibility (Hide rule maps comp → tau)
    - `comp` — computation event α ∈ Σ_α (Prefix-Comp, Div; hidden to τ at alts level)
    - `send` — async or sync channel send ∈ Σ_c
    - `recv` — channel receive ∈ Σ_c -/
inductive LocalLabel : Type where
  | tau                         : LocalLabel
  | comp (name : Var)           : LocalLabel
  | send (c : ChanId) (v : Val) : LocalLabel
  | recv (c : ChanId) (v : Val) : LocalLabel
  deriving Repr, DecidableEq

-- ───────────────────────────────────────────────────────────────────
-- §5.3.3  Expression evaluation
-- ───────────────────────────────────────────────────────────────────

/-- Evaluate an expression in a local store. -/
def eval (e : Expr) (σ : LocalStore) : Val := e σ

/-- Evaluate a boolean guard: non-empty string = true. -/
def evalBool (e : Expr) (σ : LocalStore) : Bool := eval e σ ≠ ""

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

-- ───────────────────────────────────────────────────────────────────
-- §5.3.5  Local transition relation
-- ───────────────────────────────────────────────────────────────────

/-- Local transition relation.
    `LocalTr s α s'` asserts that local state `s` steps to `s'` under label `α`. -/
inductive LocalTr : LocalState → LocalLabel → LocalState → Prop where

  -- ── Divergence ────────────────────────────────────────────────
  /-- Div: Ω emits a `comp "hang"` event — a computation event that calls the
      kernel's init-loop function. Hidden to τ at the alts level by the Hide rule. -/
  | divStep {σ} :
      LocalTr ⟨.div, σ⟩ (.comp "hang") ⟨.div, σ⟩

  -- ── Sequential composition ────────────────────────────────────
  /-- Seq-L: step the left component. -/
  | seqStep {ρ₁ ρ₁' ρ₂ σ σ'} {α} :
      LocalTr ⟨ρ₁, σ⟩ α ⟨ρ₁', σ'⟩ →
      LocalTr ⟨.seq ρ₁ ρ₂, σ⟩ α ⟨.seq ρ₁' ρ₂, σ'⟩

  /-- Seq-Skip: when left is Skip, `skip ; ρ₂` behaves directly as `ρ₂`.
      Structural reduction — no intermediate τ-step. The label α comes from ρ₂. -/
  | seqSkip {ρ₂ ρ₂' σ σ'} {α} :
      LocalTr ⟨ρ₂, σ⟩ α ⟨ρ₂', σ'⟩ →
      LocalTr ⟨.seq .skip ρ₂, σ⟩ α ⟨ρ₂', σ'⟩

  -- ── Recursion ────────────────────────────────────────────────
  /-- Rec: structural unfolding — substitutes the body and fires the first event
      of the unfolded process in a single step.  No intermediate τ. -/
  | muUnfold {x ρ ρ' σ σ'} {α} :
      LocalTr ⟨substProc x (.mu x ρ) ρ, σ⟩ α ⟨ρ', σ'⟩ →
      LocalTr ⟨.mu x ρ, σ⟩ α ⟨ρ', σ'⟩

  -- ── Guard ────────────────────────────────────────────────────
  /-- Guard-T: structural — evaluates the guard and fires the first event of ρ
      in a single step. No intermediate τ. Label ℓ comes from ρ's first step. -/
  | guardTrue {b ρ ρ' σ σ'} {α} (hb : evalBool b σ = true) :
      LocalTr ⟨ρ, σ⟩ α ⟨ρ', σ'⟩ →
      LocalTr ⟨.guard b ρ, σ⟩ α ⟨ρ', σ'⟩

  -- (Guard-F: no rule — guarded process blocks when guard is false.)

  -- ── External choice ──────────────────────────────────────────
  /-- Ext-L: left branch resolves the choice.
      No `ℓ ≠ τ` side-condition needed: τ ∉ Σ_p (no local rule produces τ). -/
  | extChoiceL {ρ₁ ρ₁' ρ₂ σ σ'} {α} :
      LocalTr ⟨ρ₁, σ⟩ α ⟨ρ₁', σ'⟩ →
      LocalTr ⟨.extChoice ρ₁ ρ₂, σ⟩ α ⟨ρ₁', σ'⟩

  /-- Ext-R: right branch resolves the choice. -/
  | extChoiceR {ρ₁ ρ₂ ρ₂' σ σ'} {α} :
      LocalTr ⟨ρ₂, σ⟩ α ⟨ρ₂', σ'⟩ →
      LocalTr ⟨.extChoice ρ₁ ρ₂, σ⟩ α ⟨ρ₂', σ'⟩

  /-- ExtDefault-L: left branch resolves the default choice. -/
  | extDefaultL {ρ₁ ρ₁' ρ₂ ρ_d σ σ'} {α} :
      LocalTr ⟨ρ₁, σ⟩ α ⟨ρ₁', σ'⟩ →
      LocalTr ⟨.extChoiceDefault ρ₁ ρ₂ ρ_d, σ⟩ α ⟨ρ₁', σ'⟩

  /-- ExtDefault-R: right branch resolves the default choice. -/
  | extDefaultR {ρ₁ ρ₂ ρ₂' ρ_d σ σ'} {α} :
      LocalTr ⟨ρ₂, σ⟩ α ⟨ρ₂', σ'⟩ →
      LocalTr ⟨.extChoiceDefault ρ₁ ρ₂ ρ_d, σ⟩ α ⟨ρ₂', σ'⟩

  /-- Ext-Default-Fall: structural fallthrough to ρ_d when both branches are stuck.
      Fires the first event of ρ_d directly (no intermediate τ).
      Negative premises enforced externally by Wf3. -/
  | extDefaultFall {ρ₁ ρ₂ ρ_d ρ_d' σ σ'} {α} :
      LocalTr ⟨ρ_d, σ⟩ α ⟨ρ_d', σ'⟩ →
      LocalTr ⟨.extChoiceDefault ρ₁ ρ₂ ρ_d, σ⟩ α ⟨ρ_d', σ'⟩

  -- ── Event prefixing ───────────────────────────────────────────
  /-- Prefix-Comp: execute a computation event α, emitting label `α ∈ Σ_α`.
      The Hide rule in the alts construction will re-label this as τ. -/
  | evtPfxComp {α k σ} :
      LocalTr ⟨.evtPfx (.comp α) k, σ⟩ (.comp α) ⟨k, σ⟩

  /-- Prefix-Send: emit value v = ⟦e⟧_σ on channel c. -/
  | evtPfxSend {c e k σ} :
      LocalTr ⟨.evtPfx (.send c e) k, σ⟩ (.send c (eval e σ)) ⟨k, σ⟩

  /-- Prefix-Recv: receive value v on channel c; bind to store slot n. -/
  | evtPfxRecv {c n k σ} {v : Val} :
      LocalTr ⟨.evtPfx (.recv c n) k, σ⟩ (.recv c v) ⟨k, storeUpdate σ n v⟩

-- ───────────────────────────────────────────────────────────────────
-- §5.3.6  CSLib LTS wrapper
-- ───────────────────────────────────────────────────────────────────

open Cslib in
/-- τ-label for the local LTS (required by CSLib's `HasTau` typeclass). -/
instance : HasTau LocalLabel := ⟨.tau⟩

open Cslib in
/-- Local LTS as a CSLib `LTS` structure. -/
def localLTS : LTS LocalState LocalLabel := ⟨LocalTr⟩

end CoreFi
