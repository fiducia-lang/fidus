import CoreFi.Syntax
import Cslib.Foundations.Semantics.LTS.Basic

/-!
# §5.3 Local LTS

Local labeled transition system for a single protection domain.

Labels:
  τ         — internal step
  send c v  — async or sync send of value v on channel c
  recv c v  — receive of value v from channel c

Rules (paper Table for local rules):
  Skip (no rule; terminal), Div, Seq-L, Seq-R, Rec, Guard-T,
  Cond-T, Cond-F, Ext-L, Ext-R, Ext-τL, Ext-τR, Ext-Default,
  Evt, Send, Loss (guarded in global), Recv.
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
    - `tau`  — internal step (Div, Seq, Rec, Guard-T, Cond-T/F, …)
    - `evt`  — computation event α ∈ Σ_α (fired by Evt rule; hidden to τ by alts Hide rule)
    - `send` — async or sync channel send ∈ Σ_c
    - `recv` — channel receive ∈ Σ_c -/
inductive LocalLabel : Type where
  | tau                         : LocalLabel
  | evt  (name : Var)           : LocalLabel
  | send (c : ChanId) (v : Val) : LocalLabel
  | recv (c : ChanId) (v : Val) : LocalLabel
  deriving Repr, DecidableEq

/-- A local label is *silent* at the global level: τ (internal) or evt (computation event
    α ∈ Σ_α, hidden by the alts Hide rule before global composition). -/
def LocalLabel.isSilent : LocalLabel → Bool
  | .tau   => true
  | .evt _ => true
  | _      => false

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
  | .skip                      => .skip
  | .div                       => .div
  | .seq ρ₁ ρ₂                 => .seq (substProc x ρ_sub ρ₁) (substProc x ρ_sub ρ₂)
  | .send c e k                => .send c e (substProc x ρ_sub k)
  | .recv c n k                => .recv c n (substProc x ρ_sub k)
  | .guard b ρ                 => .guard b (substProc x ρ_sub ρ)
  | .extChoice ρ₁ ρ₂           => .extChoice (substProc x ρ_sub ρ₁)
                                              (substProc x ρ_sub ρ₂)
  | .extChoiceDefault ρ₁ ρ₂ ρ_d =>
      .extChoiceDefault (substProc x ρ_sub ρ₁)
                        (substProc x ρ_sub ρ₂)
                        (substProc x ρ_sub ρ_d)
  | .cond b ρ₁ ρ₂              => .cond b (substProc x ρ_sub ρ₁) (substProc x ρ_sub ρ₂)
  | .mu y ρ                    => if x == y then .mu y ρ
                                  else .mu y (substProc x ρ_sub ρ)
  | .rvar y                    => if x == y then ρ_sub else .rvar y
  | .evt α k                   => .evt α (substProc x ρ_sub k)

-- ───────────────────────────────────────────────────────────────────
-- §5.3.5  Local transition relation
-- ───────────────────────────────────────────────────────────────────

/-- Local transition relation.
    `LocalTr s α s'` asserts that local state `s` steps to `s'` under label `α`. -/
inductive LocalTr : LocalState → LocalLabel → LocalState → Prop where

  -- ── Divergence ────────────────────────────────────────────────
  /-- Div: Ω loops internally forever. -/
  | divStep {σ} :
      LocalTr ⟨.div, σ⟩ .tau ⟨.div, σ⟩

  -- ── Sequential composition ────────────────────────────────────
  /-- Seq-L: step the left component. -/
  | seqStep {ρ₁ ρ₁' ρ₂ σ σ'} {α} :
      LocalTr ⟨ρ₁, σ⟩ α ⟨ρ₁', σ'⟩ →
      LocalTr ⟨.seq ρ₁ ρ₂, σ⟩ α ⟨.seq ρ₁' ρ₂, σ'⟩

  /-- Seq-R: when left is Skip, advance to right (τ-step). -/
  | seqSkip {ρ₂ σ} :
      LocalTr ⟨.seq .skip ρ₂, σ⟩ .tau ⟨ρ₂, σ⟩

  -- ── Recursion ────────────────────────────────────────────────
  /-- Rec: unfold μX.ρ. -/
  | muUnfold {x ρ σ} :
      LocalTr ⟨.mu x ρ, σ⟩ .tau ⟨substProc x (.mu x ρ) ρ, σ⟩

  -- ── Guard ────────────────────────────────────────────────────
  /-- Guard-T: guard fires τ when expression evaluates to true. -/
  | guardTrue {b ρ σ} (hb : evalBool b σ = true) :
      LocalTr ⟨.guard b ρ, σ⟩ .tau ⟨ρ, σ⟩

  -- (Guard-F: no rule — guarded process blocks when guard is false.)

  -- ── Conditional ──────────────────────────────────────────────
  /-- Cond-T: condition true → take ρ₁. -/
  | condTrue {b ρ₁ ρ₂ σ} (hb : evalBool b σ = true) :
      LocalTr ⟨.cond b ρ₁ ρ₂, σ⟩ .tau ⟨ρ₁, σ⟩

  /-- Cond-F: condition false → take ρ₂. -/
  | condFalse {b ρ₁ ρ₂ σ} (hb : evalBool b σ = false) :
      LocalTr ⟨.cond b ρ₁ ρ₂, σ⟩ .tau ⟨ρ₂, σ⟩

  -- ── External choice ──────────────────────────────────────────
  /-- Ext-L: left branch steps with a visible label. -/
  | extChoiceL {ρ₁ ρ₁' ρ₂ σ σ'} {α} (hvis : α ≠ .tau) :
      LocalTr ⟨ρ₁, σ⟩ α ⟨ρ₁', σ'⟩ →
      LocalTr ⟨.extChoice ρ₁ ρ₂, σ⟩ α ⟨ρ₁', σ'⟩

  /-- Ext-R: right branch steps with a visible label. -/
  | extChoiceR {ρ₁ ρ₂ ρ₂' σ σ'} {α} (hvis : α ≠ .tau) :
      LocalTr ⟨ρ₂, σ⟩ α ⟨ρ₂', σ'⟩ →
      LocalTr ⟨.extChoice ρ₁ ρ₂, σ⟩ α ⟨ρ₂', σ'⟩

  /-- Ext-τL: internal step propagates without resolving choice. -/
  | extTauL {ρ₁ ρ₁' ρ₂ σ σ'} :
      LocalTr ⟨ρ₁, σ⟩ .tau ⟨ρ₁', σ'⟩ →
      LocalTr ⟨.extChoice ρ₁ ρ₂, σ⟩ .tau ⟨.extChoice ρ₁' ρ₂, σ'⟩

  /-- Ext-τR: internal step propagates without resolving choice. -/
  | extTauR {ρ₁ ρ₂ ρ₂' σ σ'} :
      LocalTr ⟨ρ₂, σ⟩ .tau ⟨ρ₂', σ'⟩ →
      LocalTr ⟨.extChoice ρ₁ ρ₂, σ⟩ .tau ⟨.extChoice ρ₁ ρ₂', σ'⟩

  /-- ExtDefault-L: left branch steps with a visible label. -/
  | extDefaultL {ρ₁ ρ₁' ρ₂ ρ_d σ σ'} {α} (hvis : α ≠ .tau) :
      LocalTr ⟨ρ₁, σ⟩ α ⟨ρ₁', σ'⟩ →
      LocalTr ⟨.extChoiceDefault ρ₁ ρ₂ ρ_d, σ⟩ α ⟨ρ₁', σ'⟩

  /-- ExtDefault-R: right branch steps with a visible label. -/
  | extDefaultR {ρ₁ ρ₂ ρ₂' ρ_d σ σ'} {α} (hvis : α ≠ .tau) :
      LocalTr ⟨ρ₂, σ⟩ α ⟨ρ₂', σ'⟩ →
      LocalTr ⟨.extChoiceDefault ρ₁ ρ₂ ρ_d, σ⟩ α ⟨ρ₂', σ'⟩

  /-- ExtDefault-τL: internal step propagates without resolving choice. -/
  | extDefaultTauL {ρ₁ ρ₁' ρ₂ ρ_d σ σ'} :
      LocalTr ⟨ρ₁, σ⟩ .tau ⟨ρ₁', σ'⟩ →
      LocalTr ⟨.extChoiceDefault ρ₁ ρ₂ ρ_d, σ⟩ .tau ⟨.extChoiceDefault ρ₁' ρ₂ ρ_d, σ'⟩

  /-- ExtDefault-τR: internal step propagates without resolving choice. -/
  | extDefaultTauR {ρ₁ ρ₂ ρ₂' ρ_d σ σ'} :
      LocalTr ⟨ρ₂, σ⟩ .tau ⟨ρ₂', σ'⟩ →
      LocalTr ⟨.extChoiceDefault ρ₁ ρ₂ ρ_d, σ⟩ .tau ⟨.extChoiceDefault ρ₁ ρ₂' ρ_d, σ'⟩

  /-- Ext-Default-Fall: fallthrough to ρ_d (τ-step).
      In the paper, this fires only when both branches are stuck (negative premises).
      Lean's kernel does not allow negative self-references in inductive types,
      so the priority semantics (default fires last) is enforced externally
      by well-typedness (Wf3), not by the transition rule itself. -/
  | extDefaultFall {ρ₁ ρ₂ ρ_d σ} :
      LocalTr ⟨.extChoiceDefault ρ₁ ρ₂ ρ_d, σ⟩ .tau ⟨ρ_d, σ⟩

  -- ── Computation event ────────────────────────────────────────
  /-- Evt: execute a computation event, emitting label `α ∈ Σ_α`.
      The Hide rule in the alts construction will re-label this as τ. -/
  | evtStep {α k σ} :
      LocalTr ⟨.evt α k, σ⟩ (.evt α) ⟨k, σ⟩

  -- ── Send / Recv ───────────────────────────────────────────────
  /-- Send: emit value v = ⟦e⟧_σ on channel c. -/
  | sendStep {c e k σ} :
      LocalTr ⟨.send c e k, σ⟩ (.send c (eval e σ)) ⟨k, σ⟩

  /-- Recv: receive value v on channel c; bind to store slot n. -/
  | recvStep {c n k σ} {v : Val} :
      LocalTr ⟨.recv c n k, σ⟩ (.recv c v) ⟨k, storeUpdate σ n v⟩

/-- Multi-step local transition (reflexive transitive closure). -/
inductive LocalTrs : LocalState → List LocalLabel → LocalState → Prop where
  | refl : LocalTrs s [] s
  | step : LocalTr s α s' → LocalTrs s' αs s'' → LocalTrs s (α :: αs) s''

-- ───────────────────────────────────────────────────────────────────
-- CSLib LTS wrapper
-- ───────────────────────────────────────────────────────────────────

open Cslib in
/-- τ-label for the local LTS (required by CSLib's `HasTau` typeclass). -/
instance : HasTau LocalLabel := ⟨.tau⟩

open Cslib in
/-- Local LTS as a CSLib `LTS` structure. -/
def localLTS : LTS LocalState LocalLabel := ⟨LocalTr⟩

end CoreFi
