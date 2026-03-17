import CoreFi.Syntax
import CoreFi.GlobalSem
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation

/-!
# §6 Well-Typedness (Wf1–Wf3)

Unique endpoints are guaranteed by construction:
Chan-Async requires p₁ ≠ p₂; Chan-Sync requires p₁.pri < p₂.pri.

Wf1 (channel engagement): For each recursive loop μX.ρ involving async channel c,
  the sender's loop body has ≥1 send on c, receiver's body has ≥1 recv on c.
  Rationale: embedded systems run forever; static total counts are meaningless.

Wf3 (guard partition): Three parts:
  1. No standalone guards: Proc.guard b ρ only in extChoice branches, never alone.
  2. Branch disjointness: Two branches with same first channel event have mutually exclusive guards.
  3. Exhaustiveness: For plain guarded choices, guards cover all states.
-/

namespace CoreFi

-- ── Wf1: Channel engagement (recursive loops) ───────────────────────

/-- Extract the body of a top-level recursive binding μX.ρ. -/
def loopBody : Proc → Option Proc
  | .mu _ ρ => some ρ
  | _       => none

def countSends (c : ChanId) : Proc → ℕ
  | .skip | .div | .rvar _ => 0
  | .seq ρ₁ ρ₂             => countSends c ρ₁ + countSends c ρ₂
  | .send c' _ k            => (if c' == c then 1 else 0) + countSends c k
  | .recv _ _ k             => countSends c k
  | .guard _ ρ              => countSends c ρ
  | .extChoice ρ₁ ρ₂        => countSends c ρ₁ + countSends c ρ₂
  | .extChoiceDefault ρ₁ ρ₂ ρ_d => countSends c ρ₁ + countSends c ρ₂ + countSends c ρ_d
  | .cond _ ρ₁ ρ₂           => countSends c ρ₁ + countSends c ρ₂
  | .mu _ ρ                 => countSends c ρ
  | .evt _ k                => countSends c k

def countRecvs (c : ChanId) : Proc → ℕ
  | .skip | .div | .rvar _ => 0
  | .seq ρ₁ ρ₂             => countRecvs c ρ₁ + countRecvs c ρ₂
  | .send _ _ k             => countRecvs c k
  | .recv c' _ k            => (if c' == c then 1 else 0) + countRecvs c k
  | .guard _ ρ              => countRecvs c ρ
  | .extChoice ρ₁ ρ₂        => countRecvs c ρ₁ + countRecvs c ρ₂
  | .extChoiceDefault ρ₁ ρ₂ ρ_d => countRecvs c ρ₁ + countRecvs c ρ₂ + countRecvs c ρ_d
  | .cond _ ρ₁ ρ₂           => countRecvs c ρ₁ + countRecvs c ρ₂
  | .mu _ ρ                 => countRecvs c ρ
  | .evt _ k                => countRecvs c k

/-- Wf1: Channel engagement in loops.
    For each async channel c with sender s and receiver r:
      • If s's entry process is μX.ρ_s, then ρ_s must have ≥1 send on c.
      • If r's entry process is μX.ρ_r, then ρ_r must have ≥1 recv on c.
      • Buffer capacity N(c) ≥ 1.
    For sync channels, same engagement requirement. -/
def Wf1 (prog : Program) (N : CapacityFn) : Prop :=
  ∀ c : ChanId, ∀ ch : Chan, prog.chanDecl.lookup c = some ch →
    let sInit := (prog.pdDecl.lookup ch.sender).map (·.init) |>.getD .skip
    let rInit := (prog.pdDecl.lookup ch.receiver).map (·.init) |>.getD .skip
    (∀ ρ_s, loopBody sInit = some ρ_s → 0 < countSends c ρ_s) ∧
    (∀ ρ_r, loopBody rInit = some ρ_r → 0 < countRecvs c ρ_r) ∧
    (c ∈ prog.asyncChans → 1 ≤ N c)

-- ── Wf2: Acyclic dependency (async channels only) ───────────────────

/-- Dependency edge: receiver → sender (async channels only).
    Sync channels are excluded: priority ordering prevents sync cycles. -/
def depEdge (prog : Program) (p q : PDId) : Prop :=
  ∃ c ∈ prog.asyncChans,
    match prog.chanDecl.lookup c with
    | some ch => p == ch.receiver && q == ch.sender
    | none    => false

/-- Wf2: async dependency graph is acyclic. -/
def Wf2 (prog : Program) : Prop :=
  ∀ p, ¬ Relation.TransGen (depEdge prog) p p

-- ── Wf3: Guard partition ────────────────────────────────────────────

/-- First channel event of a process, if any: (ChanId, direction).
    Direction: true = send, false = recv. -/
def firstChanEvent : Proc → Option (ChanId × Bool)
  | .skip | .div | .rvar _ => none
  | .seq ρ₁ ρ₂             => firstChanEvent ρ₁ |>.orElse (fun _ => firstChanEvent ρ₂)
  | .send c _ _            => some (c, true)
  | .recv c _ _            => some (c, false)
  | .guard _ ρ             => firstChanEvent ρ
  | .extChoice ρ₁ ρ₂       => firstChanEvent ρ₁ |>.orElse (fun _ => firstChanEvent ρ₂)
  | .extChoiceDefault ρ₁ ρ₂ _ => firstChanEvent ρ₁ |>.orElse (fun _ => firstChanEvent ρ₂)
  | .cond _ ρ₁ ρ₂          => firstChanEvent ρ₁ |>.orElse (fun _ => firstChanEvent ρ₂)
  | .mu _ ρ                => firstChanEvent ρ
  | .evt _ ρ               => firstChanEvent ρ

/-- Wf3-Part1: No standalone guards. Proc.guard b ρ only appears as branches of extChoice. -/
def noStandaloneGuard : Proc → Prop
  | .guard b ρ             => false
  | .skip | .div | .rvar _ => true
  | .seq ρ₁ ρ₂             => noStandaloneGuard ρ₁ ∧ noStandaloneGuard ρ₂
  | .send _ _ k            => noStandaloneGuard k
  | .recv _ _ k            => noStandaloneGuard k
  | .extChoice ρ₁ ρ₂       => true  -- guards allowed here
  | .extChoiceDefault ρ₁ ρ₂ ρ_d => true  -- guards allowed here
  | .cond _ ρ₁ ρ₂          => noStandaloneGuard ρ₁ ∧ noStandaloneGuard ρ₂
  | .mu _ ρ                => noStandaloneGuard ρ
  | .evt _ k               => noStandaloneGuard k

/-- Extract guard and body from a guarded process or bare process. -/
def guardBranches : Proc → List (Expr × Proc)
  | .guard b ρ              => [(b, ρ)]
  | .extChoice ρ₁ ρ₂        => guardBranches ρ₁ ++ guardBranches ρ₂
  | .extChoiceDefault ρ₁ ρ₂ _ => guardBranches ρ₁ ++ guardBranches ρ₂
  | _                       => []

/-- Wf3-Part2: Branch disjointness. Two branches with the same first channel event have mutually exclusive guards. -/
def branchDisjoint (branches : List (Expr × Proc)) : Prop :=
  ∀ i j : Fin branches.length, i ≠ j →
    match firstChanEvent branches[i].2, firstChanEvent branches[j].2 with
    | some evt_i, some evt_j =>
        evt_i ≠ evt_j ∨
        (∀ σ : LocalStore, ¬(evalBool (branches[i].1) σ = true ∧ evalBool (branches[j].1) σ = true))
    | _, _ => true

/-- Wf3-Exhaustiveness: at least one guard is true in every state. -/
def guardsExhaustive (branches : List (Expr × Proc)) : Prop :=
  ∀ σ : LocalStore, ∃ b ∈ branches.map Prod.fst, evalBool b σ = true

/-- Wf3-Mutual Exclusivity: at most one guard is true in any state. -/
def guardsMutuallyExclusive (branches : List (Expr × Proc)) : Prop :=
  ∀ σ : LocalStore, ∀ i j : Fin branches.length, i ≠ j →
    ¬(evalBool (branches[i].1) σ = true ∧ evalBool (branches[j].1) σ = true)

/-- Guard partition = exhaustiveness ∧ mutual exclusivity. -/
def guardPartition (branches : List (Expr × Proc)) : Prop :=
  guardsExhaustive branches ∧ guardsMutuallyExclusive branches

private def subProcOf : Proc → Proc → Prop
  | sub, ρ => sub = ρ ∨ match ρ with
    | .seq ρ₁ ρ₂                => subProcOf sub ρ₁ ∨ subProcOf sub ρ₂
    | .send _ _ k               => subProcOf sub k
    | .recv _ _ k               => subProcOf sub k
    | .guard _ r                => subProcOf sub r
    | .extChoice ρ₁ ρ₂          => subProcOf sub ρ₁ ∨ subProcOf sub ρ₂
    | .extChoiceDefault ρ₁ ρ₂ ρ_d => subProcOf sub ρ₁ ∨ subProcOf sub ρ₂ ∨ subProcOf sub ρ_d
    | .cond _ ρ₁ ρ₂             => subProcOf sub ρ₁ ∨ subProcOf sub ρ₂
    | .mu _ r                   => subProcOf sub r
    | .evt _ k                  => subProcOf sub k
    | _                         => False

/-- Wf3: Three-part guard condition.
    1. No standalone guards (noStandaloneGuard).
    2. Branch disjointness (branchDisjoint).
    3. Exhaustiveness for plain guarded choices (guardPartition). -/
def Wf3 (prog : Program) : Prop :=
  (∀ (p : PDId) (ρ : Proc),
    (prog.pdDecl.lookup p).map (·.init) = some ρ →
    noStandaloneGuard ρ) ∧
  (∀ (p : PDId) (ρ : Proc),
    (prog.pdDecl.lookup p).map (·.init) = some ρ →
    ∀ sub : Proc, subProcOf sub ρ →
      let branches := guardBranches sub
      branches ≠ [] → branchDisjoint branches ∧ guardPartition branches)

-- ── WellTyped ────────────────────────────────────────────────────────

/-- A well-typed CoreFi system satisfies Wf1–Wf3.
    Unique endpoints are guaranteed by construction (Chan-Async/Chan-Sync rules).
    Wf1 requires buffer capacities N, reflecting runtime guarantees. -/
structure WellTyped (prog : Program) (N : CapacityFn) : Prop where
  wf1 : Wf1 prog N
  wf2 : Wf2 prog
  wf3 : Wf3 prog

end CoreFi
