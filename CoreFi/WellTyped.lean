import CoreFi.Glts
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation

/-!
# §6 Well-Typedness (Wf1–Wf3)

Unique endpoints are guaranteed by construction:
Chan-Async requires p₁ ≠ p₂; Chan-Sync requires p₁.pri < p₂.pri.

Wf1 (channel engagement): For each recursive loop μX.ρ involving channel c,
  the sender's loop body has ≥1 send on c, receiver's body has ≥1 recv on c.

Wf2 (acyclic channel dependency): The combined channel dependency graph
  (edge: receiver→sender, for ALL channels — async and sync) is a DAG.

  This rules out mixed cycles such as:
    PD1: c1?v → c2!v → ρ₁   (async recv on c1, then sync send on c2)
    PD2: c2?v → c1!v → ρ₂   (sync recv on c2, then async send on c1)
  which creates a cycle PD1 → PD2 → PD1 spanning both channel kinds.

  For sync-only cycles, the Chan-Sync priority ordering (sender.pri < receiver.pri)
  already prevents them: each sync edge goes from higher-priority receiver to
  lower-priority sender, so a sync-only cycle would require priorities to both
  decrease and wrap around — impossible for a strict total order on ℕ.

Wf3 (choice partition): Three parts:
  1. No standalone guards: Proc.guard b ρ only in extChoice branches, never alone.
  2. Branch disjointness: same-event guarded branches have mutually exclusive guards.
  3. Guard partition: among explicitly guarded branches (.guard b ρ), guards are
     exhaustive (≥1 true) and mutually exclusive (≤1 true) in every state.

Note: Map and Chan-Async (memory accessibility) are static declaration rules in
Declaration.lean, used by Context.lean to define accessible region sets.
They are not process well-typedness conditions and do not belong here.
-/

namespace CoreFi

-- ── Wf1: Channel engagement (recursive loops) ───────────────────────

/-- Extract the body of a top-level recursive binding μX.ρ. -/
def loopBody : Proc → Option Proc
  | .mu _ ρ => some ρ
  | _       => none

/-- Count the number of send events on channel c in process ρ (syntactic, not semantic). -/
def countSends (c : ChanId) : Proc → ℕ
  | .skip | .div | .rvar _       => 0
  | .seq ρ₁ ρ₂                   => countSends c ρ₁ + countSends c ρ₂
  | .evtPfx (.send c' _) k       => (if c' == c then 1 else 0) + countSends c k
  | .evtPfx _ k                  => countSends c k
  | .guard _ ρ                   => countSends c ρ
  | .extChoice ρ₁ ρ₂             => countSends c ρ₁ + countSends c ρ₂
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  => countSends c ρ₁ + countSends c ρ₂ + countSends c ρ_d
  | .mu _ ρ                      => countSends c ρ

/-- Count the number of recv events on channel c in process ρ (syntactic, not semantic). -/
def countRecvs (c : ChanId) : Proc → ℕ
  | .skip | .div | .rvar _       => 0
  | .seq ρ₁ ρ₂                   => countRecvs c ρ₁ + countRecvs c ρ₂
  | .evtPfx (.recv c' _ ) k      => (if c' == c then 1 else 0) + countRecvs c k
  | .evtPfx _ k                  => countRecvs c k
  | .guard _ ρ                   => countRecvs c ρ
  | .extChoice ρ₁ ρ₂             => countRecvs c ρ₁ + countRecvs c ρ₂
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  => countRecvs c ρ₁ + countRecvs c ρ₂ + countRecvs c ρ_d
  | .mu _ ρ                      => countRecvs c ρ

/-- Wf1: Channel engagement in loops.
    For each channel c (async or sync) with sender s and receiver r:
      • If s's entry process is μX.ρ_s, then ρ_s must have ≥1 send on c.
      • If r's entry process is μX.ρ_r, then ρ_r must have ≥1 recv on c.
      • Buffer capacity N(c) ≥ 1 (async channels only). -/
def Wf1 (prog : Program) (N : CapacityFn) : Prop :=
  ∀ c : ChanId, ∀ ch : Chan, prog.chanDecl.lookup c = some ch →
    let sInit := (prog.pdDecl.lookup ch.sender).map (·.init) |>.getD .skip
    let rInit := (prog.pdDecl.lookup ch.receiver).map (·.init) |>.getD .skip
    (∀ ρ_s, loopBody sInit = some ρ_s → 0 < countSends c ρ_s) ∧
    (∀ ρ_r, loopBody rInit = some ρ_r → 0 < countRecvs c ρ_r) ∧
    (c ∈ prog.asyncChans → 1 ≤ N c)

-- ── Wf2: Acyclic channel dependency (all channels) ──────────────────

/-- `dependsOn prog p q`: PD p must wait for PD q to send before it can proceed,
    via some channel where p is the receiver and q is the sender.
    Covers ALL channels (async and sync): mixed async/sync cycles are still deadlocking. -/
def dependsOn (prog : Program) (p q : PDId) : Prop :=
  ∃ c ∈ prog.chans,
    match prog.chanDecl.lookup c with
    | some ch => p == ch.receiver && q == ch.sender
    | none    => false

/-- Wf2: the combined channel dependency graph (async + sync) is acyclic.

    Covers mixed cycles that span both channel kinds, e.g.:
      c1 : async (sender = PD2, receiver = PD1)
      c2 : sync  (sender = PD1, receiver = PD2)
      PD1 : c1?v → c2!v → ρ₁   -- blocked at async recv on c1, then sync send on c2
      PD2 : c2?v → c1!v → ρ₂   -- blocked at sync  recv on c2, then async send on c1

    Dependency edges: PD1 →(c1) PD2  and  PD2 →(c2) PD1 — a cycle.
    PD1 cannot proceed past c1?v until PD2 sends on c1, but PD2 cannot proceed
    past c2?v until PD1 sends on c2 — deadlock.

    For sync-only cycles, the Chan-Sync priority ordering
    (sender.pri < receiver.pri, from Declaration.lean) already prevents them:
    each sync edge goes from higher-priority receiver to lower-priority sender,
    so a sync-only path is strictly decreasing in priority and cannot cycle. -/
def Wf2 (prog : Program) : Prop :=
  ∀ p, ¬ Relation.TransGen (dependsOn prog) p p

-- ── Wf3: Choice partition ───────────────────────────────────────────

/-- First channel event of a process, if any: (ChanId, direction).
    Direction: true = send, false = recv. -/
def firstChanEvent : Proc → Option (ChanId × Bool)
  | .skip | .div | .rvar _        => none
  | .seq ρ₁ ρ₂                    => firstChanEvent ρ₁ |>.orElse (fun _ => firstChanEvent ρ₂)
  | .evtPfx (.send c _) _         => some (c, true)
  | .evtPfx (.recv c _) _         => some (c, false)
  | .evtPfx (.comp _) k           => firstChanEvent k
  | .guard _ ρ                    => firstChanEvent ρ
  | .extChoice ρ₁ ρ₂              => firstChanEvent ρ₁ |>.orElse (fun _ => firstChanEvent ρ₂)
  | .extChoiceDefault ρ₁ ρ₂ _     => firstChanEvent ρ₁ |>.orElse (fun _ => firstChanEvent ρ₂)
  | .mu _ ρ                       => firstChanEvent ρ

/-- Wf3-Part1: No standalone guards. Proc.guard b ρ only appears as branches of extChoice. -/
def noStandaloneGuard : Proc → Prop
  | .guard _ _              => false
  | .skip | .div | .rvar _  => true
  | .seq ρ₁ ρ₂              => noStandaloneGuard ρ₁ ∧ noStandaloneGuard ρ₂
  | .evtPfx _ k             => noStandaloneGuard k
  | .extChoice _ _          => true  -- guards are valid inside extChoice; branches checked separately via subProcOf in Wf3
  | .extChoiceDefault _ _ _ => true  -- same
  | .mu _ ρ                 => noStandaloneGuard ρ

/-- Extract (guard, body) pairs from all `.guard b ρ` branches in an external choice. -/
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

/-- Wf3-Mutual Exclusivity: at most one guard is true in any state (over all pairs of branches,
    not just same-event pairs — that narrower condition is branchDisjoint). -/
def guardsMutuallyExclusive (branches : List (Expr × Proc)) : Prop :=
  ∀ σ : LocalStore, ∀ i j : Fin branches.length, i ≠ j →
    ¬(evalBool (branches[i].1) σ = true ∧ evalBool (branches[j].1) σ = true)

/-- Choice partition = exhaustiveness ∧ mutual exclusivity. -/
def guardPartition (branches : List (Expr × Proc)) : Prop :=
  guardsExhaustive branches ∧ guardsMutuallyExclusive branches

private def subProcOf : Proc → Proc → Prop
  | sub, ρ => sub = ρ ∨ match ρ with
    | .seq ρ₁ ρ₂                  => subProcOf sub ρ₁ ∨ subProcOf sub ρ₂
    | .evtPfx _ k                 => subProcOf sub k
    | .guard _ r                  => subProcOf sub r
    | .extChoice ρ₁ ρ₂            => subProcOf sub ρ₁ ∨ subProcOf sub ρ₂
    | .extChoiceDefault ρ₁ ρ₂ ρ_d => subProcOf sub ρ₁ ∨ subProcOf sub ρ₂ ∨ subProcOf sub ρ_d
    | .mu _ r                     => subProcOf sub r
    | _                           => False

/-- Wf3: Three-part choice partition condition.
    1. No standalone guards (noStandaloneGuard).
    2. Branch disjointness: same-event guarded branches have mutually exclusive guards
       (branchDisjoint; operates on guardBranches, i.e., explicit .guard b ρ entries).
    3. Guard partition: among explicitly guarded branches, guards are exhaustive ∧
       mutually exclusive (guardPartition). -/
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
    Wf1 requires buffer capacities N. Wf2 covers acyclicity for all channels (async + sync). -/
structure WellTyped (prog : Program) (N : CapacityFn) : Prop where
  wf1 : Wf1 prog N
  wf2 : Wf2 prog
  wf3 : Wf3 prog

end CoreFi
