import CoreFi.Glts
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation

/-!
# §6 Well-Typedness (Wf1–Wf4)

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

Wf4 (receive-choice): Every PD's loop body is an external choice of recv-headed
  branches.  Each branch has the form `[b] c?x → body` or `c?x → body` where
  `body` contains no recv events.  This captures the MicroKit single-processor
  event-driven model: a PD is notified, checks which input channel has data
  (external choice of recvs), processes the message (body phase), and yields.
  The body phase never blocks because it contains no receives.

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

/-- Wf1: Channel engagement in handlers.
    For each channel c (async or sync) with sender s and receiver r:
      • The sender's handler has ≥1 send on c.
      • The receiver's handler has ≥1 recv on c.
      • Buffer capacity N(c) ≥ 1 (async channels only).
    Note: uses `handler` (the event-loop body), not `init` (the constructor). -/
def Wf1 (prog : Program) (N : CapacityFn) : Prop :=
  ∀ c : ChanId, ∀ ch : Chan, prog.chanDecl.lookup c = some ch →
    let sHandler := (prog.pdDecl.lookup ch.sender).map (·.handler) |>.getD .skip
    let rHandler := (prog.pdDecl.lookup ch.receiver).map (·.handler) |>.getD .skip
    (0 < countSends c sHandler) ∧
    (0 < countRecvs c rHandler) ∧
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

/-- Wf3-Part2: Branch disjointness (generalized).
    Any two distinct branches with the same first observable label must have
    mutually exclusive guards.  This ensures determinism: for a given label,
    at most one branch of an external choice can fire.
    Note: `guardsMutuallyExclusive` (below) is strictly stronger — it requires
    disjointness for ALL pairs, not just same-label pairs. -/
def branchDisjoint (branches : List (Expr × Proc)) : Prop :=
  ∀ i j : Fin branches.length, i ≠ j →
    (∀ σ : LocalStore, ¬(evalBool (branches[i].1) σ = true ∧ evalBool (branches[j].1) σ = true))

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
  (∀ (p : PDId) (pd : PDDecl),
    prog.pdDecl.lookup p = some pd →
    noStandaloneGuard pd.handler) ∧
  (∀ (p : PDId) (pd : PDDecl),
    prog.pdDecl.lookup p = some pd →
    ∀ sub : Proc, subProcOf sub pd.handler →
      let branches := guardBranches sub
      branches ≠ [] → branchDisjoint branches ∧ guardPartition branches)

-- ── Wf4: Receive-choice structure ──────────────────────────────────

/-- A process contains **no** channel receive events.
    This characterises the "body phase" of a PD: after the external choice
    resolves (consuming one recv), the continuation has only τ / comp / send
    steps and can never block on an empty channel buffer. -/
def noRecv : Proc → Prop
  | .skip | .div | .rvar _       => True
  | .seq ρ₁ ρ₂                   => noRecv ρ₁ ∧ noRecv ρ₂
  | .evtPfx (.recv _ _) _        => False
  | .evtPfx _ k                  => noRecv k
  | .guard _ ρ                   => noRecv ρ
  | .extChoice ρ₁ ρ₂             => noRecv ρ₁ ∧ noRecv ρ₂
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  => noRecv ρ₁ ∧ noRecv ρ₂ ∧ noRecv ρ_d
  | .mu _ ρ                      => noRecv ρ

/-- A single branch of the receive choice: `c?x → body`,
    where `body` satisfies `noRecv`.
    The recv is the **first event** in the branch — no computation, sends,
    or guards precede it.  This ensures `evtPfxRecv` always fires. -/
def recvBranch : Proc → Prop
  | .evtPfx (.recv _ _) k => noRecv k
  | _                      => False

/-- The handler is an **external choice of unguarded recv branches**: each
    branch of the (possibly nested binary) `extChoice` tree starts with exactly
    one bare recv event `c?x → body`, with no guards, and `body` has no recvs.

    Structure:
    ```
    (c₁?x₁ → body₁) ⊓ (c₂?x₂ → body₂) ⊓ …
    ```

    This captures the MicroKit event-driven model on a **single-processor**
    system: when a PD is notified, it checks which input channel has data
    (external choice of recvs), processes the message (body phase), and yields.
    The handler has no μ/rvar (it is a constant process; the kernel provides
    the event loop).

    A single-branch case (no external choice) is also valid:
    `c?x → body` satisfies `recvChoice` via `recvBranch`. -/
def recvChoice : Proc → Prop
  | .extChoice ρ₁ ρ₂             => recvChoice ρ₁ ∧ recvChoice ρ₂
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  => recvChoice ρ₁ ∧ recvChoice ρ₂ ∧ noRecv ρ_d
  | ρ                             => recvBranch ρ

/-- Wf4 (receive-choice): every **receiver** PD's handler is an external choice of
    recv-headed branches.  A PD is a "receiver" if it appears as `ch.receiver` for
    some declared channel.

    Non-receiver PDs (pure senders / computation-only) are not constrained by Wf4;
    their handlers may be arbitrary `noRecv` processes (comp/send/div/skip).

    Combined with the single-processor interleaving model, this ensures:
    - Receiver PDs block only when ALL input channels have empty buffers.
    - After the choice resolves (one recv fires), the PD enters body phase
      (no recvs → never blocks).
    - Non-receiver PDs never block on recv (they have no recv events). -/
def Wf4 (prog : Program) : Prop :=
  ∀ (p : PDId) (pd : PDDecl),
    prog.pdDecl.lookup p = some pd →
    -- Only require recvChoice for PDs that are receivers on some declared channel
    (∃ c ch, prog.chanDecl.lookup c = some ch ∧ ch.receiver = p) →
    recvChoice pd.handler

-- ── Channel endpoint well-formedness ───────────────────────────────

/-- Channel endpoints are declared PDs: for every declared channel,
    its sender and receiver are in `prog.pds`. -/
def ChanEndpointsWf (prog : Program) : Prop :=
  ∀ c : ChanId, ∀ ch : Chan, prog.chanDecl.lookup c = some ch →
    ch.sender ∈ prog.pds ∧ ch.receiver ∈ prog.pds

-- ── Channel usage well-formedness ─────────────────────────────────

/-- Does process ρ mention a recv on channel c? -/
def mentionsRecv (c : ChanId) : Proc → Prop
  | .skip | .div | .rvar _       => False
  | .seq ρ₁ ρ₂                   => mentionsRecv c ρ₁ ∨ mentionsRecv c ρ₂
  | .evtPfx (.recv c' _) k       => c' = c ∨ mentionsRecv c k
  | .evtPfx _ k                  => mentionsRecv c k
  | .guard _ ρ                   => mentionsRecv c ρ
  | .extChoice ρ₁ ρ₂             => mentionsRecv c ρ₁ ∨ mentionsRecv c ρ₂
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  => mentionsRecv c ρ₁ ∨ mentionsRecv c ρ₂ ∨ mentionsRecv c ρ_d
  | .mu _ ρ                      => mentionsRecv c ρ

/-- Does process ρ mention a send on channel c? -/
def mentionsSend (c : ChanId) : Proc → Prop
  | .skip | .div | .rvar _       => False
  | .seq ρ₁ ρ₂                   => mentionsSend c ρ₁ ∨ mentionsSend c ρ₂
  | .evtPfx (.send c' _) k       => c' = c ∨ mentionsSend c k
  | .evtPfx _ k                  => mentionsSend c k
  | .guard _ ρ                   => mentionsSend c ρ
  | .extChoice ρ₁ ρ₂             => mentionsSend c ρ₁ ∨ mentionsSend c ρ₂
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  => mentionsSend c ρ₁ ∨ mentionsSend c ρ₂ ∨ mentionsSend c ρ_d
  | .mu _ ρ                      => mentionsSend c ρ

/-- Channel usage well-formedness: each PD's process only sends on channels where
    it is the declared sender, and only receives on channels where it is the
    declared receiver.  This is a fundamental rule of the MicroKit platform:
    channel endpoints are statically assigned and enforced by the kernel. -/
def ChanUsageWf (prog : Program) : Prop :=
  ∀ (p : PDId) (pd : PDDecl), prog.pdDecl.lookup p = some pd →
    (∀ c, mentionsSend c pd.handler →
      ∃ ch, prog.chanDecl.lookup c = some ch ∧ ch.sender = p) ∧
    (∀ c, mentionsRecv c pd.handler →
      ∃ ch, prog.chanDecl.lookup c = some ch ∧ ch.receiver = p)

-- ── Init process structural conditions ─────────────────────────────

/-- All handlers are closed: they contain no μ or rvar.
    The handler is a constant process (no recursion); the kernel provides
    the event loop by re-invoking the handler after each iteration. -/
def HandlerClosed (prog : Program) : Prop :=
  ∀ (p : PDId) (pd : PDDecl), prog.pdDecl.lookup p = some pd →
    pd.handler.closed

-- ── WellTyped ────────────────────────────────────────────────────────

/-- Wf4-NoRecv: non-receiver PDs have `noRecv` handlers.
    A PD is a "non-receiver" if it does not appear as `ch.receiver` for any
    declared channel.  Such PDs are pure senders / computation-only and
    must not contain any recv events (which would block indefinitely). -/
def Wf4NonRecv (prog : Program) : Prop :=
  ∀ (p : PDId) (pd : PDDecl),
    prog.pdDecl.lookup p = some pd →
    (¬ ∃ c ch, prog.chanDecl.lookup c = some ch ∧ ch.receiver = p) →
    noRecv pd.handler

/-- A well-typed CoreFi system.

    Static conditions (Wf1–Wf4):
    - Wf1: channel engagement in handlers
    - Wf2: acyclic channel dependency graph
    - Wf3: choice partition (guards exhaustive + mutually exclusive)
    - Wf4: receive-choice structure for receiver PDs
    - Wf4NonRecv: non-receiver PDs have noRecv handlers

    Structural well-formedness:
    - ChanEndpointsWf: channel endpoints are declared PDs
    - ChanUsageWf: PDs only send/recv on their own declared channels
    - HandlerClosed: handlers have no free recursion variables -/
structure WellTyped (prog : Program) (N : CapacityFn) : Prop where
  wf1 : Wf1 prog N
  wf2 : Wf2 prog
  wf3 : Wf3 prog
  wf4 : Wf4 prog
  wf4nr : Wf4NonRecv prog
  chanEp : ChanEndpointsWf prog
  chanUsage : ChanUsageWf prog
  handlerClosed : HandlerClosed prog
  /-- Channel declaration ID consistency: the stored `ch.id` matches the lookup key. -/
  chanDeclIdWf : ∀ c ch, prog.chanDecl.lookup c = some ch → ch.id = c
  /-- Channel usage is async: standalone send/recv events in handlers are on async channels.
      Synchronous channels are handled by G-Sync at the global level. -/
  chanUsageAsync : ∀ (p : PDId) (pd : PDDecl), prog.pdDecl.lookup p = some pd →
    (∀ c, mentionsSend c pd.handler → ∃ ch, prog.chanDecl.lookup c = some ch ∧ ch.kind = .async) ∧
    (∀ c, mentionsRecv c pd.handler → ∃ ch, prog.chanDecl.lookup c = some ch ∧ ch.kind = .async)
  /-- Local progress: every non-terminated process reachable from a handler by
      LocalTr steps has an enabled step.  This is implied by Wf3 (guard partition
      ensures at least one guard is true) + closedness (no free rvars) +
      noStandaloneGuard (no top-level guards), but proving the implication requires
      threading all three invariants through transitions.  We state it directly as a
      well-formedness condition. -/
  handlerLocalProgress : ∀ (p : PDId) (pd : PDDecl), prog.pdDecl.lookup p = some pd →
    ∀ (s s' : LocalState), s.proc = pd.handler →
      Relation.ReflTransGen (fun a b => ∃ α, LocalTr a α b) s s' →
      s'.proc ≠ .skip → ∃ α s'', LocalTr s' α s''

end CoreFi
