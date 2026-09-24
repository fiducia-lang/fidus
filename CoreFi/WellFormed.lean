import CoreFi.Glts
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation

/-!
# §6 Well-Formedness (Wf1–Wf3) + Platform Structure

Reconstructed for the new local layer, revised per manuscripts issue #23
(deadlock-freedom hole). The paper's `def:well-formed` is **three checked
conditions plus platform-structure/by-construction guarantees**:

* **Unique endpoints** — by construction (Chan-Async requires p₁ ≠ p₂;
  Chan-Sync requires p₁.pri < p₂.pri).
* **Wf1** (channel engagement): each channel's sender body has ≥1 send on it
  (when the sender is a declared PD — environment/irq channels have none),
  the receiver body ≥1 recv, and `N_c ≥ 1` (async).
* **Wf2** (acyclic dependency): the channel dependency graph is a DAG. The
  graph has receiver→sender edges for every channel **plus sender→receiver
  edges for sync channels** — a blocked rendezvous sender waits on its
  receiver's readiness. This is a real strengthening of the paper's Wf2
  (see the `dependsOn` docstring: PAPER FINDING, adopt in §6).
* **Wf3** (choice partition): per external choice, over the **⊤-guard
  convention** branches (`branchesOf`: unguarded branches are `[⊤]`-guarded,
  nested guards merge by conjunction — fixing the old Lean rendering, which
  ignored unguarded branches and thereby got both disjointness and
  exhaustiveness wrong): same-head-event branches have mutually exclusive
  guards; a plain choice is exhaustive; a default choice need not be (ρ_d
  covers the gap). Branches are **event-headed** (`branchWf`) — Wf3's
  "branches offering the same event" is only well-defined when a branch's
  first event is syntax; a bare-`rvar` branch (e.g. `μX. f→(X □ f→X)`) is
  genuinely nondeterministic after unfolding (determinism audit finding).
  The "else-continue" idiom `[¬b] X` is sugar for `default X` (paper-side
  desugaring sentence). Standalone guards are ill-formed outright.
  **Sync clause** (`DefaultsSyncFree`): branches *directly under a `default`
  node* never head a sync-channel event — Ext-Default's negative premises
  are local, and sync readiness (the partner's offer) is the one enabledness
  fact the local semantics cannot see. Notified heads are plain choices
  (`recvHeaded`), so sync receives at the dispatch level are unaffected; see
  `defaultSyncFree` for the full scope analysis and the rejected MicroKit
  alternative reading.

## Platform structure (§4 Entry Points — MicroKit)

Not Wf conditions but the platform contract, enforced by the entry-point
grammar paper-side and carried as by-construction fields here (the seam that
a future explicit platform semantics — kernel model, scheduling — replaces
when re-targeting):

* **Receive-headed dispatch** (`recvHeaded`): every notified body begins with
  its receive events — `notified(channel)` is invoked *with* the fired
  channel. Closes the DF hole: no PD can be silently quiescent.
* **Run-once, receive-free `init`** (`InitRecvFree`).
* The handler loop `handler = μX.(notifiedBody; X)` (in `Syntax.lean`).

Conditions are stated on **`notifiedBody`**; guards are `BExpr` over `(σ, γ)`.

The old Lean-only Wf4 (single-recv, recv-free body) remains dropped — it
contradicted the drain idiom (DD-1). `recvHeaded` keeps only its sound half:
the *head* must be receives; drain loops live after the initial receive.
-/

namespace CoreFi

-- ── Channel mentions ─────────────────────────────────────────────────

/-- `e` is a send on channel `c`. -/
def Evt.sendsOn (c : ChanId) : Evt → Prop
  | .send c' _ => c' = c
  | _          => False

/-- `e` is a receive on channel `c`. -/
def Evt.recvsOn (c : ChanId) : Evt → Prop
  | .recv c' _ => c' = c
  | _          => False

/-- Some event of `ρ` satisfies `P` (syntactic, through every constructor).
    Instantiated at `sendsOn`/`recvsOn` below; all mention lemmas
    (substitution, backwards preservation along steps — `DeadlockFree.lean`)
    are generic in `P`. -/
def mentions (P : Evt → Prop) : Proc → Prop
  | .skip | .div | .rvar _       => False
  | .seq ρ₁ ρ₂                   => mentions P ρ₁ ∨ mentions P ρ₂
  | .evtPfx e k                  => P e ∨ mentions P k
  | .guard _ ρ                   => mentions P ρ
  | .extChoice ρ₁ ρ₂             => mentions P ρ₁ ∨ mentions P ρ₂
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  => mentions P ρ₁ ∨ mentions P ρ₂ ∨ mentions P ρ_d
  | .mu _ ρ                      => mentions P ρ

/-- Does `ρ` mention a send on `c`? -/
abbrev mentionsSend (c : ChanId) : Proc → Prop := mentions (Evt.sendsOn c)

/-- Does `ρ` mention a recv on `c`? -/
abbrev mentionsRecv (c : ChanId) : Proc → Prop := mentions (Evt.recvsOn c)

-- ── Wf1: Channel engagement ─────────────────────────────────────────

/-- The handler body of PD `p`, or `Skip` if undeclared. -/
def bodyOf (prog : Program) (p : PDId) : Proc :=
  (prog.pdDecl.lookup p).map (·.notifiedBody) |>.getD .skip

/-- Environment-sourced (interrupt) channel: its declared sender is not a PD.
    The paper's open-system assumption made explicit (issue #23): `irq?n`
    events arrive on channels whose sender is the environment (hardware),
    which is not modelled and may fire at any time. -/
def Program.envChan (prog : Program) (c : ChanId) : Prop :=
  ∃ ch, prog.chanDecl.lookup c = some ch ∧ ch.sender ∉ prog.pds

/-- Wf1: for each declared channel, the sender body engages it with ≥1 send
    (only when the sender is a declared PD — environment channels have no
    sender body), the receiver body with ≥1 recv, and async capacity is ≥1. -/
def Wf1 (prog : Program) : Prop :=
  ∀ c : ChanId, ∀ ch : Chan, prog.chanDecl.lookup c = some ch →
    (ch.sender ∈ prog.pds → mentionsSend c (bodyOf prog ch.sender)) ∧
    mentionsRecv c (bodyOf prog ch.receiver) ∧
    (c ∈ prog.asyncChans → 1 ≤ prog.capacity c)

-- ── Wf2: Acyclic channel dependency ─────────────────────────────────

/-- `dependsOn prog p q`: `p` may be blocked waiting on `q`.

    Every channel contributes the **receiver→sender** edge (a blocked receiver
    waits for the sender to produce). A **sync** channel *additionally*
    contributes the **sender→receiver** edge: a synchronous send is a
    rendezvous, so a sender whose partner is not at its matching receive is a
    genuine *waiting* state — a wait the receiver→sender-only graph cannot
    see.

    **PAPER FINDING (Wf2 must be strengthened; adopt in §6).** The paper's
    dependency graph draws only receiver→sender edges. That suffices for the
    async fragment (a buffered send never blocks: Send fires with room, Loss
    at capacity), but once G-Sync is in the rule set a blocked sync *sender*
    is a third blocking primitive, and deadlock freedom's DAG argument needs
    its wait edges. Note the 2-PD pure-sync-send *cycle* (p sync-sends to q
    and q sync-sends to p) is already excluded by Chan-Sync's priority order
    (p₁.pri < p₂.pri totally orders the endpoints), but **mixed** cycles
    threading a sync sender-wait through async receiver-waits (e.g. p
    sync-sends to q while q async-receives from p) are invisible to the old
    graph and genuinely deadlock. Wf2 over the extended graph rules them out;
    the mechanised `deadlock_freedom` consumes exactly these edges. -/
def dependsOn (prog : Program) (p q : PDId) : Prop :=
  ∃ c ∈ prog.chans,
    match prog.chanDecl.lookup c with
    | some ch =>
        (p = ch.receiver ∧ q = ch.sender) ∨
        (ch.kind = .sync ∧ p = ch.sender ∧ q = ch.receiver)
    | none    => False

/-- Wf2: the channel dependency graph — receiver→sender edges for every
    channel, plus sender→receiver edges for sync channels (see `dependsOn`:
    a strengthening of the paper's Wf2) — is acyclic. -/
def Wf2 (prog : Program) : Prop :=
  ∀ p, ¬ Relation.TransGen (dependsOn prog) p p

-- ── Wf3: Choice partition ───────────────────────────────────────────

/-- The branches of a choice tree, with the ⊤-guard convention (paper Wf3:
    "with `b = ⊤` for unguarded branches"): an unguarded branch is `[⊤]`-guarded,
    and nested guards merge by conjunction, so every collected branch is a
    guard-free *leaf* (an event prefix or `Ω`, by `branchWf` below) paired with
    its full firing condition. -/
def branchesOf : Proc → List (BExpr × Proc)
  | .guard b ρ       => (branchesOf ρ).map (fun p => (.and b p.1, p.2))
  | .extChoice ρ₁ ρ₂ => branchesOf ρ₁ ++ branchesOf ρ₂
  | ρ                => [(.tt, ρ)]

/-- The syntactic head event of a branch leaf, for the "same event" comparison
    in branch disjointness. Two sends (or two recvs) on the same channel may
    collide regardless of the value sent; computation events collide by name;
    `Ω` behaves as the designated `hang` computation event (rule Div). -/
inductive EvtHead : Type where
  | comp (a : Var)   : EvtHead
  | send (c : ChanId) : EvtHead
  | recv (c : ChanId) : EvtHead
  deriving DecidableEq, Repr

def evtHead : Proc → Option EvtHead
  | .evtPfx (.comp a _) _ => some (.comp a)
  | .evtPfx (.send c _) _ => some (.send c)
  | .evtPfx (.recv c _) _ => some (.recv c)
  | .div                  => some (.comp "hang")
  | _                     => none

/-- Branch disjointness: two distinct branches offering the **same** head event
    have mutually exclusive firing conditions (at most one fires for a given
    label — the determinism ingredient). Branches with distinct events are
    unconstrained. With the ⊤-convention this correctly rejects two unguarded
    branches offering the same event (⊤ ∧ ⊤ is satisfiable). Stated as
    `Pairwise` — the condition is symmetric, so ordered pairs suffice. -/
def branchesDisjoint (bs : List (BExpr × Proc)) : Prop :=
  bs.Pairwise (fun p q => evtHead p.2 = evtHead q.2 →
    ∀ (σ : LocalStore) (γ : ChanView),
      ¬ (p.1.eval σ γ = true ∧ q.1.eval σ γ = true))

/-- Exhaustiveness: in every state, some branch's firing condition holds
    (trivially so when any branch is unguarded, via its ⊤). -/
def branchesExhaustive (bs : List (BExpr × Proc)) : Prop :=
  ∀ (σ : LocalStore) (γ : ChanView), ∃ p ∈ bs, p.1.eval σ γ = true

mutual

/-- Per-node choice well-formedness (Wf3), deep. A standalone guard is
    ill-formed outright (`.guard → False` — it would permanently block when
    false, with no rule to rescue it; this subsumes the old
    `noStandaloneGuard`). A plain external choice must be disjoint and
    exhaustive over its ⊤-convention branches; a default choice need only be
    disjoint (ρ_d covers the gap). Branches themselves must be *event-headed*
    (`branchWf`): Wf3's "branches offering the same event" is only well-defined
    when each branch's first event is syntax (issues #23 / determinism audit
    finding — a bare-`rvar` branch is genuinely nondeterministic after
    μ-unfolding). -/
def choicesWf : Proc → Prop
  | .skip | .div | .rvar _       => True
  | .seq ρ₁ ρ₂                   => choicesWf ρ₁ ∧ choicesWf ρ₂
  | .evtPfx _ k                  => choicesWf k
  | .guard _ _                   => False
  | .extChoice ρ₁ ρ₂             =>
      branchWf ρ₁ ∧ branchWf ρ₂ ∧
      branchesDisjoint (branchesOf ρ₁ ++ branchesOf ρ₂) ∧
      branchesExhaustive (branchesOf ρ₁ ++ branchesOf ρ₂)
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  =>
      branchWf ρ₁ ∧ branchWf ρ₂ ∧
      branchesDisjoint (branchesOf ρ₁ ++ branchesOf ρ₂) ∧
      choicesWf ρ_d
  | .mu _ ρ                      => choicesWf ρ

/-- A well-formed choice branch: an event-headed tree — guards and nested
    choices (the n-ary encoding) over event-prefix or `Ω` leaves. Leaf
    continuations recurse into `choicesWf`. Disjointness/exhaustiveness of a
    nested choice are checked at the *top* of the tree (where `branchesOf`
    flattens), not per nested node. -/
def branchWf : Proc → Prop
  | .evtPfx _ k      => choicesWf k
  | .div             => True
  | .guard _ ρ       => branchWf ρ
  | .extChoice ρ₁ ρ₂ => branchWf ρ₁ ∧ branchWf ρ₂
  | _                => False

end

/-- Wf3: every external choice in every notified body is partition-correct. -/
def Wf3 (prog : Program) : Prop :=
  ∀ (p : PDId) (pd : PDDecl), prog.pdDecl.lookup p = some pd →
    choicesWf pd.notifiedBody

/-- **Wf3, sync clause**: no branch of a *default* choice heads a sync-channel
    event. Structural over `ρ`, parameterised by the sync predicate: at every
    `extChoiceDefault` node, no collected branch (`branchesOf ρ₁ ++ branchesOf
    ρ₂`, ⊤-guard convention) has a sync send or sync receive as its head
    event; all constructors are descended.

    **Scope — this is narrower than it may look.** The clause constrains
    *only* the branch trees `ρ₁ □ ρ₂` sitting **directly under a `default`
    node**. Unaffected: the top-level notified dispatch (`recvHeaded` forces
    it to be a *plain* `extChoice` of receive prefixes — a top-level `default`
    is already forbidden as polling — so a sync receive at the notified head
    is fine), plain external choices anywhere, and sync events in sequences,
    under guards, in loop bodies, and in the default escape `ρ_d` itself.

    **Rationale** (decided Yan, issue #18 follow-up): Ext-Default's negative
    premises `¬ canStep` are sound only over *locally decidable* enabledness,
    and sync readiness — the rendezvous partner's offer — is the one
    enabledness fact the local semantics cannot see: a sync-headed branch
    never `canStep`s (sync channels have no buffer entry) even when its
    partner stands ready globally. A sync branch under a default would
    therefore let the escape fire (and let `terminated` hold) while G-Sync
    was enabled, silently turning "nothing enabled → take the default" into
    "nothing *locally visible* enabled". The clause restores "locally stuck ⇒
    globally stuck" for the escape's negative premises.

    **Considered and rejected alternative** (recorded so the paper edit can
    cite both readings): the MicroKit reading — `default` *means* "nothing
    locally pending", firing it while a sync partner waits is intended
    semantics, and the default-vs-G-Sync race is accepted as real
    nondeterminism (to be managed by an explicit hypothesis).
    Rejected in favour of the discipline above.

    **Consumers**: Ext-Default soundness and the determinism development —
    this clause is what makes a branch offer under a default impossible on a
    sync channel (`no_branch_sendOffer_sync`, `SyncDeterminismWf.lean`), the
    branch-vs-default offer clash that determinism of `G-Sync` must exclude. The
    deadlock-freedom proof itself does not consume it; it is kept as adopted
    design, and the paper's Wf3 gains the clause. -/
def defaultSyncFree (isSync : ChanId → Prop) : Proc → Prop
  | .skip | .div | .rvar _      => True
  | .seq ρ₁ ρ₂                  => defaultSyncFree isSync ρ₁ ∧ defaultSyncFree isSync ρ₂
  | .evtPfx _ k                 => defaultSyncFree isSync k
  | .guard _ ρ                  => defaultSyncFree isSync ρ
  | .extChoice ρ₁ ρ₂            => defaultSyncFree isSync ρ₁ ∧ defaultSyncFree isSync ρ₂
  | .extChoiceDefault ρ₁ ρ₂ ρ_d =>
      (∀ pr ∈ branchesOf ρ₁ ++ branchesOf ρ₂, ∀ c, isSync c →
        evtHead pr.2 ≠ some (.send c) ∧ evtHead pr.2 ≠ some (.recv c)) ∧
      defaultSyncFree isSync ρ₁ ∧ defaultSyncFree isSync ρ₂ ∧
      defaultSyncFree isSync ρ_d
  | .mu _ ρ                     => defaultSyncFree isSync ρ

/-- The sync clause of Wf3, program-level: every notified body's default
    choices are free of sync-channel head events (`defaultSyncFree` at the
    declared sync channels). -/
def DefaultsSyncFree (prog : Program) : Prop :=
  ∀ (p : PDId) (pd : PDDecl), prog.pdDecl.lookup p = some pd →
    defaultSyncFree (fun c => c ∈ prog.syncChans) pd.notifiedBody

-- ── Platform structure: receive-headed entry points (issue #23) ──────

/-- **Platform structure (MicroKit), not a Wf condition**: the notified body
    is *receive-headed* — its top level is an external choice of unguarded
    receive prefixes, one per channel the PD dispatches on. This transcribes
    the `notified(channel)` platform contract: an invocation exists only
    because a channel fired, and its first act is to consume that channel's
    message. Guards, computations, sends, drain loops, and `default` escapes
    may appear only *after* the initial receive (no top-level guard: the
    wake-up is unconditional; no top-level `default`: that would be polling,
    not MicroKit's parked-in-kernel idle).

    Closes the deadlock-freedom hole: a quiet PD always has an offered
    receive with an empty buffer, so it is *waiting*, never silently
    quiescent — the dependency-graph argument then covers every quiet PD.
    Seq-left/μ descent admits stateful bodies whose alternating loop heads
    are each receive-headed. -/
def recvHeaded : Proc → Prop
  | .evtPfx (.recv _ _) _ => True
  | .extChoice ρ₁ ρ₂      => recvHeaded ρ₁ ∧ recvHeaded ρ₂
  | .seq ρ₁ _             => recvHeaded ρ₁
  | .mu _ ρ               => recvHeaded ρ
  | _                     => False

/-- Every notified body is receive-headed (platform structure, §4 Entry
    Points; enforced by the grammar paper-side, carried as a by-construction
    fact here). -/
def RecvHeadedBodies (prog : Program) : Prop :=
  ∀ (p : PDId) (pd : PDDecl), prog.pdDecl.lookup p = some pd →
    recvHeaded pd.notifiedBody

-- ── By-construction structural well-formedness ──────────────────────

/-- Channel receivers are declared PDs. Senders need not be: a channel whose
    sender is not a declared PD is environment-sourced (`Program.envChan`) —
    the open-system rendering of interrupts. -/
def ChanEndpointsWf (prog : Program) : Prop :=
  ∀ c : ChanId, ∀ ch : Chan, prog.chanDecl.lookup c = some ch →
    ch.receiver ∈ prog.pds

/-- A PD only sends on channels it is the declared sender of, and only receives
    on channels it is the declared receiver of (MicroKit: endpoints are static). -/
def ChanUsageWf (prog : Program) : Prop :=
  ∀ (p : PDId) (pd : PDDecl), prog.pdDecl.lookup p = some pd →
    (∀ c, mentionsSend c pd.notifiedBody →
      ∃ ch, prog.chanDecl.lookup c = some ch ∧ ch.sender = p) ∧
    (∀ c, mentionsRecv c pd.notifiedBody →
      ∃ ch, prog.chanDecl.lookup c = some ch ∧ ch.receiver = p)

/-- Notified bodies are closed (no free recursion variables); with the grammar
    wrapper this makes `handler = μX.(notifiedBody; X)` closed. -/
def NotifiedClosed (prog : Program) : Prop :=
  ∀ (p : PDId) (pd : PDDecl), prog.pdDecl.lookup p = some pd →
    pd.notifiedBody.closed

/-- A process performs no channel receive anywhere. -/
def recvFree : Proc → Prop
  | .skip | .div | .rvar _       => True
  | .seq ρ₁ ρ₂                   => recvFree ρ₁ ∧ recvFree ρ₂
  | .evtPfx (.recv _ _) _        => False
  | .evtPfx _ k                  => recvFree k
  | .guard _ ρ                   => recvFree ρ
  | .extChoice ρ₁ ρ₂             => recvFree ρ₁ ∧ recvFree ρ₂
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  => recvFree ρ₁ ∧ recvFree ρ₂ ∧ recvFree ρ_d
  | .mu _ ρ                      => recvFree ρ

/-- Receives occur only in `notified`, never in the constructor: `init` is
    receive-free. A platform invariant from MicroKit — a receive needs a
    delivered notification, impossible during the boot-time constructor phase.
    This is the always-true part of the old Wf4 observation (the receive-choice
    *shape* of the body is **not** enforced — it would contradict the drain
    idiom). Sends in `init` are allowed: they populate the initial buffer state
    Γ₀, which the global model supports. Stated as well-formedness rather than
    grammar because forbidding only receives (not sends) in `init` would need a
    separate restricted process type. -/
def InitRecvFree (prog : Program) : Prop :=
  ∀ (p : PDId) (pd : PDDecl), prog.pdDecl.lookup p = some pd →
    recvFree pd.init

-- ── WellFormed ────────────────────────────────────────────────────────

/-- A well-formed CoreFi system: the paper's Wf1–Wf3 (developer-facing checked
    conditions) plus the platform-structure and by-construction facts —
    grammar/declaration-enforced paper-side, carried as fields here.
    Capacities come from the channel declarations (`prog.capacity`). -/
structure WellFormed (prog : Program) : Prop where
  wf1 : Wf1 prog
  wf2 : Wf2 prog
  wf3 : Wf3 prog
  -- ── Platform structure (§4 Entry Points — MicroKit) ──
  /-- Every notified body is receive-headed: the `notified(channel)` dispatch
      shape, enforced by the entry-point grammar (issue #23). -/
  recvHeadedBodies : RecvHeadedBodies prog
  /-- Receives occur only in `notified`, never in `init` (a receive needs a
      delivered notification, impossible during the boot-time constructor). -/
  initRecvFree : InitRecvFree prog
  -- ── By-construction facts (declaration rules) ──
  chanEp : ChanEndpointsWf prog
  chanUsage : ChanUsageWf prog
  notifiedClosed : NotifiedClosed prog
  /-- Notified bodies use guarded recursion — §4's grammatical condition
      (`recGuarded` at every μ-binder), carried as a by-construction fact.
      (The handler *wrapper* `μX.(body; X)` is exempt — it is not user
      syntax; the metatheory tracks its shape separately.) -/
  notifiedGuarded : ∀ (p : PDId) (pd : PDDecl), prog.pdDecl.lookup p = some pd →
    pd.notifiedBody.allMuGuarded
  /-- Every μ-subterm of a notified body is closed under its own binder
      (inner loops recurse only to themselves — `rvar` is not surface
      syntax, so this is grammar-derived). -/
  notifiedMusClosed : ∀ (p : PDId) (pd : PDDecl), prog.pdDecl.lookup p = some pd →
    pd.notifiedBody.musClosed
  /-- Declared `ch.id` matches the lookup key. -/
  chanDeclIdWf : ∀ c ch, prog.chanDecl.lookup c = some ch → ch.id = c
  /-- Wf3's sync clause: default choices never head sync-channel events
      (`DefaultsSyncFree` — Ext-Default's negative premises are local, sync
      readiness is global; see the `defaultSyncFree` docstring). Replaces the
      old `chanUsageAsync` field, which scoped every body to async channels
      and made G-Sync vacuous: bodies may now use declared channels of
      *either* kind (declaredness itself comes from `chanUsage`). -/
  defaultsSyncFree : DefaultsSyncFree prog

end CoreFi
