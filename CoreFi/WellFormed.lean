import CoreFi.Glts
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation

/-!
# Well-formedness (Wf1–Wf3) and platform structure

The paper's `def:well-formed`: three checked conditions plus by-construction
facts.

* **Unique endpoints** — by construction (Chan-Async requires p₁ ≠ p₂;
  Chan-Sync requires p₁.pri < p₂.pri).
* **Wf1** (channel engagement): the sender body has a send on the channel
  (when the sender is a declared PD — interrupt channels have no sender
  body), the receiver body a receive, and `N_c ≥ 1` for async channels.
* **Wf2** (acyclic dependency): the wait relation `dependsOn` — receiver →
  sender for every channel, sender → receiver for sync channels, since a
  rendezvous sender waits on its partner — is acyclic.
* **Wf3** (choice partition): over the ⊤-guard-convention branches of each
  external choice (`branchesOf`: unguarded branches are `[⊤]`-guarded, nested
  guards merge by conjunction), branches with the same head event have
  mutually exclusive guards; a plain choice is exhaustive; a default choice
  need not be. Branches are event-headed (`branchWf`), which is what makes
  "the same event" well-defined and keeps determinism after μ-unfolding.
  Standalone guards are ill-formed. **Sync clause** (`DefaultsSyncFree`):
  branches directly under a `default` never head a sync-channel event, since
  Ext-Default's negative premises are local and sync readiness is not.
  **Receive clause** (`DefaultsRecvFree`): nor a receive, since a receive on
  an empty buffer is disabled under a true guard, and the Ccfg renders the
  negative premises as the negated branch guards (`Lowering.lean`).

## Platform structure (entry points)

Not Wf conditions but the MicroKit contract, enforced by the entry-point
grammar and carried here as by-construction facts:

* **Receive-headed dispatch** (`recvHeaded`): every notified body begins with
  its receive events, so no PD is ever silently quiescent.
* **Receive-free `init`** (`InitRecvFree`), run once.
* **Tail recursion** (`NotifiedTailRec`): a named process is called only in
  tail position, so every loop lowers to a back-edge of a finite Ccfg.
* The handler loop `handler = μX.(notifiedBody; X)` (`Syntax.lean`).

Conditions are stated on `notifiedBody`; guards are `BExpr` over `(σ, γ)`.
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
    The paper's open-system assumption made explicit: `irq?n`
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
    genuine *waiting* state — a wait the receiver→sender edges alone cannot
    see. Buffered sends never block (Send with room, Loss at capacity), so
    async channels need no sender edge; a pure sync cycle is already excluded
    by Chan-Sync's priority order, but a mixed cycle threading a sync
    sender-wait through async receiver-waits genuinely deadlocks, and the
    sender edges are what let `deadlock_freedom` rule it out. -/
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
    ill-formed (it would block for ever once false). A plain external choice
    is disjoint and exhaustive over its ⊤-convention branches; a default
    choice need only be disjoint (ρ_d covers the gap). Branches are
    event-headed (`branchWf`): "branches offering the same event" is only
    well-defined when a branch's first event is syntax, and a bare-`rvar`
    branch is genuinely nondeterministic after μ-unfolding. -/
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

    **Rationale.** Ext-Default's negative premises `¬ canStep` are sound
    only over *locally decidable* enabledness,
    and sync readiness — the rendezvous partner's offer — is the one
    enabledness fact the local semantics cannot see: a sync-headed branch
    never `canStep`s (sync channels have no buffer entry) even when its
    partner stands ready globally. A sync branch under a default would
    therefore let the escape fire (and let `terminated` hold) while G-Sync
    was enabled, silently turning "nothing enabled → take the default" into
    "nothing *locally visible* enabled". The clause restores "locally stuck ⇒
    globally stuck" for the escape's negative premises.

    The alternative reading — `default` means "nothing locally pending", and
    the default-versus-G-Sync race is accepted as nondeterminism — is not
    taken.

    **Consumers**: the determinism development — this clause is what makes a
    branch offer under a default impossible on a sync channel
    (`no_branch_sendOffer_sync`, `SyncDeterminismWf.lean`). The
    deadlock-freedom proof does not consume it. -/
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

/-- **Wf3, receive clause**: no branch of a *default* choice heads a receive.
    On the Ccfg (`Lowering.lean`) Ext-Default's negative premises become the
    pure guard `¬(b_P ∨ b_Q)` over the ⊤-convention branch guards. That guard
    coincides with the premises exactly when a branch under a true guard is
    enabled: computation and async-send heads always are, sync heads are
    excluded by the sync clause, and a receive on an empty buffer is not.
    The C backend rejects the same shape. -/
def Proc.defaultRecvFree : Proc → Prop
  | .skip | .div | .rvar _       => True
  | .evtPfx _ k                  => k.defaultRecvFree
  | .guard _ ρ                   => ρ.defaultRecvFree
  | .extChoice ρ₁ ρ₂             => ρ₁.defaultRecvFree ∧ ρ₂.defaultRecvFree
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  =>
      (∀ pr ∈ branchesOf ρ₁ ++ branchesOf ρ₂, ∀ c, evtHead pr.2 ≠ some (.recv c)) ∧
      ρ₁.defaultRecvFree ∧ ρ₂.defaultRecvFree ∧ ρ_d.defaultRecvFree
  | .seq ρ₁ ρ₂                   => ρ₁.defaultRecvFree ∧ ρ₂.defaultRecvFree
  | .mu _ ρ                      => ρ.defaultRecvFree

/-- The receive clause of Wf3, program-level. -/
def DefaultsRecvFree (prog : Program) : Prop :=
  ∀ (p : PDId) (pd : PDDecl), prog.pdDecl.lookup p = some pd →
    pd.notifiedBody.defaultRecvFree

-- ── Platform structure: receive-headed entry points ──────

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

/-- No recursion variable inside the left operand of a `;`: a named process
    is called only in tail position (grammar), so a self-reference is a
    back-edge to its loop head and the Ccfg is finite (`Lowering.lean`); a
    non-tail reference would need a return stack. -/
def Proc.tailRec : Proc → Prop
  | .skip | .div | .rvar _       => True
  | .evtPfx _ k                  => k.tailRec
  | .guard _ ρ                   => ρ.tailRec
  | .extChoice ρ₁ ρ₂             => ρ₁.tailRec ∧ ρ₂.tailRec
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  => ρ₁.tailRec ∧ ρ₂.tailRec ∧ ρ_d.tailRec
  | .seq ρ₁ ρ₂                   => ρ₁.closed ∧ ρ₁.tailRec ∧ ρ₂.tailRec
  | .mu _ ρ                      => ρ.tailRec

/-- Every notified body is tail-recursive (grammar-derived). -/
def NotifiedTailRec (prog : Program) : Prop :=
  ∀ (p : PDId) (pd : PDDecl), prog.pdDecl.lookup p = some pd →
    pd.notifiedBody.tailRec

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
    Sends in `init` are allowed: they populate the initial buffer state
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
      shape, enforced by the entry-point grammar. -/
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
  /-- Notified bodies are tail-recursive: a named process is called only in
      tail position (grammar-derived), which is what makes every loop a
      back-edge of the Ccfg. -/
  notifiedTailRec : NotifiedTailRec prog
  /-- Declared `ch.id` matches the lookup key. -/
  chanDeclIdWf : ∀ c ch, prog.chanDecl.lookup c = some ch → ch.id = c
  /-- Wf3's sync clause: default choices never head sync-channel events
      (`DefaultsSyncFree`; see the `defaultSyncFree` docstring). Bodies may
      use declared channels of either kind; declaredness comes from
      `chanUsage`. -/
  defaultsSyncFree : DefaultsSyncFree prog
  /-- Wf3's receive clause: default choices never head a receive
      (`DefaultsRecvFree`; see the `Proc.defaultRecvFree` docstring). -/
  defaultsRecvFree : DefaultsRecvFree prog

end CoreFi
