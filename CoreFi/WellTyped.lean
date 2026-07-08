import CoreFi.Glts
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation

/-!
# §6 Well-Typedness (Wf1–Wf3) + Platform Structure

Reconstructed for the new local layer, revised per manuscripts issue #23
(deadlock-freedom hole). The paper's `def:well-typed` is **three checked
conditions plus platform-structure/by-construction guarantees**:

* **Unique endpoints** — by construction (Chan-Async requires p₁ ≠ p₂;
  Chan-Sync requires p₁.pri < p₂.pri).
* **Wf1** (channel engagement): each channel's sender body has ≥1 send on it
  (when the sender is a declared PD — environment/irq channels have none),
  the receiver body ≥1 recv, and `N_c ≥ 1` (async).
* **Wf2** (acyclic dependency): the channel dependency graph (edge
  receiver→sender, async + sync) is a DAG.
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

-- ── Wf1: Channel engagement ─────────────────────────────────────────

/-- Count syntactic sends on channel `c` in `ρ`. -/
def countSends (c : ChanId) : Proc → ℕ
  | .skip | .div | .rvar _       => 0
  | .seq ρ₁ ρ₂                   => countSends c ρ₁ + countSends c ρ₂
  | .evtPfx (.send c' _) k       => (if c' == c then 1 else 0) + countSends c k
  | .evtPfx _ k                  => countSends c k
  | .guard _ ρ                   => countSends c ρ
  | .extChoice ρ₁ ρ₂             => countSends c ρ₁ + countSends c ρ₂
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  => countSends c ρ₁ + countSends c ρ₂ + countSends c ρ_d
  | .mu _ ρ                      => countSends c ρ

/-- Count syntactic recvs on channel `c` in `ρ`. -/
def countRecvs (c : ChanId) : Proc → ℕ
  | .skip | .div | .rvar _       => 0
  | .seq ρ₁ ρ₂                   => countRecvs c ρ₁ + countRecvs c ρ₂
  | .evtPfx (.recv c' _) k       => (if c' == c then 1 else 0) + countRecvs c k
  | .evtPfx _ k                  => countRecvs c k
  | .guard _ ρ                   => countRecvs c ρ
  | .extChoice ρ₁ ρ₂             => countRecvs c ρ₁ + countRecvs c ρ₂
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  => countRecvs c ρ₁ + countRecvs c ρ₂ + countRecvs c ρ_d
  | .mu _ ρ                      => countRecvs c ρ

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
    (ch.sender ∈ prog.pds → 0 < countSends c (bodyOf prog ch.sender)) ∧
    0 < countRecvs c (bodyOf prog ch.receiver) ∧
    (c ∈ prog.asyncChans → 1 ≤ prog.capacity c)

-- ── Wf2: Acyclic channel dependency ─────────────────────────────────

/-- `dependsOn prog p q`: `p` (a receiver) waits for `q` (the sender) on some
    channel. Covers async and sync (mixed cycles still deadlock). -/
def dependsOn (prog : Program) (p q : PDId) : Prop :=
  ∃ c ∈ prog.chans,
    match prog.chanDecl.lookup c with
    | some ch => p = ch.receiver ∧ q = ch.sender
    | none    => False

/-- Wf2: the channel dependency graph is acyclic. -/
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

/-- Does `ρ` mention a recv on `c`? -/
def mentionsRecv (c : ChanId) : Proc → Prop
  | .skip | .div | .rvar _       => False
  | .seq ρ₁ ρ₂                   => mentionsRecv c ρ₁ ∨ mentionsRecv c ρ₂
  | .evtPfx (.recv c' _) k       => c' = c ∨ mentionsRecv c k
  | .evtPfx _ k                  => mentionsRecv c k
  | .guard _ ρ                   => mentionsRecv c ρ
  | .extChoice ρ₁ ρ₂             => mentionsRecv c ρ₁ ∨ mentionsRecv c ρ₂
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  => mentionsRecv c ρ₁ ∨ mentionsRecv c ρ₂ ∨ mentionsRecv c ρ_d
  | .mu _ ρ                      => mentionsRecv c ρ

/-- Does `ρ` mention a send on `c`? -/
def mentionsSend (c : ChanId) : Proc → Prop
  | .skip | .div | .rvar _       => False
  | .seq ρ₁ ρ₂                   => mentionsSend c ρ₁ ∨ mentionsSend c ρ₂
  | .evtPfx (.send c' _) k       => c' = c ∨ mentionsSend c k
  | .evtPfx _ k                  => mentionsSend c k
  | .guard _ ρ                   => mentionsSend c ρ
  | .extChoice ρ₁ ρ₂             => mentionsSend c ρ₁ ∨ mentionsSend c ρ₂
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  => mentionsSend c ρ₁ ∨ mentionsSend c ρ₂ ∨ mentionsSend c ρ_d
  | .mu _ ρ                      => mentionsSend c ρ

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
    Γ₀, which the global model supports. Stated as well-typedness rather than
    grammar because forbidding only receives (not sends) in `init` would need a
    separate restricted process type. -/
def InitRecvFree (prog : Program) : Prop :=
  ∀ (p : PDId) (pd : PDDecl), prog.pdDecl.lookup p = some pd →
    recvFree pd.init

-- ── WellTyped ────────────────────────────────────────────────────────

/-- A well-typed CoreFi system: the paper's Wf1–Wf3 (developer-facing checked
    conditions) plus the platform-structure and by-construction facts —
    grammar/declaration-enforced paper-side, carried as fields here.
    Capacities come from the channel declarations (`prog.capacity`). -/
structure WellTyped (prog : Program) : Prop where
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
  /-- Standalone channel events in a body are on async channels; sync
      communication is handled by G-Sync at the global level (async-fragment
      scope of the mechanisation). -/
  chanUsageAsync : ∀ (p : PDId) (pd : PDDecl), prog.pdDecl.lookup p = some pd →
    (∀ c, mentionsSend c pd.notifiedBody →
      ∃ ch, prog.chanDecl.lookup c = some ch ∧ ch.kind = .async) ∧
    (∀ c, mentionsRecv c pd.notifiedBody →
      ∃ ch, prog.chanDecl.lookup c = some ch ∧ ch.kind = .async)

end CoreFi
