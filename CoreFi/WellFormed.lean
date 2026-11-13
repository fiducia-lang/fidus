module

public import CoreFi.Glts
public import CoreFi.Microkit.Entry
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Relation

/-!
# Well-formedness

The paper's `def:well-formed`: three checked conditions, one grammar fact and
the platform structure of `Microkit/Entry.lean`, bundled as `WellFormed`.

* **Wf1** (channel engagement): a declared sender's body sends on the
  channel, the receiver's body receives on it, and async capacity is ≥ 1.
* **Wf2** (acyclic dependency): the wait relation `dependsOn` is acyclic.
* **Wf3** (choice partition): over the ⊤-convention branches of every
  external choice (`branchesOf`), branches with the same head event have
  mutually exclusive guards; a plain choice is exhaustive; branches are
  event-headed (`branchWf`); a standalone guard is ill-formed. **Default
  clause** (`DefaultsLocal`): a branch directly under a `default` heads a
  computation event or an async send, the heads whose enabledness the local
  semantics decides, so that Ext-Default's negative premises are local.
  Determinism consumes its sync consequence, no sync head
  (`defaultSyncFree`); the flattening's simulations carry the clause itself.
* **Grammar** (`Proc.grammatical`): a notified body is closed, uses guarded
  recursion, its inner loops recurse only to themselves, and it is
  tail-recursive.

Conditions are stated on `notifiedBody`; guards are `BExpr` over `(σ, γ)`.

* **The protected entry point** (`ProtectedWf`): a protected body meets the
  grammar fact, Wf3 with its default clause and channel usage, as a notified
  body does; it is `Skip` or receives at its head only (`recvAtHead`), on
  sync channels its PD is the receiver of; and a notified body receives no
  sync channel.
-/

@[expose] public section

namespace CoreFi

-- ── Quantifying over declarations ────────────────────────────────────

/-- `Q` holds of every declared PD. -/
abbrev Program.allPDs (prog : Program) (Q : Orchestration → Prop) : Prop :=
  ∀ (p : PDId) (pd : Orchestration), prog.orchestrations.lookup p = some pd → Q pd

/-- `Q` holds of every declared channel. -/
abbrev Program.allChans (prog : Program) (Q : ChanId → Chan → Prop) : Prop :=
  ∀ (c : ChanId) (ch : Chan), prog.channels.lookup c = some ch → Q c ch

-- ── Wf1: Channel engagement ─────────────────────────────────────────

/-- Wf1: a declared sender sends on the channel, from its notified or its
    protected body (an environment channel has no sender body); the receiver
    receives on it, an async channel in its notified body and a sync channel
    in its protected body; and an async channel has capacity ≥ 1. -/
def Wf1 (prog : Program) : Prop :=
  prog.allChans fun c ch =>
    (ch.sender ∈ prog.pds →
      mentionsSend c (bodyOf prog ch.sender) ∨ mentionsSend c (protectedOf prog ch.sender)) ∧
    (ch.kind = .async → mentionsRecv c (bodyOf prog ch.receiver)) ∧
    (ch.kind = .sync → mentionsRecv c (protectedOf prog ch.receiver)) ∧
    (c ∈ prog.asyncChans → 1 ≤ prog.capacity c)

-- ── Wf2: Acyclic channel dependency ─────────────────────────────────

/-- `p` may wait on `q`: the receiver of any channel waits on its sender, and
    the sender of a sync channel also waits on its receiver, since a
    rendezvous blocks. Async sends never block (Send, or Loss at capacity).
    The sender edges are what exclude a mixed async/sync cycle; a pure sync
    cycle is already excluded by Chan-Sync's priority order. -/
def dependsOn (prog : Program) (p q : PDId) : Prop :=
  ∃ c ∈ prog.chans,
    match prog.channels.lookup c with
    | some ch =>
        (p = ch.receiver ∧ q = ch.sender) ∨
        (ch.kind = .sync ∧ p = ch.sender ∧ q = ch.receiver)
    | none    => False

/-- Wf2: `dependsOn` is acyclic. -/
def Wf2 (prog : Program) : Prop :=
  ∀ p, ¬ Relation.TransGen (dependsOn prog) p p

-- ── Wf3: Choice partition ───────────────────────────────────────────

/-- The branches of a choice tree with their firing conditions, under the
    ⊤-guard convention: an unguarded branch is `[⊤]`-guarded and nested
    guards conjoin, so every collected branch is a guard-free leaf. -/
def branchesOf : Proc → List (BExpr × Proc)
  | .guard b ρ       => (branchesOf ρ).map (fun p => (.and b p.1, p.2))
  | .extChoice ρ₁ ρ₂ => branchesOf ρ₁ ++ branchesOf ρ₂
  | ρ                => [(.tt, ρ)]

/-- The head event of a branch leaf, for "the same event" in disjointness:
    sends and receives collide per channel, computation events per name,
    and `Ω` is the `hang` computation event (rule Div). -/
inductive EvtHead : Type where
  | comp (a : Var)   : EvtHead
  | send (c : ChanId) : EvtHead
  | recv (c : ChanId) : EvtHead
  deriving DecidableEq, Repr

/-- The head of an event, its payload erased. -/
def Evt.head : Evt → EvtHead
  | .comp a _ => .comp a
  | .send c _ => .send c
  | .recv c _ => .recv c

def evtHead : Proc → Option EvtHead
  | .evtPfx (.comp a _) _ => some (.comp a)
  | .evtPfx (.send c _) _ => some (.send c)
  | .evtPfx (.recv c _) _ => some (.recv c)
  | .div                  => some (.comp hangName)
  | _                     => none

theorem evtHead_evtPfx (e : Evt) (k : Proc) : evtHead (.evtPfx e k) = some e.head := by
  cases e <;> rfl

/-- Two branches with the same head event have mutually exclusive firing
    conditions. Symmetric, so `Pairwise` suffices. -/
def branchesDisjoint (bs : List (BExpr × Proc)) : Prop :=
  bs.Pairwise (fun p q => evtHead p.2 = evtHead q.2 →
    ∀ (σ : LocalStore) (γ : ChanView),
      ¬ (p.1.eval σ γ = true ∧ q.1.eval σ γ = true))

/-- In every state some branch's firing condition holds. -/
def branchesExhaustive (bs : List (BExpr × Proc)) : Prop :=
  ∀ (σ : LocalStore) (γ : ChanView), ∃ p ∈ bs, p.1.eval σ γ = true

mutual

/-- Wf3 at every choice of a term. A standalone guard is ill-formed (false,
    it blocks for ever). A plain choice is disjoint and exhaustive over its
    ⊤-convention branches; a default choice need only be disjoint. -/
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

/-- A branch: guards and nested choices over event-prefix or `Ω` leaves,
    whose continuations satisfy `choicesWf`. Disjointness and exhaustiveness
    are checked once, at the top of the tree, where `branchesOf` flattens. -/
def branchWf : Proc → Prop
  | .evtPfx _ k      => choicesWf k
  | .div             => True
  | .guard _ ρ       => branchWf ρ
  | .extChoice ρ₁ ρ₂ => branchWf ρ₁ ∧ branchWf ρ₂
  | _                => False

end

/-- Wf3: every choice of every notified body is partition-correct. -/
def Wf3 (prog : Program) : Prop :=
  prog.allPDs fun pd => choicesWf pd.notifiedBody

-- ── Wf3, default clause ─────────────────────────────────────────────

/-- Every branch head directly under a `default` satisfies `P`. -/
def defaultHeads (P : Option EvtHead → Prop) : Proc → Prop
  | .skip | .div | .rvar _       => True
  | .seq ρ₁ ρ₂                   => defaultHeads P ρ₁ ∧ defaultHeads P ρ₂
  | .evtPfx _ k                  => defaultHeads P k
  | .guard _ ρ                   => defaultHeads P ρ
  | .extChoice ρ₁ ρ₂             => defaultHeads P ρ₁ ∧ defaultHeads P ρ₂
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  =>
      (∀ pr ∈ branchesOf ρ₁ ++ branchesOf ρ₂, P (evtHead pr.2)) ∧
      defaultHeads P ρ₁ ∧ defaultHeads P ρ₂ ∧ defaultHeads P ρ_d
  | .mu _ ρ                      => defaultHeads P ρ

theorem defaultHeads_mono {P Q : Option EvtHead → Prop} (hPQ : ∀ h, P h → Q h) :
    ∀ ρ : Proc, defaultHeads P ρ → defaultHeads Q ρ
  | .skip, h | .div, h | .rvar _, h => h
  | .seq ρ₁ ρ₂, h => ⟨defaultHeads_mono hPQ ρ₁ h.1, defaultHeads_mono hPQ ρ₂ h.2⟩
  | .evtPfx _ k, h => defaultHeads_mono hPQ k h
  | .guard _ ρ, h => defaultHeads_mono hPQ ρ h
  | .extChoice ρ₁ ρ₂, h => ⟨defaultHeads_mono hPQ ρ₁ h.1, defaultHeads_mono hPQ ρ₂ h.2⟩
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, h =>
      ⟨fun pr hpr => hPQ _ (h.1 pr hpr), defaultHeads_mono hPQ ρ₁ h.2.1,
       defaultHeads_mono hPQ ρ₂ h.2.2.1, defaultHeads_mono hPQ ρ_d h.2.2.2⟩
  | .mu _ ρ, h => defaultHeads_mono hPQ ρ h

/-- A head whose enabledness the local semantics decides: a computation
    event, or a send on an async channel. A receive on an empty buffer is
    disabled under a true guard, and a sync event's readiness is its
    partner's, which the local semantics cannot see. -/
def localHead (isSync : ChanId → Prop) : Option EvtHead → Prop
  | some (.comp _) => True
  | some (.send c) => ¬ isSync c
  | _              => False

/-- **Wf3, default clause**: every branch directly under a `default` of a
    notified body has a local head, at the declared sync channels. The C
    backend rejects the same shapes; the Ccfg flattens the negative premises
    to the pure guard `¬(b_P ∨ b_Q)` (`Ccfg/Flatten.lean`). -/
def DefaultsLocal (prog : Program) : Prop :=
  prog.allPDs fun pd => defaultHeads (localHead (· ∈ prog.syncChans)) pd.notifiedBody

/-- The sync consequence: no branch under a `default` heads a sync event.
    Parameterised by the sync predicate, so it can travel along runs. -/
def defaultSyncFree (isSync : ChanId → Prop) : Proc → Prop :=
  defaultHeads fun h => ∀ c, isSync c → h ≠ some (.send c) ∧ h ≠ some (.recv c)

theorem localHead_syncFree {isSync : ChanId → Prop} :
    ∀ {h : Option EvtHead}, localHead isSync h →
      ∀ c, isSync c → h ≠ some (.send c) ∧ h ≠ some (.recv c)
  | some (.comp _), _, _, _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | some (.send _), hl, _, hc => ⟨fun h => (by cases h; exact hl hc), fun h => nomatch h⟩
  | some (.recv _), hl, _, _ => (hl : False).elim
  | none, hl, _, _ => (hl : False).elim

/-- Fewer sync channels, more local heads. -/
theorem localHead_mono {isSync isSync' : ChanId → Prop} (h : ∀ c, isSync' c → isSync c) :
    ∀ {hd : Option EvtHead}, localHead isSync hd → localHead isSync' hd
  | some (.comp _), _ => trivial
  | some (.send c), hl => fun hc => hl (h c hc)
  | some (.recv _), hl => (hl : False).elim
  | none, hl => (hl : False).elim

-- ── Grammar ─────────────────────────────────────────────────────────

/-- No recursion variable inside the left operand of a `;`: a named process
    is called only in tail position, so a self-reference is a back-edge to
    its loop head and the Ccfg is finite (`Ccfg/Flatten.lean`). -/
def Proc.tailRec : Proc → Prop
  | .skip | .div | .rvar _       => True
  | .evtPfx _ k                  => k.tailRec
  | .guard _ ρ                   => ρ.tailRec
  | .extChoice ρ₁ ρ₂             => ρ₁.tailRec ∧ ρ₂.tailRec
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  => ρ₁.tailRec ∧ ρ₂.tailRec ∧ ρ_d.tailRec
  | .seq ρ₁ ρ₂                   => ρ₁.closed ∧ ρ₁.tailRec ∧ ρ₂.tailRec
  | .mu _ ρ                      => ρ.tailRec

/-- The image of the surface grammar: closed (`rvar` is not surface syntax),
    guarded recursion at every μ, inner loops recurse only to themselves,
    and tail recursion. -/
def Proc.grammatical (ρ : Proc) : Prop :=
  ρ.closed ∧ ρ.allMuGuarded ∧ ρ.musClosed ∧ ρ.tailRec

-- ── Declarations ────────────────────────────────────────────────────

/-- A PD sends only on channels it is the declared sender of, and receives
    only on channels it is the declared receiver of. -/
def ChanUsageWf (prog : Program) : Prop :=
  ∀ (p : PDId) (pd : Orchestration), prog.orchestrations.lookup p = some pd →
    (∀ c, mentionsSend c pd.notifiedBody →
      ∃ ch, prog.channels.lookup c = some ch ∧ ch.sender = p) ∧
    (∀ c, mentionsRecv c pd.notifiedBody →
      ∃ ch, prog.channels.lookup c = some ch ∧ ch.receiver = p)

-- ── The protected entry point ───────────────────────────────────────

/-- **The protected side of well-formedness.** A protected body meets what a
    notified body does (the grammar fact, Wf3 with its default clause, and
    channel usage), and the platform facts of `Microkit/Entry.lean`: it is
    `Skip` or receives at its head only, it receives sync channels only, and
    a notified body receives none. -/
structure ProtectedWf (prog : Program) : Prop where
  grammatical : prog.allPDs fun pd => pd.protectedBody.grammatical
  wf3 : prog.allPDs fun pd => choicesWf pd.protectedBody
  defaultsLocal : prog.allPDs fun pd =>
    defaultHeads (localHead (· ∈ prog.syncChans)) pd.protectedBody
  /-- A protected body sends only on channels its PD is the sender of, and
      receives only on sync channels its PD is the receiver of. -/
  chanUsage : ∀ (p : PDId) (pd : Orchestration), prog.orchestrations.lookup p = some pd →
    (∀ c, mentionsSend c pd.protectedBody →
      ∃ ch, prog.channels.lookup c = some ch ∧ ch.sender = p) ∧
    (∀ c, mentionsRecv c pd.protectedBody →
      ∃ ch, prog.channels.lookup c = some ch ∧ ch.receiver = p ∧ ch.kind = .sync)
  /-- `Skip` for a PD that receives no sync channel; else receive-headed,
      with no receive after the head. -/
  headed : prog.allPDs fun pd => pd.protectedBody = .skip ∨ recvAtHead pd.protectedBody
  /-- A notified body receives no sync channel: a call does not notify. -/
  notifiedAsync : prog.allPDs fun pd => ∀ c, mentionsRecv c pd.notifiedBody → c ∉ prog.syncChans

-- ── WellFormed ────────────────────────────────────────────────────────

/-- A well-formed CoreFi system: Wf1–Wf3 with the default clause, the
    grammar fact, the declaration facts, and the MicroKit platform structure
    (`Microkit/Entry.lean`). Capacities come from the declarations
    (`prog.capacity`). -/
structure WellFormed (prog : Program) : Prop where
  wf1 : Wf1 prog
  wf2 : Wf2 prog
  wf3 : Wf3 prog
  defaultsLocal : DefaultsLocal prog
  /-- Every notified body is in the image of the surface grammar. -/
  notifiedGrammatical : prog.allPDs fun pd => pd.notifiedBody.grammatical
  chanUsage : ChanUsageWf prog
  -- ── MicroKit (`Microkit/Entry.lean`) ──
  /-- A notified body receives at its head and nowhere else: an invocation
      is for one message. -/
  notifiedHeaded : prog.allPDs fun pd => recvAtHead pd.notifiedBody
  chanEp : ChanEndpointsWf prog
  protectedWf : ProtectedWf prog

namespace WellFormed

variable {prog : Program}

/-- A notified body is receive-headed. -/
theorem recvHeadedBodies (hwf : WellFormed prog) :
    prog.allPDs fun pd => recvHeaded pd.notifiedBody :=
  fun p pd h => recvHeaded_of_recvAtHead _ (hwf.notifiedHeaded p pd h)

theorem notifiedClosed (hwf : WellFormed prog) : prog.allPDs fun pd => pd.notifiedBody.closed :=
  fun p pd h => (hwf.notifiedGrammatical p pd h).1

theorem notifiedGuarded (hwf : WellFormed prog) : prog.allPDs fun pd => pd.notifiedBody.allMuGuarded :=
  fun p pd h => (hwf.notifiedGrammatical p pd h).2.1

theorem notifiedMusClosed (hwf : WellFormed prog) : prog.allPDs fun pd => pd.notifiedBody.musClosed :=
  fun p pd h => (hwf.notifiedGrammatical p pd h).2.2.1

theorem notifiedTailRec (hwf : WellFormed prog) : prog.allPDs fun pd => pd.notifiedBody.tailRec :=
  fun p pd h => (hwf.notifiedGrammatical p pd h).2.2.2

theorem defaultsSyncFree (hwf : WellFormed prog) :
    prog.allPDs fun pd => defaultSyncFree (· ∈ prog.syncChans) pd.notifiedBody :=
  fun p pd h => defaultHeads_mono (fun _ hl => localHead_syncFree hl) _ (hwf.defaultsLocal p pd h)

end WellFormed

end CoreFi
