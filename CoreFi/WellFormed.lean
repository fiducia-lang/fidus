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
* **Wf3** (the guard rule, fic's): at every choice, and at a guard standing
  alone, over the ⊤-convention branches (`branchesOf`), some branch's guard
  holds in every state (`branchesExhaustive`), and no two branches' guards
  hold together unless both receive, on different channels
  (`branchesApart`): there the message decides, as at the head of a
  notified body. A branch need not begin with an event: `[b] Skip` and a
  guarded loop variable `[b] X` are branches. Syntactically, every side of a
  choice begins with an event or a guard (`Proc.choicesLead`), as fic's
  rule has every branch guarded off the head and receiving at it: the
  flattening shares a choice's start location among its branches.
* **Grammar** (`Proc.grammatical`): a notified body is closed, uses guarded
  recursion, its inner loops recurse only to themselves, and it is
  tail-recursive.

Conditions are stated on `notifiedBody`; guards are `BExpr`, read in the store.

* **The protected entry point** (`ProtectedWf`): a protected body meets the
  grammar fact, Wf3 and channel usage, as a notified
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

/-- `p` may wait on `q`: the receiver of an async channel waits on its
    sender, for a message, and the sender of a sync channel waits on its
    receiver, for the rendezvous. Async sends never block (Send, or Loss at
    capacity), and the receiver of a sync channel does not wait for a call:
    it answers one when it is ready, and receives on no sync channel
    otherwise (`ProtectedWf.notifiedAsync`). So a sync channel is one edge,
    from its sender; with an edge back it would be a cycle on its own, and
    Wf2 would admit no sync channel. The sender edges are what exclude a
    mixed async/sync cycle. -/
def dependsOn (prog : Program) (p q : PDId) : Prop :=
  ∃ c ∈ prog.chans,
    match prog.channels.lookup c with
    | some ch =>
        (ch.kind = .async ∧ p = ch.receiver ∧ q = ch.sender) ∨
        (ch.kind = .sync ∧ p = ch.sender ∧ q = ch.receiver)
    | none    => False

/-- Wf2: `dependsOn` is acyclic. -/
def Wf2 (prog : Program) : Prop :=
  ∀ p, ¬ Relation.TransGen (dependsOn prog) p p

-- ── Wf3: the guard rule ─────────────────────────────────────────────

/-- The branches of a choice tree with their firing conditions, under the
    ⊤-guard convention: an unguarded branch is `[⊤]`-guarded and nested
    guards conjoin, so every collected branch is a guard-free leaf. -/
def branchesOf : Proc → List (BExpr × Proc)
  | .guard b ρ       => (branchesOf ρ).map (fun p => (.and b p.1, p.2))
  | .extChoice ρ₁ ρ₂ => branchesOf ρ₁ ++ branchesOf ρ₂
  | ρ                => [(.tt, ρ)]

/-- The head event of a branch leaf, when it begins with one, its payload
    erased: sends and receives per channel, computation events per name, and
    `Ω` the `hang` computation event (rule Div). -/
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

/-- The head shape of a primitive event, values erased — what `evtHead` reads
    off a branch leaf. -/
def PrimEvent.head : PrimEvent → EvtHead
  | .comp a   => .comp a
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

/-- Two branches are **apart** in a state: their firing conditions do not
    both hold in it, or both receive, on different channels. Symmetric. -/
def BranchesApart (σ : LocalStore) (γ : ChanView) (p q : BExpr × Proc) : Prop :=
  ¬ (p.1.eval σ γ = true ∧ q.1.eval σ γ = true) ∨
    ∃ c d, c ≠ d ∧ evtHead p.2 = some (.recv c) ∧ evtHead q.2 = some (.recv d)

theorem BranchesApart.symm {σ : LocalStore} {γ : ChanView} {p q : BExpr × Proc}
    (h : BranchesApart σ γ p q) : BranchesApart σ γ q p :=
  h.imp (fun h ⟨h₁, h₂⟩ => h ⟨h₂, h₁⟩) (fun ⟨c, d, hcd, hp, hq⟩ => ⟨d, c, hcd.symm, hq, hp⟩)

/-- In every state the branches are pairwise apart: at most one branch is
    enabled, but at a choice of receives on different channels. -/
def branchesApart (bs : List (BExpr × Proc)) : Prop :=
  ∀ (σ : LocalStore) (γ : ChanView), bs.Pairwise (BranchesApart σ γ)

/-- In every state some branch's firing condition holds. -/
def branchesExhaustive (bs : List (BExpr × Proc)) : Prop :=
  ∀ (σ : LocalStore) (γ : ChanView), ∃ p ∈ bs, p.1.eval σ γ = true

mutual

/-- Wf3 at every choice of a term: at a choice, and at a guard standing
    alone, the branches are apart and exhaustive (`branchesOf` flattens the
    guards and nested choices below it). -/
def choicesWf : Proc → Prop
  | .skip | .div | .rvar _       => True
  | .seq ρ₁ ρ₂                   => choicesWf ρ₁ ∧ choicesWf ρ₂
  | .evtPfx _ k                  => choicesWf k
  | .guard b ρ                   =>
      branchWf ρ ∧ branchesApart (branchesOf (.guard b ρ)) ∧
      branchesExhaustive (branchesOf (.guard b ρ))
  | .extChoice ρ₁ ρ₂             =>
      branchWf ρ₁ ∧ branchWf ρ₂ ∧
      branchesApart (branchesOf ρ₁ ++ branchesOf ρ₂) ∧
      branchesExhaustive (branchesOf ρ₁ ++ branchesOf ρ₂)
  | .mu _ ρ                      => choicesWf ρ

/-- Below a choice: guards and nested choices, checked at the top of the tree,
    over leaves that meet `choicesWf`. On a leaf it is `choicesWf`. -/
def branchWf : Proc → Prop
  | .guard _ ρ                   => branchWf ρ
  | .extChoice ρ₁ ρ₂             => branchWf ρ₁ ∧ branchWf ρ₂
  | .skip | .div | .rvar _       => True
  | .seq ρ₁ ρ₂                   => choicesWf ρ₁ ∧ choicesWf ρ₂
  | .evtPfx _ k                  => choicesWf k
  | .mu _ ρ                      => choicesWf ρ

end

/-- Begins with an event or a guard: the first edges of its flattening each
    carry an event or a pending guard, so it can share its start location
    with the other branches of a choice. A loop, a loop variable and `Skip`
    do not, nor a `;` whose left operand does not. -/
def Proc.leads : Proc → Prop
  | .evtPfx _ _ | .div | .guard _ _ => True
  | .extChoice ρ₁ ρ₂             => ρ₁.leads ∧ ρ₂.leads
  | .seq ρ₁ _                    => ρ₁.leads
  | .skip | .rvar _ | .mu _ _    => False

/-- Every side of every choice of a term begins with an event or a guard
    (`Proc.leads`): the guard rule's syntactic half, fic's "off the head
    every branch is guarded, at the head every branch receives". -/
def Proc.choicesLead : Proc → Prop
  | .skip | .div | .rvar _       => True
  | .seq ρ₁ ρ₂                   => ρ₁.choicesLead ∧ ρ₂.choicesLead
  | .evtPfx _ k                  => k.choicesLead
  | .guard _ ρ                   => ρ.choicesLead
  | .extChoice ρ₁ ρ₂             => ρ₁.leads ∧ ρ₂.leads ∧ ρ₁.choicesLead ∧ ρ₂.choicesLead
  | .mu _ ρ                      => ρ.choicesLead

/-- Wf3: every choice of every notified body meets the guard rule, both its
    halves: apart and exhaustive (`choicesWf`), every side leading
    (`Proc.choicesLead`). -/
def Wf3 (prog : Program) : Prop :=
  prog.allPDs fun pd => choicesWf pd.notifiedBody ∧ pd.notifiedBody.choicesLead

-- ── Grammar ─────────────────────────────────────────────────────────

/-- No recursion variable inside the left operand of a `;`: a named process
    is called only in tail position, so a self-reference is a back-edge to
    its loop head and the Ccfg is finite (`Ccfg/Flatten.lean`). -/
def Proc.tailRec : Proc → Prop
  | .skip | .div | .rvar _       => True
  | .evtPfx _ k                  => k.tailRec
  | .guard _ ρ                   => ρ.tailRec
  | .extChoice ρ₁ ρ₂             => ρ₁.tailRec ∧ ρ₂.tailRec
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
    notified body does (the grammar fact, Wf3 and channel usage), and the platform facts of `Microkit/Entry.lean`: it is
    `Skip` or receives at its head only, it receives sync channels only, and
    a notified body receives none. -/
structure ProtectedWf (prog : Program) : Prop where
  grammatical : prog.allPDs fun pd => pd.protectedBody.grammatical
  wf3 : prog.allPDs fun pd => choicesWf pd.protectedBody ∧ pd.protectedBody.choicesLead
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

/-- A well-formed CoreFi system: Wf1–Wf3, the grammar fact, the declaration facts, and the MicroKit platform structure
    (`Microkit/Entry.lean`). Capacities come from the declarations
    (`prog.capacity`). -/
structure WellFormed (prog : Program) : Prop where
  wf1 : Wf1 prog
  wf2 : Wf2 prog
  wf3 : Wf3 prog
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

/-- A PD's `notified` body is receive-headed, or `Skip`: an undeclared PD's. -/
theorem bodyOf_cases (hwf : WellFormed prog) (p : PDId) :
    recvHeaded (bodyOf prog p) ∨ bodyOf prog p = .skip := by
  by_cases hp : p ∈ prog.pds
  · obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
    exact .inl (by rw [bodyOf_eq hpd]; exact hwf.recvHeadedBodies p pd hpd)
  · exact .inr (bodyOf_undeclared hp)

theorem notifiedClosed (hwf : WellFormed prog) : prog.allPDs fun pd => pd.notifiedBody.closed :=
  fun p pd h => (hwf.notifiedGrammatical p pd h).1

theorem notifiedGuarded (hwf : WellFormed prog) : prog.allPDs fun pd => pd.notifiedBody.allMuGuarded :=
  fun p pd h => (hwf.notifiedGrammatical p pd h).2.1

theorem notifiedMusClosed (hwf : WellFormed prog) : prog.allPDs fun pd => pd.notifiedBody.musClosed :=
  fun p pd h => (hwf.notifiedGrammatical p pd h).2.2.1

end WellFormed

/-- An asynchronous channel of a well-formed program has room for a value. -/
theorem capacity_pos {prog : Program} (hwf : WellFormed prog) {c : ChanId} (hc : c ∈ prog.asyncChans) :
    0 < prog.capacity c := by
  simp only [Program.asyncChans, Finset.mem_filter] at hc
  obtain ⟨ch, hch⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hc.1)
  have := (hwf.wf1 c ch hch).2.2.2
  simp only [Program.asyncChans, Finset.mem_filter] at this
  exact this hc

end CoreFi
