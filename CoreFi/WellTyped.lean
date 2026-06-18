import CoreFi.Glts
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation

/-!
# §6 Well-Typedness (Wf1–Wf3)

Reconstructed for the new local layer. The paper's `def:well-typed` is **three
conditions plus by-construction guarantees**:

* **Unique endpoints** — by construction (Chan-Async requires p₁ ≠ p₂;
  Chan-Sync requires p₁.pri < p₂.pri).
* **Wf1** (channel engagement): each channel's sender body has ≥1 send on it,
  the receiver body ≥1 recv, and `N_c ≥ 1` (async).
* **Wf2** (acyclic dependency): the channel dependency graph (edge
  receiver→sender, async + sync) is a DAG.
* **Wf3** (choice partition): per external choice — same-label branches have
  mutually exclusive guards (disjointness); a plain (non-default) guarded choice
  is exhaustive; a default choice need not be (ρ_d covers the gap).

Conditions are stated on **`notifiedBody`** — the user-written handler body —
since `handler = μX.(notifiedBody; X)` is grammar-derived (§4 Entry Points).
Guards are `BExpr` evaluated over `(σ, γ)`.

## Removed relative to the old mechanisation

* **Wf4 / `recvChoice` / `noRecv`-body** is **dropped**. It assumed each
  invocation performs a single recv with a recv-free body — which contradicts
  the **drain idiom** (a driver's body is a `μ`-loop of repeated receives) that
  the merged-recursion handler model (DD-1) is built around. It was also a
  Lean-only condition, absent from the paper. DeadlockFree must instead derive
  "a stuck PD is blocked at a receive" from Wf3 (a guarded choice always has an
  enabled branch) + send-always-enabled + the open-system irq assumption.
* **`handlerLocalProgress`** is dropped as a *stated* condition; local progress
  is a DeadlockFree proof obligation, not an assumption.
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

/-- Wf1: for each declared channel, the sender body engages it with ≥1 send, the
    receiver body with ≥1 recv, and async capacity is ≥1. -/
def Wf1 (prog : Program) : Prop :=
  ∀ c : ChanId, ∀ ch : Chan, prog.chanDecl.lookup c = some ch →
    0 < countSends c (bodyOf prog ch.sender) ∧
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

/-- First channel event of `ρ`: `(channel, isSend)`, or `none`. -/
def firstChanEvent : Proc → Option (ChanId × Bool)
  | .skip | .div | .rvar _        => none
  | .seq ρ₁ ρ₂                    => (firstChanEvent ρ₁).orElse (fun _ => firstChanEvent ρ₂)
  | .evtPfx (.send c _) _         => some (c, true)
  | .evtPfx (.recv c _) _         => some (c, false)
  | .evtPfx (.comp _ _) k         => firstChanEvent k
  | .guard _ ρ                    => firstChanEvent ρ
  | .extChoice ρ₁ ρ₂              => (firstChanEvent ρ₁).orElse (fun _ => firstChanEvent ρ₂)
  | .extChoiceDefault ρ₁ ρ₂ _     => (firstChanEvent ρ₁).orElse (fun _ => firstChanEvent ρ₂)
  | .mu _ ρ                       => firstChanEvent ρ

/-- No standalone guards: `Proc.guard` appears only inside an external choice. -/
def noStandaloneGuard : Proc → Prop
  | .guard _ _              => False
  | .skip | .div | .rvar _  => True
  | .seq ρ₁ ρ₂              => noStandaloneGuard ρ₁ ∧ noStandaloneGuard ρ₂
  | .evtPfx _ k             => noStandaloneGuard k
  | .extChoice _ _          => True
  | .extChoiceDefault _ _ _ => True
  | .mu _ ρ                 => noStandaloneGuard ρ

/-- The immediate guarded branches `[b]ρ` of an external choice. -/
def guardBranches : Proc → List (BExpr × Proc)
  | .guard b ρ                => [(b, ρ)]
  | .extChoice ρ₁ ρ₂          => guardBranches ρ₁ ++ guardBranches ρ₂
  | .extChoiceDefault ρ₁ ρ₂ _ => guardBranches ρ₁ ++ guardBranches ρ₂
  | _                         => []

/-- Branch disjointness: two distinct branches offering the **same** first event
    have mutually exclusive guards (so at most one fires for a given label —
    the determinism ingredient). Branches with distinct events are unconstrained. -/
def branchDisjoint (bs : List (BExpr × Proc)) : Prop :=
  ∀ i j : Fin bs.length, i ≠ j →
    firstChanEvent bs[i].2 = firstChanEvent bs[j].2 →
    ∀ (σ : LocalStore) (γ : ChanView),
      ¬ (bs[i].1.eval σ γ = true ∧ bs[j].1.eval σ γ = true)

/-- Exhaustiveness: in every state, some branch guard holds. -/
def guardsExhaustive (bs : List (BExpr × Proc)) : Prop :=
  ∀ (σ : LocalStore) (γ : ChanView), ∃ b ∈ bs.map Prod.fst, b.eval σ γ = true

/-- Per-node choice well-formedness: a plain external choice must be disjoint and
    exhaustive; a default choice need only be disjoint (ρ_d covers the gap). -/
def choicesWf : Proc → Prop
  | .skip | .div | .rvar _       => True
  | .seq ρ₁ ρ₂                   => choicesWf ρ₁ ∧ choicesWf ρ₂
  | .evtPfx _ k                  => choicesWf k
  | .guard _ ρ                   => choicesWf ρ
  | .extChoice ρ₁ ρ₂             =>
      let bs := guardBranches (.extChoice ρ₁ ρ₂)
      branchDisjoint bs ∧ guardsExhaustive bs ∧ choicesWf ρ₁ ∧ choicesWf ρ₂
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  =>
      let bs := guardBranches (.extChoiceDefault ρ₁ ρ₂ ρ_d)
      branchDisjoint bs ∧ choicesWf ρ₁ ∧ choicesWf ρ₂ ∧ choicesWf ρ_d
  | .mu _ ρ                      => choicesWf ρ

/-- Wf3: no standalone guards, and every external choice is partition-correct. -/
def Wf3 (prog : Program) : Prop :=
  ∀ (p : PDId) (pd : PDDecl), prog.pdDecl.lookup p = some pd →
    noStandaloneGuard pd.notifiedBody ∧ choicesWf pd.notifiedBody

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

/-- Channel endpoints are declared PDs. -/
def ChanEndpointsWf (prog : Program) : Prop :=
  ∀ c : ChanId, ∀ ch : Chan, prog.chanDecl.lookup c = some ch →
    ch.sender ∈ prog.pds ∧ ch.receiver ∈ prog.pds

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

/-- A well-typed CoreFi system: the paper's Wf1–Wf3 plus the by-construction
    structural facts. Capacities come from the channel declarations
    (`prog.capacity`). -/
structure WellTyped (prog : Program) : Prop where
  wf1 : Wf1 prog
  wf2 : Wf2 prog
  wf3 : Wf3 prog
  chanEp : ChanEndpointsWf prog
  chanUsage : ChanUsageWf prog
  notifiedClosed : NotifiedClosed prog
  /-- Receives occur only in `notified`, never in `init` (MicroKit platform
      invariant; the always-true part of the old Wf4 — the recv-choice body
      *shape* is deliberately not enforced, to allow draining). -/
  initRecvFree : InitRecvFree prog
  /-- Declared `ch.id` matches the lookup key. -/
  chanDeclIdWf : ∀ c ch, prog.chanDecl.lookup c = some ch → ch.id = c
  /-- Standalone channel events in a body are on async channels; sync
      communication is handled by G-Sync at the global level. -/
  chanUsageAsync : ∀ (p : PDId) (pd : PDDecl), prog.pdDecl.lookup p = some pd →
    (∀ c, mentionsSend c pd.notifiedBody →
      ∃ ch, prog.chanDecl.lookup c = some ch ∧ ch.kind = .async) ∧
    (∀ c, mentionsRecv c pd.notifiedBody →
      ∃ ch, prog.chanDecl.lookup c = some ch ∧ ch.kind = .async)

end CoreFi
