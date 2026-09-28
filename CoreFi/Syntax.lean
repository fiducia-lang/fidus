import CoreFi.Util
import Mathlib.Data.Finmap

/-!
# Abstract syntax

Paper BNF (§Processes):
```
ρ ::= Ω | Skip | evt → ρ | [b] ρ
    | ρ₁ □ ρ₂ | (ρ₁ □ ρ₂) default ρ_d
    | ρ₁; ρ₂ | μX. ρ
```
where `evt ::= α | c?x | c!e`.

## Design notes

* **Expressions are deep-embedded** (`Expr`, `BExpr`) so that guards can
  appear on labels (`[b]ℓ`) and Wf3 can inspect them. Evaluation is over
  `(σ, γ)`: an expression may read a value held in a channel buffer in place,
  never the communication state of a channel.
* **No ✓ label, no `Stop` term.** Termination is the predicate `terminated`
  (`Llts.lean`); `Skip` is a terminal term; Seq needs no side-condition.
* **`Ω` (`Proc.div`) is primitive**, standing for `μX. X`, the sole unguarded
  recursion, with its own Div rule. All other recursion is guarded:
  `Proc.recGuarded` requires every `rvar` to sit beneath an event prefix
  (conservative at `seq`; write loops prefix-headed, `μX. evt → (…; X)`).
* **`X` (`Proc.rvar`)** is not surface syntax; it appears only bound inside
  `μX.ρ` and during substitution-based unfolding.
* The **local store** is a total function `ℕ → Val` with default `""`,
  standing for the paper's partial `σ : ℕ ⇀ Val`; the domain discipline is
  recovered by the Context/Declaration invariants.
* The **channel-buffer view** `γ : ChanView` maps async channel ids to FIFO
  queues — the paper's `γ_p : C_p ⇀ Val*`. Sync channels are never in its
  domain.
-/

namespace CoreFi

-- ───────────────────────────────────────────────────────────────────
-- Identifiers
-- ───────────────────────────────────────────────────────────────────

/-- Protection domain identifier. -/
structure PDId where
  id : ℕ
  deriving DecidableEq, BEq, Repr, Hashable

/-- Channel identifier. -/
structure ChanId where
  id : ℕ
  deriving DecidableEq, BEq, Repr, Hashable

/-- MicroKit priority level. -/
abbrev Priority := ℕ

-- ───────────────────────────────────────────────────────────────────
-- Local store σ and channel-buffer view γ
-- ───────────────────────────────────────────────────────────────────

/-- Local store σ: total function from slot index (physical address) to value.
    Uninitialised slots return the default value `""`.
    Stands for the paper's partial `σ : ℕ ⇀ Val` (see module header). -/
abbrev LocalStore := ℕ → Val

/-- The empty local store. -/
def LocalStore.empty : LocalStore := fun _ => ""

/-- Update slot `n` with value `v`. -/
def storeUpdate (σ : LocalStore) (n : ℕ) (v : Val) : LocalStore :=
  fun m => if m = n then v else σ m

/-- Channel-buffer view γ: per-channel FIFO queue over the async channels of a PD
    (paper `γ_p : C_p ⇀ Val*`, def:local-store). Front of the list = next dequeue.
    Sync channels are never in the domain. -/
abbrev ChanView := Finmap (fun _ : ChanId => List Val)

-- ───────────────────────────────────────────────────────────────────
-- Expressions and boolean guards (deep embedding)
-- ───────────────────────────────────────────────────────────────────

/-- Expression syntax. Evaluated over `(σ, γ)` — paper `⟦e⟧_{σ,γ}`. -/
inductive Expr : Type where
  /-- Constant value. -/
  | const (v : Val) : Expr
  /-- Read store slot `x`. -/
  | var (x : ℕ) : Expr
  /-- Read the `i`-th buffered value on channel `c` in place (head = 0).
      Buffer contents only — never the communication state of a channel. -/
  | bufNth (c : ChanId) (i : ℕ) : Expr
  deriving DecidableEq, Repr

/-- Evaluate an expression in `(σ, γ)`. Out-of-domain reads default to `""`. -/
def Expr.eval (σ : LocalStore) (γ : ChanView) : Expr → Val
  | .const v   => v
  | .var x     => σ x
  | .bufNth c i => (((γ.lookup c).getD []).getD i "")

/-- Boolean guard syntax. Deep-embedded so guards can appear on labels (`[b]ℓ`)
    and be inspected by Wf3 (disjointness/exhaustiveness). -/
inductive BExpr : Type where
  | tt  : BExpr
  | ff  : BExpr
  /-- Value equality of two expressions. -/
  | eq  (e₁ e₂ : Expr) : BExpr
  | not (b : BExpr) : BExpr
  | and (b₁ b₂ : BExpr) : BExpr
  | or  (b₁ b₂ : BExpr) : BExpr
  deriving DecidableEq, Repr

/-- Evaluate a guard in `(σ, γ)` — paper `⟦b⟧_{σ,γ}`. -/
def BExpr.eval (σ : LocalStore) (γ : ChanView) : BExpr → Bool
  | .tt        => true
  | .ff        => false
  | .eq e₁ e₂  => e₁.eval σ γ == e₂.eval σ γ
  | .not b     => !(b.eval σ γ)
  | .and b₁ b₂ => b₁.eval σ γ && b₂.eval σ γ
  | .or  b₁ b₂ => b₁.eval σ γ || b₂.eval σ γ

-- ───────────────────────────────────────────────────────────────────
-- Computation event bodies (paper Table 1: Block α)
-- ───────────────────────────────────────────────────────────────────

/-- One statement of a computation event block (paper `Block α` BNF):
    assignment or external function call. -/
inductive Stmt : Type where
  /-- `x ← e`: assign expression `e` to store slot `x` (Evt-Assign). -/
  | assign (x : ℕ) (e : Expr) : Stmt
  /-- `call(g, x̄)`: external function call; `g` names the function in the
      external implementation, `args` are slot addresses passed by reference
      (Evt-Call; the semantics of `g` is an opaque parameter of the LTS). -/
  | call (g : Var) (args : List ℕ) : Stmt
  deriving DecidableEq, Repr

/-- A computation event body: a sequence of statements (Evt-Seq threads the
    store left-to-right; γ is read-only for computation). -/
abbrev Block := List Stmt

-- ───────────────────────────────────────────────────────────────────
-- Channels
-- ───────────────────────────────────────────────────────────────────

/-- Channel kind: async (with shared-memory buffer) or synchronous. -/
inductive ChanKind : Type where
  | async : ChanKind
  | sync  : ChanKind
  deriving DecidableEq, Repr

@[simp] def ChanKind.isAsync : ChanKind → Bool
  | .async => true
  | .sync  => false

@[simp] def ChanKind.isSync : ChanKind → Bool
  | .async => false
  | .sync  => true

/-- A declared channel. `capacity` is the buffer bound N_c (async; Wf1 requires
    `N_c ≥ 1`). Sync channels have no buffer; their capacity field is unused. -/
structure Chan where
  id       : ChanId
  kind     : ChanKind
  sender   : PDId
  receiver : PDId
  capacity : ℕ
  deriving DecidableEq, Repr

-- ───────────────────────────────────────────────────────────────────
-- Unified event (evt)
-- ───────────────────────────────────────────────────────────────────

/-- A unified event: computation event or channel event.
    Paper BNF: `evt ::= α | c?x | c!e`. -/
inductive Evt : Type where
  /-- Computation event `α`: a named statement block. -/
  | comp (name : Var) (body : Block) : Evt
  /-- Channel send `c ! e`. -/
  | send (c : ChanId) (e : Expr) : Evt
  /-- Channel receive `c ? x`; binds the received value to store slot `x`. -/
  | recv (c : ChanId) (x : ℕ) : Evt
  deriving DecidableEq, Repr

-- ───────────────────────────────────────────────────────────────────
-- Process syntax (ρ)
-- ───────────────────────────────────────────────────────────────────

/-- CoreFi process terms. -/
inductive Proc : Type where
  /-- Skip — successful termination. A terminal term: it has no transitions;
      `terminated` (Llts.lean) holds of it. -/
  | skip : Proc
  /-- Ω — divergence (≜ μX. X), the sole unguarded recursion; emits `hang`. -/
  | div  : Proc
  /-- Sequential composition `ρ₁; ρ₂`. -/
  | seq  : Proc → Proc → Proc
  /-- Event prefixing `evt → ρ`. -/
  | evtPfx : Evt → Proc → Proc
  /-- Guarded process `[b] ρ`: fires only when `b` holds, atomically with the
      first event of `ρ` (Guard-T, label `[b]·ℓ`); blocks while `b` is false. -/
  | guard : BExpr → Proc → Proc
  /-- Binary external choice `ρ₁ □ ρ₂`. -/
  | extChoice : Proc → Proc → Proc
  /-- Default external choice `(ρ₁ □ ρ₂) default ρ_d`. -/
  | extChoiceDefault : Proc → Proc → Proc → Proc
  /-- Named recursion `μX. ρ`. Must be guarded (`Proc.recGuarded`). -/
  | mu : Var → Proc → Proc
  /-- Bound variable reference `X` inside `μX.ρ`. Not surface syntax. -/
  | rvar : Var → Proc

-- ───────────────────────────────────────────────────────────────────
-- Programs and declarations
-- ───────────────────────────────────────────────────────────────────

/-- Reserved recursion variable for the grammar-enforced notified loop.
    Not user-writable (`rvar` is not surface syntax); μ-shadowing in
    `substProc` keeps user binders from capturing it. -/
def notifiedVar : Var := "_notified"

/-- A protection domain declaration. The paper's `(pri, irq, β, δ)` attributes:
    `irq` is modelled as an ordinary channel-shaped event in the process
    language; β and δ (budget, period) are unused by the formalism (reserved
    for the timing extension) and therefore not carried here. -/
structure Orchestration where
  pd          : PDId
  priority    : Priority
  /-- Named process definitions (for recursive unrolling). -/
  procs       : Finmap (fun _ : Var => Proc)
  /-- Constructor (`init` entry point): executes *before* `notified` and
      exactly once — **not** wrapped in a loop. It is outside the llts:
      σ₀ is the store it produces (paper def:local-automaton,
      s₀ = ⟨handler, σ₀, γ₀⟩). -/
  init        : Proc
  /-- Body of the `notified` entry point — what the developer writes.
      The event-loop handler is derived by the grammar-enforced wrapper
      `Orchestration.handler = μX. (notifiedBody; X)`: the top-level loop is part of
      the syntax, not a well-formedness condition.
      A PD therefore never retires; `default Skip` in the body ends the
      *invocation* (Seq-Term passes to the next iteration), mirroring
      MicroKit's `notified()` returning to the kernel. -/
  notifiedBody : Proc
  /-- Memory mappings: the region IDs accessible to this PD.
      Access rights ω are enforced by the seL4 kernel (capability-based),
      not tracked here (paper §5.1: separation of concerns). -/
  memMappings : List RegionId

/-- The event-loop handler `handler^p ≜ μX. (ρ_notified; X)` (paper
    def:local-automaton, s₀ = ⟨handler, σ₀, γ₀⟩). Every iteration runs the
    notified body; when the body is `terminated` (e.g. via `default Skip`),
    Seq-Term recurs — the kernel's re-invocation, folded into the term.
    The wrapper is exempt from `recGuarded`
    (it is not user syntax; a zero-event iteration leaves (σ, γ) unchanged,
    so the loop blocks rather than spins). -/
def Orchestration.handler (d : Orchestration) : Proc :=
  .mu notifiedVar (.seq d.notifiedBody (.rvar notifiedVar))

/-- A CoreFi program. -/
structure Program where
  channels : Finmap (fun _ : ChanId => Chan)
  orchestrations   : Finmap (fun _ : PDId   => Orchestration)

/-- Set of declared channel ids. -/
@[simp] def Program.chans (prog : Program) : Finset ChanId :=
  prog.channels.keys

/-- Set of declared PD ids. -/
@[simp] def Program.pds (prog : Program) : Finset PDId :=
  prog.orchestrations.keys

/-- Buffer bound N_c of channel `c` (0 when undeclared). -/
def Program.capacity (prog : Program) (c : ChanId) : ℕ :=
  match prog.channels.lookup c with
  | some ch => ch.capacity
  | none    => 0

def asyncFilter (decl : Finmap (fun _ : ChanId => Chan)) (c : ChanId) : Bool :=
  match decl.lookup c with
  | some ch => ch.kind.isAsync
  | none    => false

def syncFilter (decl : Finmap (fun _ : ChanId => Chan)) (c : ChanId) : Bool :=
  match decl.lookup c with
  | some ch => ch.kind.isSync
  | none    => false

/-- Set of async channel ids. -/
def Program.asyncChans (prog : Program) : Finset ChanId :=
  prog.channels.keys.filter fun c => asyncFilter prog.channels c = true

/-- Set of sync channel ids. -/
def Program.syncChans (prog : Program) : Finset ChanId :=
  prog.channels.keys.filter fun c => syncFilter prog.channels c = true

/-- A channel cannot be both async and sync. -/
theorem Program.not_async_and_sync {prog : Program} {c : ChanId}
    (ha : c ∈ prog.asyncChans) (hs : c ∈ prog.syncChans) : False := by
  simp only [asyncChans, syncChans, Finset.mem_filter] at ha hs
  obtain ⟨_, ha'⟩ := ha
  obtain ⟨_, hs'⟩ := hs
  simp only [asyncFilter, syncFilter] at ha' hs'
  split at ha' <;> simp_all
  split at hs' <;> simp_all

/-- If a channel is declared as async, it's in asyncChans. -/
theorem Program.mem_asyncChans_of_lookup {prog : Program} {c : ChanId}
    {ch : Chan} (hlook : prog.channels.lookup c = some ch)
    (hkind : ch.kind = .async) :
    c ∈ prog.asyncChans := by
  simp only [asyncChans, Finset.mem_filter]
  refine ⟨Finmap.mem_keys.mpr (Finmap.mem_iff.mpr ⟨_, hlook⟩),
    by simp [asyncFilter, hlook, hkind, ChanKind.isAsync]⟩

/-- If a channel is declared as sync, it's in syncChans. -/
theorem Program.mem_syncChans_of_lookup {prog : Program} {c : ChanId}
    {ch : Chan} (hlook : prog.channels.lookup c = some ch)
    (hkind : ch.kind = .sync) :
    c ∈ prog.syncChans := by
  simp only [syncChans, Finset.mem_filter]
  refine ⟨Finmap.mem_keys.mpr (Finmap.mem_iff.mpr ⟨_, hlook⟩),
    by simp [syncFilter, hlook, hkind, ChanKind.isSync]⟩

/-- A channel declared as sync is not in asyncChans (kind-uniqueness of the
    declaration lookup). -/
theorem Program.not_mem_asyncChans_of_sync {prog : Program} {c : ChanId}
    {ch : Chan} (hlook : prog.channels.lookup c = some ch)
    (hkind : ch.kind = .sync) :
    c ∉ prog.asyncChans := by
  simp [asyncChans, Finset.mem_filter, asyncFilter, hlook, hkind]

-- ───────────────────────────────────────────────────────────────────
-- Memory helpers (used by Context and Declaration)
-- ───────────────────────────────────────────────────────────────────

/-- Canonical RegionId for an async channel's FIFO buffer.
    Each async channel c owns a unique buffer region; we use `c.id` as its RegionId. -/
def chanBufferRegionId (c : ChanId) : RegionId := c.id

/-- Whether PD `p` can access region `m` (has a mapping to it).
    Access rights are kernel-enforced; this predicate tracks only accessibility. -/
def hasAccess (prog : Program) (p : PDId) (m : RegionId) : Prop :=
  match prog.orchestrations.lookup p with
  | some pd => m ∈ pd.memMappings
  | none    => False

-- ───────────────────────────────────────────────────────────────────
-- Process structural predicates
-- ───────────────────────────────────────────────────────────────────

/-- Guarded recursion (paper §4): every `rvar` lies beneath an event prefix, so
    each unfolding performs at least one event before recurring. Conservative at
    `seq`: the left component's events are not credited to the right — write
    loops prefix-headed (`μX. evt → (…; X)`), as the paper's examples do. -/
def Proc.recGuarded : Proc → Prop
  | .skip | .div                 => True
  | .rvar _                      => False
  | .evtPfx _ _                  => True
  | .guard _ ρ                   => ρ.recGuarded
  | .seq ρ₁ ρ₂                   => ρ₁.recGuarded ∧ ρ₂.recGuarded
  | .extChoice ρ₁ ρ₂             => ρ₁.recGuarded ∧ ρ₂.recGuarded
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  => ρ₁.recGuarded ∧ ρ₂.recGuarded ∧ ρ_d.recGuarded
  | .mu _ ρ                      => ρ.recGuarded

/-- All μ-binders in the term have guarded bodies (`recGuarded` checked at every
    `mu`, recursively). This is the grammatical guardedness condition of §4;
    it stratifies Ext-Default's negative premises (Bol–Groote). -/
def Proc.allMuGuarded : Proc → Prop
  | .skip | .div | .rvar _       => True
  | .seq ρ₁ ρ₂                   => ρ₁.allMuGuarded ∧ ρ₂.allMuGuarded
  | .evtPfx _ k                  => k.allMuGuarded
  | .guard _ ρ                   => ρ.allMuGuarded
  | .extChoice ρ₁ ρ₂             => ρ₁.allMuGuarded ∧ ρ₂.allMuGuarded
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  => ρ₁.allMuGuarded ∧ ρ₂.allMuGuarded ∧ ρ_d.allMuGuarded
  | .mu _ ρ                      => ρ.recGuarded ∧ ρ.allMuGuarded

/-- Every `rvar` in ρ belongs to the allowed set (given as a predicate).
    This is the core notion for tracking free recursion variables through
    mu bindings: at each `μ y. ρ`, the binder `y` is added to the allowed set. -/
def Proc.closedIn (allowed : Var → Prop) : Proc → Prop
  | .skip | .div                  => True
  | .rvar y                       => allowed y
  | .seq ρ₁ ρ₂                   => ρ₁.closedIn allowed ∧ ρ₂.closedIn allowed
  | .evtPfx _ k                  => k.closedIn allowed
  | .guard _ ρ                   => ρ.closedIn allowed
  | .extChoice ρ₁ ρ₂             => ρ₁.closedIn allowed ∧ ρ₂.closedIn allowed
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  => ρ₁.closedIn allowed ∧ ρ₂.closedIn allowed ∧ ρ_d.closedIn allowed
  | .mu y ρ                      => ρ.closedIn (fun z => allowed z ∨ z = y)

/-- A process is *closed under* variable `x`: every free `rvar` is `x`. -/
def Proc.closedUnder (x : Var) : Proc → Prop
  | .skip | .div                  => True
  | .rvar y                       => y = x
  | .seq ρ₁ ρ₂                   => ρ₁.closedUnder x ∧ ρ₂.closedUnder x
  | .evtPfx _ k                  => k.closedUnder x
  | .guard _ ρ                   => ρ.closedUnder x
  | .extChoice ρ₁ ρ₂             => ρ₁.closedUnder x ∧ ρ₂.closedUnder x
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  => ρ₁.closedUnder x ∧ ρ₂.closedUnder x ∧ ρ_d.closedUnder x
  | .mu y ρ                      => ρ.closedIn (fun z => z = x ∨ z = y)

/-- A process term is *closed* (no free recursion variables). -/
def Proc.closed : Proc → Prop
  | .skip | .div                  => True
  | .rvar _                       => False
  | .seq ρ₁ ρ₂                   => ρ₁.closed ∧ ρ₂.closed
  | .evtPfx _ k                  => k.closed
  | .guard _ ρ                   => ρ.closed
  | .extChoice ρ₁ ρ₂             => ρ₁.closed ∧ ρ₂.closed
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  => ρ₁.closed ∧ ρ₂.closed ∧ ρ_d.closed
  | .mu x ρ                      => ρ.closedUnder x

-- ── Core lemma: monotonicity of closedIn ──

theorem Proc.closedIn_mono {P Q : Var → Prop} (hPQ : ∀ z, P z → Q z)
    (ρ : Proc) (h : ρ.closedIn P) : ρ.closedIn Q := by
  induction ρ generalizing P Q with
  | skip | div => trivial
  | rvar y => exact hPQ y h
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁ hPQ h.1, ih₂ hPQ h.2⟩
  | evtPfx _ _ ih => exact ih hPQ h
  | guard _ _ ih => exact ih hPQ h
  | extChoice _ _ ih₁ ih₂ => exact ⟨ih₁ hPQ h.1, ih₂ hPQ h.2⟩
  | extChoiceDefault _ _ _ ih₁ ih₂ ih₃ => exact ⟨ih₁ hPQ h.1, ih₂ hPQ h.2.1, ih₃ hPQ h.2.2⟩
  | mu y _ ih =>
    exact ih (fun z hz => hz.elim (fun hp => Or.inl (hPQ z hp)) Or.inr) h

/-- `closedUnder x ρ` is equivalent to `closedIn (· = x) ρ`. -/
theorem Proc.closedUnder_iff_closedIn (x : Var) (ρ : Proc) :
    ρ.closedUnder x ↔ ρ.closedIn (· = x) := by
  induction ρ with
  | skip | div | rvar _ => simp [closedUnder, closedIn]
  | seq _ _ ih₁ ih₂ => simp [closedUnder, closedIn, ih₁, ih₂]
  | evtPfx _ _ ih => simp [closedUnder, closedIn, ih]
  | guard _ _ ih => simp [closedUnder, closedIn, ih]
  | extChoice _ _ ih₁ ih₂ => simp [closedUnder, closedIn, ih₁, ih₂]
  | extChoiceDefault _ _ _ ih₁ ih₂ ih₃ => simp [closedUnder, closedIn, ih₁, ih₂, ih₃]
  | mu _ _ _ => simp [closedUnder, closedIn]

/-- `closed` is equivalent to `closedIn (fun _ => False)`. -/
theorem Proc.closed_iff_closedIn (ρ : Proc) :
    ρ.closed ↔ ρ.closedIn (fun _ => False) := by
  induction ρ with
  | skip | div | rvar _ => simp [closed, closedIn]
  | seq _ _ ih₁ ih₂ => simp [closed, closedIn, ih₁, ih₂]
  | evtPfx _ _ ih => simp [closed, closedIn, ih]
  | guard _ _ ih => simp [closed, closedIn, ih]
  | extChoice _ _ ih₁ ih₂ => simp [closed, closedIn, ih₁, ih₂]
  | extChoiceDefault _ _ _ ih₁ ih₂ ih₃ => simp [closed, closedIn, ih₁, ih₂, ih₃]
  | mu y _ _ =>
    simp only [closed, closedIn]
    constructor
    · intro h
      exact Proc.closedIn_mono (fun z hz => Or.inr hz) _
        ((Proc.closedUnder_iff_closedIn _ _).mp h)
    · intro h
      exact (Proc.closedUnder_iff_closedIn _ _).mpr
        (Proc.closedIn_mono (fun z hz => hz.elim (fun h => absurd h id) id) _ h)

/-- `closed` implies `closedUnder x` for any `x` (vacuously — closed terms have no rvars). -/
theorem Proc.closed_implies_closedUnder {x : Var} {ρ : Proc} (h : ρ.closed) :
    ρ.closedUnder x := by
  induction ρ with
  | skip | div => trivial
  | rvar _ => exact absurd h id
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | evtPfx _ _ ih => exact ih h
  | guard _ _ ih => exact ih h
  | extChoice _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | extChoiceDefault _ _ _ ih₁ ih₂ ih₃ => exact ⟨ih₁ h.1, ih₂ h.2.1, ih₃ h.2.2⟩
  | mu y _ _ =>
    have h' := (Proc.closedUnder_iff_closedIn y _).mp h
    exact Proc.closedIn_mono (fun z hz => Or.inr hz) _ h'

-- ───────────────────────────────────────────────────────────────────
-- Event mentions
-- ───────────────────────────────────────────────────────────────────

/-- `e` is a send on channel `c`. -/
def Evt.sendsOn (c : ChanId) : Evt → Prop
  | .send c' _ => c' = c
  | _          => False

/-- `e` is a receive on channel `c`. -/
def Evt.recvsOn (c : ChanId) : Evt → Prop
  | .recv c' _ => c' = c
  | _          => False

/-- Some event of `ρ` satisfies `P`, through every constructor. -/
def mentions (P : Evt → Prop) : Proc → Prop
  | .skip | .div | .rvar _       => False
  | .seq ρ₁ ρ₂                   => mentions P ρ₁ ∨ mentions P ρ₂
  | .evtPfx e k                  => P e ∨ mentions P k
  | .guard _ ρ                   => mentions P ρ
  | .extChoice ρ₁ ρ₂             => mentions P ρ₁ ∨ mentions P ρ₂
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  => mentions P ρ₁ ∨ mentions P ρ₂ ∨ mentions P ρ_d
  | .mu _ ρ                      => mentions P ρ

/-- `ρ` mentions a send on `c`. -/
abbrev mentionsSend (c : ChanId) : Proc → Prop := mentions (Evt.sendsOn c)

/-- `ρ` mentions a receive on `c`. -/
abbrev mentionsRecv (c : ChanId) : Proc → Prop := mentions (Evt.recvsOn c)

end CoreFi
