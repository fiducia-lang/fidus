import CoreFi.Util
import Mathlib.Data.Finmap

/-!
# §4 Abstract Syntax

Paper BNF (§4 ¶Processes):
```
ρ ::= Ω | Skip | evt → ρ | [b] ρ
    | ρ₁ ⊓ ρ₂ | (ρ₁ ⊓ ρ₂) default ρ_d
    | ρ₁; ρ₂ | μX. ρ
```
where `evt ::= α | c?x | c!e` (unified event: computation event or channel event).

Note: `X` (the recursion variable) is not a surface-syntax form; it appears only
bound inside `μX.ρ`. In this mechanisation, `Proc.rvar` represents a reference to
such a bound variable and is used solely to express the body of a `μX.ρ` term during
substitution-based unfolding. It does not appear in any closed (well-typed) program.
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
-- Local store (simplified: ℕ → Val)
-- ───────────────────────────────────────────────────────────────────

/-- Local store: total function from slot index to value.
    Uninitialised slots return the default value "". -/
abbrev LocalStore := ℕ → Val

/-- The empty local store. -/
def LocalStore.empty : LocalStore := fun _ => ""

/-- Update slot `n` with value `v`. -/
def storeUpdate (σ : LocalStore) (n : ℕ) (v : Val) : LocalStore :=
  fun m => if m = n then v else σ m

-- ───────────────────────────────────────────────────────────────────
-- Expressions and boolean guards
-- ───────────────────────────────────────────────────────────────────

/-- Expression: a function from the local store to a value. -/
abbrev Expr := LocalStore → Val

/-- Constant expression. -/
def Expr.const (v : Val) : Expr := fun _ => v

/-- Variable lookup at store slot `n`. -/
def Expr.var (n : ℕ) : Expr := fun σ => σ n

/-- Boolean literal as an expression ("1" = true, "" = false). -/
def Expr.boolE (b : Bool) : Expr := fun _ => if b then "1" else ""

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

/-- A declared channel. -/
structure Chan where
  id       : ChanId
  kind     : ChanKind
  sender   : PDId
  receiver : PDId
  deriving DecidableEq, Repr

-- ───────────────────────────────────────────────────────────────────
-- Unified event (evt)
-- ───────────────────────────────────────────────────────────────────

/-- A unified event: either a computation event or a channel event.
    Matches the paper BNF: `evt ::= α | c?x | c!e`. -/
inductive Evt : Type where
  /-- Computation event `α` (abstract named statement block). -/
  | comp : Var → Evt
  /-- Channel send `c ! e`. -/
  | send : ChanId → Expr → Evt
  /-- Channel receive `c ? n`; binds received value to store slot `n`. -/
  | recv : ChanId → ℕ → Evt
  -- Note: no `deriving Repr, DecidableEq` — Evt contains Expr (a function type)

-- ───────────────────────────────────────────────────────────────────
-- Process syntax (ρ)
-- ───────────────────────────────────────────────────────────────────

/-- CoreFi process terms. -/
inductive Proc : Type where
  /-- Skip (terminated). -/
  | skip : Proc
  /-- Ω — divergence (≜ μX. X). -/
  | div  : Proc
  /-- Sequential composition `ρ₁; ρ₂`. -/
  | seq  : Proc → Proc → Proc
  /-- Event prefixing `evt → ρ` (computation event or channel event). -/
  | evtPfx : Evt → Proc → Proc
  /-- Guarded process `[b] ρ`: fires τ when b evaluates to true. -/
  | guard : Expr → Proc → Proc
  /-- Binary external choice `ρ₁ ⊓ ρ₂`. -/
  | extChoice : Proc → Proc → Proc
  /-- Default external choice `(ρ₁ ⊓ ρ₂) default ρ_d`. -/
  | extChoiceDefault : Proc → Proc → Proc → Proc
  /-- Named recursion `μX. ρ`. -/
  | mu : Var → Proc → Proc
  /-- Bound variable reference `X` inside `μX.ρ`.
      Not a surface-syntax form; used only as the body of a μ-term during unfolding.
      Does not appear in any closed (well-typed) program. -/
  | rvar : Var → Proc

-- ───────────────────────────────────────────────────────────────────
-- Programs and declarations
-- ───────────────────────────────────────────────────────────────────

/-- A protection domain declaration. -/
structure PDDecl where
  pd          : PDId
  priority    : Priority
  /-- Named process definitions (for recursive unrolling). -/
  procs       : Finmap (fun _ : Var => Proc)
  /-- Constructor process: runs once at startup to initialise the PD's local store.
      After the constructor completes, the PD enters the event loop (`handler`). -/
  init        : Proc
  /-- Event-loop handler: the main process that runs after the constructor.
      Typically a μ-loop over a recv-choice: `μX. (c₁?x₁ → body₁ ; X) ⊓ …`.
      May also terminate (reach `.skip`) if the PD is done. -/
  handler     : Proc
  /-- Memory mappings: the region IDs accessible to this PD.
      Access rights are enforced by the seL4 kernel (capability-based),
      not tracked here. The Map rule (DeclWf.mapWf) ensures no duplicates. -/
  memMappings : List RegionId

/-- A CoreFi program. -/
structure Program where
  chanDecl : Finmap (fun _ : ChanId => Chan)
  pdDecl   : Finmap (fun _ : PDId   => PDDecl)

/-- Set of declared channel ids. -/
@[simp] def Program.chans (prog : Program) : Finset ChanId :=
  prog.chanDecl.keys

/-- Set of declared PD ids. -/
@[simp] def Program.pds (prog : Program) : Finset PDId :=
  prog.pdDecl.keys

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
  prog.chanDecl.keys.filter fun c => asyncFilter prog.chanDecl c = true

/-- Set of sync channel ids. -/
def Program.syncChans (prog : Program) : Finset ChanId :=
  prog.chanDecl.keys.filter fun c => syncFilter prog.chanDecl c = true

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
    {ch : Chan} (hlook : prog.chanDecl.lookup c = some ch)
    (hkind : ch.kind = .async) :
    c ∈ prog.asyncChans := by
  simp only [asyncChans, Finset.mem_filter]
  refine ⟨Finmap.mem_keys.mpr (Finmap.mem_iff.mpr ⟨_, hlook⟩),
    by simp [asyncFilter, hlook, hkind, ChanKind.isAsync]⟩

-- ───────────────────────────────────────────────────────────────────
-- Memory helpers (used by Context and Declaration)
-- ───────────────────────────────────────────────────────────────────

/-- Canonical RegionId for an async channel's FIFO buffer.
    Each async channel c owns a unique buffer region; we use `c.id` as its RegionId. -/
def chanBufferRegionId (c : ChanId) : RegionId := c.id

/-- Whether PD `p` can access region `m` (has a mapping to it).
    Access rights are kernel-enforced; this predicate tracks only accessibility. -/
def hasAccess (prog : Program) (p : PDId) (m : RegionId) : Prop :=
  match prog.pdDecl.lookup p with
  | some pd => m ∈ pd.memMappings
  | none    => False

-- ───────────────────────────────────────────────────────────────────
-- Process structural predicates
-- ───────────────────────────────────────────────────────────────────

/-- A process term is *closed* (no free recursion variables).
    Closed terms never reach `.rvar` at top level because `muUnfold`
    substitutes the binding before exposing the body.
    For `.mu x ρ`, closedness is automatic (the binding closes x). -/
def Proc.closed : Proc → Prop
  | .skip | .div                  => True
  | .rvar _                       => False
  | .seq ρ₁ ρ₂                   => ρ₁.closed ∧ ρ₂.closed
  | .evtPfx _ k                  => k.closed
  | .guard _ ρ                   => ρ.closed
  | .extChoice ρ₁ ρ₂             => ρ₁.closed ∧ ρ₂.closed
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  => ρ₁.closed ∧ ρ₂.closed ∧ ρ_d.closed
  | .mu _ _                      => True

end CoreFi
