import CoreFi.Util
import Mathlib.Data.Int.Basic

/-!
# XTA: UPPAAL-Flavoured Timed Automata Fragment

Syntax for the UPPAAL fragment used to model CoreFi communication protocols.
Lives in `Lean4Corefi` (not upstreamed — UPPAAL-specific, too narrow for CSLib).

## Scope

This covers the restricted UPPAAL XTA fragment sufficient for CoreFi:

- Templates with integer parameters (one per protection domain)
- Binary sync channels (`c!` / `c?`)
- Bounded-int globals and arrays thereof
- Per-location invariants (clock constraints)
- Per-edge: guard (clock + data), sync action, sequential update
- Committed and urgent locations
- Networks of template instances with shared global declarations

## Out of scope

The following UPPAAL features are **not** needed for CoreFi and are excluded:

- Broadcast channels
- Urgent channels (urgent *locations* are supported)
- `select` expressions on edges
- Channel / process priorities
- User-defined functions on edges
- Typedef structs

## Elaboration

`XtaNetwork` elaborates to a product of Classic TA instances (from
`Cslib.Languages.TimedAutomata`) plus a shared `DataState`. See `Xta.Semantics`.

## References

* [J. Bengtsson, W. Yi, *Timed Automata: Semantics, Algorithms and Tools*][BengtssonYi03]
* [K. G. Larsen, P. Pettersson, W. Yi, *UPPAAL in a Nutshell*][LarsenPetterssonYi97]
-/

-- NOTE: Once fiducia-lang/cslib feat/timed-automata is merged, replace this section
-- with `import Cslib.Languages.TimedAutomata.Basic` and use `Cslib.TA.ClockConstraint`.
-- Until then, we provide a local placeholder that mirrors the planned API.
section ClockConstraintPlaceholder

/-- Placeholder for `Cslib.TA.ClockConstraint`.
    Replace with the real type once Classic TA (cslib issue #1) is available.
    A clock constraint is a conjunction of atomic constraints of the form
    `xᵢ ⊲ c` or `xᵢ − xⱼ ⊲ c` where `⊲ ∈ {<, ≤, =, ≥, >}` and `c : ℤ`. -/
def ClockConstraint (n : ℕ) : Type :=
  (Fin n → ℚ) → Prop   -- checked against clock valuation; placeholder

/-- Placeholder: constraint satisfied by all valuations (⊤). -/
def ClockConstraint.top (n : ℕ) : ClockConstraint n := fun _ => True

/-- Placeholder: conjunction of two constraints. -/
def ClockConstraint.and {n : ℕ} (p q : ClockConstraint n) : ClockConstraint n :=
  fun v => p v ∧ q v

end ClockConstraintPlaceholder

namespace CoreFi.Xta

-- ─────────────────────────────────────────────────────────────────────────────
-- §1  Shared data types
-- ─────────────────────────────────────────────────────────────────────────────

/-- A variable index in the shared (global) data state.
    Globals include bounded-int scalars and arrays of bounded ints. -/
abbrev DataVar := ℕ

/-- Integer data value.  Bounded-int constraints are checked at run-time by the
    semantics; the static type is `ℤ` for simplicity. -/
abbrev DataVal := ℤ

/-- Shared data state: total function from variable index to integer value.
    Out-of-range values are not representable; the semantic transitions guard
    against them. -/
abbrev DataState := DataVar → DataVal

/-- Update a single variable in the data state. -/
def DataState.update (d : DataState) (x : DataVar) (v : DataVal) : DataState :=
  fun y => if y = x then v else d y

/-- An expression over the shared data state, yielding an integer. -/
abbrev DataExpr := DataState → DataVal

/-- A guard (predicate) over the shared data state. -/
abbrev DataGuard := DataState → Bool

/-- Constant data expression. -/
def DataExpr.const (v : DataVal) : DataExpr := fun _ => v

/-- Variable-lookup data expression. -/
def DataExpr.var (x : DataVar) : DataExpr := fun d => d x

-- ─────────────────────────────────────────────────────────────────────────────
-- §2  Bounded-int declaration (static type information)
-- ─────────────────────────────────────────────────────────────────────────────

/-- Declaration of a bounded-int global variable or array element. -/
structure BoundedIntDecl where
  /-- Inclusive lower bound. -/
  lo : ℤ
  /-- Inclusive upper bound. -/
  hi : ℤ
  /-- Sanity: lo ≤ hi. -/
  lo_le_hi : lo ≤ hi

/-- Global data variable declaration: either a scalar or an array.
    Arrays are modelled by allocating `size` consecutive `DataVar` indices. -/
inductive DataDecl where
  /-- A scalar bounded-int variable at index `idx`. -/
  | scalar (idx : DataVar) (decl : BoundedIntDecl)
  /-- An array of `size` bounded-int elements starting at index `base`. -/
  | array  (base : DataVar) (size : ℕ) (decl : BoundedIntDecl)

-- ─────────────────────────────────────────────────────────────────────────────
-- §3  Synchronisation channels
-- ─────────────────────────────────────────────────────────────────────────────

/-- An XTA synchronisation channel identifier. -/
structure XtaChanId where
  id : ℕ
  deriving DecidableEq, BEq, Repr, Hashable

/-- Synchronisation kind: send (`c!`) or receive (`c?`). -/
inductive SyncKind : Type where
  | send : SyncKind  -- c!
  | recv : SyncKind  -- c?
  deriving DecidableEq, Repr

/-- An optional synchronisation action on a channel. -/
abbrev SyncAction := Option (XtaChanId × SyncKind)

/-- True iff two sync actions form a complementary send/receive pair on the same channel. -/
def SyncAction.complement : SyncAction → SyncAction → Bool
  | some (c₁, .send), some (c₂, .recv) => c₁ == c₂
  | some (c₁, .recv), some (c₂, .send) => c₁ == c₂
  | _, _ => false

-- ─────────────────────────────────────────────────────────────────────────────
-- §4  Location kinds
-- ─────────────────────────────────────────────────────────────────────────────

/-- Location kind in the UPPAAL fragment.

- `normal`: no special restriction.
- `committed`: time cannot elapse while any template is in a committed location;
  the template must fire an edge before any other template can move.
- `urgent`: time cannot elapse while the template is in an urgent location. -/
inductive LocKind : Type where
  | normal    : LocKind
  | committed : LocKind
  | urgent    : LocKind
  deriving DecidableEq, Repr

-- ─────────────────────────────────────────────────────────────────────────────
-- §5  Edges and templates
-- ─────────────────────────────────────────────────────────────────────────────

/-- A single update step in the sequential per-edge update list. -/
inductive UpdateStep where
  /-- Assign `expr` to `DataVar`. -/
  | dataAssign (x : DataVar) (e : DataExpr)
  /-- Reset a clock (index into the template's clock vector). -/
  | clockReset (k : ℕ)  -- interpreted as `Fin n` at the template level

/-- An XTA edge.

`n` is the number of clocks in the containing template.
`Loc` is the type of locations in the containing template. -/
structure XtaEdge (n : ℕ) (Loc : Type) where
  /-- Source location. -/
  source     : Loc
  /-- Clock guard (evaluated against the template's clock valuation). -/
  clockGuard : ClockConstraint n
  /-- Data guard (evaluated against the shared data state). -/
  dataGuard  : DataGuard
  /-- Optional synchronisation action. -/
  sync       : SyncAction
  /-- Sequential updates to clocks and data, applied left-to-right. -/
  updates    : List UpdateStep
  /-- Target location. -/
  target     : Loc

/-- An XTA template.

`n` is the number of clocks.
`Loc` is the type of locations (typically a finite inductive or `Fin k`).
The template is independent of its instantiation parameter; the network
applies an `Int` parameter to select a per-PD variant. -/
structure XtaTemplate (n : ℕ) (Loc : Type) where
  /-- For each location, its kind (normal / committed / urgent). -/
  locKind   : Loc → LocKind
  /-- Per-location clock invariant. -/
  invariant : Loc → ClockConstraint n
  /-- Initial location. -/
  init      : Loc
  /-- List of edges. -/
  edges     : List (XtaEdge n Loc)

-- ─────────────────────────────────────────────────────────────────────────────
-- §6  Network declaration
-- ─────────────────────────────────────────────────────────────────────────────

/-- A concrete template instance: a template applied to an `Int` parameter.
    The parameter is used to name the instance (e.g. PD index) but does not
    affect the template structure in this formalisation — it is captured by the
    choice of `XtaTemplate` value. -/
structure XtaInstance where
  /-- Number of clocks. -/
  n        : ℕ
  /-- Location type. -/
  Loc      : Type
  /-- Instantiation parameter (e.g. PD index). -/
  param    : ℤ
  /-- The template. -/
  template : XtaTemplate n Loc

/-- An XTA network: a finite list of template instances plus global declarations.

Clock valuations are *per-instance* (each instance has its own `n` clocks).
Data state is shared across all instances. -/
structure XtaNetwork where
  /-- Template instances in the network. -/
  instances  : List XtaInstance
  /-- Global data variable declarations. -/
  dataDecls  : List DataDecl
  /-- Declared synchronisation channels. -/
  chanDecls  : List XtaChanId
  /-- Initial data state. -/
  dataInit   : DataState

-- ─────────────────────────────────────────────────────────────────────────────
-- §7  Convenience constructors and predicates
-- ─────────────────────────────────────────────────────────────────────────────

namespace XtaTemplate

/-- True iff location `loc` is committed. -/
@[inline]
def isCommitted {n : ℕ} {Loc : Type} (t : XtaTemplate n Loc) (loc : Loc) : Bool :=
  t.locKind loc == .committed

/-- True iff location `loc` is urgent or committed (time must not elapse). -/
@[inline]
def timeBlocked {n : ℕ} {Loc : Type} (t : XtaTemplate n Loc) (loc : Loc) : Bool :=
  match t.locKind loc with
  | .committed | .urgent => true
  | .normal               => false

end XtaTemplate

-- (Time-blocking predicates over `XtaState` live in `Xta.Semantics` where
--  the full state type is available.)

end CoreFi.Xta
