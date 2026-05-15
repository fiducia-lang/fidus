import CoreFi.Xta.Syntax

-- NOTE: Once fiducia-lang/cslib feat/timed-automata is merged, replace with:
-- import Cslib.Languages.TimedAutomata.Basic
-- import Cslib.Languages.TimedAutomata.Semantics
-- import Cslib.Foundations.Semantics.LTS.Basic
-- import Cslib.Foundations.Semantics.LTS.HasTau
-- and replace `ClockConstraint`, `ClockVal` with the real cslib types.

/-!
# XTA Semantics

Concrete dense-time semantics for `XtaNetwork` as a product LTS.

## State

For a network with `k` template instances:
```
XtaState net = {
  locs : (i : Fin k) → inst(i).Loc,   -- per-template current location
  clks : (i : Fin k) → ClockVal inst(i).n,  -- per-template clock valuation
  data : DataState                       -- shared data state
}
```

## Labels

```
XtaLabel net =
  | elapse Δt            -- time elapses by Δt ≥ 0
  | internal i eidx      -- template i fires unsynced edge eidx
  | synced i j ei ej     -- templates i and j fire complementary sync edges
```

## Transitions

Three rules:
1. **Elapse**: all clocks advance by Δt, blocked by urgent/committed, invariants maintained.
2. **Internal**: one template fires an edge with `sync = none`.
3. **Synced**: two templates fire complementary `c!`/`c?` edges simultaneously.
-/

open CoreFi.Xta

namespace CoreFi.Xta

-- ─────────────────────────────────────────────────────────────────────────────
-- §1  Clock valuation placeholders
-- ─────────────────────────────────────────────────────────────────────────────
-- NOTE: Replace with Cslib.TA.ClockVal, ClockVal.reset, ClockVal.elapse
-- once Classic TA (cslib feat/timed-automata) is available.

/-- Clock valuation: total function from clock index to non-negative rational.
    (Placeholder for `NNReal` from Classic TA.) -/
abbrev ClockVal (n : ℕ) := Fin n → ℚ

/-- Advance all clocks by `Δt`. -/
def ClockVal.elapse {n : ℕ} (v : ClockVal n) (Δt : ℚ) : ClockVal n :=
  fun i => v i + Δt

/-- Reset the listed clocks to zero. -/
def ClockVal.reset {n : ℕ} (v : ClockVal n) (resets : List (Fin n)) : ClockVal n :=
  fun i => if resets.contains i then 0 else v i

/-- Satisfaction of a `ClockConstraint` by a `ClockVal`. -/
def ClockConstraint.sat {n : ℕ} (φ : ClockConstraint n) (v : ClockVal n) : Prop := φ v

-- ─────────────────────────────────────────────────────────────────────────────
-- §2  Data state update
-- ─────────────────────────────────────────────────────────────────────────────

/-- Apply a single `UpdateStep` to a `(ClockVal n, DataState)` pair. -/
def applyUpdateStep {n : ℕ} (step : UpdateStep)
    (v : ClockVal n) (d : DataState) : ClockVal n × DataState :=
  match step with
  | .dataAssign x e =>
    (v, DataState.update d x (e d))
  | .clockReset k =>
    -- Saturate k to Fin n; if n = 0, no-op.
    if hn : 0 < n then
      let fi : Fin n := ⟨k % n, Nat.mod_lt k hn⟩
      (ClockVal.reset v [fi], d)
    else
      (v, d)

/-- Apply a list of `UpdateStep`s sequentially (left-to-right). -/
def applyUpdates {n : ℕ} (steps : List UpdateStep)
    (v : ClockVal n) (d : DataState) : ClockVal n × DataState :=
  steps.foldl (fun ⟨v', d'⟩ step => applyUpdateStep step v' d') (v, d)

-- ─────────────────────────────────────────────────────────────────────────────
-- §3  XTA state
-- ─────────────────────────────────────────────────────────────────────────────

/-- State of an `XtaNetwork`: per-template location, per-template clock valuation,
    and shared data state. -/
structure XtaState (net : XtaNetwork) where
  /-- Current location of each template instance. -/
  locs : (i : Fin net.instances.length) → (net.instances.get i).Loc
  /-- Current clock valuation of each template instance. -/
  clks : (i : Fin net.instances.length) → ClockVal (net.instances.get i).n
  /-- Current shared data state. -/
  data : DataState

namespace XtaState

/-- Initial state: all at `init`, all clocks zero, data from `net.dataInit`. -/
def init (net : XtaNetwork) : XtaState net where
  locs := fun i => (net.instances.get i).template.init
  clks := fun _ => fun _ => 0
  data := net.dataInit

/-- Advance all clock valuations by `Δt`. -/
def elapseClocks {net : XtaNetwork} (s : XtaState net) (Δt : ℚ) : XtaState net where
  locs := s.locs
  clks := fun i => ClockVal.elapse (s.clks i) Δt
  data := s.data

/-- Update the location, clocks, and data for template `i`, leaving others unchanged. -/
def updateInstance {net : XtaNetwork} (s : XtaState net)
    (i : Fin net.instances.length)
    (newLoc : (net.instances.get i).Loc)
    (newClks : ClockVal (net.instances.get i).n)
    (newData : DataState) : XtaState net where
  locs := fun j => if h : j = i then h ▸ newLoc else s.locs j
  clks := fun j => if h : j = i then h ▸ newClks else s.clks j
  data := newData

/-- Update the locations, clocks, and data for templates `i` and `j` simultaneously. -/
def updateTwoInstances {net : XtaNetwork} (s : XtaState net)
    (i j : Fin net.instances.length)
    (newLocI : (net.instances.get i).Loc) (newClksI : ClockVal (net.instances.get i).n)
    (newLocJ : (net.instances.get j).Loc) (newClksJ : ClockVal (net.instances.get j).n)
    (newData : DataState) : XtaState net where
  locs := fun k =>
    if h : k = i then h ▸ newLocI
    else if h : k = j then h ▸ newLocJ
    else s.locs k
  clks := fun k =>
    if h : k = i then h ▸ newClksI
    else if h : k = j then h ▸ newClksJ
    else s.clks k
  data := newData

end XtaState

-- ─────────────────────────────────────────────────────────────────────────────
-- §4  XTA labels
-- ─────────────────────────────────────────────────────────────────────────────

/-- Transition labels for the XTA product LTS.

- `elapse Δt hΔt`: time elapses by `Δt ≥ 0`.
- `internal i eidx`: template `i` fires unsynced edge `eidx`.
- `synced i j eidx_i eidx_j`: templates `i` and `j` fire complementary sync edges. -/
inductive XtaLabel (net : XtaNetwork) : Type where
  | elapse (Δt : ℚ) (hΔt : 0 ≤ Δt) : XtaLabel net
  | internal
      (i    : Fin net.instances.length)
      (eidx : Fin (net.instances.get i).template.edges.length)
      : XtaLabel net
  | synced
      (i j   : Fin net.instances.length)
      (eidx_i : Fin (net.instances.get i).template.edges.length)
      (eidx_j : Fin (net.instances.get j).template.edges.length)
      : XtaLabel net

/-- τ for XTA: zero-duration time elapse (the silent step). -/
def XtaLabel.τ {net : XtaNetwork} : XtaLabel net := .elapse 0 le_refl

-- ─────────────────────────────────────────────────────────────────────────────
-- §5  Enabledness and state-update functions
-- ─────────────────────────────────────────────────────────────────────────────

section Enabledness

variable {net : XtaNetwork}

/-- True iff any template in state `s` is at a committed or urgent location,
    blocking time elapse. -/
def anyTimeBlocked (s : XtaState net) : Prop :=
  ∃ i, (net.instances.get i).template.timeBlocked (s.locs i) = true

/-- True iff any template in state `s` is at a committed location,
    requiring that only committed templates may fire. -/
def anyCommitted (s : XtaState net) : Prop :=
  ∃ i, (net.instances.get i).template.isCommitted (s.locs i) = true

/-- True iff the clock constraint `φ` is satisfied at template `i`'s current clocks. -/
@[inline]
def clkSat (s : XtaState net) (i : Fin net.instances.length)
    (φ : ClockConstraint (net.instances.get i).n) : Prop :=
  ClockConstraint.sat φ (s.clks i)

/-- True iff all location invariants hold in state `s`. -/
def allInvSat (s : XtaState net) : Prop :=
  ∀ i, clkSat s i ((net.instances.get i).template.invariant (s.locs i))

/-- Enabledness condition for an internal (unsynced) edge. -/
structure InternalEnabled (s : XtaState net)
    (i : Fin net.instances.length)
    (eidx : Fin (net.instances.get i).template.edges.length) : Prop where
  /-- Source location matches current location of template `i`. -/
  hSrc    : (net.instances.get i).template.edges.get eidx |>.source = s.locs i
  /-- Edge has no sync action. -/
  hNoSync : (net.instances.get i).template.edges.get eidx |>.sync = none
  /-- Clock guard satisfied. -/
  hClkG   : clkSat s i ((net.instances.get i).template.edges.get eidx |>.clockGuard)
  /-- Data guard satisfied. -/
  hDatG   : (net.instances.get i).template.edges.get eidx |>.dataGuard s.data = true
  /-- Committed constraint: if any template is committed, template `i` must be committed. -/
  hComm   : anyCommitted s →
            (net.instances.get i).template.isCommitted (s.locs i) = true

/-- Enabledness condition for a synchronised edge pair. -/
structure SyncEnabled (s : XtaState net)
    (i j : Fin net.instances.length)
    (eidx_i : Fin (net.instances.get i).template.edges.length)
    (eidx_j : Fin (net.instances.get j).template.edges.length) : Prop where
  /-- Distinct templates. -/
  hNeq    : i ≠ j
  /-- Source locations match. -/
  hSrcI   : (net.instances.get i).template.edges.get eidx_i |>.source = s.locs i
  hSrcJ   : (net.instances.get j).template.edges.get eidx_j |>.source = s.locs j
  /-- Sync actions are complementary on the same channel. -/
  hSync   : SyncAction.complement
              ((net.instances.get i).template.edges.get eidx_i |>.sync)
              ((net.instances.get j).template.edges.get eidx_j |>.sync) = true
  /-- Clock guards satisfied. -/
  hClkGI  : clkSat s i ((net.instances.get i).template.edges.get eidx_i |>.clockGuard)
  hClkGJ  : clkSat s j ((net.instances.get j).template.edges.get eidx_j |>.clockGuard)
  /-- Data guards satisfied. -/
  hDatGI  : (net.instances.get i).template.edges.get eidx_i |>.dataGuard s.data = true
  hDatGJ  : (net.instances.get j).template.edges.get eidx_j |>.dataGuard s.data = true
  /-- Committed constraint. -/
  hComm   : anyCommitted s →
            (net.instances.get i).template.isCommitted (s.locs i) = true ∨
            (net.instances.get j).template.isCommitted (s.locs j) = true

end Enabledness

/-- Compute the state after template `i` fires internal edge `eidx`.
    Applies the edge's updates and moves to the target location. -/
def afterInternal (net : XtaNetwork) (s : XtaState net)
    (i : Fin net.instances.length)
    (eidx : Fin (net.instances.get i).template.edges.length) : XtaState net :=
  let edge := (net.instances.get i).template.edges.get eidx
  let ⟨newClks, newData⟩ := applyUpdates edge.updates (s.clks i) s.data
  s.updateInstance i edge.target newClks newData

/-- Compute the state after templates `i` and `j` fire complementary sync edges.
    Send side (`i`) updates are applied before receive side (`j`) updates. -/
def afterSynced (net : XtaNetwork) (s : XtaState net)
    (i j : Fin net.instances.length)
    (eidx_i : Fin (net.instances.get i).template.edges.length)
    (eidx_j : Fin (net.instances.get j).template.edges.length) : XtaState net :=
  let edgeI := (net.instances.get i).template.edges.get eidx_i
  let edgeJ := (net.instances.get j).template.edges.get eidx_j
  let ⟨newClksI, dataAfterI⟩ := applyUpdates edgeI.updates (s.clks i) s.data
  let ⟨newClksJ, newData⟩    := applyUpdates edgeJ.updates (s.clks j) dataAfterI
  s.updateTwoInstances i j edgeI.target newClksI edgeJ.target newClksJ newData

-- ─────────────────────────────────────────────────────────────────────────────
-- §6  Target invariant satisfaction after a step
-- ─────────────────────────────────────────────────────────────────────────────

/-- True iff the target invariant holds after template `i` fires edge `eidx`. -/
def tgtInvSatInternal (net : XtaNetwork) (s : XtaState net)
    (i : Fin net.instances.length)
    (eidx : Fin (net.instances.get i).template.edges.length) : Prop :=
  let edge := (net.instances.get i).template.edges.get eidx
  let ⟨newClks, _⟩ := applyUpdates edge.updates (s.clks i) s.data
  ClockConstraint.sat
    ((net.instances.get i).template.invariant edge.target)
    newClks

/-- True iff both target invariants hold after the sync pair `i`/`j` fires. -/
def tgtInvSatSynced (net : XtaNetwork) (s : XtaState net)
    (i j : Fin net.instances.length)
    (eidx_i : Fin (net.instances.get i).template.edges.length)
    (eidx_j : Fin (net.instances.get j).template.edges.length) : Prop :=
  let edgeI := (net.instances.get i).template.edges.get eidx_i
  let edgeJ := (net.instances.get j).template.edges.get eidx_j
  let ⟨newClksI, dataAfterI⟩ := applyUpdates edgeI.updates (s.clks i) s.data
  let ⟨newClksJ, _⟩          := applyUpdates edgeJ.updates (s.clks j) dataAfterI
  ClockConstraint.sat ((net.instances.get i).template.invariant edgeI.target) newClksI ∧
  ClockConstraint.sat ((net.instances.get j).template.invariant edgeJ.target) newClksJ

-- ─────────────────────────────────────────────────────────────────────────────
-- §7  Transition relation
-- ─────────────────────────────────────────────────────────────────────────────

/-- The transition relation for the XTA product LTS. -/
inductive Tr (net : XtaNetwork) : XtaState net → XtaLabel net → XtaState net → Prop where

  /-- **Time elapse** by `Δt ≥ 0`.
  Preconditions:
  1. No template is in a committed or urgent location.
  2. All location invariants hold at the advanced clock valuation. -/
  | elapse
      {s : XtaState net} {Δt : ℚ} {hΔt : 0 ≤ Δt}
      (hUnblocked : ¬ anyTimeBlocked s)
      (hInv : allInvSat (s.elapseClocks Δt))
      : Tr net s (.elapse Δt hΔt) (s.elapseClocks Δt)

  /-- **Internal (unsynced) edge** fired by template `i`.
  Preconditions captured by `InternalEnabled`.
  Target invariant must hold after the update. -/
  | internal
      {s : XtaState net}
      {i : Fin net.instances.length}
      {eidx : Fin (net.instances.get i).template.edges.length}
      (hEnabled  : InternalEnabled s i eidx)
      (hTgtInv   : tgtInvSatInternal net s i eidx)
      : Tr net s (.internal i eidx) (afterInternal net s i eidx)

  /-- **Synchronised step**: templates `i` and `j` fire complementary sync edges.
  Preconditions captured by `SyncEnabled`.
  Both target invariants must hold after the updates. -/
  | synced
      {s : XtaState net}
      {i j : Fin net.instances.length}
      {eidx_i : Fin (net.instances.get i).template.edges.length}
      {eidx_j : Fin (net.instances.get j).template.edges.length}
      (hEnabled  : SyncEnabled s i j eidx_i eidx_j)
      (hTgtInv   : tgtInvSatSynced net s i j eidx_i eidx_j)
      : Tr net s (.synced i j eidx_i eidx_j) (afterSynced net s i j eidx_i eidx_j)

-- ─────────────────────────────────────────────────────────────────────────────
-- §8  LTS instance
-- ─────────────────────────────────────────────────────────────────────────────

-- NOTE: Replace with `@[lts xta_lts]` once cslib is available:
-- @[lts xta_lts]
-- def xta_lts (net : XtaNetwork) : LTS (XtaState net) (XtaLabel net) := { Tr := Tr net }

/-- The XTA product LTS for a given network. -/
def xta_lts (net : XtaNetwork) :
    { Tr : XtaState net → XtaLabel net → XtaState net → Prop } :=
  ⟨Tr net⟩

end CoreFi.Xta
