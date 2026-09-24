import CoreFi.Llts

/-!
# Communicating control-flow graph (Ccfg)

The finite object that stands for a process program (paper §Unification,
Table "The Ccfg and the lowering of process terms into it"): the graph the
compiler manipulates and both backends lower. Its interpretation over the
data state is an LTS with the same states-modulo-control, labels and effects
as the llts (`Llts.lean`); the correspondence is proved in later modules.

## Forms

```
Transition  (g, c, p, ℓ')   pure guard, comm (channel event), comp (named event), target
Ccfg        (L, ℓ₀, T)      locations, initial location, transitions; one per entry point
```

An `Edge` carries at most one event: `Evt` is already the unified
comm/comp event of the syntax (`comp | send | recv`, interrupts being
channel-shaped), so `evt : Option Evt` renders "`c` or `p`, or neither". The
event-less edges are the guarded transitions to an exit location that the
lowering produces for a `Skip` under a pending guard. `guard : Option BExpr`
distinguishes "no pending guard" from `[⊤]`, so that an edge's label is
exactly the llts's: `ev ℓ` for an unguarded edge, `gev g ℓ` for a guarded one
(`edgeLabel`, matching `gmerge` on a plain label).

The exits are recorded explicitly: `P ; Q` continues `Q` from the exits of `P`,
so an exit of a sub-lowering is an interior location of the whole; the exits
of an entry point's graph are where the invocation ends.

## Interpretation

A state is `⟨ℓ, σ, γ⟩` (`CcfgState`). `Ccfg.Step` fires an event edge whose
guard holds with the effect of its event (Tables 1–2: Evt, Send, Loss, Recv),
follows an event-less edge silently (a structural reduction, folded into the
next event exactly as Seq-Term, Guard-T and Ext-Default are in the llts —
there is no τ), and, with `loop = true`, re-enters at `ℓ₀` from an exit: the
kernel's re-invocation of the handler, the graph-side counterpart of
`PDDecl.handler = μX.(body; X)`. `loop = false` interprets a graph run once
(`init`). No rule has a negative premise: Ext-Default's are lowered to the
pure guard `¬(b_P ∨ b_Q)`, as the paper's Table and the UPPAAL backend do.

Sync channels: as in the llts, Send/Loss/Recv require `c ∈ dom γ` and γ
ranges over async channels only; rendezvous is the global level's.
-/

namespace CoreFi

-- ───────────────────────────────────────────────────────────────────
-- Forms
-- ───────────────────────────────────────────────────────────────────

/-- A location: a control point without a store valuation. -/
abbrev Loc := ℕ

/-- A transition `(g, c, p, ℓ')` from location `src`. `evt = none` is an
    event-less guarded transition (to an exit). -/
structure Edge where
  src    : Loc
  guard  : Option BExpr
  evt    : Option Evt
  target : Loc
  deriving DecidableEq, Repr

/-- A communicating control-flow graph `(L, ℓ₀, T)` with its exit locations. -/
structure Ccfg where
  locs  : Finset Loc
  init  : Loc
  exits : Finset Loc
  edges : List Edge

/-- Every location the graph mentions is in `L`. -/
structure Ccfg.Scoped (G : Ccfg) : Prop where
  init_mem  : G.init ∈ G.locs
  exits_sub : G.exits ⊆ G.locs
  src_mem   : ∀ e ∈ G.edges, e.src ∈ G.locs
  tgt_mem   : ∀ e ∈ G.edges, e.target ∈ G.locs

-- ───────────────────────────────────────────────────────────────────
-- Guards and labels
-- ───────────────────────────────────────────────────────────────────

/-- A pending guard holds; no guard always holds. -/
def guardHolds (σ : LocalStore) (γ : ChanView) : Option BExpr → Prop
  | none   => True
  | some b => b.eval σ γ = true

@[simp] theorem guardHolds_none {σ : LocalStore} {γ : ChanView} :
    guardHolds σ γ none := trivial

@[simp] theorem guardHolds_some {σ : LocalStore} {γ : ChanView} {b : BExpr} :
    guardHolds σ γ (some b) ↔ b.eval σ γ = true := Iff.rfl

/-- The llts label of an edge firing event `ℓ`: plain when unguarded, `[g]ℓ`
    when guarded — `gmerge g (.ev ℓ)`. -/
def edgeLabel : Option BExpr → PrimEvent → LocalLabel
  | none,   ℓ => .ev ℓ
  | some g, ℓ => .gev g ℓ

@[simp] theorem edgeLabel_none (ℓ : PrimEvent) : edgeLabel none ℓ = .ev ℓ := rfl
@[simp] theorem edgeLabel_some (g : BExpr) (ℓ : PrimEvent) :
    edgeLabel (some g) ℓ = .gev g ℓ := rfl

theorem edgeLabel_some_eq_gmerge (g : BExpr) (ℓ : PrimEvent) :
    edgeLabel (some g) ℓ = gmerge g (.ev ℓ) := rfl

@[simp] theorem edgeLabel_base (g : Option BExpr) (ℓ : PrimEvent) :
    (edgeLabel g ℓ).base = ℓ := by
  cases g <;> rfl

-- ───────────────────────────────────────────────────────────────────
-- Interpretation
-- ───────────────────────────────────────────────────────────────────

/-- A Ccfg state: location, local store, channel-buffer view. -/
structure CcfgState where
  loc   : Loc
  store : LocalStore
  view  : ChanView

/-- The interpretation of `G` over the data state. `loop = true` adds the
    handler re-entry from an exit; `loop = false` runs the graph once. -/
inductive Ccfg.Step (G : Ccfg) (loop : Bool) (env : FnEnv) (N : ChanId → ℕ) :
    CcfgState → LocalLabel → CcfgState → Prop where
  /-- Evt: a comp edge runs its block atomically. -/
  | comp {e : Edge} {a : Var} {blk : Block} {σ γ}
      (he : e ∈ G.edges) (hev : e.evt = some (.comp a blk))
      (hg : guardHolds σ γ e.guard) :
      Ccfg.Step G loop env N ⟨e.src, σ, γ⟩ (edgeLabel e.guard (.comp a))
        ⟨e.target, Block.effect env blk σ γ, γ⟩
  /-- Send (async, `|γ(c)| < N_c`): enqueue. -/
  | send {e : Edge} {c : ChanId} {ex : Expr} {σ γ q}
      (he : e ∈ G.edges) (hev : e.evt = some (.send c ex))
      (hg : guardHolds σ γ e.guard)
      (hq : γ.lookup c = some q) (hlt : q.length < N c) :
      Ccfg.Step G loop env N ⟨e.src, σ, γ⟩ (edgeLabel e.guard (.send c (ex.eval σ γ)))
        ⟨e.target, σ, γ.insert c (q ++ [ex.eval σ γ])⟩
  /-- Loss (async, `|γ(c)| = N_c`): same label, buffer unchanged. -/
  | loss {e : Edge} {c : ChanId} {ex : Expr} {σ γ q}
      (he : e ∈ G.edges) (hev : e.evt = some (.send c ex))
      (hg : guardHolds σ γ e.guard)
      (hq : γ.lookup c = some q) (hfull : q.length = N c) :
      Ccfg.Step G loop env N ⟨e.src, σ, γ⟩ (edgeLabel e.guard (.send c (ex.eval σ γ)))
        ⟨e.target, σ, γ⟩
  /-- Recv (async, `γ(c) = v · q'`): dequeue into slot `x`. -/
  | recv {e : Edge} {c : ChanId} {x : ℕ} {σ γ v q'}
      (he : e ∈ G.edges) (hev : e.evt = some (.recv c x))
      (hg : guardHolds σ γ e.guard)
      (hq : γ.lookup c = some (v :: q')) :
      Ccfg.Step G loop env N ⟨e.src, σ, γ⟩ (edgeLabel e.guard (.recv c v))
        ⟨e.target, storeUpdate σ x v, γ.insert c q'⟩
  /-- An event-less edge whose guard holds is a structural reduction: the
      step is the target location's, with its own label. -/
  | eps {e : Edge} {σ γ l s'}
      (he : e ∈ G.edges) (hev : e.evt = none)
      (hg : guardHolds σ γ e.guard)
      (hnext : Ccfg.Step G loop env N ⟨e.target, σ, γ⟩ l s') :
      Ccfg.Step G loop env N ⟨e.src, σ, γ⟩ l s'
  /-- Handler re-entry: an exit behaves as `ℓ₀` (Seq-Term into the next
      iteration). A zero-event iteration derives nothing, so it blocks. -/
  | reenter {ℓ : Loc} {σ γ l s'}
      (hloop : loop = true) (hex : ℓ ∈ G.exits)
      (hnext : Ccfg.Step G loop env N ⟨G.init, σ, γ⟩ l s') :
      Ccfg.Step G loop env N ⟨ℓ, σ, γ⟩ l s'

open Cslib in
/-- The interpretation as a CSLib `LTS`. No `HasTau` instance, as for the llts. -/
def ccfgLTS (G : Ccfg) (loop : Bool) (env : FnEnv) (N : ChanId → ℕ) :
    LTS CcfgState LocalLabel :=
  ⟨Ccfg.Step G loop env N⟩

-- ───────────────────────────────────────────────────────────────────
-- Exits reached silently, and the shape of a step
-- ───────────────────────────────────────────────────────────────────

/-- `⟨ℓ, σ, γ⟩` is at an exit, possibly through event-less edges whose guards
    hold: the graph-side `terminated`. -/
inductive Ccfg.AtExit (G : Ccfg) : Loc → LocalStore → ChanView → Prop where
  | here {ℓ σ γ} (hex : ℓ ∈ G.exits) : Ccfg.AtExit G ℓ σ γ
  | eps {e : Edge} {σ γ}
      (he : e ∈ G.edges) (hev : e.evt = none)
      (hg : guardHolds σ γ e.guard)
      (hnext : Ccfg.AtExit G e.target σ γ) :
      Ccfg.AtExit G e.src σ γ

namespace Ccfg

variable {G : Ccfg} {env : FnEnv} {N : ChanId → ℕ}

/-- A run-once step is a looping step. -/
theorem Step.mono {s l s'} (h : Step G false env N s l s') :
    Step G true env N s l s' := by
  induction h with
  | comp he hev hg => exact .comp he hev hg
  | send he hev hg hq hlt => exact .send he hev hg hq hlt
  | loss he hev hg hq hfull => exact .loss he hev hg hq hfull
  | recv he hev hg hq => exact .recv he hev hg hq
  | eps he hev hg _ ih => exact .eps he hev hg ih
  | reenter hloop => exact absurd hloop Bool.false_ne_true

/-- Re-entry from a silently reached exit. -/
theorem Step.reenter_of_atExit {ℓ σ γ l s'} (hex : AtExit G ℓ σ γ)
    (hnext : Step G true env N ⟨G.init, σ, γ⟩ l s') :
    Step G true env N ⟨ℓ, σ, γ⟩ l s' := by
  induction hex with
  | here hex => exact .reenter rfl hex hnext
  | eps he hev hg _ ih => exact .eps he hev hg (ih hnext)

/-- A looping step is a run-once step, or re-entry from a silently reached
    exit. -/
theorem step_loop_iff {ℓ σ γ l s'} :
    Step G true env N ⟨ℓ, σ, γ⟩ l s' ↔
      Step G false env N ⟨ℓ, σ, γ⟩ l s' ∨
        (AtExit G ℓ σ γ ∧ Step G true env N ⟨G.init, σ, γ⟩ l s') := by
  constructor
  · intro h
    generalize hs : (⟨ℓ, σ, γ⟩ : CcfgState) = s at h
    induction h generalizing ℓ σ γ with
    | comp he hev hg => cases hs; exact Or.inl (.comp he hev hg)
    | send he hev hg hq hlt => cases hs; exact Or.inl (.send he hev hg hq hlt)
    | loss he hev hg hq hfull => cases hs; exact Or.inl (.loss he hev hg hq hfull)
    | recv he hev hg hq => cases hs; exact Or.inl (.recv he hev hg hq)
    | eps he hev hg _ ih =>
      cases hs
      rcases ih rfl with h | ⟨hex, hinit⟩
      · exact Or.inl (.eps he hev hg h)
      · exact Or.inr ⟨.eps he hev hg hex, hinit⟩
    | reenter _ hex hnext =>
      cases hs
      exact Or.inr ⟨.here hex, hnext⟩
  · rintro (h | ⟨hex, hinit⟩)
    · exact h.mono
    · exact Step.reenter_of_atExit hex hinit

/-- Every step fires one event edge: the label is that edge's, the target
    location is the edge's target. -/
theorem Step.fires {loop : Bool} {s l s'} (h : Step G loop env N s l s') :
    ∃ e ∈ G.edges, ∃ ℓ : PrimEvent, e.evt.isSome ∧
      l = edgeLabel e.guard ℓ ∧ s'.loc = e.target := by
  induction h with
  | comp he hev _ => exact ⟨_, he, _, by simp [hev], rfl, rfl⟩
  | send he hev _ _ _ => exact ⟨_, he, _, by simp [hev], rfl, rfl⟩
  | loss he hev _ _ _ => exact ⟨_, he, _, by simp [hev], rfl, rfl⟩
  | recv he hev _ _ => exact ⟨_, he, _, by simp [hev], rfl, rfl⟩
  | eps _ _ _ _ ih => exact ih
  | reenter _ _ _ ih => exact ih

end Ccfg

end CoreFi
