module

public import CoreFi.Llts

/-!
# Communicating control-flow graph (Ccfg)

The finite object that stands for a process program (paper §Unification,
Table "The Ccfg and the flattening of process terms into it"): the graph the
compiler manipulates and both backends flatten. Its interpretation over the
data state is an LTS with the same states-modulo-control, labels and effects
as the llts (`Llts.lean`); the correspondence is proved in later modules.

## Forms

```
Edge  (ℓ, g, e, ℓ')   source, pure guard, at most one event (comm or comp), target
Ccfg  (ℓ₀, X, E)       initial location, exit locations, edges; one per entry point
```

An edge carries at most one event: `Evt` is already the unified comm/comp event
of the syntax (`comp | send | recv`, interrupts being channel-shaped), so
`evt : Option Evt` renders "`c` or `p`, or neither". The
event-less edges are the guarded edges to an exit location that the
flattening produces for a `Skip` under a pending guard. `guard : Option BExpr`
distinguishes "no pending guard" from `[⊤]`, so that an edge's label is
exactly the llts's: `evt ℓ` for an unguarded edge, `gevt g ℓ` for a guarded one
(`edgeLabel`, matching `gmerge` on a plain label).

Locations are anonymous numbers: whatever an edge, the head or an exit
mentions. Which process and program point a location comes from is an
annotation of the implementation, read by nothing here. The exits are
recorded explicitly: `P ; Q` continues `Q` from the exits of `P`, so an exit
of a sub-flattening is an interior location of the whole; the exits of an entry
point's graph are where the invocation ends.

## Interpretation

A state is `⟨ℓ, σ, γ⟩` (`CcfgState`). `Ccfg.Step` fires an event edge whose
guard holds with the effect of its event (Tables 1–2: Evt, Send, Loss, Recv),
and follows an event-less edge silently: a structural reduction, folded into
the next event exactly as Seq-Term and Guard-T are in the llts —
there is no τ. A graph is one invocation of its entry point, run once; when
an exit is reached (`AtExit`, the graph-side `terminated`) the invocation has
ended, and re-invocation is the scheduler's rule at the global level, not an
edge. No rule has a negative premise: the calculus has no `default` choice
(fic desugars it into a guard).

Sync channels: as in the llts, Send/Loss/Recv require `c ∈ dom γ` and γ
ranges over async channels only; rendezvous is the global level's. What a
graph offers it (`EvtOffer`), as the llts's offers do: from a location,
through event-less edges whose guards hold, an edge whose event is offered.
-/

@[expose] public section

namespace CoreFi

-- ───────────────────────────────────────────────────────────────────
-- Forms
-- ───────────────────────────────────────────────────────────────────

/-- An edge `(ℓ, g, e, ℓ')` from `src` to `target`. Locations are control
    points without a store valuation, numbered by `ℕ`. `evt = none` is an
    event-less guarded edge (to an exit). -/
structure Edge where
  src    : ℕ
  guard  : Option BExpr
  evt    : Option Evt
  target : ℕ
  deriving DecidableEq, Repr

/-- A communicating control-flow graph `(ℓ₀, X, E)`. -/
structure Ccfg where
  init  : ℕ
  exits : Finset ℕ
  edges : List Edge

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
    when guarded — `gmerge g (.evt ℓ)`. -/
def edgeLabel : Option BExpr → PrimEvent → LocalLabel
  | none,   ℓ => .evt ℓ
  | some g, ℓ => .gevt g ℓ

@[simp] theorem edgeLabel_none (ℓ : PrimEvent) : edgeLabel none ℓ = .evt ℓ := rfl
@[simp] theorem edgeLabel_some (g : BExpr) (ℓ : PrimEvent) :
    edgeLabel (some g) ℓ = .gevt g ℓ := rfl

theorem edgeLabel_some_eq_gmerge (g : BExpr) (ℓ : PrimEvent) :
    edgeLabel (some g) ℓ = gmerge g (.evt ℓ) := rfl

@[simp] theorem edgeLabel_base (g : Option BExpr) (ℓ : PrimEvent) :
    (edgeLabel g ℓ).base = ℓ := by
  cases g <;> rfl

-- ───────────────────────────────────────────────────────────────────
-- Interpretation
-- ───────────────────────────────────────────────────────────────────

/-- A Ccfg state: location, local store, channel-buffer view. -/
structure CcfgState where
  loc   : ℕ
  store : LocalStore
  view  : ChanView

/-- The interpretation of `G` over the data state: one invocation. -/
inductive Ccfg.Step (G : Ccfg) (env : FnEnv) (N : ChanId → ℕ) :
    CcfgState → LocalLabel → CcfgState → Prop where
  /-- Evt: a comp edge runs its block atomically. -/
  | comp {e : Edge} {a : Var} {blk : Block} {σ γ}
      (he : e ∈ G.edges) (hevt : e.evt = some (.comp a blk))
      (hg : guardHolds σ γ e.guard) :
      Ccfg.Step G env N ⟨e.src, σ, γ⟩ (edgeLabel e.guard (.comp a))
        ⟨e.target, Block.effect env blk σ γ, γ⟩
  /-- Send (async, `|γ(c)| < N_c`): enqueue. -/
  | send {e : Edge} {c : ChanId} {ex : Expr} {σ γ q}
      (he : e ∈ G.edges) (hevt : e.evt = some (.send c ex))
      (hg : guardHolds σ γ e.guard)
      (hq : γ.lookup c = some q) (hlt : q.length < N c) :
      Ccfg.Step G env N ⟨e.src, σ, γ⟩ (edgeLabel e.guard (.send c (ex.eval σ γ)))
        ⟨e.target, σ, γ.insert c (q ++ [ex.eval σ γ])⟩
  /-- Loss (async, `|γ(c)| = N_c`): same label, buffer unchanged. -/
  | loss {e : Edge} {c : ChanId} {ex : Expr} {σ γ q}
      (he : e ∈ G.edges) (hevt : e.evt = some (.send c ex))
      (hg : guardHolds σ γ e.guard)
      (hq : γ.lookup c = some q) (hfull : q.length = N c) :
      Ccfg.Step G env N ⟨e.src, σ, γ⟩ (edgeLabel e.guard (.send c (ex.eval σ γ)))
        ⟨e.target, σ, γ⟩
  /-- Recv (async, `γ(c) = v · q'`): dequeue into slot `x`. -/
  | recv {e : Edge} {c : ChanId} {x : ℕ} {σ γ v q'}
      (he : e ∈ G.edges) (hevt : e.evt = some (.recv c x))
      (hg : guardHolds σ γ e.guard)
      (hq : γ.lookup c = some (v :: q')) :
      Ccfg.Step G env N ⟨e.src, σ, γ⟩ (edgeLabel e.guard (.recv c v))
        ⟨e.target, storeUpdate σ x v, γ.insert c q'⟩
  /-- An event-less edge whose guard holds is a structural reduction: the
      step is the target location's, with its own label. -/
  | eps {e : Edge} {σ γ l s'}
      (he : e ∈ G.edges) (hevt : e.evt = none)
      (hg : guardHolds σ γ e.guard)
      (hnext : Ccfg.Step G env N ⟨e.target, σ, γ⟩ l s') :
      Ccfg.Step G env N ⟨e.src, σ, γ⟩ l s'

open Cslib in
/-- The interpretation as a CSLib `LTS`. No `HasTau` instance, as for the llts. -/
def ccfgLTS (G : Ccfg) (env : FnEnv) (N : ChanId → ℕ) :
    LTS CcfgState LocalLabel :=
  ⟨Ccfg.Step G env N⟩

-- ───────────────────────────────────────────────────────────────────
-- Exits, and the shape of a step
-- ───────────────────────────────────────────────────────────────────

/-- `⟨ℓ, σ, γ⟩` is at an exit, possibly through event-less edges whose guards
    hold: the graph-side `terminated`, which the handler loop reads. -/
inductive Ccfg.AtExit (G : Ccfg) : ℕ → LocalStore → ChanView → Prop where
  | here {ℓ σ γ} (hex : ℓ ∈ G.exits) : Ccfg.AtExit G ℓ σ γ
  | eps {e : Edge} {σ γ}
      (he : e ∈ G.edges) (hevt : e.evt = none)
      (hg : guardHolds σ γ e.guard)
      (hnext : Ccfg.AtExit G e.target σ γ) :
      Ccfg.AtExit G e.src σ γ

/-- An offer of a graph, of an event the global level takes (generic in
    `fire`, as the llts's `EvtOffer`): from `⟨ℓ, σ, γ⟩`, through event-less
    edges whose guards hold, an edge whose guard holds and whose event `fire`
    accepts, to its target with `fire`'s store; the view untouched. -/
inductive Ccfg.EvtOffer (G : Ccfg) (fire : Evt → LocalStore → ChanView → LocalStore → Prop) :
    CcfgState → CcfgState → Prop where
  | here {e : Edge} {evt : Evt} {σ σ' : LocalStore} {γ : ChanView}
      (he : e ∈ G.edges) (hevt : e.evt = some evt) (hg : guardHolds σ γ e.guard)
      (hf : fire evt σ γ σ') :
      Ccfg.EvtOffer G fire ⟨e.src, σ, γ⟩ ⟨e.target, σ', γ⟩
  | eps {e : Edge} {σ γ s'}
      (he : e ∈ G.edges) (hevt : e.evt = none) (hg : guardHolds σ γ e.guard)
      (hnext : Ccfg.EvtOffer G fire ⟨e.target, σ, γ⟩ s') :
      Ccfg.EvtOffer G fire ⟨e.src, σ, γ⟩ s'

namespace Ccfg

variable {G : Ccfg} {env : FnEnv} {N : ChanId → ℕ}

/-- Every step fires one event edge: the label is that edge's, the target
    location is the edge's target. -/
theorem Step.fires {s l s'} (h : Step G env N s l s') :
    ∃ e ∈ G.edges, ∃ ℓ : PrimEvent, e.evt.isSome ∧
      l = edgeLabel e.guard ℓ ∧ s'.loc = e.target := by
  induction h with
  | comp he hevt _ => exact ⟨_, he, _, by simp [hevt], rfl, rfl⟩
  | send he hevt _ _ _ => exact ⟨_, he, _, by simp [hevt], rfl, rfl⟩
  | loss he hevt _ _ _ => exact ⟨_, he, _, by simp [hevt], rfl, rfl⟩
  | recv he hevt _ _ => exact ⟨_, he, _, by simp [hevt], rfl, rfl⟩
  | eps _ _ _ _ ih => exact ih

end Ccfg

end CoreFi
