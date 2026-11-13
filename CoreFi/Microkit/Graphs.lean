module

public import CoreFi.Ccfg.Offers

/-!
# The graphs of MicroKit's entry points, and the system they make

fic flattens each entry point of a PD to a graph (`Proc.toCcfg`): `notified`,
run once per message; `protected`, run to answer a protected procedure call;
`init`, run once at the boot (`Orchestration.notifiedCcfg`, `protectedCcfg`,
`initCcfg`). Composed as MicroKit runs them, they make a system of graphs
(`GraphTr`): the glts on MicroKit, read on the graphs.

* A PD in its event loop is at the head of its `notified` graph; one in a run
  is at a location of its entry point's graph (`GMode`).
* **Ileave**: a step of the graph a PD runs.
* **G-Sync**: the sender's graph offers the send (`Ccfg.EvtOffer`), and the
  receiver, in its event loop with no step of its `notified` graph enabled,
  answers from the head of its `protected` graph.
* **HandlerLoop**: after every step, a run whose location is at an exit or
  waits on a receive (`Ccfg.Returned`) is over, and its PD is back in its
  event loop.

`GraphsSound.lean` proves the system bisimilar to the glts on MicroKit.
-/

@[expose] public section

namespace CoreFi

-- ───────────────────────────────────────────────────────────────────
-- The entry points as graphs
-- ───────────────────────────────────────────────────────────────────

/-- MicroKit's entry points as graphs, one invocation each. Re-invoking
    `notified`, answering a call with `protected`, and running `init` once
    before both are the scheduler's: `GraphTr` composes the graphs. -/
def Orchestration.notifiedCcfg (d : Orchestration) : Ccfg := d.notifiedBody.toCcfg

def Orchestration.protectedCcfg (d : Orchestration) : Ccfg := d.protectedBody.toCcfg

def Orchestration.initCcfg (d : Orchestration) : Ccfg := d.init.toCcfg

/-- An entry point a PD runs on its own thread. -/
inductive EntryPoint where
  /-- A run of `notified`, invoked for a message. -/
  | notified
  /-- A run of `protected`, answering a protected procedure call
      (`microkit_ppcall`). -/
  | ppcall
  deriving DecidableEq

/-- The body of PD `p`'s entry point (`Skip` for an undeclared PD). -/
def entryBody (prog : Program) (p : PDId) : EntryPoint → Proc
  | .notified  => bodyOf prog p
  | .ppcall => protectedOf prog p

-- ───────────────────────────────────────────────────────────────────
-- The system of graphs
-- ───────────────────────────────────────────────────────────────────

/-- Where a PD's thread is, on the graphs: in its event loop, or in a run of
    an entry point at a location of its graph. -/
inductive GMode where
  | idle
  | run (e : EntryPoint) (ℓ : ℕ)

/-- A configuration of the system of graphs: each PD's mode and store, and the
    shared channel store. -/
structure GraphState where
  mode  : PDId → GMode
  store : PDId → LocalStore
  chan  : ChanState

/-- A run is over at a location: at an exit, or waiting on a receive. -/
def Ccfg.Returned (G : Ccfg) (ℓ : ℕ) (σ : LocalStore) (γ : ChanView) : Prop :=
  Ccfg.AtExit G ℓ σ γ ∨ ∃ c, Ccfg.WaitsOn G ℓ σ γ c

namespace GraphState

variable (prog : Program) (gg : GraphState)

/-- The entry point PD `p` runs: its run's, or in its event loop `notified`. -/
def entry (p : PDId) : EntryPoint :=
  match gg.mode p with
  | .idle => .notified
  | .run e _ => e

/-- Where PD `p` is: its run's location, or in its event loop the head `0`
    of its `notified` graph (HandlerLoop). -/
def loc (p : PDId) : ℕ :=
  match gg.mode p with
  | .idle => 0
  | .run _ ℓ => ℓ

/-- The graph PD `p` runs. -/
def graph (p : PDId) : Ccfg := (entryBody prog p (gg.entry p)).toCcfg

/-- PD `p`'s state in the graph it runs. -/
def cstate (p : PDId) : CcfgState := ⟨gg.loc p, gg.store p, gg.chan⟩

/-- PD `p` runs entry point `e`, now at `c'`. -/
def setRun (p : PDId) (e : EntryPoint) (c' : CcfgState) : GraphState where
  mode  := fun q => if q = p then .run e c'.loc else gg.mode q
  store := fun q => if q = p then c'.store else gg.store q
  chan  := c'.view

open Classical in
/-- **HandlerLoop, on the graphs.** A run that is over sends its PD back to
    its event loop. -/
noncomputable def settle : GraphState :=
  { gg with
    mode := fun p =>
      match gg.mode p with
      | .idle => .idle
      | .run e ℓ =>
          if Ccfg.Returned (entryBody prog p e).toCcfg ℓ (gg.store p) gg.chan then .idle
          else .run e ℓ }

/-- PD `r` can answer a call: it is in its event loop, and its `notified`
    graph has no step from the head. -/
def ready (env : FnEnv) (r : PDId) : Prop :=
  gg.mode r = .idle ∧
    ¬ ∃ l c', Ccfg.Step (bodyOf prog r).toCcfg env prog.capacity ⟨0, gg.store r, gg.chan⟩ l c'

/-- Every PD in its event loop, with the stores and channels of `gs`. -/
def boot (gs : GlobalState) : GraphState := ⟨fun _ => .idle, gs.store, gs.chan⟩

end GraphState

/-- **The system of graphs**: MicroKit's glts read on the graphs of the entry
    points. -/
inductive GraphTr (prog : Program) (env : FnEnv) : GraphState → GlobalLabel → GraphState → Prop
  /-- Ileave: a step of the graph PD `p` runs. -/
  | ileave {p : PDId} {l : LocalLabel} {c' : CcfgState} {gg : GraphState}
      (h : Ccfg.Step (gg.graph prog p) env prog.capacity (gg.cstate p) l c') :
      GraphTr prog env gg (liftLabel p l) ((gg.setRun p (gg.entry p) c').settle prog)
  /-- G-Sync: the sender's graph offers the send; the ready receiver answers
      from the head of its `protected` graph. -/
  | gSync {c : ChanId} {ch : Chan} {v : Val} {cs' cr' : CcfgState} {gg : GraphState}
      (hch : prog.channels.lookup c = some ch) (hkind : ch.kind = .sync)
      (hΓ : gg.chan.lookup c = none) (hne : ch.sender ≠ ch.receiver)
      (hready : gg.ready prog env ch.receiver)
      (hs : Ccfg.EvtOffer (gg.graph prog ch.sender) (sendFire c v) (gg.cstate ch.sender) cs')
      (hr : Ccfg.EvtOffer (protectedOf prog ch.receiver).toCcfg (recvFire c v)
        ⟨0, gg.store ch.receiver, gg.chan⟩ cr') :
      GraphTr prog env gg (.sync c v)
        (((gg.setRun ch.sender (gg.entry ch.sender) cs').setRun ch.receiver .ppcall cr').settle
          prog)

open Cslib in
/-- The system of graphs as an LTS. -/
def graphLTS (prog : Program) (env : FnEnv) : LTS GraphState GlobalLabel :=
  ⟨GraphTr prog env⟩

end CoreFi
