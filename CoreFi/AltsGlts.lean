import CoreFi.Glts
import CoreFi.Alts

/-!
# The alts-composed glts `|||ₚ A_p` (archived line)

The paper's glts composes the llts directly (`GlobalTr`, `Glts.lean`). This
module keeps the earlier composition of the per-PD *alts* (`AltsTr`,
`Alts.lean`) over the same global configurations, so that the trace equality
between the two compositions (`CompositionRefinement.lean`) and the results
stated over it remain in the development. The full history of this line, with
the theorems stated over it as the primary glts, is archived on branch
`alts-glts` (tag `alts-glts-2026-09-23`).

## Rules

* **G-Tau** — lift a silent alts step (`τ̂` or `[b]τ̂`) of one PD; `Γ` unchanged.
* **G-Ileave** — lift a channel alts step of one PD; `Γ ←` the step's result
  view. The global label erases the guard (`glabel`).
* **G-Sync** — sync rendezvous, verbatim the `GlobalTr.gSync` rule.
-/

namespace CoreFi

open Cslib

/-- Project an alts label to the global alphabet, erasing guards. Silent
    labels map to `τ`. -/
def glabel : AltsLabel → GlobalLabel
  | .tau                => .tau
  | .gtau _             => .tau
  | .ev  (.send c v)    => .send c v
  | .gev _ (.send c v)  => .send c v
  | .ev  (.recv c v)    => .recv c v
  | .gev _ (.recv c v)  => .recv c v
  | .ev  (.comp _)      => .tau   -- unreachable in the alts (comp is hidden); total
  | .gev _ (.comp _)    => .tau

/-- The alts-composed global transition relation. -/
inductive AltsGlobalTr (prog : Program) (env : FnEnv) :
    GlobalState → GlobalLabel → GlobalState → Prop where

  /-- **G-Tau**: lift a silent alts step (`τ̂` / `[b]τ̂`) of one PD. -/
  | gTau {p : PDId} {lab : AltsLabel} {sp' : LocalState} {gs : GlobalState}
      (hsil : lab.silent)
      (h : AltsTr env prog.capacity (gs.localStateOf p) lab sp') :
      AltsGlobalTr prog env gs .tau (gs.setLocalFrom p sp')

  /-- **G-Ileave**: lift a channel alts step of one PD (Send/Loss/Recv). -/
  | gIleave {p : PDId} {lab : AltsLabel} {sp' : LocalState} {gs : GlobalState}
      (hchan : lab.isChan)
      (h : AltsTr env prog.capacity (gs.localStateOf p) lab sp') :
      AltsGlobalTr prog env gs (glabel lab) (gs.setLocalFrom p sp')

  /-- **G-Sync**: synchronous rendezvous (as in `GlobalTr.gSync`). -/
  | gSync {c : ChanId} {ch : Chan} {v : Val} {ss' sr' : LocalState}
      {gs : GlobalState}
      (hch : prog.chanDecl.lookup c = some ch) (hkind : ch.kind = .sync)
      (hΓ : gs.chan.lookup c = none)
      (hne : ch.sender ≠ ch.receiver)
      (hs : SendOffer env prog.capacity (gs.localStateOf ch.sender) c v ss')
      (hr : RecvOffer env prog.capacity (gs.localStateOf ch.receiver) c v sr') :
      AltsGlobalTr prog env gs (.sync c v)
        ((gs.setLocalFrom ch.sender ss').setLocalFrom ch.receiver sr')

open Cslib in
/-- The alts-composed glts as a CSLib `LTS`. -/
def altsGlobalLTS (prog : Program) (env : FnEnv) : LTS GlobalState GlobalLabel :=
  ⟨AltsGlobalTr prog env⟩

/-- Reachability in the alts-composed glts. -/
def AltsReachable (prog : Program) (env : FnEnv) (gs₀ gs : GlobalState) : Prop :=
  ∃ μs, (altsGlobalLTS prog env).MTr gs₀ μs gs

end CoreFi
