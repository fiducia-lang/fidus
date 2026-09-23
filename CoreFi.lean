import CoreFi.Util
import CoreFi.Syntax
import CoreFi.Declaration
import CoreFi.Context
import CoreFi.Llts
import CoreFi.Alts
import CoreFi.SyncOffers
import CoreFi.Refinement
import CoreFi.CompositionRefinement
import CoreFi.Glts
import CoreFi.AltsGlts
import CoreFi.WellTyped
import CoreFi.Invariants
import CoreFi.Preservation
import CoreFi.Determinism
import CoreFi.DeterminismGlobal
import CoreFi.SubjectReduction
import CoreFi.DeadlockFree
import CoreFi.Sync

/-!
# CoreFi — Lean 4 Mechanisation

Mechanisation of the CoreFi orchestration language for seL4 MicroKit embedded
systems, faithful to the paper's semantics (reconstruction tracked by
the paper's tracker; gap analysis in the re-alignment PRs #8–#13).

## Reconstruction status

The local layer (§4 syntax, §5.3 llts) has been rebuilt paper-faithfully:
deep-embedded `Expr`/`BExpr`, local state `⟨ρ, σ, γ⟩` with the channel-buffer
view, guarded labels `[b]ℓ` with guard merge, local Send/Loss/Recv over γ,
computation-event effects, Ext-Default with stratified negative premises, and
guarded recursion. Per the ✓-removal decision (Yan, 2026-06-12), the llts has
**no unobservable events at all**: no τ and no ✓ — termination is the
`terminated` predicate (with stratified propagation through default choices),
`Skip` is a terminal term, `Stop` does not exist, and Seq needs no
side-condition.

The re-alignment is **complete**: every module of the mechanisation builds on
the reconstructed local layer, with no sorries. The remaining roadmap is the
XTA track (issues #2–#4) and the deferred `G-Sync` rule.

## Simplified memory model

The paper writes `σ_p : ℕ ⇀ Val` (partial function) to emphasise that only
allocated slots belong to the domain. In this mechanisation we use the total
function `ℕ → Val` — justified because the number of slots is fixed at
initialisation time, so every index is always in-domain; unwritten slots hold
the default `""`. Physical-address arithmetic (regions, mappings, paddr) is
elided at the syntax level and recovered by Context/Declaration invariants.

## Built modules

| File            | Paper section | Contents                                        |
|-----------------|---------------|-------------------------------------------------|
| `CoreFi/Util`   | —             | Type aliases: Val = String, Var                 |
| `CoreFi/Syntax` | §4            | Deep Expr/BExpr, Evt, Proc, Chan (capacity), Program; guardedness |
| `CoreFi/Llts`   | §5.3          | Local state ⟨ρ, σ, γ⟩; Λ^p with guarded labels; Table 1 effect; Table 2 rules |
| `CoreFi/Alts`   | §5.4.2        | AltsLabel {τ, [b]τ, ℓ, [b]ℓ}; Hide as label translation; big-step AltsTr (Collapse/Seq family); Σ_c projection |
| `CoreFi/Refinement` | §5.4 thm:refinement, lem:alts-completeness | Σ_c-trace sets of llts and alts coincide (`refinement_trace_eq`); per-PD trace refinement |
| `CoreFi/Glts`   | §5.4.3        | Global LTS ζ = \|\|\|ₚ A_p (async fragment): ⟨(ρ_p,σ_p)_p, Γ⟩; G-Tau + G-Ileave (Γ-as-view, G-Coh by construction); ΓWf. G-Sync deferred |
| `CoreFi/Declaration` | §5.2     | Map / Chan-Async-mem / Chan-Sync-priority declaration well-formedness |
| `CoreFi/Context` | §5.1         | Region sets M^p/M^C/M^{p,l}/M^{p,c}; (Disj), (Coh) |
| `CoreFi/WellTyped` | §6 def:well-typed | Wf1–Wf3 (on notifiedBody, guards over (σ,γ)); structural by-construction facts. Wf4 dropped (incompatible with the drain idiom; not in paper) |
| `CoreFi/Invariants` | §5/§6      | ΓBufWf (domain = async ∧ capacity bound); send/loss/recv buffer-update preservation lemmas |
| `CoreFi/Preservation` | §6 thm:preservation | LocalTr/AltsTr view-change inversion; ΓBufWf preserved by every global rule; `invariants_reachable` |
| `CoreFi/Determinism` | §6 thm:determinism | `local_det`: observable-label determinism from Wf3 branch disjointness (no sorries) |
| `CoreFi/SubjectReduction` | §6 | `LocalWf` bundle (closed ∧ allMuGuarded ∧ musClosed ∧ choicesWf) preserved by every local step |
| `CoreFi/DeadlockFree` | §6 thm:deadlock-freedom | blocked trichotomy (canStep ∨ terminated ∨ waitsOn); handler-shape + mention invariants; enabled transition ∨ some PD awaits the environment (issue #23) |

## Dependencies
- **Mathlib**: Finmap, List, Finset, arithmetic tactics
- **CSLib**: LTS (the llts carries no τ and no `HasTau`; weak machinery enters
  at the alts level)
-/
