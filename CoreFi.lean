import CoreFi.Util
import CoreFi.Syntax
import CoreFi.Declaration
import CoreFi.Context
import CoreFi.Llts
import CoreFi.SyncOffers
import CoreFi.Glts
import CoreFi.Microkit
import CoreFi.WellFormed
import CoreFi.Invariants
import CoreFi.Metatheory.Preservation
import CoreFi.Metatheory.DeterminismGlobal
import CoreFi.Metatheory.DeterminismWf
import CoreFi.Metatheory.SyncDeterminismWf
import CoreFi.Metatheory.SubjectReduction
import CoreFi.Metatheory.DeadlockFree
import CoreFi.Boot
import CoreFi.Alts
import CoreFi.Refinement
import CoreFi.CompositionRefinement

/-!
# CoreFi — Lean 4 mechanisation

Mechanisation of the CoreFi orchestration language for seL4 MicroKit embedded
systems, faithful to the paper's semantics: the local LTS of each protection
domain (`Llts`), the glts composed directly from them (`Glts`: `Ileave` +
`G-Sync`, computation events as labels of Σ_g, no τ), well-formedness
(`WellFormed`), and the theorems over the glts — preservation, deadlock
freedom and per-label determinism — from well-formedness and reachability
alone. Beside the glts, the alts abstraction of each llts (`Alts`), its
refinement (`Refinement`) and the refinement of the alts composition by the
glts (`CompositionRefinement`). No sorries; every theorem depends only on
Lean's three standard axioms. This branch carries the semantics and its abstraction only; the Ccfg and its flattening live on `main`.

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
| `CoreFi/Glts`   | §Global Composition | The glts ζ = \|\|\|ₚ llts_p: ⟨(ρ_p,σ_p)_p, Γ⟩ (Γ-as-view, G-Coh by construction); `GlobalLabel` with `comp p a`; `GlobalState.invocation` (MK-Restart: a terminated residual restarts as the fresh body, folded into the next step); `Ileave` (`liftLabel`) + `G-Sync` over invocations |
| `CoreFi/Declaration` | §5.2     | Map / Chan-Async-mem / Chan-Sync-priority declaration well-formedness |
| `CoreFi/Context` | §5.1         | Region sets M^p/M^C/M^{p,l}/M^{p,c}; (Disj), (Coh) |
| `CoreFi/Microkit` | §4 Entry Points | MicroKit platform structure: `recvHeaded` notified bodies, `Proc.straight`, environment-sourced channels (`Program.envChan`, `ChanEndpointsWf`) |
| `CoreFi/Boot` | §Global Composition (G₀), §4 Entry Points | MK-Init: `InitWf` (receive-free, sync-free, straight-line `init`); `emptyBuffers`, `InitRun` (a constructor's llts run to a terminated residual), `BootFrom`/`Boot` in `bootOrder` (by priority; distinct priorities fix it, `InitWf.bootOrder_unique`); `Boot.invariants`; `deadlock_freedom_boot`, `determinism_boot`; `straight_mtr_length` (a constructor's runs are bounded by its size) |
| `CoreFi/WellFormed` | def:well-formed | Wf1–Wf3 (on notifiedBody, guards over (σ,γ)) with the `default` clause (`DefaultsLocal`: local heads under `default`, giving `defaultSyncFree` and `Proc.defaultRecvFree`); grammar (`Proc.grammatical`: closed, guarded, tail-recursive); `WellFormed` bundle |
| `CoreFi/Invariants` | §5/§6      | ΓBufWf (domain = async ∧ capacity bound); send/loss/recv buffer-update preservation lemmas |
| `CoreFi/Metatheory/Preservation` | thm:preservation | `localTr_view_cases`; ΓBufWf preserved by every `GlobalTr` rule (`preservation`, `invariants_reachable`) |
| `CoreFi/Metatheory/DeterminismWf` | thm:determinism (local) | `branchWf_step`, `branchTree_det`, `local_det_wf` from `LocalWf` |
| `CoreFi/Metatheory/SyncDeterminismWf` | thm:determinism (offers) | the sync clause along runs; `sendOffer_det_wf`/`recvOffer_det_wf`; `DetInv` (bundle + sync clause of every residual, `DetInv.invocation`) |
| `CoreFi/Metatheory/DeterminismGlobal` | thm:determinism | routing, `UndeclaredSkip`; `global_det_comp/send/recv/sync`, `global_det`, `determinism` from `WellFormed` alone |
| `CoreFi/Metatheory/SubjectReduction` | — | `LocalWf` bundle (closed ∧ allMuGuarded ∧ musClosed ∧ choicesWf) preserved by every local step |
| `CoreFi/Metatheory/DeadlockFree` | thm:deadlock-freedom | blocked trichotomy (canStep ∨ terminated ∨ waitsOn ∨ waitsOnSend); bundle + mention invariants of every residual (`DFInv`), carried to the invocation (`DFInv.invocation_localWf`, `invocation_waits`); `waitsEnv_of_quiet` core; `deadlock_freedom`/`progress` over `GlobalTr` |
| `CoreFi/Alts` | §Abstraction | `AltsLabel` {τ, [b]τ, ℓ, [b]ℓ}; `hideLabel`; the hidden llts `HideTr`, committed τ-steps; big-step `AltsTr` (Collapse, Collapse-G, Seq-Pre, Seq-G); Σ_c-projection `obsTraceL`/`obsTraceA` |
| `CoreFi/Refinement` | §Abstraction, thm:refinement, lem:alts-completeness | every alts big-step unfolds to an llts run with the same Σ_c-projection and conversely; `refinement_trace_eq`: the Σ_c-trace sets of an llts and its alts coincide |
| `CoreFi/CompositionRefinement` | §Abstraction, cor:composition-refinement | the alts composition `GlobalTrA` (Ileave over alts big-steps of the invocations, G-Sync verbatim); `composition_traces_eq`: its Σ_c-trace set is the glts's at every configuration carrying the bundle (`DFInv`, `UndeclaredSkip`), hence at every reachable one; `composition_refinement`, `composition_completeness` |

## Dependencies
- **Mathlib**: Finmap, List, Finset, arithmetic tactics
- **CSLib**: LTS (no τ anywhere: neither the llts nor the glts has a silent label)
-/
