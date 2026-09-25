import CoreFi.Util
import CoreFi.Syntax
import CoreFi.Declaration
import CoreFi.Context
import CoreFi.Llts
import CoreFi.SyncOffers
import CoreFi.Glts
import CoreFi.Ccfg
import CoreFi.Lowering
import CoreFi.Located
import CoreFi.LoweringFwd
import CoreFi.LoweringBwd
import CoreFi.LoweringCorrect
import CoreFi.CcfgDet
import CoreFi.LoweringProgram
import CoreFi.WellFormed
import CoreFi.Invariants
import CoreFi.Preservation
import CoreFi.DeterminismGlobal
import CoreFi.DeterminismWf
import CoreFi.SyncDeterminismWf
import CoreFi.SubjectReduction
import CoreFi.DeadlockFree

/-!
# CoreFi — Lean 4 mechanisation

Mechanisation of the CoreFi orchestration language for seL4 MicroKit embedded
systems, faithful to the paper's semantics: the local LTS of each protection
domain (`Llts`), the glts composed directly from them (`Glts`: `Ileave` +
`G-Sync`, computation events as labels of Σ_g, no τ), well-formedness
(`WellFormed`), and the theorems over the glts — preservation, deadlock
freedom and per-label determinism — from well-formedness and reachability
alone. No sorries; every theorem depends only on Lean's three standard
axioms. The remaining roadmap is the XTA track.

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
| `CoreFi/Glts`   | §Global Composition | The glts ζ = \|\|\|ₚ llts_p: ⟨(ρ_p,σ_p)_p, Γ⟩ (Γ-as-view, G-Coh by construction); `GlobalLabel` with `comp p a`; `Ileave` (`liftLabel`) + `G-Sync` |
| `CoreFi/Ccfg`   | §Unification (Ccfg table) | Ccfg `(ℓ₀, X, E)`: head, exits, edges `(ℓ, g, e, ℓ')`; interpretation `Ccfg.Step` over ⟨ℓ, σ, γ⟩ (run-once / handler re-entry), `AtExit`, `step_loop_iff` |
| `CoreFi/Lowering` | §Unification (Ccfg table) | `Proc.tailRec`/`defaultRecvFree` fragment; `Proc.lower` per the table (guards pend onto the next edge, default as an event-less edge, tail `X` as a back-edge, `;` joins a skip-like operand or a tail variable); `Proc.lower_silent_guarded` (every silent edge carries a guard); `PDDecl.notifiedCcfg`/`initCcfg` |
| `CoreFi/Located` | §Unification (lowering correctness) | `Located G env ρ ℓᵢ ℓₒ g E` (term at a location, owning edges `E`), `Owns`, `Silent`; `lower_located`/`toCcfg_located` (the lowering is located, exactly); `Located.env_congr`, `Located.subst` (μ-unfolding keeps the location) |
| `CoreFi/LoweringFwd` | §Unification (lowering correctness) | `LowerWf` bundle; `canStep_iff_branches`, `default_fallthrough_iff` (the fallthrough guard is Ext-Default's premise); `Located.terminated_silent`; `Located.fwd` — forward simulation llts → Ccfg, labels through `base` |
| `CoreFi/LoweringBwd` | §Unification (lowering correctness) | `StepVia`, `step_loop_decomp`; open-term bundle `OpenWf`, `localTr_subst_exact`, `LowerWf.step`; `Located.silent_terminated`; `Located.bwd` — backward simulation Ccfg → llts by first edge |
| `CoreFi/LoweringCorrect` | §Unification (thm: lowering correct) | `HRel` handler ↔ graph; `HRel.fwd`/`HRel.bwd`; `handler_isBisimulation` (cslib `IsBisimulation` on the sum, labels by `base`); `PDDecl.notifiedCcfg_correct` |
| `CoreFi/CcfgDet` | §Unification (Wf3 on the Ccfg) | `Ccfg.Det` (pairwise-exclusive edges per location, exits closed); `Ccfg.det` — the interpretation is deterministic per event; `lower_heads` (head edges ↔ branches), `Proc.lower_det`, `Proc.toCcfg_det`, `PDDecl.notifiedCcfg_det`, `notifiedCcfg_det_of_wf3` |
| `CoreFi/LoweringProgram` | §Unification (from WellFormed) | `Program.Lowerable`; the local hypotheses from `WellFormed` + `GammaBufWf` (`lowerWf_of_wellFormed`, `hcap_of_gammaBufWf`); `HRel.env_change`; `notified_correct` — per-PD bisimulation from any reachable global state |
| `CoreFi/Declaration` | §5.2     | Map / Chan-Async-mem / Chan-Sync-priority declaration well-formedness |
| `CoreFi/Context` | §5.1         | Region sets M^p/M^C/M^{p,l}/M^{p,c}; (Disj), (Coh) |
| `CoreFi/WellFormed` | def:well-formed | Wf1–Wf3 (on notifiedBody, guards over (σ,γ)); platform-structure and by-construction facts |
| `CoreFi/Invariants` | §5/§6      | ΓBufWf (domain = async ∧ capacity bound); send/loss/recv buffer-update preservation lemmas |
| `CoreFi/Preservation` | thm:preservation | `localTr_view_cases`; ΓBufWf preserved by every `GlobalTr` rule (`preservation`, `invariants_reachable`) |
| `CoreFi/DeterminismWf` | thm:determinism (local) | `branchWf_step`, `branchTree_det`, `local_det_wf` from `LocalWf`; `shaped_det` for handler-shaped terms |
| `CoreFi/SyncDeterminismWf` | thm:determinism (offers) | the sync clause along runs; `sendOffer_det_wf`/`recvOffer_det_wf`; `SyncShaped`, `DetInv` |
| `CoreFi/DeterminismGlobal` | thm:determinism | routing, `UndeclaredSkip`; `global_det_comp/send/recv/sync`, `global_det`, `determinism` from `WellFormed` alone |
| `CoreFi/SubjectReduction` | — | `LocalWf` bundle (closed ∧ allMuGuarded ∧ musClosed ∧ choicesWf) preserved by every local step |
| `CoreFi/DeadlockFree` | thm:deadlock-freedom | blocked trichotomy (canStep ∨ terminated ∨ waitsOn ∨ waitsOnSend); handler-shape + mention invariants (`DFInv`); `waitsEnv_of_quiet` core; `deadlock_freedom`/`progress` over `GlobalTr` |

## Dependencies
- **Mathlib**: Finmap, List, Finset, arithmetic tactics
- **CSLib**: LTS (no τ anywhere: neither the llts nor the glts has a silent label)
-/
