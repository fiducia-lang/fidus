import CoreFi.Util
import CoreFi.Syntax
import CoreFi.Declaration
import CoreFi.Context
import CoreFi.Llts
import CoreFi.SyncOffers
import CoreFi.Glts
import CoreFi.WellFormed
import CoreFi.Invariants
import CoreFi.Preservation
import CoreFi.DeterminismGlobal
import CoreFi.DeterminismWf
import CoreFi.SyncDeterminismWf
import CoreFi.SubjectReduction
import CoreFi.DeadlockFree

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
the reconstructed local layer, with no sorries. The glts composes the llts
directly (paper §Global Composition: `Ileave` + `G-Sync`, computation events
as labels of Σ_g), and Preservation, Deadlock Freedom and per-label
Determinism are stated over it. The earlier alts-composed glts lives only on
branch `alts-glts` (tag `alts-glts-2026-09-23`). The remaining roadmap is the
XTA track (issues #2–#4).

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
| `CoreFi/Declaration` | §5.2     | Map / Chan-Async-mem / Chan-Sync-priority declaration well-formedness |
| `CoreFi/Context` | §5.1         | Region sets M^p/M^C/M^{p,l}/M^{p,c}; (Disj), (Coh) |
| `CoreFi/WellFormed` | §6 def:well-formed | Wf1–Wf3 (on notifiedBody, guards over (σ,γ)); structural by-construction facts. Wf4 dropped (incompatible with the drain idiom; not in paper) |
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
