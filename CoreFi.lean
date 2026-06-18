import CoreFi.Util
import CoreFi.Syntax
import CoreFi.Llts
import CoreFi.Alts
import CoreFi.Refinement
import CoreFi.Glts

/-!
# CoreFi — Lean 4 Mechanisation

Mechanisation of the CoreFi orchestration language for seL4 MicroKit embedded
systems, faithful to the paper's semantics (reconstruction tracked by
the paper's tracker; gap analysis in `llts-alignment-audit.md`).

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

The downstream modules below are **temporarily excluded from the build** until
they are re-aligned on top of the new local layer (each in its own PR — no
sorry-ed shims):

| Excluded module        | Paper section            | Re-alignment PR |
|------------------------|--------------------------|-----------------|
| `CoreFi/Declaration`   | §5.2                     | follow-up       |
| `CoreFi/Context`       | §5.1                     | follow-up       |
| `CoreFi/WellTyped`     | §6 def:well-typed        | follow-up       |
| `CoreFi/Invariants`    | §5/§6                    | follow-up       |
| `CoreFi/Preservation`  | §6 thm:preservation      | follow-up       |
| `CoreFi/DeadlockFree`  | §6 thm:deadlock-freedom  | follow-up       |
| `CoreFi/Determinism`   | §6 thm:determinism       | follow-up       |
| `CoreFi/SubjectReduction` | §6                    | follow-up       |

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

## Dependencies
- **Mathlib**: Finmap, List, Finset, arithmetic tactics
- **CSLib**: LTS (the llts carries no τ and no `HasTau`; weak machinery enters
  at the alts level)
-/
