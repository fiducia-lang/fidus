import CoreFi.Util
import CoreFi.Syntax
import CoreFi.Declaration
import CoreFi.Context
import CoreFi.Llts
import CoreFi.Alts
import CoreFi.Glts
import CoreFi.WellTyped
import CoreFi.Invariants
import CoreFi.Preservation
import CoreFi.DeadlockFree
import CoreFi.Determinism
import CoreFi.Refinement
import CoreFi.SubjectReduction
import CoreFi.Xta

/-!
# CoreFi — Lean 4 Mechanisation

Mechanisation of the CoreFi orchestration language for seL4 MicroKit embedded systems.
Covers all structural invariants, LTS rules, and the theorems of §6 of the paper
(Preservation, Deadlock Freedom, Progress).

## Simplified memory model

The paper writes `σ_p : ℕ ⇀ Val` (partial function) to emphasise that only
allocated slots belong to the domain.  In this mechanisation we use the total
function `ℕ → Val` — justified because the number of slots is fixed at
initialisation time, so every index in `{0..N-1}` is always in-domain.  Slots
that have not yet been written hold the default value `""` (logically empty but
not absent).  The physical-address arithmetic (regions, mappings, paddr) is
elided; it does not affect Preservation, Deadlock Freedom, or Determinism.

## Structure

| File               | Paper section      | Contents                               |
|--------------------|--------------------|----------------------------------------|
| `CoreFi/Util`      | —                  | Type aliases: Val = String, Var        |
| `CoreFi/Syntax`    | §4                 | Abstract syntax (Proc, Chan, Program)  |
| \`CoreFi/Declaration\`   | §5.2          | DeclWf (Map, Chan-Async memory, Chan-Sync priority) |
| `CoreFi/Context`   | §5.1               | Region sets M^p, M^C, M^{p,l}, M^{p,c}; MemDisj, MemCoh |
| `CoreFi/Llts`         | §5.3                    | Local LTS (SOS rules)                                         |
| `CoreFi/Alts`         | §5.4.2                  | alts (τ-saturated llts); Hide/Collapse/Seq; observable traces |
| `CoreFi/Glts`         | §5.4.3                  | Global LTS (G-Tau, Ileave-Async*, G-Sync) composed from alts  |
| `CoreFi/Refinement`   | §5.4 thm:refinement     | llts ⊑_T alts (trace inclusion proof)                        |
| `CoreFi/WellTyped`    | §6 def:well-typed       | Wf1–Wf3                                                       |
| `CoreFi/Invariants`   | §5 / §6                 | (ΓWf) — channel buffer well-formedness                        |
| `CoreFi/Preservation` | §6 thm:preservation     | Preservation theorem                                          |
| `CoreFi/DeadlockFree` | §6 thm:deadlock-freedom | Deadlock Freedom                                              |
| `CoreFi/Determinism`  | §6 thm:determinism      | Observable-label determinism                                  |

## Dependencies
- **Mathlib**: Finmap, List, Finset, arithmetic tactics
- **CSLib**: LTS, MTr, STr (saturated transitions), HasTau — used by LLTS, Alts, GLTS, Refinement
-/
