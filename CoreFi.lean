import CoreFi.Util
import CoreFi.Syntax
import CoreFi.Configuration
import CoreFi.Context
import CoreFi.LocalSem
import CoreFi.GlobalSem
import CoreFi.WellTyped
import CoreFi.Invariants
import CoreFi.Preservation
import CoreFi.Progress
import CoreFi.Determinism
import CoreFi.Refinement

/-!
# CoreFi — Lean 4 Mechanisation

Mechanisation of the CoreFi orchestration language for seL4 MicroKit embedded systems.
Covers all structural invariants, LTS rules, and the theorems of §6 of the paper
(Preservation, Deadlock Freedom, Progress).

## Simplified memory model

Per the paper, the local store is modelled as `ℕ → Val` (total function from
slot index to string value). The full physical-address memory model (regions,
mappings, Paddr) is elided.

## Structure

| File               | Paper section      | Contents                               |
|--------------------|--------------------|----------------------------------------|
| `CoreFi/Util`      | —                  | Type aliases: Val = String, Var        |
| `CoreFi/Syntax`    | §4                 | Abstract syntax (Proc, Chan, Program)  |
| `CoreFi/Configuration` | §5.2          | DeclWf (Chan-Sync priority constraint) |
| `CoreFi/Context`   | §5.2               | (stub — no memory model)               |
| `CoreFi/LocalSem`  | §5.3               | Local LTS (SOS rules)                  |
| `CoreFi/GlobalSem` | §5.4               | Global LTS (G-Tau, Ileave-Async*, G-Sync) |
| `CoreFi/WellTyped` | §6 def:well-typed  | Wf1–Wf3                                |
| `CoreFi/Invariants`| §5 / §6            | (ΓWf) — channel buffer well-formedness |
| `CoreFi/Preservation` | §6 thm:preservation | Preservation theorem              |
| `CoreFi/Progress`  | §6 thm:deadlock-freedom | Deadlock Freedom, Progress       |
| `CoreFi/Determinism`  | §6 thm:determinism  | Observable-label determinism      |
| `CoreFi/Refinement`   | §5.4 thm:refinement | llts ⊑_T alts (trace refinement)  |

## Dependencies
- **Mathlib**: Finmap, List, Finset, arithmetic tactics
-/
