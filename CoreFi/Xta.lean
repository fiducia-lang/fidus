import CoreFi.Xta.Syntax
import CoreFi.Xta.Semantics

/-!
# XTA: UPPAAL-Flavoured Timed Automata for CoreFi

This module provides XTA syntax (`XtaNetwork`, `XtaTemplate`, `XtaEdge`) and
semantics (`XtaState`, `XtaLabel`, `Tr`, `xta_lts`) for modelling CoreFi
protection-domain communication as a product timed automaton network.

XTA is the first layer above Classic Timed Automata (from
`Cslib.Languages.TimedAutomata`), adding:
- Integer parameters per template (per-PD instantiation)
- Binary sync channels (`c!` / `c?`)
- Bounded-int global variables and arrays
- Committed and urgent locations

## See also

- `CoreFi/Xta/Syntax.lean` — abstract syntax definitions
- `CoreFi/Xta/Semantics.lean` — concrete product LTS
- `CoreFi/Xta/Examples.lean` — smoke test (two PDs + async channel buffer)
- Lean4Corefi issue #3 — CoreFi → XTA translation function
- Lean4Corefi issue #4 — translation validity (timed weak bisimulation proof)
-/
