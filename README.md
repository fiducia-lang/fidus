# Lean4Corefi

Lean 4 mechanisation of the formal foundations of [CoreFi](https://github.com/fiducia-lang/manuscripts/tree/main/CoreFi) — a CSP-inspired orchestration language for embedded systems. This repository stands alone and is intended for further development beyond the CoreFi paper.

## Scope

The mechanisation covers:

- Abstract syntax (processes, events, channels) and the entry-point grammar
  (handler loop, receive-headed notified bodies, receive-free constructors)
- Memory model and declaration rules
- Local labelled transition system (llts) — paper-faithful: no unobservable
  events, guarded labels, local Send/Loss/Recv over the buffer view
- Abstracted local LTS (alts: Hide/Collapse/Seq big-steps) and the global LTS
  (glts, asynchronous fragment; G-Sync pending)
- Well-typedness conditions (Wf1–Wf3) plus platform-structure facts
- Theorems: Preservation, Determinism, Subject Reduction, Refinement
  (llts ≡ alts on observable traces), and Deadlock Freedom (every reachable
  configuration of a well-typed system has an enabled transition or awaits
  the environment)

The development has no `sorry`s; the theorems depend only on Lean's three
standard axioms.

## Building

Requires [Lean 4](https://leanprover.github.io/) and [Lake](https://github.com/leanprover/lake).

```bash
lake build
```

## Authors

Yan Liu — [yan.liu@anu.edu.au](mailto:yan.liu@anu.edu.au)
Alex Potanin — [Alex.Potanin@anu.edu.au](mailto:Alex.Potanin@anu.edu.au)

School of Computing, The Australian National University, Canberra, Australia
