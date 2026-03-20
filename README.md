# Lean4Corefi

Lean 4 mechanisation of the formal foundations of CoreFi — a CSP-inspired orchestration language for embedded systems. This repository stands alone and is intended for further development beyond the CoreFi paper.

## Scope

The mechanisation covers:

- Abstract syntax (processes, events, channels)
- Memory model and declaration rules
- Local labelled transition system (llts)
- Global LTS (glts) and composition rules
- Well-typedness conditions (Wf1–Wf3)
- Key theorems: Preservation, Deadlock Freedom, Refinement

## Building

Requires [Lean 4](https://leanprover.github.io/) and [Lake](https://github.com/leanprover/lake).

```bash
lake build
```

## Authors

Yan Liu — [](mailto:)
Alex Potanin — [](mailto:)

School of Computing, The Australian National University, Canberra, Australia
