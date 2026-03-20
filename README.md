# Lean4Corefi

Lean 4 mechanisation of the formal foundations of [CoreFi](https://github.com/fiducia-lang/manuscripts/tree/main/CoreFi) — a CSP-inspired orchestration language for embedded systems. This repository stands alone and is intended for further development beyond the CoreFi paper.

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

Yan Liu — [yan.liu@anu.edu.au](mailto:yan.liu@anu.edu.au)
Alex Potanin — [Alex.Potanin@anu.edu.au](mailto:Alex.Potanin@anu.edu.au)

School of Computing, The Australian National University, Canberra, Australia
