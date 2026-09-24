# Lean4Corefi

Lean 4 mechanisation of the formal foundations of [CoreFi](https://github.com/fiducia-lang/manuscripts/tree/main/CoreFi) — a CSP-inspired orchestration language for embedded systems. This repository stands alone and is intended for further development beyond the CoreFi paper.

## Scope

The mechanisation covers:

- Abstract syntax (processes, events, channels) and the entry-point grammar
  (handler loop, receive-headed notified bodies, receive-free constructors)
- Memory model and declaration rules
- Local labelled transition system (llts) — paper-faithful: no unobservable
  events, guarded labels, local Send/Loss/Recv over the buffer view
- Global LTS (glts): the llts composed directly over the shared channel
  store — `Ileave` lifts any local step (computation events are labels of
  Σ_g, qualified by their PD; no τ) and `G-Sync` fires a rendezvous
- Well-formedness conditions (Wf1–Wf3) plus platform-structure facts
- Theorems over the glts: Preservation, Deadlock Freedom (every reachable
  configuration of a well-formed system has an enabled transition or awaits
  the environment), per-label Determinism (computation, send, recv and sync
  labels, from well-formedness and reachability alone), and Subject Reduction at the local level
- An earlier line with an abstracted local LTS (alts) and a glts composed
  from it is archived on branch `alts-glts` (tag `alts-glts-2026-09-23`) and
  is not part of `main`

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
