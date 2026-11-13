# Lean4Corefi

A Lean 4 mechanisation of CoreFi, the formal core of a CSP-inspired
orchestration language for embedded systems on seL4 MicroKit. The paper is
[`corefi.pdf`](corefi.pdf); the compiler is
[fiducia-lang/fic](https://github.com/fiducia-lang/fic). This repository
stands alone and is intended for further development beyond the paper.

The development has no `sorry`. The main theorems depend only on Lean's
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## What is mechanised

### The calculus

- **Syntax**, the memory model and the declaration rules (`Syntax`,
  `Context`, `Declaration`).
- **The local LTS** (`Llts`), as in the paper: no silent event, guarded
  labels, and Send, Loss and Recv as local rules over the PD's view of the
  buffers.
- **The global LTS** (`Glts`): the local LTSs composed over the shared
  channel store. *Ileave* lifts a step of what a PD's thread runs;
  computation events are labels, qualified by their PD, and there is no τ.
  *G-Sync* is a protected procedure call: the sender's thread enters the
  receiver's `protected` entry point and waits until it returns.
- **Well-formedness** (`WellFormed`): Wf1–Wf3 with the `default` clause, the
  grammar, and the shapes MicroKit's entry points must have.
- **Theorems over the global LTS**, from well-formedness and reachability:
  preservation, deadlock freedom (every reachable configuration has a step,
  or a PD waits on the environment) and determinism per label; subject
  reduction for the local LTS (`Metatheory/`).

### MicroKit (`CoreFi/Microkit/`)

The platform's semantics is kept apart from the calculus, in modules named
after MicroKit's own notions.

- **Entry points** (`Entry`): `init`, `notified` and `protected`. A
  `notified` or `protected` body receives at its head only, and runs to
  completion.
- **The scheduler** (`Scheduler`): MK-Init, the boot, runs the constructors
  in priority order from empty buffers; HandlerLoop (after libmicrokit's
  `handler_loop`) invokes `notified` once per message, and a run that is
  over stays over. What is proved of the
  boot is in `BootSound`.
- **The protected procedure call** (`PPCall`): call frames, when a PD can
  take a call, and the return.
- **Notifications** (`Notify`), and the machine that parks and wakes PDs on
  them (`Park`, with MK-Park and MK-Wake): no wake-up is lost
  (`ParkSound`), and the machine is weakly bisimilar to the global LTS, so
  deadlock freedom carries over to it (`ParkInv`, `ParkBisim`; for programs
  without sync channels so far).

### The control-flow graph (`CoreFi/Ccfg/`)

A `notified` body is flattened to a control-flow graph. The body's local LTS
and the graph's interpretation are bisimilar, per invocation (`Correct`),
and the graph of a body that meets Wf3 is deterministic per event (`Det`).

### The runtime ring (`CoreFi/Ring/`)

The ring buffer fic's runtime uses for an async channel: its specification
as a bounded FIFO queue (`Queue`), the two ends interleaved one access to
shared memory at a time (`Ends`), linearizability and FIFO order
(`Linearizable`), the queue as the local LTS's buffer (`Refines`), and why
the receiver's re-check is needed: without it, a wake-up is lost
(`Recheck`). fic's index arithmetic, translated from its Rust source by
Aeneas (`Filib`), computes what the model's does (`FilibArithmetic`).

### Not yet

- G-Sync in the park machine, and so its results for programs with sync
  channels (issue #83).
- Flattening a `protected` body (#53).
- A machine-checked example run of a concrete program (#89).
- The translation to UPPAAL's timed automata and its validity (#76).

An earlier line, with an abstracted local LTS and a global LTS composed from
it, is archived on branch `alts-glts` (tag `alts-glts-2026-09-23`).

## Building

The toolchain is pinned in `lean-toolchain` (Lean `v4.36.0-rc2`, with
mathlib and cslib at the same tag, the version Aeneas pins; Aeneas is a
dependency too). With [elan](https://github.com/leanprover/elan)
installed:

```bash
lake exe cache get   # mathlib's prebuilt files
lake build CoreFi
```

Every file is a Lean module. `CoreFi.lean` lists the modules with what each
holds, and `CLAUDE.md` has the conventions for new files.
