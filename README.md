# fidus

*Fīdūcia* is Latin for *trust, confidence*, and *fīdus* (pronounced *FEE-dus*)
is Latin for *trustworthy*. Both come from the verb *fīdere*, "to trust".
Fiducia is a language about trust; this repository is where that trust is
earned, by proof.

The fidus project hosts the formalisation of the Fiducia language in Lean 4:
its core calculus CoreFi with its semantics and metatheory, the seL4 MicroKit
platform Fiducia programs run on, the control-flow graphs the compiler
flattens them to, and the ring buffers of its runtime. Fiducia is a
CSP-inspired orchestration language for embedded systems on seL4 MicroKit; it
will be CoreFi with a type system on top. The compiler is
[fiducia-lang/fic](https://github.com/fiducia-lang/fic). This repository
stands alone and is intended for further development beyond the paper.

The development has no `sorry`. The main theorems depend only on Lean's
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## What is mechanised

### The calculus

- **Syntax** (`Syntax`). Memory regions, mappings and the declaration rules
  over them are not mechanised: no theorem reads them.
- **The local LTS** (`Llts`), as in the paper: no silent event, guarded
  labels, and Send, Loss and Recv as local rules over the PD's view of the
  buffers.
- **The global LTS** (`Glts`): the local LTSs composed over the shared
  channel store, on a platform. What it needs of the platform it takes as
  interfaces (`Platform`): what a PD runs and how its runs end
  (`HandlerLoop`), and how a sync channel's receiver answers (`Rendezvous`).
  *Ileave* lifts a step of what a PD runs; computation events are labels,
  qualified by their PD, and there is no τ. *G-Sync* is a rendezvous: the
  sender's offer meets the body the receiver answers with, and both go on.
- **Well-formedness** (`WellFormed`): Wf1–Wf3, the grammar, and the shapes
  MicroKit's entry points must have. Wf3 is fic's guard rule: at every
  choice some branch is enabled, and two branches are never enabled together
  unless both receive, on different channels.
  Wf2, the acyclic wait relation, has the receiver of an async channel wait
  on its sender and the sender of a sync channel on its receiver.
  `Examples/Call` is a well-formed program with a sync channel.
- **Theorems over the global LTS on MicroKit**, from well-formedness and
  reachability: preservation, deadlock freedom (every reachable
  configuration has a step, or a PD waits on the environment) and
  determinism per label; subject reduction for the local LTS
  (`Metatheory/`).

### MicroKit (`CoreFi/Microkit/`)

MicroKit implements the global LTS's interfaces, in modules named after its
own notions; `GlobalTr MicroKit` is the global LTS on MicroKit.

- **Entry points** (`Entry`): `init`, `notified` and `protected`. A
  `notified` or `protected` body receives at its head only, and runs to
  completion.
- **The scheduler** (`Scheduler`): HandlerLoop (after libmicrokit's
  `handler_loop`, MicroKit's `HandlerLoop`) invokes `notified` once per
  message, and a run that is over stays over; Init, the boot, runs the
  constructors in priority order from empty buffers; Park and Wake
  park and wake PDs on notifications; Reply releases a caller when its
  callee's `protected` has returned. What is proved of the boot is in
  `BootSound`.
- **The protected procedure call** (`PPCall`, MicroKit's `Rendezvous`): the
  receiver's `protected` answers a sync channel, when the receiver is in its
  event loop with no `notified` step enabled.
- **Notifications** (`Notify`), and the machine that parks and wakes PDs on
  them, in which a caller waits for its callee's reply: no wake-up is lost
  (`ParkSound`); the machine refines the global LTS, so MicroKit's
  protected procedure call refines G-Sync, and it is deadlock-free
  (`ParkRefines`); without sync channels it is weakly bisimilar to the
  global LTS (`ParkBisim`).

### The control-flow graph (`CoreFi/Ccfg/`)

Each entry point's body, `notified` and `protected`, is flattened to a
control-flow graph. The body's local LTS and the graph's interpretation are
bisimilar, per invocation and across the offers of a rendezvous (`Correct`,
`Offers`), and the graph of a body that meets Wf3 is deterministic per event
(`Det`). Composed as MicroKit runs them (`Microkit/Graphs`), the graphs are
bisimilar to the glts on MicroKit from the boot (`Microkit/GraphsSound`),
asynchronous and synchronous channels alike.

### The runtime ring (`CoreFi/Ring/`)

The ring buffer fic's runtime uses for an async channel: its specification
as a bounded FIFO queue (`Queue`), the two ends interleaved one access to
shared memory at a time (`Ends`), linearizability and FIFO order
(`Linearizable`), the queue as the local LTS's buffer (`Refines`), and why
the receiver's re-check is needed: without it, a wake-up is lost
(`Recheck`). fic's index arithmetic, translated from its Rust source by
Aeneas (`Filib`), computes what the model's does (`FilibArithmetic`).

Put under the glts, a ring for each async channel and one access to shared
memory per step, the rings make a machine (`Machine`) that refines the glts
on MicroKit (`MachineRefines`): every run of it is a run of the glts,
internal steps apart, each buffer being its ring's queue. From the boot
(`MachineBoot`), no wake-up is lost (`MachineWake`): a parked PD that the
glts lets step has a notification pending, or a sender on its way to raise
it; and the sender gets there, so the PD is run again (`MachineProgress`).
The machine stops only where the glts does, so it is deadlock-free from the
boot as the glts is (`MachineEnabled`, `MachineDeadlock`).

### Not yet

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

## Contributing and licence

See [`CONTRIBUTING.md`](CONTRIBUTING.md) and the
[Code of Conduct](CODE_OF_CONDUCT.md). The code is licensed under the
[Apache License 2.0](LICENSE).
