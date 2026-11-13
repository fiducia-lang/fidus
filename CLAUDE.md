# CLAUDE.md — Lean4Corefi

Repo-specific guidance. Read alongside the global `~/.claude/` instructions.

## Mission

Lean 4 mechanisation of [CoreFi](corefi.pdf), the formal kernel of the full language. The repo proves:

- **CoreFi metatheory**: subject reduction, preservation, deadlock freedom, determinism (under appropriate well-formedness conditions Wf1–Wf3).
- **Translation validity**: CoreFi → UPPAAL XTA is a *timed weak bisimulation*, modulo a value abstraction `α` and an observability projection `obs`.

The XTA system produced by the translation is then handed to `verifyta` (out of repo) for actual model checking. **Our trust boundary ends at XTA** — `verifyta` and the execution-side toolchain are not in scope. What else the theorems assume (sequentially consistent memory for the rings, MicroKit as the modules state it, hand-written models of fic's code, fic's laxer checks) is listed in the README's *What is assumed*; keep it current when a result's scope changes.

## Companion repositories

This repo is one of three working in lockstep:

| Repo | Role | Notes |
|------|------|-------|
| this repository | Verification side: CoreFi semantics, metatheory, translation validity. | Pure Lean 4. |
| the compiler repository | Engineering side: the compiler (Rust). | Owns `vir/llts.rs` — the **same** LLTS, in code. |
| the cslib fork (of `leanprover/cslib`) | Shared Lean infrastructure: LTS, bisimulation, **and** the upcoming classic TA module (`feat/timed-automata` branch). | Upstreamed when stable; coordinate on Lean Zulip per cslib's CONTRIBUTING.md. |

Cross-repo file-name parity is load-bearing: `CoreFi/Llts.lean` ↔ `fic/src/vir/llts.rs`. Don't rename without coordinating both.

## Architecture: two LTS layers (plus an archived third)

CoreFi's operational semantics, mirrored in code:

- **`localLTS`** (`CoreFi/Llts.lean`) — per-PD local LTS, paper-faithful (reconstructed 2026-06). State = `⟨Proc, LocalStore, ChanView⟩` (the paper's `⟨ρ, σ, γ⟩` — γ is part of the *local* state; Send/Loss/Recv are local rules over γ, lifted globally by Ileave). Labels = `Λ^p`: `PrimEvent` (`comp | send | recv | tick`) plus guarded labels `[b]ℓ` (`LocalLabel.gevt`; `gmerge` flattens nesting). **There is no τ constructor at all** — τ ∉ Λ^p by definition; structural reductions (`Seq-Skip`, `Rec`, `Guard-T`) fold into the next observable event. There is no `default` choice (fic desugars it into a guard), so no rule has a negative premise; `canStep` agrees with the llts (`localTr_of_canStep`). Parameterised by `FnEnv` (opaque `⟦g⟧`) and capacities `N : ChanId → ℕ` (source of truth `Program.capacity`). Expressions/guards are deep-embedded and read the store only (`eval σ γ` keeps the paper's signature; as in fic, no expression reads a buffer: `BExpr.eval_view`). This design is load-bearing for #4's bisim being one-sided in τs.
- **`globalLTS`** (`CoreFi/Glts.lean`) — the paper's glts: the llts composed **directly** over the shared channel store `Γ` (paper §Global Composition). State = `GlobalState = (proc, store, Γ)`; a PD's view is `Γ` at step time (G-Coh by construction). The glts is **parametric in the platform**: what it reads of the platform it takes as interfaces (`CoreFi/Platform.lean`: `HandlerLoop`, what a PD runs and how its runs end; `Rendezvous`, which body of a sync receiver answers and when), and `GlobalTr π` is the glts on platform `π`; MicroKit implements the interfaces (`CoreFi/Microkit/`), and the theorems are stated for `GlobalTr MicroKit`. Two rules: `ileave` lifts *any* local step of what a PD runs — label `liftLabel p l`: guard erased, computation events qualified by their PD (`GlobalLabel.comp p a`), so **Σ_g has no τ** — and `gSync`, a rendezvous between the sender's offer and the body the receiver answers with (on MicroKit its `protected`, when it is ready). Every step records the runs that are over (`HandlerLoop.settle`; on MicroKit a residual whose run is over is reset to `Skip` and not tested again), so the end of a run has no label. MicroKit's caller waiting for its `protected` to return is not part of `gSync`: it is in MicroKit's machine, which refines the glts (`CoreFi/Microkit/ParkRefines.lean`). This is the **source LTS for translation validity** and the object of `preservation`, `deadlock_freedom`/`progress` and `global_det`; already a `Cslib.LTS` instance.
- *Archived*: an earlier third layer hid computation events to τ and collapsed them (`altsLTS`), then composed those. It lives only on branch `alts-glts` (tag `alts-glts-2026-09-23`), with `alts_*` variants of the theorems and the trace equality between the two compositions. Do not revive it on `main` unprompted — the paper no longer presents it.

Every module builds with no sorries. Preservation, deadlock freedom and determinism are stated over `GlobalTr`; deadlock freedom's conclusion is "enabled transition ∨ some PD waits on an environment channel" (no environment transition rule); determinism (`determinism`, `determinism_init`) needs only `WellFormed` and reachability.

## Verification stack

```
Lean4Corefi (this repo)
  ├── CoreFi syntax, semantics, metatheory
  ├── XTA syntax and semantics                 — UPPAAL fragment, lives here (not upstream)
  ├── CoreFi → XTA translation function        — anchored on llts labels
  └── Translation validity theorem             — timed weak bisim, quoted against cslib's IsWeakBisimulation

the cslib fork (branch feat/timed-automata)
  └── Classic Alur–Dill TA module              — flattens to cslib's existing LTS; no extension to LTS itself

leanprover/cslib (upstream)
  └── LTS, Bisimulation, HasTau, Simulation, TraceEq    — consumed as-is
```

## Settled design decisions (don't relitigate unprompted)

- **TA flattens to cslib's `LTS`, no extension.** State = `(Loc, ClockVal)`, label = `Action ⊕ ℝ≥0`. Region/zone graphs and decidability are *outside our trust boundary* — `verifyta` does that work.
- **Bisim quoted against cslib's `IsWeakBisimulation`**, not redefined. `HasTau` carries τ.
- **τs on XTA side only.** CoreFi's `localLTS` emits no τ by design; XTA's time-elapse and intermediate chained-edge locations are absorbed by weak bisim. Do **not** lift CoreFi with idle time-elapse transitions.
- **Translation cases per llts label, not per syntactic construct.** `comp α` / `send c v` / `recv c v` are the three cases (with sync vs async sub-cases on channels). Structural constructs (`seq`, `μX`, `guard`, choice) emit no label of their own — they shape the template's location graph, not its τ-edges.
- **No CLAUDE.md-driven feature flags.** Use the roadmap below; the repo's `Metatheory/Preservation.lean`, `Metatheory/DeadlockFree.lean`, etc. are existing metatheory, not in-flight scope.

## Roadmap (XTA track)

1. Classic TA module — lives in the cslib fork, *not* in this repo.
2. XTA syntax + semantics — lives here (`CoreFi/Xta/`).
3. Translation function — lives here.
4. Translation validity — lives here.

Item 1 is a blocker for 2 and 4. Items 3 and 4 cross-cite via the llts-label framing.

## Conventions

- **Lean toolchain**: pinned in `lean-toolchain` (currently `v4.36.0-rc2`, the version Aeneas pins, for fic#636). When bumping, align with the cslib fork's toolchain and with Aeneas.
- **Generated Lean**: `CoreFi/Ring/Filib.lean` is written by Aeneas from fic's `filib/src/arithmetic.rs` and is not edited by hand; `CoreFi/Ring/FilibArithmetic.lean` says how to regenerate it. `lakefile.lean` requires Aeneas at the commit of the Aeneas that wrote it, and mathlib last.
- **Modules**: every file is a Lean module, as mathlib's and cslib's are: `module` first, `public import`s, the `/-! -/` header, then `@[expose] public section`. A new file follows the same shape.
- **Style**: follow cslib's existing patterns; cslib follows mathlib style. New `LTS` instances annotated `@[lts ...]` mirroring `Cslib.Languages.CCS`.
- **Naming**: bisimulation, simulation, LTS terminology comes from cslib — do not invent parallel vocabulary.
- **References**: BibTeX-style; paper PDF in `corefi.pdf`.

## Where to look first

| Question | File |
|----------|------|
| What is CoreFi's syntax? | `CoreFi/Syntax.lean` |
| What does a local PD step look like? | `CoreFi/Llts.lean` |
| How are channels and PDs composed? | `CoreFi/Glts.lean` (the rules), over the configuration in `CoreFi/GlobalState.lean` |
| What is MicroKit's, and not the calculus's? | `CoreFi/Platform.lean` (the interfaces the glts takes: `HandlerLoop`, `Rendezvous`), implemented in `CoreFi/Microkit/`: `Entry.lean` (the entry points' facts and bodies, the platform type `MicroKit`), `Scheduler.lean` (MicroKit's scheduler: HandlerLoop, MicroKit's `HandlerLoop`, when a run is over and the invocation a PD is in; Init, the boot; Park, Wake and Reply, the glts with notification state and the caller's wait), `BootSound.lean` (the boot is sound: what is proved of it), `PPCall.lean` (MicroKit's `Rendezvous`: the receiver's `protected` answers, when it is ready), `Notify.lean` (MicroKit's notifications: the signal word and the pending notification, and what a send does to them), `ParkWf.lean` (what the park asks of a configuration: a parked PD is in its event loop), `ParkSound.lean` (no wake-up is lost), `ParkInv.lean` (the invariant the machine keeps from the boot), `ParkRefines.lean` (the machine refines the glts, and is deadlock-free), `ParkBisim.lean` (weakly bisimilar to the glts, async fragment) |
| What is the Ccfg and how is it interpreted? | `CoreFi/Ccfg.lean` |
| How is a term flattened to a Ccfg, and why is that correct? | `CoreFi/Ccfg/Flatten.lean`; `Located.lean`, `FlattenFwd.lean`, `FlattenBwd.lean`, `Offers.lean` (a rendezvous's offers), `Correct.lean` (the bisimulation, per invocation), `Det.lean` in the same folder; the entry points' graphs and the system they make in `CoreFi/Microkit/Graphs.lean`, proved bisimilar to the glts in `GraphsSound.lean` |
| How does the system boot, and where does G₀ come from? | `CoreFi/Microkit/Scheduler.lean` (Init: the constructors run in priority order from empty buffers); its properties in `CoreFi/Microkit/BootSound.lean` |
| What does "well-formed" mean? | `CoreFi/WellFormed.lean`, `CoreFi/Declaration.lean`; MicroKit platform facts in `CoreFi/Microkit/Entry.lean` |
| Existing metatheory | `CoreFi/Metatheory/Preservation.lean`, `CoreFi/Metatheory/DeadlockFree.lean`, `CoreFi/Metatheory/DeterminismWf.lean` + `Metatheory/SyncDeterminismWf.lean` + `Metatheory/DeterminismGlobal.lean` (`determinism`), `CoreFi/Metatheory/SubjectReduction.lean`; all for `GlobalTr MicroKit` |
| Paper | `corefi.pdf` |
