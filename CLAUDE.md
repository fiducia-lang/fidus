# CLAUDE.md — Lean4Corefi

Repo-specific guidance. Read alongside the global `~/.claude/` instructions.

## Mission

Lean 4 mechanisation of [CoreFi](corefi.pdf), the formal kernel of the Fiducia language. The repo proves:

- **CoreFi metatheory**: subject reduction, preservation, deadlock freedom, refinement, determinism (under appropriate well-typedness conditions Wf1–Wf3).
- **Translation validity**: CoreFi → UPPAAL XTA is a *timed weak bisimulation*, modulo a value abstraction `α` and an observability projection `obs` (issue #4).

The XTA system produced by the translation is then handed to `verifyta` (out of repo) for actual model checking. **Our trust boundary ends at XTA** — `verifyta` and the execution-side toolchain are not in scope.

## Companion repositories

This repo is one of three working in lockstep:

| Repo | Role | Notes |
|------|------|-------|
| `fiducia-lang/Lean4Corefi` (this) | Verification side: CoreFi semantics, metatheory, translation validity. | Pure Lean 4. |
| `fiducia-lang/fic` | Engineering side: Fiducia compiler (Rust). | Owns `vir/llts.rs` — the **same** LLTS, in code. See fic#147. |
| `fiducia-lang/cslib` (fork of `leanprover/cslib`) | Shared Lean infrastructure: LTS, bisimulation, **and** the upcoming classic TA module (`feat/timed-automata` branch). | Upstreamed when stable; coordinate on Lean Zulip per cslib's CONTRIBUTING.md. |

Cross-repo file-name parity is load-bearing: `CoreFi/Llts.lean` ↔ `fic/src/vir/llts.rs`. Don't rename without coordinating both.

## Architecture: three LTS layers

CoreFi's operational semantics is stratified (paper §5.3, mirrored in code):

- **`localLTS`** (`CoreFi/Llts.lean`) — per-PD local LTS, paper-faithful (reconstructed 2026-06, PR #8). State = `⟨Proc, LocalStore, ChanView⟩` (the paper's `⟨ρ, σ, γ⟩` — γ is part of the *local* state; Send/Loss/Recv are local rules over γ, lifted globally by Ileave). Labels = `Λ^p`: `PrimEvent` (`comp | send | recv | tick`) plus guarded labels `[b]ℓ` (`LocalLabel.gev`; `gmerge` flattens nesting). **There is no τ constructor at all** — τ ∉ Λ^p by definition; structural reductions (`Seq-Skip`, `Rec`, `Guard-T`, `Ext-Default`) fold into the next observable event. Ext-Default's negative premises use the stratified `canStep` (agreement lemma = metatheory-PR obligation). Parameterised by `FnEnv` (opaque `⟦g⟧`) and capacities `N : ChanId → ℕ` (source of truth `Program.capacity`). Expressions/guards are deep-embedded and evaluate over `(σ, γ)`. This design is load-bearing for #4's bisim being one-sided in τs.
- **`altsLTS`** (`CoreFi/Alts.lean`) — abstracted local LTS. Computation events `comp α` re-labelled as τ (Hide rule), then τ-saturated.
- **`globalLTS`** (`CoreFi/Glts.lean`) — network of PDs + channel buffers. State = `GlobalState = (LocalStates, ChanState)`. This is the **source LTS for translation validity** (#4); it is already a `Cslib.LTS` instance, no lifting needed.

✅ **Re-alignment complete (PRs #8–#11):** every module — `Alts`, `Glts` (async fragment; `G-Sync` deferred to its own PR), and the four §6 metatheory theorems (Preservation, Determinism, SubjectReduction, DeadlockFree) — builds on the reconstructed local layer with no sorries. DeadlockFree follows the issue #23 decision: `recvHeaded` platform structure closes the quiescent-PD hole, and the conclusion is "enabled transition ∨ some PD waits on an environment channel" (no environment transition rule).

## Verification stack

```
Lean4Corefi (this repo)
  ├── CoreFi syntax, semantics, metatheory
  ├── XTA syntax and semantics (#2)            — UPPAAL fragment, lives here (not upstream)
  ├── CoreFi → XTA translation function (#3)   — anchored on llts labels
  └── Translation validity theorem (#4)        — timed weak bisim, quoted against cslib's IsWeakBisimulation

fiducia-lang/cslib (fork, branch feat/timed-automata)
  └── Classic Alur–Dill TA module (#1)         — flattens to cslib's existing LTS; no extension to LTS itself

leanprover/cslib (upstream)
  └── LTS, Bisimulation, HasTau, Simulation, TraceEq    — consumed as-is
```

## Settled design decisions (don't relitigate unprompted)

- **TA flattens to cslib's `LTS`, no extension.** State = `(Loc, ClockVal)`, label = `Action ⊕ ℝ≥0`. Region/zone graphs and decidability are *outside our trust boundary* — `verifyta` does that work.
- **Bisim quoted against cslib's `IsWeakBisimulation`**, not redefined. `HasTau` carries τ.
- **τs on XTA side only.** CoreFi's `localLTS` emits no τ by design; XTA's time-elapse and intermediate chained-edge locations are absorbed by weak bisim. Do **not** lift CoreFi with idle time-elapse transitions.
- **Translation cases per llts label, not per syntactic construct.** `comp α` / `send c v` / `recv c v` are the three cases (with sync vs async sub-cases on channels). Structural constructs (`seq`, `μX`, `guard`, choice) emit no label of their own — they shape the template's location graph, not its τ-edges.
- **No CLAUDE.md-driven feature flags.** Use the issues (#1–#4) as the roadmap; the repo's `Refinement.lean`, `Preservation.lean`, etc. are existing metatheory, not in-flight scope.

## Issue roadmap

- **#1** Classic TA module — lives in the cslib fork, *not* in this repo.
- **#2** XTA syntax + semantics — lives here (`CoreFi/Xta/`).
- **#3** Translation function — lives here.
- **#4** Translation validity — lives here.

`#1` is a blocker for `#2`/`#4`. `#3` and `#4` cross-cite via the llts-label framing.

## Conventions

- **Lean toolchain**: pinned in `lean-toolchain` (currently `v4.29.0-rc6`). When bumping, align with the cslib fork's toolchain.
- **Style**: follow cslib's existing patterns; cslib follows mathlib style. New `LTS` instances annotated `@[lts ...]` mirroring `Cslib.Languages.CCS`.
- **Naming**: bisimulation, simulation, LTS terminology comes from cslib — do not invent parallel vocabulary.
- **References**: BibTeX-style; paper PDF in `corefi.pdf`.

## Where to look first

| Question | File |
|----------|------|
| What is CoreFi's syntax? | `CoreFi/Syntax.lean` |
| What does a local PD step look like? | `CoreFi/Llts.lean` |
| How are channels and PDs composed? | `CoreFi/Glts.lean` |
| What does "well-typed" mean? | `CoreFi/WellTyped.lean`, `CoreFi/Declaration.lean` |
| Existing metatheory | `CoreFi/Preservation.lean`, `CoreFi/Refinement.lean`, `CoreFi/Determinism.lean`, `CoreFi/DeadlockFree.lean` |
| Paper | `corefi.pdf` |
