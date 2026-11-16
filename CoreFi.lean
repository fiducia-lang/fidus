module

public import CoreFi.Util
public import CoreFi.Syntax
public import CoreFi.Llts
public import CoreFi.SyncOffers
public import CoreFi.WaitsOn
public import CoreFi.GlobalState
public import CoreFi.Platform
public import CoreFi.Glts
public import CoreFi.Invariants
public import CoreFi.Microkit.Entry
public import CoreFi.Microkit.PPCall
public import CoreFi.Microkit.Notify
public import CoreFi.Microkit.Scheduler
public import CoreFi.WellFormed
public import CoreFi.Examples.Call
public import CoreFi.Metatheory.SubjectReduction
public import CoreFi.Metatheory.Offers
public import CoreFi.Metatheory.Preservation
public import CoreFi.Metatheory.DeadlockFree
public import CoreFi.Metatheory.DeterminismWf
public import CoreFi.Metatheory.SyncDeterminismWf
public import CoreFi.Metatheory.DeterminismGlobal
public import CoreFi.Ccfg
public import CoreFi.Ccfg.Flatten
public import CoreFi.Ccfg.Located
public import CoreFi.Ccfg.Offers
public import CoreFi.Ccfg.FlattenFwd
public import CoreFi.Ccfg.FlattenBwd
public import CoreFi.Ccfg.Det
public import CoreFi.Ccfg.Correct
public import CoreFi.Microkit.BootSound
public import CoreFi.Microkit.ParkSound
public import CoreFi.Microkit.ParkInv
public import CoreFi.Microkit.ParkRefines
public import CoreFi.Microkit.ParkBisim
public import CoreFi.Microkit.Graphs
public import CoreFi.Microkit.GraphsSound
public import CoreFi.Ring.Arithmetic
public import CoreFi.Ring.Filib
public import CoreFi.Ring.FilibArithmetic
public import CoreFi.Ring.Queue
public import CoreFi.Ring.Ends
public import CoreFi.Ring.Linearizable
public import CoreFi.Ring.Refines
public import CoreFi.Ring.Recheck
public import CoreFi.Ring.Machine
public import CoreFi.Ring.MachineRefines
public import CoreFi.Ring.MachineBoot
public import CoreFi.Ring.MachineWake
public import CoreFi.Ring.MachineProgress
public import CoreFi.Ring.MachineEnabled
public import CoreFi.Ring.MachineDeadlock

/-!
# CoreFi — Lean 4 mechanisation

Mechanisation of the CoreFi orchestration language for seL4 MicroKit embedded
systems, faithful to the paper's semantics: the local LTS of each protection
domain (`Llts`), the glts composed directly from them (`Glts`: `Ileave` +
`G-Sync`, a rendezvous; computation events as labels of Σ_g, no τ), on a
platform given by interfaces (`Platform`) that MicroKit implements
(`Microkit/`), well-formedness
(`WellFormed`), and the theorems over the glts — preservation, deadlock
freedom and per-label determinism — for well-formed programs, from the
boot. No sorries; every theorem depends only on Lean's three standard
axioms. What the theorems assume is listed in issue #122.

## Simplified memory model

The paper writes `σ_p : ℕ ⇀ Val` (partial function) to emphasise that only
allocated slots belong to the domain. In this mechanisation we use the total
function `ℕ → Val` — justified because the number of slots is fixed at
initialisation time, so every index is always in-domain; unwritten slots hold
the default `""`. Physical-address arithmetic (regions, mappings, paddr) is
not mechanised: regions, mappings and the declaration rules over them (paper
§5.1–5.2) are read by no theorem, and seL4 enforces them.

## Built modules

| File            | Paper section | Contents                                        |
|-----------------|---------------|-------------------------------------------------|
| `CoreFi/Util`   | —             | Type aliases: Val = String, Var                 |
| `CoreFi/Syntax` | §4            | Deep Expr/BExpr, Evt, Proc, Chan (capacity), Program; guardedness |
| `CoreFi/Llts`   | §5.3          | Local state ⟨ρ, σ, γ⟩; Λ^p with guarded labels; Table 1 effect; Table 2 rules |
| `CoreFi/SyncOffers` | §Global Composition (G-Sync) | The offers of a rendezvous, which the llts does not take: `SendOffer`, `RecvOffer`, both instances of `EvtOffer` (`sendFire`, `recvFire`), by the llts's structural descent without the buffer premises (Ω offers its `hang` event, which neither a send nor a receive is); an offer leaves the view (`view_eq`); a step is an offer of its event, plus the event's effect (`Evt.Fires`, `pinFire`, `LocalTr.toOffer`, `EvtOffer.toLocalTr`) |
| `CoreFi/WaitsOn` | §5.3 | The offers at a term's enabled frontier, by `canStep`'s descent: receive-offers (`waitsOn`) and send-offers (`waitsOnSend`); an offer with its buffer premise met is a step (`canStep_of_waitsOn`, `localTr_recv_of_waitsOn`), and an offer is a mention; waiting reads the guards alone (`waitsOn_view`) and the shallow structure (`waitsOn_subst`) |
| `CoreFi/GlobalState` | §Global Composition (def:global-store) | The global configuration ⟨(ρ_p,σ_p)_p, Γ⟩ (Γ-as-view, G-Coh by construction); `setLocalFrom`; `initGlobalState` |
| `CoreFi/Platform` | — | What the glts needs of a platform, as interfaces (classes over a platform type `π`): `HandlerLoop` (what a PD runs, `invocation`; the runs that are over recorded, `settle`) and `Rendezvous` (which body of a sync channel's receiver answers, `body`, and when it can, `ready`); `GlobalState.runState` |
| `CoreFi/Microkit/Scheduler` | §Global Composition (HandlerLoop, G₀) | MicroKit's scheduler, as definitions. HandlerLoop (MicroKit's `HandlerLoop` instance): a run is over when terminated or back at a receive (`returned`); `GlobalState.invocation` (a PD in its event loop, at `Skip`, is in a fresh run of its body, folded into the next step; the residual alone is read, so a finished run is not tested again), `invocationState`; `GlobalState.settle` (a residual whose run is over is reset to `Skip`). Init: `emptyBuffers`, `InitRun` (a constructor's llts run to a terminated residual), `BootFrom`/`Boot` in `bootOrder` (by priority). The machine: the glts with `awake`, `signalled`, `pend` and `waiting` (`ParkState`, `ParkTr`, `parkLTS`): Ileave and G-Sync for a free PD (`free`, `owes`), the call waking the receiver and the caller waiting on it; **Park** in the event loop, **Wake**, **Reply** (a callee back in its event loop returns); `ParkTr.forget` (a visible step is the glts's, a `τ` step changes nothing); the state after the boot (`ParkState.boot`) |
| `CoreFi/Microkit/PPCall` | — (MicroKit's protected procedure call) | MicroKit's `Rendezvous` instance: the receiver's `protected` body answers a sync channel (`protectedOf`), when the receiver is `ready` (in its event loop, its `notified` with no step enabled). The caller's wait is in the machine (`Scheduler`), which refines the glts (`ParkRefines`) |
| `CoreFi/Glts`   | §Global Composition | The glts ζ = \|\|\|ₚ llts_p over `GlobalState`, on a platform `π` (`GlobalTr π`, `globalLTS π`, `Reachable π`): `GlobalLabel` with `comp p a`; `Ileave` (`liftLabel`) lifts a step of what a PD runs, and `G-Sync` is a rendezvous between the sender's offer and the body the receiver answers with; every step settles (`HandlerLoop.settle`) |
| `CoreFi/Ccfg`   | §Unification (Ccfg table) | Ccfg `(ℓ₀, X, E)`: head, exits, edges `(ℓ, g, e, ℓ')`; interpretation `Ccfg.Step` over ⟨ℓ, σ, γ⟩ (one invocation), `AtExit` |
| `CoreFi/Ccfg/Flatten` | §Unification (Ccfg table) | `Proc.flatten` per the table (guards pend onto the next edge, tail `X` as a back-edge, a prefix or `;` joins a skip-like continuation or operand and a tail variable); `Proc.flatten_silent_guarded` (every silent edge carries a guard); `Proc.toCcfg`, the graph of one invocation |
| `CoreFi/Ccfg/Located` | §Unification (flattening correctness) | `Located G env ρ ℓᵢ ℓₒ g E` (term at a location, owning edges `E`), `Owns`, `Silent`; `flatten_located`/`toCcfg_located` (the flattening is located, exactly); `Located.env_congr`, `Located.subst` (μ-unfolding keeps the location) |
| `CoreFi/Ccfg/Offers` | — (G-Sync on the graph) | a graph's offer by its first edge (`Ccfg.EvtOfferVia`); a step of the graph is an offer of its event, plus the event's effect (`Ccfg.Step.toOffer`, `Ccfg.EvtOffer.toStep`); `Ccfg.WaitsOn` |
| `CoreFi/Ccfg/FlattenFwd` | §Unification (flattening correctness) | `FlattenWf` bundle (the grammar fact and Wf3's syntactic half), kept by what a step or an offer leaves (`Proc.Residual.tailRec`, `FlattenWf.residual`); `Located.terminated_silent` (a choice through its terminated branch); `Located.fwd_offer` — a located term's offer is the graph's, the one induction; `Located.fwd` — forward simulation llts → Ccfg, labels through `base`, from it |
| `CoreFi/Ccfg/FlattenBwd` | §Unification (flattening correctness) | `StepVia`; open-term bundle `OpenWf`, `FlattenWf.step`; `Located.silent_terminated`; `Located.bwd_offer` — the graph's offer by its first edge is a located term's, the one induction; `Located.bwd` — backward simulation Ccfg → llts by first edge, from it |
| `CoreFi/Ccfg/Correct` | §Unification (thm:flattening), per invocation | `IRel` (residual located at the graph's location, exactly); `IRel.fwd`/`IRel.bwd`; `localEventLTS`, `Ccfg.eventLTS` (the llts and a graph's interpretation, labelled by event); `invocation_isBisimulation` (`IRel` is a `Cslib.LTS.IsBisimulation` between them, for any body); offers carried (`IRel.fwd_offer`, `IRel.bwd_offer`); a run's end on both sides (`IRel.terminated_iff`, `IRel.waitsOn_iff`, `IRel.canStep_iff`) |
| `CoreFi/Ccfg/Det` | §Unification (Wf3 on the Ccfg) | `Ccfg.Det` (pairwise-exclusive edges per location); `Ccfg.det` — the interpretation is deterministic per event (`Det.via_eq`: same event, same first edge); `flatten_start_branch` (a start edge stands for a branch), `TreeApart`, `Proc.flatten_excl`, `Proc.toCcfg_det` |
| `CoreFi/Microkit/Entry` | §4 Entry Points | MicroKit's entry points: the platform type `MicroKit`; the bodies (`initOf`, `bodyOf`, `protectedOf`); a `notified` and a `protected` body receive at the head only and run to completion (`recvAtHead`, which gives `recvHeaded`); `Proc.straight`; environment-sourced channels (`Program.envChan`, `ChanEndpointsWf`); the body of a declared and of an undeclared PD (`bodyOf_eq`, `protectedOf_eq`, `bodyOf_undeclared`) |
| `CoreFi/Microkit/BootSound` | §Global Composition (G₀), §4 Entry Points | The boot is sound, what is proved of Init (`Microkit/Scheduler`): `InitWf` (receive-free, sync-free, straight-line `init`); distinct priorities fix the boot order (`InitWf.bootOrder_unique`); `Boot.invariants`; `deadlock_freedom_boot`, `determinism_boot`; `straight_mtr_length` (a constructor's runs are bounded by its size) |
| `CoreFi/Microkit/Notify` | — (MicroKit's notifications) | Per channel, the receiver's request (`signalled`, sDDF's signal word) and MicroKit's pending notification (`pend`): a send that goes in (`sendsIn`) sets the signal word and notifies if a signal was requested (`signalledAfter`, `pendAfter`); a buffer holds a value (`hasValue`, `chanReady`); what a local step does to the buffers (`localTr_sendsIn_cases`, `localTr_sendsIn_hasValue`, `localTr_fills`) |
| `CoreFi/Microkit/ParkSound` | — | The park is sound: `NoLostWakeup` holds after the boot (`NoLostWakeup.boot`), and a parked PD that can step can be woken (`NoLostWakeup.wake`). A PD in its event loop: it is enabled only by a value on a channel it waits on (`value_of_skip`), what it waits on is fixed (`waits_skip_iff`), and it is those channels' receiver (`waits_receiver`) |
| `CoreFi/Microkit/ParkInv` | — | The park's invariant `ParkInv` (buffer invariant, `DFInv`, no run that is over left, undeclared PDs at `Skip`, a parked PD in its event loop, a caller waits on the receiver of a sync channel it sends on), for a well-formed program: in a state that has it no step loses a wake-up (`ParkTr.noLostWakeup`); the invariant holds after the boot (`Boot.parkInv`), every step of the machine keeps it (`ParkTr.parkInv`); `Boot.noLostWakeup`; `park_run` (the invariant and no lost wake-up along a run) |
| `CoreFi/Microkit/ParkRefines` | — | For every well-formed program: the machine refines the glts (`park_refines`, a `Cslib.LTS.IsSimulation` of the machine by the glts with its labels read as the machine's visible ones, `globalVisLTS`; so MicroKit's protected procedure call, where the caller waits, refines G-Sync), and the machine is deadlock-free (`park_deadlock_freedom`: a step, or a PD waiting on the environment) |
| `CoreFi/Microkit/ParkBisim` | — | In the async fragment, where no call is made: a step of the glts is a step of the machine after at most one wake (`ParkTr.of_globalTr`); the machine and the glts are weakly bisimilar (`park_isWeakBisimulation`, `boot_weakBisimilar` from the boot) |
| `CoreFi/Microkit/Graphs` | — (the graphs fic prints) | the entry points' graphs (`notifiedCcfg`, `protectedCcfg`); `EntryPoint` (`notified`, `ppcall`); the system of graphs (`GraphState`, `GraphTr`: Ileave, G-Sync and HandlerLoop on the graphs; `Ccfg.Returned`), `graphLTS` |
| `CoreFi/Microkit/GraphsSound` | §Unification (thm:flattening), from the program; the system of graphs is the glts | Each entry point's graph, one invocation: `notifiedCcfg_correct`, `protectedCcfg_correct` (bisimilar to the body's llts), `notifiedCcfg_det`; from the program: `flattenWf_of_wellFormed`, `parked_invocation_correct` (any configuration, a parked PD), `boot_invocation_correct`. The system: `SysRel`; `graphs_isBisimulation` (a `Cslib.LTS.IsBisimulation` between the glts on MicroKit and the system of graphs), `boot_graphs_correct` (from the boot); every run of `notified` and `protected`, async and sync channels alike |
| `CoreFi/WellFormed` | def:well-formed | Wf1–Wf3 (on notifiedBody, guards over (σ,γ); Wf3 is fic's guard rule: at every choice the branches are apart, `branchesApart`, and exhaustive, and every side begins with an event or a guard, `Proc.choicesLead`); grammar (`Proc.grammatical`: closed, guarded, tail-recursive); the protected side (`ProtectedWf`: the same for a protected body, received sync channels only, at its head only); `WellFormed` bundle |
| `CoreFi/Examples/Call` | def:well-formed | A well-formed program with a sync channel (`Examples.Call.wellFormed`, `call_sync`, `not_asyncOnly`): a client that calls a server. Well-formedness does not confine a program to async channels |
| `CoreFi/Invariants` | §5/§6      | ΓBufWf (domain = async ∧ capacity bound); send/loss/recv buffer-update preservation lemmas |
| `CoreFi/Metatheory/Preservation` | thm:preservation | `localTr_view_cases`; ΓBufWf preserved by every step of `GlobalTr MicroKit` (`preservation`, `invariants_reachable`) |
| `CoreFi/Metatheory/DeterminismWf` | thm:determinism (local) | `localTr_branch` (a step of a choice is a step of an enabled branch); `ApartAt`; `terminated_not_canStep` (never both, for a well-formed term); `localTr_det_apart` (two steps whose labels have one head are one step); `local_det_wf` from `LocalWf` |
| `CoreFi/Metatheory/SyncDeterminismWf` | thm:determinism (offers) | an offer is the step the term takes over buffers where the channel is ready (`SendOffer.localTr`, the Loss step on a full buffer; `RecvOffer.localTr`); so `sendOffer_det_wf`/`recvOffer_det_wf` from local determinism; the bundle of a `protected` body (`WellFormed.protected_det`) |
| `CoreFi/Metatheory/DeterminismGlobal` | thm:determinism | routing (`RunFacts`: what a declared PD runs uses its channels only), `UndeclaredSkip`; `global_det_ileave`, `global_det_sync`, `global_det`, `determinism` (the invariants carried along a run), `determinism_init` (from `WellFormed` alone), for `GlobalTr MicroKit` |
| `CoreFi/Metatheory/SubjectReduction` | — | `LocalWf` bundle (closed ∧ allMuGuarded ∧ musClosed ∧ choicesWf) preserved by every local step (`localWf_preserved`); `Proc.Residual` (what a step or an offer leaves of a term, `LocalTr.residual`), for which each fact is proved once: `Proc.Residual.structure` (the first three, whatever the choices), `Proc.Residual.localWf`, `Proc.Residual.choicesLead` (Wf3's syntactic half, with `choicesLead_subst`) |
| `CoreFi/Metatheory/Offers` | — | An offer leaves a residual (`EvtOffer.residual`), so subject reduction holds across an offer; mentions only shrink along a step or an offer (`Proc.Residual.mentions_back`); a step that sends or receives on a channel mentions it (`localTr_send_mentions`, `localTr_recv_mentions`); an offer of any event (`EvtOffer`): substitution (`EvtOffer.subst_exact`), and waiting on a receive is offering one (`EvtOffer.of_waitsOn`, `EvtOffer.waitsOn`) |
| `CoreFi/Metatheory/DeadlockFree` | thm:deadlock-freedom | blocked trichotomy (canStep ∨ terminated ∨ waitsOn ∨ waitsOnSend); what a step of the glts leaves of a PD's residual (`GlobalTr.proc_cases`); bundle + channel invariants of every residual (`DFInv`, `MentionsBounded`: a residual uses its PD's channels only), carried to the invocation (`DFInv.invocation_localWf`, `invocation_waits`); no run that is over is left (`Settled`); `waitsEnv_of_stuck` core (a stuck PD depends on another: by a send on a sync channel not taken, or a receive with no message); `deadlock_freedom`/`progress` over `GlobalTr MicroKit` |
| `CoreFi/Ring/Arithmetic` | — (fic's runtime ring) | The ring's indices mod `2N` against Lamport's unbounded counters: `len` is the count (`len_mod`, with the empty and full tests), `advance` the counter's `+ 1` (`advance_mod`), `slotIdx` the counter mod `N` (`slotIdx_mod`) |
| `CoreFi/Ring/Filib` | — (fic's runtime ring) | fic's `filib/src/arithmetic.rs` as Lean, written by Aeneas, unedited: `filib.arithmetic.len`, `advance`, `slot_idx` over `U32` |
| `CoreFi/Ring/FilibArithmetic` | — (fic's runtime ring) | The code's three functions return what `Ring/Arithmetic`'s do: `arithmetic.len_spec`, `advance_spec`, `slot_idx_spec` (a capacity up to `maxCapacity`; for `len`, a head index below `2N`); how to regenerate `Filib` |
| `CoreFi/Ring/Queue` | rules Send, Loss, Recv, as the ring's specification | `queueLTS`: a FIFO queue of at most `N` values, its steps Send, Loss, Recv and a receive that finds nothing (`Op`, with `τ` for the implementation); `QueueTr.det`, `send_or_loss`, `not_send_and_loss`, `send_iff`, `loss_iff`, `recv_iff`, `empty_iff`; `queue_bounded`; `fifo`, `fifo_empty` (what went in is what came out, in order, then what is held) |
| `CoreFi/Ring/Ends` | — (fic's runtime ring) | `endsLTS`: the ring's sender and receiver, one step per access to shared memory, interleaved under any scheduler (`fi_send`, `fi_recv`, park, wake, run), with the ghost state `Ghost` (Lamport's counters and `requested`, read by no step); `Tracks` (the indices are Lamport's counters mod `2N`, `EndsTr.tracks`); `EndsTr.empty_requested` (a receive that finds nothing leaves the receiver's request standing); `Signalling` (the signalling protocol, `EndsTr.signalling`); `Signalling.owes`, `no_lost_wakeup`, `reachable_no_lost_wakeup` |
| `CoreFi/Ring/Linearizable` | — (fic's runtime ring) | `contents` (Lamport's state function: the slots from the oldest value to the newest); `Linked`; `EndsTr.refines` (one step of the ends is one step of the queue, or none, with each call's linearization point); `run_refines`, `linearizable` (a run of the ends, internal steps dropped, is a run of the queue); `ends_fifo`; `stands_simulation` (the same as a `Cslib.LTS.IsSimulation` of the saturated ends by the saturated queue) |
| `CoreFi/Ring/Refines` | rules Send, Loss, Recv | The queue is the llts's buffer `γ(c)`: `localTr_send_queue`, `localTr_recv_queue` (any step that sends or receives on `c` acts on the buffer as the queue's Send, Loss or Recv); at a prefix, exactly: `send_step`, `recv_step`, `recv_blocked_iff` (a receive is blocked exactly when the queue's step is `empty`) |
| `CoreFi/Ring/Recheck` | — (fic's runtime ring) | The receiver's re-check is needed, as in the echo server's queues: `blindLTS` (a receiver that may request a signal and return without the re-check), `blind_loses_a_wakeup` (a run of it, on a ring of any size, to the state `no_lost_wakeup` rules out) |
| `CoreFi/Ring/Machine` | rules Ileave, Send, Loss, Recv, with fic's runtime ring | `machineLTS`: the glts on MicroKit with a ring for each async channel, one access to shared memory per step (`Machine`, `MachineTr`): a PD's send and receive run as the ring's `fi_send` and `fi_recv`, the configuration's step at the ring's linearization point; a PD parks once a receive on each channel it waits on has found nothing, and a notification wakes it; `Machine.Coherent` (a ring sleeps exactly when its receiver does); `MachineTr.ring_run` (each ring moves by a run of `endsLTS`) |
| `CoreFi/Ring/MachineRefines` | rules Ileave, Send, Loss, Recv, with fic's runtime ring | `machine_refines`: the glts simulates the machine, internal steps apart; `MInv` (the buffer invariant, each buffer its ring's queue with the ring `Linked`: `Machine.Coupled`, and `Coherent`), kept by every step (`MachineTr.minv`); `MachineTr.forget` (a visible step is a glts step, an internal one leaves the configuration); `machine_run_reachable` (a run of the machine is a run of the glts) |
| `CoreFi/Ring/MachineBoot` | rule Init, with fic's runtime ring | `Machine.boot`: the booted configuration, every PD parked, each async channel's ring holding its buffer (`bootRing`: what `fi_send`, once per value, leaves in a zeroed ring, `ringAfter_reachable`; `contents_bootRing`); `Boot.minv`; `boot_machine_refines` (the booted glts simulates the booted machine, `Cslib.LTS.Similarity`) |
| `CoreFi/Ring/MachineWake` | rules Park, Wake, with fic's runtime ring | `boot_no_lost_wakeup`: from the boot, a parked PD that the glts lets step has a channel it receives on whose notification is pending (a wake runs it, `wake_of_pend`) or whose sender is on its way to raise it (`Owed`); `WInv` (the refinement's invariant, `ParkInv` read of the machine, `Signalling` on every ring, a parked PD's request standing on every channel it waits on), kept by every step (`MachineTr.winv`, `machine_run`) and holding at the boot (`Boot.winv`); `WInv.owes`, `WInv.no_lost_wakeup` |
| `CoreFi/Ring/MachineProgress` | rules Park, Wake, with fic's runtime ring | `boot_wakes`: from the boot, a parked PD that the glts lets step is run again by internal steps (the rest of a sender's `fi_send`, then the wake) that leave the glts's configuration as it was; `SendInv` (a sender in a send runs, free of every other channel operation), kept by every step (`MachineTr.sendInv`) and holding at the boot (`sendInv_boot`); `owed_wakes` (what a ring owes is delivered) |
| `CoreFi/Ring/MachineEnabled` | rules Send, Loss, Recv, with fic's runtime ring | What a channel operation needs at its end holds there: `SendOfferInv` (a send in progress keeps its step, of the same value, whatever the buffers: `localTr_send_view`, `Llts`), kept by every step (`MachineTr.sendOfferInv`); `RecvInv` (a receive in progress is its PD's only one, from its event loop, on a channel it waits on), kept by every step (`MachineTr.recvInv`) |
| `CoreFi/Ring/MachineDeadlock` | deadlock freedom, with fic's runtime ring | `boot_machine_deadlock_free`: from the boot, the machine with rings can step, or some PD waits on a channel of the environment (async channels only); `machine_enabled` (wherever the glts can step, the machine can); `DInv`, `dInv_boot`, `machine_run_dInv` |

## Dependencies
- **Mathlib**: Finmap, List, Finset, arithmetic tactics
- **CSLib**: LTS, simulation, bisimulation and their weak forms. Neither the llts nor the glts has a silent label; MicroKit's machine and the ring have `τ`
-/
