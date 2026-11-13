module

public import CoreFi.Util
public import CoreFi.Syntax
public import CoreFi.Declaration
public import CoreFi.Context
public import CoreFi.Llts
public import CoreFi.SyncOffers
public import CoreFi.WaitsOn
public import CoreFi.GlobalState
public import CoreFi.Microkit.Scheduler
public import CoreFi.Microkit.PPCall
public import CoreFi.Glts
public import CoreFi.Ccfg
public import CoreFi.Ccfg.Flatten
public import CoreFi.Microkit.Entry
public import CoreFi.Ccfg.Located
public import CoreFi.Ccfg.FlattenFwd
public import CoreFi.Ccfg.FlattenBwd
public import CoreFi.Ccfg.Det
public import CoreFi.Ccfg.Correct
public import CoreFi.WellFormed
public import CoreFi.Invariants
public import CoreFi.Metatheory.Preservation
public import CoreFi.Metatheory.DeterminismGlobal
public import CoreFi.Metatheory.DeterminismWf
public import CoreFi.Metatheory.SyncDeterminismWf
public import CoreFi.Metatheory.SubjectReduction
public import CoreFi.Metatheory.Offers
public import CoreFi.Metatheory.CallInv
public import CoreFi.Metatheory.DeadlockFree
public import CoreFi.Microkit.BootSound
public import CoreFi.Microkit.Notify
public import CoreFi.Microkit.Park
public import CoreFi.Microkit.ParkWf
public import CoreFi.Microkit.ParkSound
public import CoreFi.Microkit.ParkInv
public import CoreFi.Microkit.ParkBisim
public import CoreFi.Ring.Arithmetic
public import CoreFi.Ring.Filib
public import CoreFi.Ring.FilibArithmetic
public import CoreFi.Ring.Queue
public import CoreFi.Ring.Ends
public import CoreFi.Ring.Linearizable
public import CoreFi.Ring.Refines
public import CoreFi.Ring.Recheck
public import CoreFi.Ring.C11
public import CoreFi.Ring.C11Sc
public import CoreFi.Ring.C11Stale
public import CoreFi.Ring.C11Queue
public import CoreFi.Ring.C11Signal

/-!
# CoreFi — Lean 4 mechanisation

Mechanisation of the CoreFi orchestration language for seL4 MicroKit embedded
systems, faithful to the paper's semantics: the local LTS of each protection
domain (`Llts`), the glts composed directly from them (`Glts`: `Ileave` +
`G-Sync`, a protected procedure call; computation events as labels of Σ_g,
no τ), well-formedness
(`WellFormed`), and the theorems over the glts — preservation, deadlock
freedom and per-label determinism — from well-formedness and reachability
alone. No sorries; every theorem depends only on Lean's three standard
axioms. The remaining roadmap is the XTA track.

## Simplified memory model

The paper writes `σ_p : ℕ ⇀ Val` (partial function) to emphasise that only
allocated slots belong to the domain. In this mechanisation we use the total
function `ℕ → Val` — justified because the number of slots is fixed at
initialisation time, so every index is always in-domain; unwritten slots hold
the default `""`. Physical-address arithmetic (regions, mappings, paddr) is
elided at the syntax level and recovered by Context/Declaration invariants.

## Built modules

| File            | Paper section | Contents                                        |
|-----------------|---------------|-------------------------------------------------|
| `CoreFi/Util`   | —             | Type aliases: Val = String, Var                 |
| `CoreFi/Syntax` | §4            | Deep Expr/BExpr, Evt, Proc, Chan (capacity), Program; guardedness |
| `CoreFi/Llts`   | §5.3          | Local state ⟨ρ, σ, γ⟩; Λ^p with guarded labels; Table 1 effect; Table 2 rules |
| `CoreFi/WaitsOn` | §5.3 | The offers at a term's enabled frontier, by `canStep`'s descent: receive-offers (`waitsOn`) and send-offers (`waitsOnSend`); an offer with its buffer premise met is a step, and an offer is a mention |
| `CoreFi/GlobalState` | §Global Composition (def:global-store) | The global configuration ⟨(ρ_p,σ_p)_p, Γ⟩ (Γ-as-view, G-Coh by construction), with the protected procedure calls each PD's thread is in (`Frame`, `calls`; empty until G-Sync is a call); `setLocalFrom` and the write-back algebra; `initGlobalState` |
| `CoreFi/Microkit/Scheduler` | §Global Composition (MK-Restart, G₀) | MicroKit's scheduler, as definitions. The entry points' bodies (`bodyOf`, `initOf`, `protectedOf`). MK-Restart: a run is over when terminated or back at a receive (`returned`); `GlobalState.invocation` (a PD in its event loop, at `Skip`, is in a fresh run of its body, folded into the next step; the residual alone is read, so a finished run is not tested again), `invocationState`. MK-Init: `emptyBuffers`, `InitRun` (a constructor's llts run to a terminated residual), `BootFrom`/`Boot` in `bootOrder` (by priority) |
| `CoreFi/Microkit/PPCall` | — (MicroKit's protected procedure call) | What the glts reads of the calls in progress: what a PD's thread runs (`runner`, `runState`: its invocation, or the innermost callee's `protected` residual) and whether it may (`runs`); a PD can take a call when `idle`; the write-backs `setRun`, `enter`, and `settle`, which records the runs that are over: a `notified` residual is reset to `Skip` and a call is dropped (`settle_proc_settled`, `settle_head`) |
| `CoreFi/Glts`   | §Global Composition | The glts ζ = \|\|\|ₚ llts_p over `GlobalState`: `GlobalLabel` with `comp p a`; `Ileave` (`liftLabel`) lifts a step of what a thread runs, and `G-Sync` is a protected procedure call into the receiver's `protected` (`Microkit/PPCall`); every step settles, so a return has no label |
| `CoreFi/Ccfg`   | §Unification (Ccfg table) | Ccfg `(ℓ₀, X, E)`: head, exits, edges `(ℓ, g, e, ℓ')`; interpretation `Ccfg.Step` over ⟨ℓ, σ, γ⟩ (one invocation), `AtExit`, `Step.fires` |
| `CoreFi/Ccfg/Flatten` | §Unification (Ccfg table) | `Proc.flatten` per the table (guards pend onto the next edge, default as an event-less edge, tail `X` as a back-edge, a prefix or `;` joins a skip-like continuation or operand and a tail variable); `Proc.flatten_silent_guarded` (every silent edge carries a guard); `Orchestration.notifiedCcfg`/`initCcfg` |
| `CoreFi/Ccfg/Located` | §Unification (flattening correctness) | `Located G env ρ ℓᵢ ℓₒ g E` (term at a location, owning edges `E`), `Owns`, `Silent`; `flatten_located`/`toCcfg_located` (the flattening is located, exactly); `Located.env_congr`, `Located.subst` (μ-unfolding keeps the location) |
| `CoreFi/Ccfg/FlattenFwd` | §Unification (flattening correctness) | `FlattenWf` bundle; `canStep_iff_branches`, `default_fallthrough_iff` (the fallthrough guard is Ext-Default's premise); `Located.terminated_silent`; `Located.fwd` — forward simulation llts → Ccfg, labels through `base` |
| `CoreFi/Ccfg/FlattenBwd` | §Unification (flattening correctness) | `StepVia`, `step_loop_decomp`; open-term bundle `OpenWf`, `localTr_subst_exact`, `FlattenWf.step`; `Located.silent_terminated`; `Located.bwd` — backward simulation Ccfg → llts by first edge |
| `CoreFi/Ccfg/Correct` | §Unification (thm:flattening), per invocation | `IRel` (residual located at the graph's location, exactly); `IRel.fwd`/`IRel.bwd`; `localEventLTS`, `Ccfg.eventLTS` (the llts and a graph's interpretation, labelled by event); `invocation_isBisimulation` (`IRel` is a `Cslib.LTS.IsBisimulation` between them); `flattenWf_of_wellFormed`, `defaultHeads_localHead_view`; `parked_invocation_correct` (any reachable configuration, a parked PD), `boot_invocation_correct` |
| `CoreFi/Ccfg/Det` | §Unification (Wf3 on the Ccfg) | `Ccfg.Det` (pairwise-exclusive edges per location); `Ccfg.det` — the interpretation is deterministic per event (`Det.via_eq`: same event, same first edge); `flatten_heads` (head edges ↔ branches), `Proc.flatten_det`, `Proc.toCcfg_det`, `Orchestration.notifiedCcfg_det`, `notifiedCcfg_det_of_wf3` |
| `CoreFi/Declaration` | §5.2     | Map / Chan-Async-mem / Chan-Sync-priority declaration well-formedness |
| `CoreFi/Context` | §5.1         | Region sets M^p/M^C/M^{p,l}/M^{p,c}; (Disj), (Coh) |
| `CoreFi/Microkit/Entry` | §4 Entry Points | MicroKit's entry points: a `notified` and a `protected` body receive at the head only and run to completion (`recvAtHead`, which gives `recvHeaded`); `Proc.straight`; environment-sourced channels (`Program.envChan`, `ChanEndpointsWf`) |
| `CoreFi/Microkit/BootSound` | §Global Composition (G₀), §4 Entry Points | The boot is sound, what is proved of MK-Init (`Microkit/Scheduler`): `InitWf` (receive-free, sync-free, straight-line `init`); distinct priorities fix the boot order (`InitWf.bootOrder_unique`); `Boot.invariants`; `deadlock_freedom_boot`, `determinism_boot`; `straight_mtr_length` (a constructor's runs are bounded by its size) |
| `CoreFi/Microkit/Notify` | — (MicroKit's notifications) | Per channel, the receiver's request (`signalled`, sDDF's signal word) and MicroKit's pending notification (`pend`): a send that goes in (`sendsIn`) sets the signal word and notifies if a signal was requested (`signalledAfter`, `pendAfter`); a buffer holds a value (`hasValue`, `chanReady`); what a local step does to the buffers (`localTr_sendsIn_cases`, `localTr_sendsIn_hasValue`, `localTr_fills`) |
| `CoreFi/Microkit/Park` | — (MK-Park, MK-Wake) | The glts with `awake`, `signalled` and `pend` (`ParkState`): Ileave for an awake PD (a send that goes in notifies if a signal was requested), **MK-Park** and **MK-Wake** (`ParkTr`, `parkLTS`); `ParkTr.forget` (a visible step is the glts's, a `τ` step changes nothing); the state after the boot (`ParkState.boot`). The machine has no G-Sync yet, so it is for configurations with no call in progress |
| `CoreFi/Microkit/ParkWf` | — | What the park asks of a configuration (`ParkWf`): a parked PD is in its event loop (`ended`), is `ParkStable` (enabled only by a value on a channel it waits on), and waits only on channels it receives on (`waits_receiver`, in a well-formed system). The second follows from the first at a receive-headed body (`parkStable_of_skip`, with `recvHeaded_value` and `recvHeaded_waitsOn_iff`) |
| `CoreFi/Microkit/ParkSound` | — | The park is sound: `NoLostWakeup` holds after the boot (`NoLostWakeup.boot`) and every step keeps it given `ParkWf` (`ParkTr.noLostWakeup`, `noLostWakeup_run`), so a parked PD that can step can be woken (`NoLostWakeup.wake`) |
| `CoreFi/Microkit/ParkInv` | — | The park's invariant `ParkInv` (buffer invariant, `DFInv`, no run that is over left, undeclared PDs at `Skip`, no call in progress, a parked PD in its event loop), for a well-formed program in the async fragment (`Program.asyncOnly`): a quiet PD is in its event loop (`ParkInv.quiet_skip`); the invariant holds after the boot (`Boot.parkInv`), every step of the machine keeps it (`ParkTr.parkInv`), and it gives `ParkWf` (`ParkInv.parkWf`); `Boot.noLostWakeup`; `park_run` (the invariant and no lost wake-up along a run) |
| `CoreFi/Microkit/ParkBisim` | — | For such a program: a step of the glts is a step of the machine after at most one wake (`ParkTr.of_globalTr`); the machine and the glts are weakly bisimilar (`park_isWeakBisimulation`, between `parkLTS` and the glts with its labels read as the machine's visible ones, `globalVisLTS`; `boot_weakBisimilar` from the boot); deadlock freedom carries over (`park_deadlock_freedom`) |
| `CoreFi/WellFormed` | def:well-formed | Wf1–Wf3 (on notifiedBody, guards over (σ,γ)) with the `default` clause (`DefaultsLocal`: local heads under `default`, giving `defaultSyncFree` and `Proc.defaultRecvFree`); grammar (`Proc.grammatical`: closed, guarded, tail-recursive); the protected side (`ProtectedWf`: the same for a protected body, received sync channels only, at its head only); `WellFormed` bundle |
| `CoreFi/Invariants` | §5/§6      | ΓBufWf (domain = async ∧ capacity bound); send/loss/recv buffer-update preservation lemmas |
| `CoreFi/Metatheory/Preservation` | thm:preservation | `localTr_view_cases`; ΓBufWf preserved by every `GlobalTr` rule (`preservation`, `invariants_reachable`) |
| `CoreFi/Metatheory/DeterminismWf` | thm:determinism (local) | `branchWf_step`, `branchTree_det`, `local_det_wf` from `LocalWf` |
| `CoreFi/Metatheory/SyncDeterminismWf` | thm:determinism (offers) | the sync clause along runs; `sendOffer_det_wf`/`recvOffer_det_wf`; `DetInv` (bundle + sync clause of every residual and of every protected run, `DetInv.invocation`) |
| `CoreFi/Metatheory/DeterminismGlobal` | thm:determinism | routing (`RunFacts`: the code a thread runs is declared and uses its PD's channels; `thread_unique`: a PD's code runs on one thread), `UndeclaredSkip`; `global_det_ileave`, `global_det_sync`, `global_det`, `determinism` from `WellFormed` alone |
| `CoreFi/Metatheory/SubjectReduction` | — | `LocalWf` bundle (closed ∧ allMuGuarded ∧ musClosed ∧ choicesWf) preserved by every local step |
| `CoreFi/Metatheory/Offers` | — | Subject reduction for offers (`localWf_sendOffer'`, `localWf_recvOffer'`), and mentions only shrink along a step or an offer (`localTr_mentions_back`, `sendOffer_mentions_back`, `recvOffer_mentions_back`) |
| `CoreFi/Metatheory/CallInv` | — | The invariant of the calls in progress (`CallInv`): frames well-formed (`FrameWf`), each call on a declared sync channel (`Linked`, `SyncEdge`), a PD's `protected` on one thread at most, no innermost run over; kept by every step (`callInv_step`) |
| `CoreFi/Metatheory/DeadlockFree` | thm:deadlock-freedom | blocked trichotomy (canStep ∨ terminated ∨ waitsOn ∨ waitsOnSend); bundle + mention invariants of every residual (`DFInv`), carried to the invocation (`DFInv.invocation_localWf`, `invocation_waits`); `waitsEnv_of_stuck` core (a stuck PD depends on another: by a call in progress, a call not taken, or a receive with no message); `deadlock_freedom`/`progress` over `GlobalTr` |
| `CoreFi/Ring/Arithmetic` | — (fic's runtime ring) | The ring's indices mod `2N` against Lamport's unbounded counters: `len` is the count (`len_mod`, with the empty and full tests), `advance` the counter's `+ 1` (`advance_mod`), `slotIdx` the counter mod `N` (`slotIdx_mod`) |
| `CoreFi/Ring/Filib` | — (fic's runtime ring) | fic's `filib/src/arithmetic.rs` as Lean, written by Aeneas, unedited: `filib.arithmetic.len`, `advance`, `slot_idx` over `U32` |
| `CoreFi/Ring/FilibArithmetic` | — (fic's runtime ring) | The code's three functions return what `Ring/Arithmetic`'s do: `arithmetic.len_spec`, `advance_spec`, `slot_idx_spec` (a capacity up to `maxCapacity`; for `len`, a head index below `2N`); how to regenerate `Filib` |
| `CoreFi/Ring/Queue` | rules Send, Loss, Recv, as the ring's specification | `queueLTS`: a FIFO queue of at most `N` values, its steps Send, Loss, Recv and a receive that finds nothing (`Op`, with `τ` for the implementation); `QueueTr.det`, `send_or_loss`, `not_send_and_loss`, `send_iff`, `loss_iff`, `recv_iff`, `empty_iff`; `queue_bounded`; `fifo`, `fifo_empty` (what went in is what came out, in order, then what is held) |
| `CoreFi/Ring/Ends` | — (fic's runtime ring) | `endsLTS`: the ring's sender and receiver, one step per access to shared memory, interleaved under any scheduler (`fi_send`, `fi_recv`, park, wake, run), with the ghost state `Ghost` (Lamport's counters and `requested`, read by no step); `Tracks` (the indices are Lamport's counters mod `2N`, `EndsTr.tracks`); `EndsTr.empty_requested` (a receive that finds nothing leaves the receiver's request standing); `Signalling` (the signalling protocol, `EndsTr.signalling`); `Signalling.owes`, `no_lost_wakeup`, `reachable_no_lost_wakeup` |
| `CoreFi/Ring/Linearizable` | — (fic's runtime ring) | `contents` (Lamport's state function: the slots from the oldest value to the newest); `Linked`; `EndsTr.refines` (one step of the ends is one step of the queue, or none, with each call's linearization point); `run_refines`, `linearizable` (a run of the ends, internal steps dropped, is a run of the queue); `ends_fifo`; `stands_simulation` (the same as a `Cslib.LTS.IsSimulation` of the saturated ends by the saturated queue) |
| `CoreFi/Ring/Refines` | rules Send, Loss, Recv | The queue is the llts's buffer `γ(c)`: `localTr_send_queue`, `localTr_recv_queue` (any step that sends or receives on `c` acts on the buffer as the queue's Send, Loss or Recv); at a prefix, exactly: `send_step`, `recv_step`, `recv_blocked_iff` (a receive is blocked exactly when the queue's step is `empty`) |
| `CoreFi/Ring/Recheck` | — (fic's runtime ring) | The receiver's re-check is needed, as in the echo server's queues: `blindLTS` (a receiver that may request a signal and return without the re-check), `blind_loses_a_wakeup` (a run of it, on a ring of any size, to the state `no_lost_wakeup` rules out) |
| `CoreFi/Ring/C11` | — (fic's runtime ring) | The ring's index accesses under C11's acquire and release, after Lê et al. (SBAC-PAD 2013), for one value per call and no cached index: `Exec` (each end's calls and the store every load reads), `sb`, `rfAcq`, `hb`, the axioms `Consistent`; `own_src` (an end reads its own latest store), `peer_mono` (the peer's index never goes back), `Runs.sender_bounds`, `Runs.receiver_bounds` (`head ≤ tail ≤ head + N` on the indices a call reads), `Runs.sender_len`, `Runs.receiver_len` (the code's `len` mod `2N` is their difference) |
| `CoreFi/Ring/C11Sc` | — (fic's runtime ring) | The axioms of `Ring/C11` can be met: an execution with a schedule (`Sched`: a time for every access at which each load reads the last store) is consistent (`Sched.consistent`), which is sequential consistency; `handover`, an execution in which the two ends take turns, is well-formed, runs the code's tests and is consistent (`handover_consistent`) |
| `CoreFi/Ring/C11Stale` | — (fic's runtime ring) | `stale`: on two slots, two sends then a full ring for ever, one receive then an empty ring for ever. It meets the axioms (`stale_consistent`, by `consistent_of_rel`) and no interleaving gives it (`stale_not_sched`): under acquire and release a receive that finds nothing is not a step of the queue |
| `CoreFi/Ring/C11Queue` | rules Send, Loss, Recv | Under acquire and release the ring is still the queue, the receives that find nothing left out: a send acts when the `head` it read was current (`ops`, `queue_run`); `linearizable` (the sender's first `K` calls with the code's outcomes and any `H` receives between those it has seen and those it has sent are a run of `queueLTS`); `recv_exists`, `recv_lt_own`; `own_succ`, `own_exists` |
| `CoreFi/Ring/C11Signal` | — (fic's runtime ring) | No lost wake-up under C11, by the two `SeqCst` fences: `SigExec` (the writes to the signal word `SigW`, their modification order, the write each swap reads, the order of the fences, the `tail` published and re-read), the axioms `SigConsistent` (a swap reads the write just before it; C++20's rule for fences); `no_lost_wakeup` (a request the receiver has not written over, and a send whose value the re-check did not see: some send's swap reads the request); `once_consistent` |

## Dependencies
- **Mathlib**: Finmap, List, Finset, arithmetic tactics
- **CSLib**: LTS (no τ anywhere: neither the llts nor the glts has a silent label)
-/
