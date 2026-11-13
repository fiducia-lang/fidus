# Prototypes for the refactors in #130

Scratch files from the whole-repo review. They are not part of the build: nothing imports them,
and `lake build` does not see them. Each one states and proves, beside the library, what a
refactor would put in it. None changes a file under `CoreFi/`.

All eight compile against main at `7e383ac`, with no `sorry`. To check one:

```
lake build CoreFi
lake env lean prototypes/review-130/Residual.lean
```

| File | Refactor in #130 | What it shows |
|------|------------------|---------------|
| `SchedulerSplit_HandlerLoop.lean`, `SchedulerSplit_Boot.lean` | Split `Microkit/Scheduler.lean` | The handler loop and the boot as two modules with their own imports (`Platform`, `WaitsOn`, `Entry`; `GlobalState`, `Entry`). The machine (Park, Wake, Reply) is what stays. They redeclare the names in `Scheduler.lean`, so they compile alone, not next to it. |
| `Residual.lean` | One relation for what a step or an offer leaves | `Residual`, its embeddings from `LocalTr` and `EvtOffer`, and the lemmas on the residual term proved once from it. |
| `OfferDeterminism.lean` | Offer determinism from step determinism | An offer is a step over ready buffers (`SendOffer.localTr`, `RecvOffer.localTr`); `localTr_det_head` compares labels by head; `sendOffer_det_wf'` and the receive case follow with no induction of their own. |
| `StepSimsFromOfferSims.lean` | Step simulations from offer simulations | A step is an offer of its event plus the event's effect. Uses `HOffer`, a copy of `EvtOffer` with one more rule for Ω; the in-place change to `EvtOffer` is not tried here. |
| `ProcCases.lean` | Smaller leftover | `GlobalTr.proc_cases`: what a global step does to each PD's term, once. |
| `Mentions.lean` | Smaller leftover | `localTr_mentions`, generic in the predicate. |
| `BootOrderUnique.lean` | Smaller leftover | `BootSound`'s private list lemma is core's `List.Perm.eq_of_pairwise`. |

What is left for each: move the declarations into the library, delete what they replace, and
rebuild. The line counts in #130 are estimates from these files.
