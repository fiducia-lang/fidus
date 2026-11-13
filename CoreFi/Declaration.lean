module

public import CoreFi.Syntax

/-!
# §5.2 Declarations — well-formedness

Three declaration rules, using the `ℕ → Val` memory abstraction.
Access rights (read/write) are enforced by the seL4 kernel, not tracked here.

Each rule is a standalone predicate; `DeclWf` bundles all three:

| Predicate        | Rule        | Condition                                               |
|------------------|-------------|---------------------------------------------------------|
| `mapWf`          | Map         | No duplicate regions in a PD's mapping list             |
| `chanAsyncMemWf` | Chan-Async  | Sender and receiver both have access to the buffer region |
| `chanSyncPriWf`  | Chan-Sync   | Sender priority < receiver priority                     |
-/

@[expose] public section

namespace CoreFi

-- ── Map rule ──────────────────────────────────────────────────────────

/-- **Map rule**: PD `p` has at most one mapping per region (no duplicates).
    Ensures `accessibleRegions` is well-defined as a proper set. -/
def mapWf (prog : Program) : Prop :=
  ∀ p : PDId, ∀ pd : Orchestration, prog.orchestrations.lookup p = some pd →
    pd.memMappings.Nodup

-- ── Chan-Async memory requirements ────────────────────────────────────

/-- **Chan-Async** (memory): for every async channel c with sender s and receiver r,
    both have access to c's buffer region.
    The kernel separately enforces sender write + receiver read capabilities. -/
def chanAsyncMemWf (prog : Program) : Prop :=
  ∀ c ∈ prog.asyncChans, ∀ ch : Chan, prog.channels.lookup c = some ch →
    hasAccess prog ch.sender   (chanBufferRegionId c) ∧
    hasAccess prog ch.receiver (chanBufferRegionId c)

-- ── Chan-Sync priority requirement ────────────────────────────────────

/-- **Chan-Sync** (priority): for every sync channel, sender priority < receiver priority.
    This structural ordering ensures sync-only dependency paths are strictly decreasing
    in priority and cannot form cycles. -/
def chanSyncPriWf (prog : Program) : Prop :=
  ∀ c ∈ prog.syncChans, ∀ ch : Chan,
    prog.channels.lookup c = some ch →
    ∀ ps pr : Orchestration,
      prog.orchestrations.lookup ch.sender   = some ps →
      prog.orchestrations.lookup ch.receiver = some pr →
      ps.priority < pr.priority

-- ── Declaration well-formedness ────────────────────────────────────────

/-- Declaration well-formedness: the three static declaration rules. -/
structure DeclWf (prog : Program) : Prop where
  /-- Map: no duplicate region in any PD's mapping list. -/
  map_wf         : mapWf prog
  /-- Chan-Async (memory): sender and receiver both mapped to the buffer region. -/
  chan_async_mem : chanAsyncMemWf prog
  /-- Chan-Sync (priority): caller priority < callee priority. -/
  chan_sync      : chanSyncPriWf prog

end CoreFi
