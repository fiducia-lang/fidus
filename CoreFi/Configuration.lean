import CoreFi.Syntax

/-!
# §5.2 Declarations — well-formedness

Three declaration rules, using the `ℕ → Val` memory abstraction.
Access rights (read/write) are enforced by the seL4 kernel, not tracked here.

- **Map**: no duplicate regions in a PD's mapping list — ensures `hasAccess` is
  unambiguous and `accessibleRegions` is well-defined.
- **Chan-Async** (memory): both sender and receiver have access to the channel's
  buffer region.  The kernel enforces the sender's write capability and the
  receiver's read capability separately.
- **Chan-Sync** (priority): sender priority < receiver priority.
-/

namespace CoreFi

-- ── Map rule ──────────────────────────────────────────────────────────

/-- **Map rule**: PD `p` has at most one mapping per region (no duplicates).
    Ensures `accessibleRegions` is well-defined as a proper set. -/
def mapWf (prog : Program) : Prop :=
  ∀ p : PDId, ∀ pd : PDDecl, prog.pdDecl.lookup p = some pd →
    ∀ i j : Fin pd.memMappings.length, i ≠ j →
      pd.memMappings[i] ≠ pd.memMappings[j]

-- ── Chan-Async memory requirements ────────────────────────────────────

/-- **Chan-Async** (memory): for every async channel c with sender s and receiver r,
    both have access to c's buffer region.
    The kernel separately enforces sender write + receiver read capabilities. -/
def chanAsyncMemWf (prog : Program) : Prop :=
  ∀ c ∈ prog.asyncChans, ∀ ch : Chan, prog.chanDecl.lookup c = some ch →
    hasAccess prog ch.sender   (chanBufferRegionId c) ∧
    hasAccess prog ch.receiver (chanBufferRegionId c)

-- ── Declaration well-formedness ────────────────────────────────────────

/-- Declaration well-formedness: the three static declaration rules. -/
structure DeclWf (prog : Program) : Prop where
  /-- Map: no duplicate region in any PD's mapping list. -/
  map_wf         : mapWf prog
  /-- Chan-Async (memory): sender and receiver both mapped to the buffer region. -/
  chan_async_mem : chanAsyncMemWf prog
  /-- Chan-Sync (priority): caller priority < callee priority. -/
  chan_sync       : ∀ c ∈ prog.syncChans, ∀ ch : Chan,
    prog.chanDecl.lookup c = some ch →
    ∀ ps pr : PDDecl,
      prog.pdDecl.lookup ch.sender   = some ps →
      prog.pdDecl.lookup ch.receiver = some pr →
      ps.priority < pr.priority

end CoreFi
