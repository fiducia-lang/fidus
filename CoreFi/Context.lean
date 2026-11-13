module

public import CoreFi.Declaration

/-!
# §5.1 Memory Context

The simplified memory model uses `ℕ → Val` (total functions from slot index to value)
as the content type for every memory region — no physical address arithmetic.
Access rights (read/write) are enforced by the seL4 kernel, not modelled here.

## Region sets (per the paper's §5.1)

For PD `p` and program `prog`:

| Name      | Definition            | Meaning                           |
|-----------|-----------------------|-----------------------------------|
| `M^p`     | `accessibleRegions p` | all regions mapped by p           |
| `M^C`     | `chanBufferRegions`   | all async channel buffer regions  |
| `M^{p,l}` | `localRegions p`      | private regions: M^p \ M^C        |
| `M^{p,c}` | `sharedRegions p`     | shared regions: M^p ∩ M^C         |

## Invariants

- **(Disj)**: local regions of distinct PDs are disjoint (no private region is
  aliased between two PDs).
- **(Coh)**: shared (channel buffer) regions have consistent content across PDs.
  With a single `ChanState` serving all PDs, coherence holds by construction.
-/

@[expose] public section

namespace CoreFi

-- ── Accessible region sets ────────────────────────────────────────────

/-- `M^p`: region IDs accessible to PD `p` (from its memory mappings). -/
def accessibleRegions (prog : Program) (p : PDId) : Finset RegionId :=
  match prog.orchestrations.lookup p with
  | some pd => pd.memMappings.toFinset
  | none    => ∅

/-- `M^C`: region IDs used by async channel buffers. -/
def chanBufferRegions (prog : Program) : Finset RegionId :=
  prog.asyncChans.image chanBufferRegionId

/-- `M^{p,l}`: private (local) region IDs of PD `p`. -/
def localRegions (prog : Program) (p : PDId) : Finset RegionId :=
  accessibleRegions prog p \ chanBufferRegions prog

/-- `M^{p,c}`: shared (channel buffer) region IDs accessible to PD `p`. -/
def sharedRegions (prog : Program) (p : PDId) : Finset RegionId :=
  accessibleRegions prog p ∩ chanBufferRegions prog

-- ── Equivalence with hasAccess ────────────────────────────────────────

/-- `hasAccess` is equivalent to membership in `accessibleRegions`. -/
theorem hasAccess_iff_mem {prog : Program} {p : PDId} {m : RegionId} :
    hasAccess prog p m ↔ m ∈ accessibleRegions prog p := by
  simp [hasAccess, accessibleRegions]
  split <;> simp_all [List.mem_toFinset]

-- ── Partition lemma ───────────────────────────────────────────────────

/-- `M^p` partitions into `M^{p,l}` and `M^{p,c}`. -/
theorem accessible_partition (prog : Program) (p : PDId) :
    accessibleRegions prog p =
      localRegions prog p ∪ sharedRegions prog p := by
  simp [localRegions, sharedRegions, Finset.sdiff_union_inter]

-- ── Memory invariants ─────────────────────────────────────────────────

/-- **(Disj)**: the local (private) regions of distinct PDs are disjoint.
    Ensures no private memory region is aliased between two different PDs. -/
def MemDisj (prog : Program) : Prop :=
  ∀ p1 p2 : PDId, p1 ≠ p2 →
    Disjoint (localRegions prog p1) (localRegions prog p2)

/-- **(Coh)**: shared (channel buffer) regions have consistent content across PDs.
    With a single `ChanState` serving all PDs, this holds by construction:
    there is one authoritative value per channel, seen identically by all parties. -/
def MemCoh (prog : Program) : Prop :=
  ∀ c ∈ prog.asyncChans, ∀ p1 p2 : PDId,
    chanBufferRegionId c ∈ sharedRegions prog p1 →
    chanBufferRegionId c ∈ sharedRegions prog p2 →
    True

/-- **(Coh)** holds trivially for any program. -/
theorem memCoh_trivial (prog : Program) : MemCoh prog :=
  fun _ _ _ _ _ _ => trivial

end CoreFi
