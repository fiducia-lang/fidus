import CoreFi.Syntax

/-!
# §5.2 Declarations — well-formedness

Four declaration rules, using the `ℕ → Val` memory abstraction.
Access rights (read/write) are enforced by the seL4 kernel, not tracked here.

Each rule is a standalone predicate; `DeclWf` bundles all four:

| Predicate        | Rule        | Condition                                               |
|------------------|-------------|---------------------------------------------------------|
| `mapWf`          | Map         | No duplicate regions in a PD's mapping list             |
| `chanAsyncMemWf` | Chan-Async  | Sender and receiver both have access to the buffer region |
| `chanSyncPriWf`  | Chan-Sync   | Sender priority < receiver priority                     |
| `compsWf`        | Comps-Wf    | Every `comp α` references a declared block body         |
-/

namespace CoreFi

-- ── Comps well-formedness ─────────────────────────────────────────────

/-- Every `comp α` event occurring in a process `ρ` references a name in `keys`. -/
def Proc.compsReferenced (keys : Finset Var) : Proc → Prop
  | .skip | .div | .rvar _               => True
  | .evtPfx (.comp α) ρ                  => α ∈ keys ∧ ρ.compsReferenced keys
  | .evtPfx _ ρ                          => ρ.compsReferenced keys
  | .guard _ ρ                           => ρ.compsReferenced keys
  | .seq ρ₁ ρ₂                           => ρ₁.compsReferenced keys ∧ ρ₂.compsReferenced keys
  | .extChoice ρ₁ ρ₂                     => ρ₁.compsReferenced keys ∧ ρ₂.compsReferenced keys
  | .extChoiceDefault ρ₁ ρ₂ ρ_d          =>
      ρ₁.compsReferenced keys ∧ ρ₂.compsReferenced keys ∧ ρ_d.compsReferenced keys
  | .mu _ ρ                              => ρ.compsReferenced keys

/-- **Comps-Wf**: every `comp α` event in every PD's `init` and `handler` references
    a block declared in that PD's `comps` map. -/
def compsWf (prog : Program) : Prop :=
  ∀ p : PDId, ∀ pd : PDDecl, prog.pdDecl.lookup p = some pd →
    pd.init.compsReferenced pd.comps.keys ∧
    pd.handler.compsReferenced pd.comps.keys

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

-- ── Chan-Sync priority requirement ────────────────────────────────────

/-- **Chan-Sync** (priority): for every sync channel, sender priority < receiver priority.
    This structural ordering ensures sync-only dependency paths are strictly decreasing
    in priority and cannot form cycles. -/
def chanSyncPriWf (prog : Program) : Prop :=
  ∀ c ∈ prog.syncChans, ∀ ch : Chan,
    prog.chanDecl.lookup c = some ch →
    ∀ ps pr : PDDecl,
      prog.pdDecl.lookup ch.sender   = some ps →
      prog.pdDecl.lookup ch.receiver = some pr →
      ps.priority < pr.priority

-- ── Declaration well-formedness ────────────────────────────────────────

/-- Declaration well-formedness: the four static declaration rules. -/
structure DeclWf (prog : Program) : Prop where
  /-- Map: no duplicate region in any PD's mapping list. -/
  map_wf         : mapWf prog
  /-- Chan-Async (memory): sender and receiver both mapped to the buffer region. -/
  chan_async_mem : chanAsyncMemWf prog
  /-- Chan-Sync (priority): caller priority < callee priority. -/
  chan_sync      : chanSyncPriWf prog
  /-- Comps-Wf: every `comp α` in every PD references a declared block body. -/
  comps_wf       : compsWf prog

end CoreFi
