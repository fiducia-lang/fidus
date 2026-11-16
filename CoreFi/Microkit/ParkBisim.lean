module

public import CoreFi.Microkit.ParkRefines

/-!
# The park changes nothing observable: weak bisimulation with the glts

In general the machine only refines the glts (`ParkRefines.lean`): a caller
waits for its reply, which the glts does not ask. Without sync channels no
call is made, and the machine and the glts are weakly bisimilar: for a
well-formed program in the async fragment (`Program.asyncOnly`), the park and
the wake are the only internal steps, and they change nothing observable.

* `ParkTr.of_globalTr`: a step of the glts is a step of the machine, after at
  most one wake. This is where no lost wake-up is used.
* `park_isWeakBisimulation`: a machine state and its glts configuration are
  related by a weak bisimulation between the machine and the glts, whose
  labels are read as the machine's visible ones (`globalVisLTS`; cslib's
  `IsWeakBisimulation`). `ParkTr.forget` is the other direction.
* `boot_weakBisimilar`: so the machine after the boot is weakly bisimilar to
  the glts from the booted configuration.

The relation carries `ParkAsync`: the park's invariant (`ParkInv.lean`), no
lost wake-up (`ParkSound.lean`), and that no PD waits on a reply.
-/

@[expose] public section

namespace CoreFi

open Cslib

variable {prog : Program} {env : FnEnv}

/-- In the async fragment every step of the glts on MicroKit is a step of a
    PD's invocation: there is no rendezvous. -/
theorem GlobalTr.ileave_of_asyncOnly {gs gs' : GlobalState} {α : GlobalLabel}
    (hasync : prog.asyncOnly) (h : GlobalTr MicroKit prog env gs α gs') :
    ∃ p l sp', α = liftLabel p l ∧ gs' = (gs.setLocalFrom p sp').settle prog ∧
      LocalTr env prog.capacity (gs.invocationState prog p) l sp' := by
  cases h with
  | @ileave p l sp' _ h => exact ⟨p, l, sp', rfl, rfl, h⟩
  | gSync hch hkind => rw [hasync _ _ hch] at hkind; cases hkind

/-- In the async fragment no call is made, so no PD comes to wait on a
    reply. -/
theorem ParkTr.waiting_none (hasync : prog.asyncOnly) {m m' : ParkState} {μ : ParkLabel}
    (h : ParkTr prog env m μ m') (hnw : ∀ q, m.waiting q = none) :
    ∀ q, m'.waiting q = none := by
  cases h with
  | ileave => exact hnw
  | gSync hch hkind => rw [hasync _ _ hch] at hkind; cases hkind
  | park => exact hnw
  | wake => exact hnw
  | reply hw => rw [hnw] at hw; cases hw

/-- With no PD waiting on a reply, every PD is free. -/
theorem ParkState.free_of_waiting_none {m : ParkState} (hnw : ∀ q, m.waiting q = none)
    (p : PDId) : m.free p :=
  ⟨hnw p, fun _ ⟨q, hq⟩ => by rw [hnw q] at hq; cases hq⟩

/-- What the bisimulation carries along a run of the machine in the async
    fragment: the park's invariant, no lost wake-up, and no PD waiting on a
    reply. -/
structure ParkAsync (prog : Program) (m : ParkState) : Prop where
  inv : ParkInv prog m
  noLost : NoLostWakeup prog m
  waiting : ∀ q, m.waiting q = none

/-- Every step of the machine keeps it, in the async fragment. -/
theorem ParkTr.parkAsync (hwf : WellFormed prog) (hasync : prog.asyncOnly)
    {m m' : ParkState} {μ : ParkLabel} (h : ParkTr prog env m μ m') (ha : ParkAsync prog m) :
    ParkAsync prog m' :=
  ⟨h.parkInv hwf ha.inv, h.noLostWakeup hwf ha.inv ha.noLost, h.waiting_none hasync ha.waiting⟩

/-- **A step of the glts is a step of the machine, after at most one wake**,
    in the async fragment, with no PD waiting. A PD that is awake takes the
    step. A parked one can step, so it has a notification pending (no lost
    wake-up): it is woken, and takes the step. -/
theorem ParkTr.of_globalTr (hwf : WellFormed prog) (hasync : prog.asyncOnly)
    {m : ParkState} {α : GlobalLabel} {gs' : GlobalState}
    (h : GlobalTr MicroKit prog env m.gs α gs') (ha : ParkAsync prog m) :
    ∃ m₁ m', (m₁ = m ∨ ParkTr prog env m .τ m₁) ∧ ParkTr prog env m₁ (.vis α) m' ∧
      m'.gs = gs' ∧ ParkAsync prog m' := by
  obtain ⟨p, l, sp', rfl, rfl, hl⟩ := h.ileave_of_asyncOnly hasync
  by_cases hawake : m.awake p = true
  · have htr := ParkTr.ileave hawake (ParkState.free_of_waiting_none ha.waiting p) hl
    exact ⟨m, _, .inl rfl, htr, rfl, htr.parkAsync hwf hasync ha⟩
  · have hpark : m.awake p = false := by simpa using hawake
    have hcan : ¬ m.gs.quiet prog p := fun hq =>
      hq (canStep_of_localTr hl (ha.inv.guarded hwf p))
    obtain ⟨m₁, hwake, hawake₁, hgs₁⟩ := ha.noLost.wake (env := env) hpark hcan
    have ha₁ := hwake.parkAsync hwf hasync ha
    have htr := ParkTr.ileave hawake₁ (ParkState.free_of_waiting_none ha₁.waiting p)
      (show LocalTr env prog.capacity (m₁.gs.invocationState prog p) l sp' by rw [hgs₁]; exact hl)
    exact ⟨m₁, _, .inr hwake, htr,
      by show (m₁.gs.setLocalFrom p sp').settle prog = _; rw [hgs₁],
      htr.parkAsync hwf hasync ha₁⟩

-- ───────────────────────────────────────────────────────────────────
-- The weak bisimulation
-- ───────────────────────────────────────────────────────────────────

/-- A machine state and its glts configuration, with what a run keeps
    (`ParkAsync`). -/
def ParkRel (prog : Program) (m : ParkState) (gs : GlobalState) : Prop :=
  m.gs = gs ∧ ParkAsync prog m

/-- **The machine and the glts are weakly bisimilar**, in the async
    fragment: parks and wakes are the only internal steps, and they change
    nothing observable. -/
theorem park_isWeakBisimulation (hwf : WellFormed prog) (hasync : prog.asyncOnly) :
    LTS.IsWeakBisimulation (parkLTS prog env) (globalVisLTS prog env) (ParkRel prog) := by
  apply LTS.IsSWBisimulation.isWeakBisimulation
  rintro m _ ⟨rfl, ha⟩ μ
  constructor
  · -- A step of the machine: the glts's step, or none.
    intro m' htr
    have htr' : ParkTr prog env m μ m' := htr
    have hrel := htr'.parkAsync hwf hasync ha
    rcases htr'.forget with ⟨α, rfl, hglobal⟩ | ⟨rfl, hgs⟩
    · exact ⟨m'.gs, LTS.STr.single hglobal, rfl, hrel⟩
    · exact ⟨m.gs, LTS.STr.refl, hgs, hrel⟩
  · -- A step of the glts: the machine's, after at most one wake.
    intro gs' htr
    match μ, htr with
    | .vis α, htr =>
      obtain ⟨m₁, m', hwake, hstep, hgs, hrel⟩ :=
        ParkTr.of_globalTr hwf hasync (show GlobalTr MicroKit prog env m.gs α gs' from htr) ha
      refine ⟨m', ?_, hgs, hrel⟩
      rcases hwake with rfl | hwake
      · exact LTS.STr.single hstep
      · have h₁ : (parkLTS prog env).Tr m HasTau.τ m₁ := hwake
        exact LTS.STr.comp (LTS.STr.single h₁) (LTS.STr.single hstep) LTS.STr.refl

/-- **The machine after the boot is weakly bisimilar to the glts** from the
    booted configuration, in the async fragment. -/
theorem boot_weakBisimilar (hwf : WellFormed prog) (hasync : prog.asyncOnly)
    {gs₀ : GlobalState} (hboot : Boot prog env gs₀) :
    LTS.WeakBisimilarity (parkLTS prog env) (globalVisLTS prog env) (ParkState.boot gs₀) gs₀ :=
  ⟨ParkRel prog, ⟨rfl, hboot.parkInv, hboot.noLostWakeup hwf, fun _ => rfl⟩,
    park_isWeakBisimulation hwf hasync⟩

end CoreFi
