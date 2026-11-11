import CoreFi.Microkit.ParkInv
import Cslib.Foundations.Semantics.LTS.Bisimulation

/-!
# The park changes nothing observable: weak bisimulation with the glts

For a well-formed program in the async fragment (`Program.asyncOnly`: no
sync channel is declared; the machine has no G-Sync yet) whose guards read no
buffer (`GuardsBufFree`), the glts with MicroKit's notifications (`Park.lean`)
and the glts are weakly bisimilar.

* `ParkTr.of_globalTr`: a step of the glts is a step of the machine, after at
  most one wake. This is where no lost wake-up is used.
* `park_isWeakBisimulation`: on the two systems side by side (`parkSumLTS`),
  a machine state and its glts configuration are related by a weak
  bisimulation (cslib's `IsWeakBisimulation`). `ParkTr.forget` is the other
  direction.
* `boot_weakBisimilar`: so the machine after the boot is weakly bisimilar to
  the glts from the booted configuration.
* `park_deadlock_freedom`: deadlock freedom carries over to the machine.

The relation carries the park's invariant (`ParkInv.lean`) and no lost
wake-up (`ParkSound.lean`).
-/

namespace CoreFi

open Cslib

variable {prog : Program} {env : FnEnv}

/-- In the async fragment, with no call in progress, every step of the glts
    is a step of a PD's own invocation. -/
theorem GlobalTr.ileave_of_asyncOnly {gs gs' : GlobalState} {α : GlobalLabel}
    (hasync : prog.asyncOnly) (hcalls : ∀ q, gs.calls q = [])
    (h : GlobalTr prog env gs α gs') :
    ∃ p l sp', α = liftLabel p l ∧ gs' = gs.setLocalFrom p sp' ∧
      LocalTr env prog.capacity (gs.invocationState prog p) l sp' := by
  cases h with
  | @ileave p l sp' _ _ h =>
    refine ⟨p, l, sp', by rw [GlobalState.runner_of_nil (hcalls p)], ?_, ?_⟩
    · rw [GlobalState.setRun_of_nil (hcalls p),
        GlobalState.settle_of_no_calls (gs := gs.setLocalFrom p sp') hcalls]
    · rwa [GlobalState.runState_of_nil (hcalls p)] at h
  | gSync hch hkind => rw [hasync _ _ hch] at hkind; cases hkind

/-- **A step of the glts is a step of the machine, after at most one wake.**
    A PD that is awake takes the step. A parked one can step, so it has a
    notification pending (no lost wake-up): it is woken, and takes the step. -/
theorem ParkTr.of_globalTr (hwf : WellFormed prog) (hasync : prog.asyncOnly)
    (hg : GuardsBufFree prog) {m : ParkState} {α : GlobalLabel} {gs' : GlobalState}
    (h : GlobalTr prog env m.gs α gs') (hinv : ParkInv prog m.gs)
    (inv : NoLostWakeup prog m) :
    ∃ m₁ m', (m₁ = m ∨ ParkTr prog env m .τ m₁) ∧ ParkTr prog env m₁ (.vis α) m' ∧
      m'.gs = gs' ∧ ParkInv prog m'.gs ∧ NoLostWakeup prog m' := by
  obtain ⟨p, l, sp', rfl, rfl, hl⟩ := h.ileave_of_asyncOnly hasync hinv.nocalls
  have hpw := hinv.parkWf hwf hasync hg (m := m)
  by_cases hawake : m.awake p = true
  · have htr := ParkTr.ileave hawake hl
    exact ⟨m, _, .inl rfl, htr, rfl, htr.parkInv hwf hg hinv, htr.noLostWakeup hpw inv⟩
  · have hpark : m.awake p = false := by simpa using hawake
    have hcan : ¬ m.gs.quiet prog p := fun hq =>
      hq (canStep_of_localTr hl (hinv.guarded hwf p))
    obtain ⟨m₁, hwake, hawake₁, hgs₁⟩ := inv.wake (env := env) hpark hcan
    have hinv₁ : ParkInv prog m₁.gs := hwake.parkInv hwf hg hinv
    have inv₁ := hwake.noLostWakeup hpw inv
    have htr := ParkTr.ileave hawake₁ (show LocalTr env prog.capacity
      (m₁.gs.invocationState prog p) l sp' by rw [hgs₁]; exact hl)
    exact ⟨m₁, _, .inr hwake, htr, by show m₁.gs.setLocalFrom p sp' = _; rw [hgs₁],
      htr.parkInv hwf hg hinv₁, htr.noLostWakeup (hinv₁.parkWf hwf hasync hg) inv₁⟩

-- ───────────────────────────────────────────────────────────────────
-- The weak bisimulation
-- ───────────────────────────────────────────────────────────────────

/-- The machine and the glts, side by side. -/
def parkSumLTS (prog : Program) (env : FnEnv) : LTS (ParkState ⊕ GlobalState) ParkLabel where
  Tr
    | .inl m, μ, .inl m' => ParkTr prog env m μ m'
    | .inr gs, .vis α, .inr gs' => GlobalTr prog env gs α gs'
    | _, _, _ => False

/-- A machine state and its glts configuration, with the invariants. -/
def ParkRel (prog : Program) : ParkState ⊕ GlobalState → ParkState ⊕ GlobalState → Prop
  | .inl m, .inr gs => m.gs = gs ∧ ParkInv prog m.gs ∧ NoLostWakeup prog m
  | _, _ => False

/-- **The machine and the glts are weakly bisimilar**, in the async
    fragment: parks and wakes are the only internal steps, and they change
    nothing observable. -/
theorem park_isWeakBisimulation (hwf : WellFormed prog) (hasync : prog.asyncOnly)
    (hg : GuardsBufFree prog) : (parkSumLTS prog env).IsWeakBisimulation (ParkRel prog) := by
  apply SWBisimulation.toWeakBisimulation
  intro x y hr μ
  match x, y, hr with
  | .inl m, .inr _, ⟨rfl, hinv, inv⟩ =>
    constructor
    · -- A step of the machine: the glts's step, or none.
      intro x' htr
      match x', htr with
      | .inl m', htr =>
        have htr' : ParkTr prog env m μ m' := htr
        have hrel : ParkInv prog m'.gs ∧ NoLostWakeup prog m' :=
          ⟨htr'.parkInv hwf hg hinv, htr'.noLostWakeup (hinv.parkWf hwf hasync hg) inv⟩
        rcases htr'.forget hinv.nocalls with ⟨α, rfl, hglobal⟩ | ⟨rfl, hgs⟩
        · exact ⟨.inr m'.gs, LTS.STr.single _ hglobal, rfl, hrel⟩
        · exact ⟨.inr m.gs, LTS.STr.refl, hgs, hrel⟩
    · -- A step of the glts: the machine's, after at most one wake.
      intro y' htr
      match y', μ, htr with
      | .inr gs', .vis α, htr =>
        obtain ⟨m₁, m', hwake, hstep, hgs, hinv', inv'⟩ :=
          ParkTr.of_globalTr hwf hasync hg (show GlobalTr prog env m.gs α gs' from htr) hinv inv
        refine ⟨.inl m', ?_, hgs, hinv', inv'⟩
        rcases hwake with rfl | hwake
        · exact LTS.STr.single _ hstep
        · have h₁ : (parkSumLTS prog env).Tr (.inl m) HasTau.τ (.inl m₁) := hwake
          have h₂ : (parkSumLTS prog env).Tr (.inl m₁) (.vis α) (.inl m') := hstep
          exact LTS.STr.comp _ (LTS.STr.single _ h₁) (LTS.STr.single _ h₂) LTS.STr.refl

/-- **The machine after the boot is weakly bisimilar to the glts** from the
    booted configuration. -/
theorem boot_weakBisimilar (hwf : WellFormed prog) (hasync : prog.asyncOnly)
    (hg : GuardsBufFree prog) {gs₀ : GlobalState} (hboot : Boot prog env gs₀) :
    (.inl (ParkState.boot gs₀)) ≈[parkSumLTS prog env] (.inr gs₀) :=
  ⟨ParkRel prog, ⟨rfl, hboot.parkInv, hboot.noLostWakeup hwf⟩,
    park_isWeakBisimulation hwf hasync hg⟩

/-- **Deadlock freedom carries over.** In every state the machine reaches
    from the boot it has a step, or a PD waits on the environment. -/
theorem park_deadlock_freedom (hwf : WellFormed prog) (hasync : prog.asyncOnly)
    (hg : GuardsBufFree prog) (hne : prog.pds.Nonempty) {gs₀ : GlobalState}
    (hboot : Boot prog env gs₀) {m : ParkState} {μs : List ParkLabel}
    (hrun : (parkLTS prog env).MTr (ParkState.boot gs₀) μs m) :
    (∃ μ m', ParkTr prog env m μ m') ∨ (∃ p ∈ prog.pds, ∃ c, WaitsOnEnv prog m.gs p c) := by
  obtain ⟨hinv, inv⟩ := park_run hwf hasync hg hrun hboot.parkInv (hboot.noLostWakeup hwf)
  rcases deadlock_freedom (env := env) hwf hne hinv.inv hinv.df
      (callInv_of_no_calls hinv.nocalls) ⟨[], .refl⟩ with
    ⟨α, gs', h⟩ | henv
  · obtain ⟨m₁, m', hwake, hstep, -⟩ := ParkTr.of_globalTr hwf hasync hg h hinv inv
    rcases hwake with rfl | hwake
    · exact .inl ⟨_, _, hstep⟩
    · exact .inl ⟨_, _, hwake⟩
  · exact .inr henv

end CoreFi
