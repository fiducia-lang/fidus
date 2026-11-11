import CoreFi.Microkit.Park

/-!
# What the park asks of a configuration

`ParkSound.lean` shows that no wake-up is lost for configurations that meet
`ParkWf`:

* `ParkStable`: a parked PD is enabled only by a value arriving on a channel
  it waits on, and comes to wait on nothing new. A guard on a blocking receive
  that reads a buffer breaks it: the guard can turn true with nobody
  notified. Such a guard under a `default` does no harm, as the PD does not
  park there.
* A PD waits only on channels it is the receiver of.

Both are met in the intended case. `parkStable_of_skip`: a PD whose
invocation has ended, parked at a body that is a choice of unguarded
receives (`RecvChoice`), is park-stable. `waits_receiver`: a declared PD of a
well-formed system waits only on channels it receives on.
-/

namespace CoreFi

/-- The configuration with other buffers. -/
def GlobalState.withChan (gs : GlobalState) (Γ : ChanState) : GlobalState :=
  { gs with chan := Γ }

/-- **Park-stable.** With `p`'s process and store as they are and any other
    buffers `Γ'`: a quiet `p` is enabled only by a value arriving on a channel
    it waits on, and while quiet it comes to wait on nothing new. -/
def ParkStable (prog : Program) (gs : GlobalState) (p : PDId) : Prop :=
  ∀ Γ', gs.quiet prog p →
    (¬ (gs.withChan Γ').quiet prog p →
      ∃ c, gs.waits prog p c ∧ ¬ hasValue gs.chan c ∧ hasValue Γ' c) ∧
    ((gs.withChan Γ').quiet prog p →
      ∀ c, (gs.withChan Γ').waits prog p c → gs.waits prog p c)

/-- What the park asks of a configuration: its parked PDs are park-stable
    and wait only on channels they are the receivers of. -/
structure ParkWf (prog : Program) (m : ParkState) : Prop where
  stable : ∀ p, m.awake p = false → ParkStable prog m.gs p
  receives : ∀ p c, m.awake p = false → m.gs.waits prog p c →
    ∃ ch, prog.channels.lookup c = some ch ∧ ch.receiver = p

/-- A choice of unguarded receives: a notified head with no guard and no
    `default`. -/
inductive RecvChoice : Proc → Prop
  | recv {c : ChanId} {x : ℕ} {k : Proc} : RecvChoice (.evtPfx (.recv c x) k)
  | choice {ρ₁ ρ₂ : Proc} : RecvChoice ρ₁ → RecvChoice ρ₂ → RecvChoice (.extChoice ρ₁ ρ₂)

/-- A choice of unguarded receives can step exactly when a channel it waits
    on has a value. -/
theorem RecvChoice.canStep_iff {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView} {ρ : Proc}
    (h : RecvChoice ρ) : canStep N σ γ ρ ↔ ∃ c, waitsOn N σ γ ρ c ∧ hasValue γ c := by
  induction h with
  | recv => simp [canStep, waitsOn, hasValue]
  | choice _ _ ih₁ ih₂ => simp only [canStep, waitsOn, ih₁, ih₂, or_and_right, exists_or]

/-- What a choice of unguarded receives waits on does not depend on the store
    or the buffers. -/
theorem RecvChoice.waitsOn_iff {N : ChanId → ℕ} {σ σ' : LocalStore} {γ γ' : ChanView}
    {ρ : Proc} (h : RecvChoice ρ) (c : ChanId) :
    waitsOn N σ γ ρ c ↔ waitsOn N σ' γ' ρ c := by
  induction h with
  | recv => simp [waitsOn]
  | choice _ _ ih₁ ih₂ => simp only [waitsOn, ih₁, ih₂]

/-- A PD whose invocation has ended is in a fresh run of its body. -/
theorem GlobalState.invocation_of_skip {prog : Program} {gs : GlobalState} {p : PDId}
    (hproc : gs.proc p = .skip) : gs.invocation prog p = bodyOf prog p :=
  gs.invocation_of_terminated (by rw [hproc]; trivial)

/-- At a head of unguarded receives, a PD that can step has a value on a
    channel it waits on. -/
theorem value_of_skip {prog : Program} {gs : GlobalState} {p : PDId}
    (hproc : gs.proc p = .skip) (hbody : RecvChoice (bodyOf prog p))
    (hcan : ¬ gs.quiet prog p) : ∃ c, gs.waits prog p c ∧ hasValue gs.chan c := by
  unfold GlobalState.quiet GlobalState.waits at *
  rw [GlobalState.invocation_of_skip hproc] at hcan ⊢
  exact hbody.canStep_iff.mp (not_not.mp hcan)

/-- **`ParkStable` at the head.** A PD whose invocation has ended, parked at
    a body that is a choice of unguarded receives, is park-stable. -/
theorem parkStable_of_skip {prog : Program} {gs : GlobalState} {p : PDId}
    (hproc : gs.proc p = .skip) (hbody : RecvChoice (bodyOf prog p)) : ParkStable prog gs p := by
  intro Γ' hquiet
  have h₁ : (gs.withChan Γ').invocation prog p = bodyOf prog p :=
    GlobalState.invocation_of_skip (gs := gs.withChan Γ') hproc
  unfold GlobalState.quiet GlobalState.waits at *
  rw [GlobalState.invocation_of_skip hproc] at hquiet ⊢
  rw [h₁]
  constructor
  · intro hnq
    obtain ⟨c, hw, hv⟩ := hbody.canStep_iff.mp (not_not.mp hnq)
    have hw₀ := (hbody.waitsOn_iff (σ' := gs.store p) (γ' := gs.chan) c).mp hw
    exact ⟨c, hw₀, fun hv₀ => hquiet (hbody.canStep_iff.mpr ⟨c, hw₀, hv₀⟩), hv⟩
  · exact fun _ c hw => (hbody.waitsOn_iff c).mp hw

/-- **A declared PD waits only on channels it is the receiver of**, in a
    well-formed system (`ChanUsageWf`, through the mentions' bound). -/
theorem waits_receiver {prog : Program} {gs : GlobalState} {p : PDId} {c : ChanId}
    (hwf : WellFormed prog) (hdf : DFInv prog gs) (hp : p ∈ prog.pds)
    (hw : gs.waits prog p c) : ∃ ch, prog.channels.lookup c = some ch ∧ ch.receiver = p := by
  have hb := (hdf.invocation_mentionsBounded hp).2 c (waitsOn_mentionsRecv _ c hw)
  obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
  rw [bodyOf_eq hpd] at hb
  exact (hwf.chanUsage p pd hpd).2 c hb

end CoreFi
