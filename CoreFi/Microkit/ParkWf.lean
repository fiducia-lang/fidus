module

public import CoreFi.Microkit.Scheduler
public import CoreFi.Metatheory.DeadlockFree

/-!
# What the park asks

Of a configuration (`ParkWf`), for no wake-up to be lost (`ParkSound.lean`):

* `ended`: a parked PD is in its event loop, its residual `Skip`.
* `ParkStable`: a parked PD is enabled only by a value arriving on a channel
  it waits on, and comes to wait on nothing new.
* A PD waits only on channels it is the receiver of. `waits_receiver`: a
  declared PD of a well-formed system does.

The second follows from the first: a PD in its event loop is in a fresh run
of its body (HandlerLoop), which is receive-headed, so it can step exactly
when a head receive has a value, and what it waits on is fixed
(`parkStable_of_skip`). Neither the store nor another buffer has a say: a
run that is over is not tested again.
-/

@[expose] public section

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

/-- What the park asks of a configuration: its parked PDs are in their event
    loop, park-stable, and wait only on channels they are the receivers of. -/
structure ParkWf (prog : Program) (m : ParkState) : Prop where
  ended : ∀ p, m.awake p = false → m.gs.proc p = .skip
  stable : ∀ p, m.awake p = false → ParkStable prog m.gs p
  receives : ∀ p c, m.awake p = false → m.gs.waits prog p c →
    ∃ ch, prog.channels.lookup c = some ch ∧ ch.receiver = p

/-- **A declared PD waits only on channels it is the receiver of**, in a
    well-formed system (the bound on its channels, `MentionsBounded`). -/
theorem waits_receiver {prog : Program} {gs : GlobalState} {p : PDId} {c : ChanId}
    (hwf : WellFormed prog) (hdf : DFInv prog gs) (hp : p ∈ prog.pds)
    (hw : gs.waits prog p c) : ∃ ch, prog.channels.lookup c = some ch ∧ ch.receiver = p :=
  (hdf.invocation_mentionsBounded hwf hp).2 c (waitsOn_mentionsRecv _ c hw)

-- ───────────────────────────────────────────────────────────────────
-- At the head
-- ───────────────────────────────────────────────────────────────────

/-- A receive-headed term that can step has a value on a channel it waits
    on. -/
theorem recvHeaded_value {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView} :
    ∀ ρ : Proc, recvHeaded ρ → canStep N σ γ ρ → ∃ c, waitsOn N σ γ ρ c ∧ hasValue γ c
  | .evtPfx (.recv c _) _, _, hc => ⟨c, rfl, hc⟩
  | .extChoice ρ₁ ρ₂, hr, hc => by
      rcases hc with hc | hc
      · obtain ⟨c, hw, hv⟩ := recvHeaded_value ρ₁ hr.1 hc
        exact ⟨c, Or.inl hw, hv⟩
      · obtain ⟨c, hw, hv⟩ := recvHeaded_value ρ₂ hr.2 hc
        exact ⟨c, Or.inr hw, hv⟩
  | .seq ρ₁ ρ₂, hr, hc => by
      rcases hc with hc | ⟨ht, -⟩
      · obtain ⟨c, hw, hv⟩ := recvHeaded_value ρ₁ hr hc
        exact ⟨c, Or.inl hw, hv⟩
      · exact absurd ht (recvHeaded_not_terminated ρ₁ hr)
  | .mu _ ρ, hr, hc => recvHeaded_value ρ hr hc
  | .skip, hr, _ | .div, hr, _ | .rvar _, hr, _ => hr.elim
  | .evtPfx (.comp _ _) _, hr, _ => hr.elim
  | .evtPfx (.send _ _) _, hr, _ => hr.elim
  | .guard _ _, hr, _ => hr.elim

/-- What a receive-headed term waits on does not depend on the store or the
    buffers: its head receives are unguarded. -/
theorem recvHeaded_waitsOn_iff {N : ChanId → ℕ} {σ σ' : LocalStore} {γ γ' : ChanView} :
    ∀ ρ : Proc, recvHeaded ρ → ∀ c, waitsOn N σ γ ρ c ↔ waitsOn N σ' γ' ρ c
  | .evtPfx (.recv _ _) _, _, _ => Iff.rfl
  | .extChoice ρ₁ ρ₂, hr, c =>
      or_congr (recvHeaded_waitsOn_iff ρ₁ hr.1 c) (recvHeaded_waitsOn_iff ρ₂ hr.2 c)
  | .seq ρ₁ ρ₂, hr, c => by
      constructor
      · rintro (hw | ⟨ht, -⟩)
        · exact Or.inl ((recvHeaded_waitsOn_iff ρ₁ hr c).mp hw)
        · exact absurd ht (recvHeaded_not_terminated ρ₁ hr)
      · rintro (hw | ⟨ht, -⟩)
        · exact Or.inl ((recvHeaded_waitsOn_iff ρ₁ hr c).mpr hw)
        · exact absurd ht (recvHeaded_not_terminated ρ₁ hr)
  | .mu _ ρ, hr, c => recvHeaded_waitsOn_iff ρ hr c
  | .skip, hr, _ | .div, hr, _ | .rvar _, hr, _ => hr.elim
  | .evtPfx (.comp _ _) _, hr, _ => hr.elim
  | .evtPfx (.send _ _) _, hr, _ => hr.elim
  | .guard _ _, hr, _ => hr.elim

/-- In its event loop, at a receive-headed body, a PD that can step has a
    value on a channel it waits on. -/
theorem value_of_skip {prog : Program} {gs : GlobalState} {p : PDId}
    (hproc : gs.proc p = .skip) (hbody : recvHeaded (bodyOf prog p))
    (hcan : ¬ gs.quiet prog p) : ∃ c, gs.waits prog p c ∧ hasValue gs.chan c := by
  unfold GlobalState.quiet GlobalState.waits at *
  rw [GlobalState.invocation_of_skip hproc] at hcan ⊢
  exact recvHeaded_value _ hbody (not_not.mp hcan)

/-- The same of any PD of a well-formed program: an undeclared PD's body is
    `Skip`, which cannot step. -/
theorem value_of_skip_wf {prog : Program} (hwf : WellFormed prog) {gs : GlobalState} {p : PDId}
    (hproc : gs.proc p = .skip) (hcan : ¬ gs.quiet prog p) :
    ∃ c, gs.waits prog p c ∧ hasValue gs.chan c := by
  rcases hwf.bodyOf_cases p with hb | hb
  · exact value_of_skip hproc hb hcan
  · exact absurd (by
      show ¬ canStep _ _ _ (gs.invocation prog p)
      rw [GlobalState.invocation_of_skip hproc, hb]; exact id) hcan

/-- **`ParkStable` in the event loop.** A PD at `Skip` whose body is
    receive-headed is park-stable. -/
theorem parkStable_of_skip {prog : Program} {gs : GlobalState} {p : PDId}
    (hproc : gs.proc p = .skip) (hbody : recvHeaded (bodyOf prog p)) : ParkStable prog gs p := by
  intro Γ' hquiet
  have h₁ : (gs.withChan Γ').invocation prog p = bodyOf prog p :=
    GlobalState.invocation_of_skip (gs := gs.withChan Γ') hproc
  unfold GlobalState.quiet GlobalState.waits at *
  rw [GlobalState.invocation_of_skip hproc] at hquiet ⊢
  rw [h₁]
  constructor
  · intro hnq
    obtain ⟨c, hw, hv⟩ := recvHeaded_value _ hbody (not_not.mp hnq)
    have hw₀ := (recvHeaded_waitsOn_iff (σ' := gs.store p) (γ' := gs.chan) _ hbody c).mp hw
    exact ⟨c, hw₀, fun hv₀ => hquiet (canStep_of_waitsOn _ c hw₀ hv₀), hv⟩
  · exact fun _ c hw => (recvHeaded_waitsOn_iff _ hbody c).mp hw

/-- A PD at `Skip` whose body is `Skip` (an undeclared one) is park-stable:
    it never steps and waits on nothing. -/
theorem parkStable_of_skip_body {prog : Program} {gs : GlobalState} {p : PDId}
    (hproc : gs.proc p = .skip) (hbody : bodyOf prog p = .skip) : ParkStable prog gs p := by
  intro Γ' _
  have h₁ : (gs.withChan Γ').invocation prog p = .skip := by
    rw [GlobalState.invocation_of_skip (gs := gs.withChan Γ') hproc, hbody]
  unfold GlobalState.quiet GlobalState.waits
  rw [h₁]
  exact ⟨fun hnq => absurd (fun h => h) hnq, fun _ _ hw => hw.elim⟩

end CoreFi
