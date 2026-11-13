module

public import CoreFi.Microkit.Scheduler
public import CoreFi.Metatheory.DeadlockFree

/-!
# The park is sound: no wake-up is lost

`NoLostWakeup`: a parked PD has a notification pending on a channel it is
the receiver of, or it is quiet and its request stands on every channel it
waits on.

* `NoLostWakeup.boot`: it holds after the boot (`ParkState.boot`), where a
  value a constructor sent has notified its receiver.
* `NoLostWakeup.wake`: so a parked PD that can step can be woken.
* Every step keeps it, given the park's invariant: `ParkTr.noLostWakeup`, in
  `ParkInv.lean`, with `park_run` along a run.

Why a step keeps it. A parked PD is in its event loop, in a fresh run of its
body (HandlerLoop), which is receive-headed. So it can step exactly when a
head receive has a value (`value_of_skip`), what it waits on is fixed
(`waits_skip_iff`), and it waits only on channels it is the receiver of
(`waits_receiver`). Neither the store nor another buffer has a say.
-/

@[expose] public section

namespace CoreFi

open Cslib

-- ───────────────────────────────────────────────────────────────────
-- What a PD's enabledness reads
-- ───────────────────────────────────────────────────────────────────

-- ───────────────────────────────────────────────────────────────────
-- A PD in its event loop: what it waits on, and what enables it
-- ───────────────────────────────────────────────────────────────────

/-- **A declared PD waits only on channels it is the receiver of**, in a
    well-formed system (the bound on its channels, `MentionsBounded`). -/
theorem waits_receiver {prog : Program} {gs : GlobalState} {p : PDId} {c : ChanId}
    (hwf : WellFormed prog) (hdf : DFInv prog gs) (hp : p ∈ prog.pds)
    (hw : gs.waits prog p c) : ∃ ch, prog.channels.lookup c = some ch ∧ ch.receiver = p :=
  (hdf.invocation_mentionsBounded hwf hp).2 c (waitsOn_mentionsRecv _ c hw)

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

/-- In its event loop, a PD waits on the same channels, whatever the store
    and the buffers: its body's head receives are unguarded. -/
theorem waits_skip_iff {prog : Program} (hwf : WellFormed prog) {gs gs' : GlobalState} {p : PDId} {c : ChanId}
    (h : gs.proc p = .skip) (h' : gs'.proc p = .skip) :
    gs'.waits prog p c ↔ gs.waits prog p c := by
  unfold GlobalState.waits
  rw [GlobalState.invocation_of_skip h, GlobalState.invocation_of_skip h']
  rcases hwf.bodyOf_cases p with hb | hb
  · exact recvHeaded_waitsOn_iff _ hb c
  · rw [hb]; exact Iff.rfl

/-- A PD in its event loop is quiet, and waits on a channel, by its store and
    the buffers alone. -/
theorem GlobalState.quiet_waits_congr {prog : Program} {gs gs' : GlobalState} {p : PDId}
    (h : gs.proc p = .skip) (h' : gs'.proc p = .skip) (hs : gs'.store p = gs.store p)
    (hc : gs'.chan = gs.chan) :
    (gs'.quiet prog p ↔ gs.quiet prog p) ∧ (∀ c, gs'.waits prog p c ↔ gs.waits prog p c) := by
  unfold GlobalState.quiet GlobalState.waits
  rw [GlobalState.invocation_of_skip h, GlobalState.invocation_of_skip h', hs, hc]
  exact ⟨Iff.rfl, fun _ => Iff.rfl⟩

-- ───────────────────────────────────────────────────────────────────
-- No lost wake-up
-- ───────────────────────────────────────────────────────────────────

/-- **No lost wake-up.** A parked PD has a notification pending on a channel
    it is the receiver of, or it is quiet and its request stands on every
    channel it waits on. -/
def NoLostWakeup (prog : Program) (m : ParkState) : Prop :=
  ∀ p, m.awake p = false →
    (∃ c ch, m.pend c = true ∧ prog.channels.lookup c = some ch ∧ ch.receiver = p) ∨
    (m.gs.quiet prog p ∧ ∀ c, m.gs.waits prog p c → m.signalled c = false)

/-- **A parked PD that can step can be woken.** -/
theorem NoLostWakeup.wake {prog : Program} {env : FnEnv} {m : ParkState} {p : PDId}
    (inv : NoLostWakeup prog m) (hpark : m.awake p = false) (hcan : ¬ m.gs.quiet prog p) :
    ∃ m', ParkTr prog env m .τ m' ∧ m'.awake p = true ∧ m'.gs = m.gs := by
  rcases inv p hpark with ⟨c, ch, hpend, hch, hrecv⟩ | ⟨hq, _⟩
  · exact ⟨_, .wake hpark hpend hch hrecv, by simp, rfl⟩
  · exact absurd hq hcan

/-- **No wake-up is lost at the boot**, when a PD that can step has a value
    on a channel it waits on (`value_of_skip`) and waits only on channels it
    is the receiver of (`waits_receiver`). -/
theorem NoLostWakeup.boot {prog : Program} {gs₀ : GlobalState}
    (hvalue : ∀ p, ¬ gs₀.quiet prog p → ∃ c, gs₀.waits prog p c ∧ hasValue gs₀.chan c)
    (hrecv : ∀ p c, gs₀.waits prog p c →
      ∃ ch, prog.channels.lookup c = some ch ∧ ch.receiver = p) :
    NoLostWakeup prog (ParkState.boot gs₀) := by
  intro p _
  by_cases hq : gs₀.quiet prog p
  · refine .inr ⟨hq, fun c hw => ?_⟩
    by_contra h
    exact hq (canStep_of_waitsOn _ c hw (chanReady_iff.mp (by simpa [ParkState.boot] using h)))
  · obtain ⟨c, hw, hv⟩ := hvalue p hq
    obtain ⟨ch, hch, hr⟩ := hrecv p c hw
    exact .inl ⟨c, ch, chanReady_iff.mpr hv, hch, hr⟩

end CoreFi
