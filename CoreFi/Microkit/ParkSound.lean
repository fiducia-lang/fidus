module

public import CoreFi.Microkit.ParkWf

/-!
# The park is sound: no wake-up is lost

`NoLostWakeup`: a parked PD has a notification pending on a channel it is
the receiver of, or it is quiet and its request stands on every channel it
waits on.

* `NoLostWakeup.boot`: it holds after the boot (`ParkState.boot`), where a
  value a constructor sent has notified its receiver.
* `ParkTr.noLostWakeup`, `noLostWakeup_run`: every step keeps it, and so a
  run, given `ParkWf`.
* `NoLostWakeup.wake`: so a parked PD that can step can be woken.
-/

@[expose] public section

namespace CoreFi

open Cslib

-- ───────────────────────────────────────────────────────────────────
-- What a PD's enabledness reads
-- ───────────────────────────────────────────────────────────────────

/-- Another PD's step leaves a PD in its event loop there, with its store;
    `quiet` then reads the step's buffers. -/
theorem GlobalState.quiet_step_ne {prog : Program} (gs : GlobalState) {p p₀ : PDId}
    (sp' : LocalState) (hne : p ≠ p₀) (hskip : gs.proc p = .skip) :
    ((gs.setLocalFrom p₀ sp').settle prog).quiet prog p ↔
      (gs.withChan sp'.view).quiet prog p := by
  have hp : ((gs.setLocalFrom p₀ sp').settle prog).proc p = .skip :=
    GlobalState.settle_proc_of_skip (by rw [gs.setLocalFrom_proc_ne sp' hne]; exact hskip)
  have hs : (gs.setLocalFrom p₀ sp').store p = gs.store p := by
    simp [GlobalState.setLocalFrom, hne]
  unfold GlobalState.quiet
  rw [GlobalState.invocation_of_skip hp,
    GlobalState.invocation_of_skip (gs := gs.withChan sp'.view) hskip]
  show ¬ canStep _ ((gs.setLocalFrom p₀ sp').store p) sp'.view _ ↔ _
  rw [hs]
  rfl

theorem GlobalState.waits_step_ne {prog : Program} (gs : GlobalState) {p p₀ : PDId}
    (sp' : LocalState) (hne : p ≠ p₀) (hskip : gs.proc p = .skip) (c : ChanId) :
    ((gs.setLocalFrom p₀ sp').settle prog).waits prog p c ↔
      (gs.withChan sp'.view).waits prog p c := by
  have hp : ((gs.setLocalFrom p₀ sp').settle prog).proc p = .skip :=
    GlobalState.settle_proc_of_skip (by rw [gs.setLocalFrom_proc_ne sp' hne]; exact hskip)
  have hs : (gs.setLocalFrom p₀ sp').store p = gs.store p := by
    simp [GlobalState.setLocalFrom, hne]
  unfold GlobalState.waits
  rw [GlobalState.invocation_of_skip hp,
    GlobalState.invocation_of_skip (gs := gs.withChan sp'.view) hskip]
  show waitsOn _ ((gs.setLocalFrom p₀ sp').store p) sp'.view _ c ↔ _
  rw [hs]
  rfl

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

/-- **Every step keeps the invariant.** -/
theorem ParkTr.noLostWakeup {prog : Program} {env : FnEnv} {m m' : ParkState} {μ : ParkLabel}
    (h : ParkTr prog env m μ m') (hwf : ParkWf prog m) (inv : NoLostWakeup prog m) :
    NoLostWakeup prog m' := by
  cases h with
  | @ileave p₀ l sp' hawake _ hstep =>
    intro p hp
    have hp' : m.awake p = false := hp
    have hne : p ≠ p₀ := by rintro rfl; rw [hawake] at hp'; cases hp'
    rcases inv p hp' with ⟨c, ch, hpend, hch, hrecv⟩ | ⟨hquiet, hsig⟩
    · exact .inl ⟨c, ch, by simp [pendAfter, hpend], hch, hrecv⟩
    · obtain ⟨hen, hkeep⟩ := hwf.stable p hp' sp'.view hquiet
      by_cases hq' : (m.gs.withChan sp'.view).quiet prog p
      · -- Still quiet: it waits on nothing new, and no request of its was taken.
        refine .inr ⟨(m.gs.quiet_step_ne sp' hne (hwf.ended p hp')).mpr hq', fun c hc => ?_⟩
        have hc' := (m.gs.waits_step_ne sp' hne (hwf.ended p hp') c).mp hc
        have hin : sendsIn prog.capacity m.gs.chan l.base ≠ some c := fun hin =>
          hq' (canStep_of_waitsOn _ c hc' (localTr_sendsIn_hasValue hstep hin))
        simp [signalledAfter, hsig c (hkeep hq' c hc'), hin]
      · -- Enabled: by a value on a channel it waits on, and that send notified.
        obtain ⟨c, hc, hno, hyes⟩ := hen hq'
        obtain ⟨ch, hch, hrecv⟩ := hwf.receives p c hp' hc
        have hin : sendsIn prog.capacity m.gs.chan l.base = some c := localTr_fills hstep hno hyes
        exact .inl ⟨c, ch, by simp [pendAfter, hin, hsig c hc], hch, hrecv⟩
  | @gSync c₀ ch₀ v ss' sr' hch hkind hΓ hne hready hawake hfree hidle hs hr =>
    -- The receiver is woken and the sender is awake; every other PD keeps its
    -- process and store, and the buffers stay as they are.
    intro p hp
    have hpr : p ≠ ch₀.receiver := by rintro rfl; simp at hp
    have hp' : m.awake p = false := by simpa [Function.update_of_ne hpr] using hp
    have hps : p ≠ ch₀.sender := by rintro rfl; rw [hawake] at hp'; cases hp'
    have hskip := hwf.ended p hp'
    have hcongr := GlobalState.quiet_waits_congr (prog := prog)
      (gs' := ((m.gs.setLocalFrom ch₀.sender ss').setLocalFrom ch₀.receiver sr').settle prog)
      hskip
      (GlobalState.settle_proc_of_skip (by
        rw [GlobalState.setLocalFrom_proc_ne _ sr' hpr, m.gs.setLocalFrom_proc_ne ss' hps]
        exact hskip))
      (by simp [GlobalState.setLocalFrom, hpr, hps])
      (show sr'.view = m.gs.chan from hr.view_eq)
    rcases inv p hp' with hpend | ⟨hq, hsig⟩
    · exact .inl hpend
    · exact .inr ⟨hcongr.1.mpr hq, fun c hc => hsig c ((hcongr.2 c).mp hc)⟩
  | @park p₀ signalled' hawake _ _ hquiet hreq hkeep =>
    intro p hp
    by_cases hpp : p = p₀
    · subst hpp
      exact .inr ⟨hquiet, hreq⟩
    · have hp' : m.awake p = false := by simpa [Function.update_of_ne hpp] using hp
      rcases inv p hp' with hpend | ⟨hq, hsig⟩
      · exact .inl hpend
      · refine .inr ⟨hq, fun c hc => ?_⟩
        by_cases hc₀ : m.gs.waits prog p₀ c
        · exact hreq c hc₀
        · exact (hkeep c hc₀).trans (hsig c hc)
  | @wake p₀ c₀ ch₀ hawake hpend hch hrecv =>
    intro p hp
    have hpp : p ≠ p₀ := by rintro rfl; simp at hp
    have hp' : m.awake p = false := by simpa [Function.update_of_ne hpp] using hp
    rcases inv p hp' with ⟨c, ch, hpc, hchc, hrc⟩ | hright
    · have hcc : c ≠ c₀ := by
        rintro rfl
        obtain rfl := Option.some.inj (hch.symm.trans hchc)
        exact hpp (hrc.symm.trans hrecv)
      exact .inl ⟨c, ch, by simpa [Function.update_of_ne hcc] using hpc, hchc, hrc⟩
    · exact .inr hright
  | reply => exact inv

/-- **No lost wake-up along a run**, on which `ParkWf` holds: `P` is any
    property the steps keep that gives it. -/
theorem noLostWakeup_run {prog : Program} {env : FnEnv} {P : ParkState → Prop}
    (hstep : ∀ m μ m', P m → ParkTr prog env m μ m' → P m')
    (hwf : ∀ m, P m → ParkWf prog m) {m₀ m : ParkState} {μs : List ParkLabel}
    (hrun : (parkLTS prog env).MTr m₀ μs m) (h₀ : P m₀) (inv₀ : NoLostWakeup prog m₀) :
    NoLostWakeup prog m := by
  induction hrun with
  | refl => exact inv₀
  | stepL htr _ ih =>
    exact ih (hstep _ _ _ h₀ htr) (ParkTr.noLostWakeup htr (hwf _ h₀) inv₀)

end CoreFi
