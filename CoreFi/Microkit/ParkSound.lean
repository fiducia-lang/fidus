import CoreFi.Microkit.ParkWf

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

namespace CoreFi

open Cslib

-- ───────────────────────────────────────────────────────────────────
-- A local step and the buffers
-- ───────────────────────────────────────────────────────────────────

/-- How a local step changes the buffers, by whether it is a send that goes
    in. -/
theorem localTr_sendsIn_cases {env : FnEnv} {N : ChanId → ℕ} {s s' : LocalState} {l : LocalLabel}
    (h : LocalTr env N s l s') :
    (sendsIn N s.view l.base = none ∧
      (s'.view = s.view ∨
        ∃ c v q', s.view.lookup c = some (v :: q') ∧ s'.view = s.view.insert c q')) ∨
    (∃ c v q, sendsIn N s.view l.base = some c ∧ s.view.lookup c = some q ∧
      s'.view = s.view.insert c (q ++ [v])) := by
  induction h with
  | divStep => exact .inl ⟨rfl, .inl rfl⟩
  | evtComp => exact .inl ⟨rfl, .inl rfl⟩
  | @evtSend c e k σ γ q hq hlt =>
    exact .inr ⟨c, e.eval σ γ, q, by simp [sendsIn, LocalLabel.base, hq, hlt], hq, rfl⟩
  | @evtLoss c e k σ γ q hq hfull =>
    exact .inl ⟨by simp [sendsIn, LocalLabel.base, hq, hfull], .inl rfl⟩
  | @evtRecv c x k σ γ v q' hq => exact .inl ⟨rfl, .inr ⟨c, v, q', hq, rfl⟩⟩
  | guardT _ _ ih => rw [gmerge_base]; exact ih
  | extL _ ih | extR _ ih | extDefaultL _ ih | extDefaultR _ ih | extDefault _ _ _ ih
  | seqStep _ ih | seqTerm _ _ ih | muUnfold _ ih => exact ih

/-- A send that goes in leaves a value in the buffer. -/
theorem localTr_sendsIn_hasValue {env : FnEnv} {N : ChanId → ℕ} {s s' : LocalState}
    {l : LocalLabel} {c : ChanId} (h : LocalTr env N s l s')
    (hin : sendsIn N s.view l.base = some c) : hasValue s'.view c := by
  rcases localTr_sendsIn_cases h with ⟨hnone, _⟩ | ⟨c₀, v, q, hsome, _, hview⟩
  · rw [hnone] at hin; cases hin
  · obtain rfl : c₀ = c := Option.some.inj (hsome.symm.trans hin)
    rw [hview]
    cases q <;> simp [hasValue]

/-- A buffer gets its first value only by a send that goes in. -/
theorem localTr_fills {env : FnEnv} {N : ChanId → ℕ} {s s' : LocalState} {l : LocalLabel}
    {c : ChanId} (h : LocalTr env N s l s') (hno : ¬ hasValue s.view c)
    (hyes : hasValue s'.view c) : sendsIn N s.view l.base = some c := by
  have keep : ∀ {c₀ : ChanId} {q : List Val}, c ≠ c₀ → s'.view = s.view.insert c₀ q → False :=
    fun hc hview => by
      rw [hview] at hyes
      obtain ⟨v, q', h'⟩ := hyes
      exact hno ⟨v, q', by rwa [Finmap.lookup_insert_of_ne _ hc] at h'⟩
  rcases localTr_sendsIn_cases h with ⟨_, hview | ⟨c₀, v, q', hq, hview⟩⟩ |
    ⟨c₀, v, q, hsome, _, hview⟩
  · rw [hview] at hyes; exact absurd hyes hno
  · by_cases hc : c = c₀
    · subst hc; exact absurd ⟨v, q', hq⟩ hno
    · exact (keep hc hview).elim
  · by_cases hc : c = c₀
    · subst hc; exact hsome
    · exact (keep hc hview).elim

-- ───────────────────────────────────────────────────────────────────
-- What a PD's enabledness reads
-- ───────────────────────────────────────────────────────────────────

/-- The invocation reads `p`'s process and store, and the buffers. -/
theorem GlobalState.invocation_congr {prog : Program} {gs gs' : GlobalState} {p : PDId}
    (hp : gs'.proc p = gs.proc p) (hs : gs'.store p = gs.store p) (hc : gs'.chan = gs.chan) :
    gs'.invocation prog p = gs.invocation prog p := by
  by_cases ht : terminated prog.capacity (gs.store p) gs.chan (gs.proc p)
  · rw [gs.invocation_of_terminated ht, gs'.invocation_of_terminated (by rwa [hp, hs, hc])]
  · rw [gs.invocation_of_not_terminated ht,
      gs'.invocation_of_not_terminated (by rwa [hp, hs, hc]), hp]

/-- Another PD's local step leaves `p`'s process and store; `quiet` and
    `waits` then read the step's buffers. -/
theorem GlobalState.quiet_setLocalFrom_ne {prog : Program} (gs : GlobalState) {p p₀ : PDId}
    (sp' : LocalState) (hne : p ≠ p₀) :
    (gs.setLocalFrom p₀ sp').quiet prog p ↔ (gs.withChan sp'.view).quiet prog p := by
  have hp : (gs.setLocalFrom p₀ sp').proc p = gs.proc p := by simp [GlobalState.setLocalFrom, hne]
  have hs : (gs.setLocalFrom p₀ sp').store p = gs.store p := by
    simp [GlobalState.setLocalFrom, hne]
  unfold GlobalState.quiet
  rw [GlobalState.invocation_congr (gs := gs.withChan sp'.view) hp hs rfl, hs]
  rfl

theorem GlobalState.waits_setLocalFrom_ne {prog : Program} (gs : GlobalState) {p p₀ : PDId}
    (sp' : LocalState) (hne : p ≠ p₀) (c : ChanId) :
    (gs.setLocalFrom p₀ sp').waits prog p c ↔ (gs.withChan sp'.view).waits prog p c := by
  have hp : (gs.setLocalFrom p₀ sp').proc p = gs.proc p := by simp [GlobalState.setLocalFrom, hne]
  have hs : (gs.setLocalFrom p₀ sp').store p = gs.store p := by
    simp [GlobalState.setLocalFrom, hne]
  unfold GlobalState.waits
  rw [GlobalState.invocation_congr (gs := gs.withChan sp'.view) hp hs rfl, hs]
  rfl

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

theorem chanReady_iff {Γ : ChanState} {c : ChanId} : chanReady Γ c = true ↔ hasValue Γ c := by
  unfold chanReady hasValue
  rcases Γ.lookup c with _ | (_ | ⟨v, q⟩) <;> simp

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
  | @ileave p₀ l sp' hawake hstep =>
    intro p hp
    have hp' : m.awake p = false := hp
    have hne : p ≠ p₀ := by rintro rfl; rw [hawake] at hp'; cases hp'
    rcases inv p hp' with ⟨c, ch, hpend, hch, hrecv⟩ | ⟨hquiet, hsig⟩
    · exact .inl ⟨c, ch, by simp [pendAfter, hpend], hch, hrecv⟩
    · obtain ⟨hen, hkeep⟩ := hwf.stable p hp' sp'.view hquiet
      by_cases hq' : (m.gs.withChan sp'.view).quiet prog p
      · -- Still quiet: it waits on nothing new, and no request of its was taken.
        refine .inr ⟨(m.gs.quiet_setLocalFrom_ne sp' hne).mpr hq', fun c hc => ?_⟩
        have hc' := (m.gs.waits_setLocalFrom_ne sp' hne c).mp hc
        have hin : sendsIn prog.capacity m.gs.chan l.base ≠ some c := fun hin =>
          hq' (canStep_of_waitsOn _ c hc' (localTr_sendsIn_hasValue hstep hin))
        simp [signalledAfter, hsig c (hkeep hq' c hc'), hin]
      · -- Enabled: by a value on a channel it waits on, and that send notified.
        obtain ⟨c, hc, hno, hyes⟩ := hen hq'
        obtain ⟨ch, hch, hrecv⟩ := hwf.receives p c hp' hc
        have hin : sendsIn prog.capacity m.gs.chan l.base = some c := localTr_fills hstep hno hyes
        exact .inl ⟨c, ch, by simp [pendAfter, hin, hsig c hc], hch, hrecv⟩
  | @park p₀ signalled' hawake hquiet hreq hkeep =>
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
