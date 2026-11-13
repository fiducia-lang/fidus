module

public import CoreFi.Ring.MachineWake

/-!
# A parked PD that can step is woken

`boot_no_lost_wakeup` leaves a parked PD that the glts lets step with a ring
that owes it a notification: one already pending, or one its sender is on its
way to raise. **The sender gets there** (`boot_wakes`). From every state the
machine reaches from the boot, a run of internal steps runs the parked PD
again, and leaves the glts's configuration as it was: the rest of the
sender's `fi_send` (swapping the signal word, notifying), then the wake.

What it rests on (`SendInv`): a sender in a send runs, and is in no other
channel operation. The park asks for a PD in no channel operation, and a PD
starts a channel operation only when free of the others.
-/

@[expose] public section

namespace CoreFi.Ring

open Cslib

variable {prog : Program} {env : FnEnv}

theorem ringSender_unique {c : ChanId} {p q : PDId} (hp : prog.ringSender c p)
    (hq : prog.ringSender c q) : p = q := by
  obtain ⟨ch, hch, -, rfl⟩ := hp
  obtain ⟨ch', hch', -, rfl⟩ := hq
  rw [hch] at hch'
  cases hch'
  rfl

-- ───────────────────────────────────────────────────────────────────
-- A sender in a send
-- ───────────────────────────────────────────────────────────────────

/-- **A sender in a send runs, free of every other channel operation.** -/
def SendInv (prog : Program) (m : Machine) : Prop :=
  ∀ c p, prog.ringSender c p → (m.rings c).spc ≠ .idle →
    m.awake p = true ∧ m.freeToSend prog p c

/-- An operation reads only its ring's pcs. -/
private theorem busyOn_congr {m m' : Machine} {q : PDId} {c : ChanId}
    (hs : (m'.rings c).spc = (m.rings c).spc) (hr : (m'.rings c).rpc = (m.rings c).rpc) :
    m'.busyOn prog q c ↔ m.busyOn prog q c := by
  simp [Machine.busyOn, hs, hr]

/-- A step that leaves every ring's pcs, and puts to sleep only PDs in no
    channel operation, keeps the invariant. -/
private theorem sendInv_of_pcs {m m' : Machine} (hinv : SendInv prog m)
    (hs : ∀ c, (m'.rings c).spc = (m.rings c).spc) (hr : ∀ c, (m'.rings c).rpc = (m.rings c).rpc)
    (hawake : ∀ q, m.awake q = true → m'.awake q = true ∨ m.idle prog q) : SendInv prog m' := by
  intro c q hq hspc'
  have hspc : (m.rings c).spc ≠ .idle := by rwa [hs c] at hspc'
  obtain ⟨ha, hf⟩ := hinv c q hq hspc
  refine ⟨?_, fun c' hc' hb => hf.1 c' hc' ((busyOn_congr (hs c') (hr c')).mp hb),
    fun hrr => (hr c).trans (hf.2 hrr)⟩
  rcases hawake q ha with h | hidle
  · exact h
  · exact absurd (.inl ⟨hq, hspc⟩) (hidle c)

/-- A step of the sender of `c₀`, free to send on it, that leaves every other
    ring, the receiver's pc and the sleep, keeps the invariant. -/
private theorem sendInv_of_sender {m m' : Machine} {c₀ : ChanId} {p₀ : PDId}
    (hinv : SendInv prog m) (hs₀ : prog.ringSender c₀ p₀) (hawake₀ : m.awake p₀ = true)
    (hfree : m.freeToSend prog p₀ c₀) (hrings : ∀ c, c ≠ c₀ → m'.rings c = m.rings c)
    (hrpc : (m'.rings c₀).rpc = (m.rings c₀).rpc) (hawake : m'.awake = m.awake) :
    SendInv prog m' := by
  intro c q hq hspc'
  rw [hawake]
  by_cases hc : c = c₀
  · subst hc
    obtain rfl := ringSender_unique hs₀ hq
    refine ⟨hawake₀, fun c' hc' hb => hfree.1 c' hc' ?_, fun hrr => hrpc.trans (hfree.2 hrr)⟩
    exact (busyOn_congr (by rw [hrings c' hc']) (by rw [hrings c' hc'])).mp hb
  · have hspc : (m.rings c).spc ≠ .idle := by rwa [hrings c hc] at hspc'
    obtain ⟨ha, hf⟩ := hinv c q hq hspc
    by_cases hqp : q = p₀
    · subst hqp
      exact absurd (.inl ⟨hq, hspc⟩) (hfree.1 c hc)
    refine ⟨ha, fun c' hc' hb => hf.1 c' hc' ?_, fun hrr => by rw [hrings c hc]; exact hf.2 hrr⟩
    by_cases hc'₀ : c' = c₀
    · subst hc'₀
      rcases hb with ⟨hs', -⟩ | ⟨hr', hne⟩
      · exact absurd (ringSender_unique hs' hs₀) hqp
      · exact .inr ⟨hr', by rwa [hrpc] at hne⟩
    · exact (busyOn_congr (by rw [hrings c' hc'₀]) (by rw [hrings c' hc'₀])).mp hb

/-- A step of the receiver of `c₀`, free to receive on it, that leaves every
    other ring, the sender's pc and the sleep, keeps the invariant. -/
private theorem sendInv_of_receiver {m m' : Machine} {c₀ : ChanId} {p₀ : PDId}
    (hinv : SendInv prog m) (hr₀ : prog.ringReceiver c₀ p₀) (hfree : m.freeToRecv prog p₀ c₀)
    (hrings : ∀ c, c ≠ c₀ → m'.rings c = m.rings c)
    (hspc₀ : (m'.rings c₀).spc = (m.rings c₀).spc) (hawake : m'.awake = m.awake) :
    SendInv prog m' := by
  intro c q hq hspc'
  have hspc : (m.rings c).spc ≠ .idle := by
    by_cases hc : c = c₀
    · subst hc; rwa [hspc₀] at hspc'
    · rwa [hrings c hc] at hspc'
  obtain ⟨ha, hf⟩ := hinv c q hq hspc
  rw [hawake]
  refine ⟨ha, fun c' hc' hb => hf.1 c' hc' ?_, fun hrr => ?_⟩
  · by_cases hc'₀ : c' = c₀
    · subst hc'₀
      rcases hb with ⟨hs', hne⟩ | ⟨hr', -⟩
      · exact .inl ⟨hs', by rwa [hspc₀] at hne⟩
      · obtain rfl := Program.ringReceiver_unique hr₀ hr'
        exact absurd (.inl ⟨hq, hspc⟩) (hfree.1 c (Ne.symm hc'))
    · exact (busyOn_congr (by rw [hrings c' hc'₀]) (by rw [hrings c' hc'₀])).mp hb
  · by_cases hc : c = c₀
    · subst hc
      obtain rfl := Program.ringReceiver_unique hr₀ hrr
      exact absurd (hfree.2 hq) hspc
    · rw [hrings c hc]
      exact hf.2 hrr

/-- **Every step of the machine keeps the invariant.** -/
theorem MachineTr.sendInv {m m' : Machine} {μ : ParkLabel} (h : MachineTr prog env m μ m')
    (hinv : SendInv prog m) : SendInv prog m' := by
  cases h with
  | comp hawake _ _ _ =>
    exact sendInv_of_pcs hinv (fun _ => rfl) (fun _ => rfl) (fun _ h => .inl h)
  | @send p₀ c₀ r hs hawake hfree _ hrpc _ _ =>
    exact sendInv_of_sender hinv hs hawake hfree (fun c hc => by simp [Machine.setRing, hc])
      (by simpa [Machine.setRing] using hrpc) rfl
  | @loss p₀ c₀ v r l sp' hs hawake hidle hstep _ _ =>
    have hfree : m.freeToSend prog p₀ c₀ :=
      ⟨fun c' _ => hidle c', fun hrr => by
        by_contra hne
        exact hidle c₀ (.inr ⟨hrr, hne⟩)⟩
    exact sendInv_of_sender hinv hs hawake hfree (fun c hc => by simp [Machine.setRing, hc])
      (by cases hstep; simp [Machine.setRing]) rfl
  | @publish p₀ c₀ v r l sp' hs hawake hfree hstep _ _ =>
    exact sendInv_of_sender hinv hs hawake hfree (fun c hc => by simp [Machine.setRing, hc])
      (by cases hstep; simp [Machine.setRing]) rfl
  | @recv p₀ c₀ μ r hr _ hfree _ _ hspc _ _ =>
    exact sendInv_of_receiver hinv hr hfree (fun c hc => by simp [Machine.setRing, hc])
      (by simpa [Machine.setRing] using hspc) rfl
  | @take p₀ c₀ v r l sp' hr _ hfree hstep _ _ =>
    exact sendInv_of_receiver hinv hr hfree (fun c hc => by simp [Machine.setRing, hc])
      (by cases hstep; simp [Machine.setRing]) rfl
  | @park p₀ _ hidle _ _ =>
    refine sendInv_of_pcs hinv
      (fun c => by by_cases hcp : prog.ringReceiver c p₀ <;> simp [Machine.parkPD, hcp])
      (fun c => by by_cases hcp : prog.ringReceiver c p₀ <;> simp [Machine.parkPD, hcp])
      (fun q hq => ?_)
    by_cases hqp : q = p₀
    · subst hqp
      exact .inr hidle
    · exact .inl (by simp [Machine.parkPD, hqp, hq])
  | @wake p₀ c₀ _ _ _ =>
    refine sendInv_of_pcs hinv
      (fun c => ?_) (fun c => ?_) (fun q hq => .inl ?_)
    · by_cases hc : c = c₀
      · subst hc; simp [Machine.wakePD]
      · by_cases hcp : prog.ringReceiver c p₀ <;> simp [Machine.wakePD, hc, hcp]
    · by_cases hc : c = c₀
      · subst hc; simp [Machine.wakePD]
      · by_cases hcp : prog.ringReceiver c p₀ <;> simp [Machine.wakePD, hc, hcp]
    · by_cases hqp : q = p₀
      · subst hqp; simp [Machine.wakePD]
      · simp [Machine.wakePD, hqp, hq]

/-- At the boot no PD is in a send. -/
theorem sendInv_boot (gs₀ : GlobalState) : SendInv prog (Machine.boot gs₀) :=
  fun _ _ _ h => absurd (by simp [Machine.boot, bootRing, ringAfter, Ends.init]) h

/-- **Along a run of the machine** both invariants hold. -/
theorem machine_run_sendInv (hwf : WellFormed prog) {m₀ m : Machine} {μs : List ParkLabel}
    (hrun : (machineLTS prog env).MTr m₀ μs m) (h₀ : WInv prog m₀) (hs₀ : SendInv prog m₀) :
    WInv prog m ∧ SendInv prog m := by
  induction hrun with
  | refl => exact ⟨h₀, hs₀⟩
  | stepL htr _ ih => exact ih (MachineTr.winv hwf htr h₀) (MachineTr.sendInv htr hs₀)

-- ───────────────────────────────────────────────────────────────────
-- The wake
-- ───────────────────────────────────────────────────────────────────

/-- A notification about to be raised is raised, and wakes its parked
    receiver. -/
private theorem notify_wakes {m : Machine} {p : PDId} {c : ChanId} (hs : SendInv prog m)
    (hpark : m.awake p = false) (hr : prog.ringReceiver c p)
    (hnotify : (m.rings c).spc = .notify) :
    ∃ m', (machineLTS prog env).τSTr m m' ∧ m'.gs = m.gs ∧ m'.awake p = true := by
  obtain ⟨ch, hch, hk, rfl⟩ := hr
  have hsend : prog.ringSender c ch.sender := ⟨ch, hch, hk, rfl⟩
  obtain ⟨hawake, hfree⟩ := hs c ch.sender hsend (by simp [hnotify])
  have h₁ : MachineTr prog env m .τ
      (m.setRing c { (m.rings c) with pend := true, spc := .idle }) :=
    .send hsend hawake hfree (.notify hnotify) rfl rfl (fun h => by rw [hnotify] at h; cases h)
  have h₂ := MachineTr.wake (env := env) (c := c)
    (m := m.setRing c { (m.rings c) with pend := true, spc := .idle })
    (by simpa [Machine.setRing] using hpark) ⟨ch, hch, hk, rfl⟩ (by simp [Machine.setRing])
  exact ⟨_, .head h₁ (.single h₂), rfl, by simp [Machine.wakePD]⟩

/-- **What a ring owes is delivered.** A parked PD whose ring owes it a
    notification is run again by internal steps that leave the glts's
    configuration as it was. -/
theorem owed_wakes {m : Machine} {p : PDId} {c : ChanId} (hs : SendInv prog m)
    (hpark : m.awake p = false) (hr : prog.ringReceiver c p) (howed : Owed (m.rings c)) :
    ∃ m', (machineLTS prog env).τSTr m m' ∧ m'.gs = m.gs ∧ m'.awake p = true := by
  rcases howed with hpend | hnotify | ⟨hreq, hsig⟩
  · exact ⟨_, .single (MachineTr.wake hpark hr hpend), rfl, by simp [Machine.wakePD]⟩
  · exact notify_wakes hs hpark hr hnotify
  · obtain ⟨ch, hch, hk, hrecv⟩ := hr
    have hsend : prog.ringSender c ch.sender := ⟨ch, hch, hk, rfl⟩
    obtain ⟨hawake, hfree⟩ := hs c ch.sender hsend (by simp [hreq])
    have h₁ : MachineTr prog env m .τ
        (m.setRing c { (m.rings c) with signalled := true, spc := .notify }) :=
      .send hsend hawake hfree (.required hreq hsig) rfl rfl
        (fun h => by rw [hreq] at h; cases h)
    obtain ⟨m', hrun, hgs, ha⟩ := notify_wakes (h₁.sendInv hs)
      (by simpa [Machine.setRing] using hpark) ⟨ch, hch, hk, hrecv⟩ (by simp [Machine.setRing])
    exact ⟨m', .head h₁ hrun, hgs, ha⟩

/-- **A parked PD that can step is woken, from the boot.** In every state the
    machine reaches from the boot, a parked PD that the glts lets step is run
    again by internal steps — the rest of a sender's `fi_send`, then the
    wake — that leave the glts's configuration as it was. -/
theorem boot_wakes {gs₀ : GlobalState} (hwf : WellFormed prog) (hboot : Boot prog env gs₀)
    {m : Machine} {μs : List ParkLabel} (hrun : (machineLTS prog env).MTr (Machine.boot gs₀) μs m)
    {p : PDId} (hpark : m.awake p = false) (hcan : ¬ m.gs.quiet prog p) :
    ∃ m', (machineLTS prog env).τSTr m m' ∧ m'.gs = m.gs ∧ m'.awake p = true := by
  obtain ⟨hw, hs⟩ := machine_run_sendInv hwf hrun (hboot.winv hwf) (sendInv_boot gs₀)
  obtain ⟨c, hr, howed⟩ := hw.no_lost_wakeup hwf hpark hcan
  exact owed_wakes hs hpark hr howed

end CoreFi.Ring
