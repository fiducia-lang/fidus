module

public import CoreFi.Ring.MachineBoot
public import CoreFi.Microkit.ParkInv

/-!
# No wake-up is lost on the machine with rings

**A parked PD that the glts lets step is woken, or about to be**
(`boot_no_lost_wakeup`): in every state the machine reaches from the boot, it
has a channel it receives on whose notification is pending, so that a wake
runs it, or whose sender is on its way to raise it. This is the ring's no
lost wake-up (`Signalling.owes`) at the scale of the machine: every ring at
once, interleaved with every PD.

What it carries (`WInv`), besides the refinement's invariant:
* the park's invariant (`ParkInv`), read of the machine's configuration and
  sleep: a parked PD is in its event loop and waits only on channels it is
  the receiver of;
* each ring keeps the signalling protocol (`Signalling`), since each ring
  runs as the two ends (`MachineTr.ring_run`);
* a parked PD's request stands on every channel it waits on: the park asks
  for it, and only the PD's own receive or wake withdraws it.

A value on a channel the parked PD waits on makes the ring owe it a
notification (`WInv.owes`); in its event loop, a PD that can step has such a
value (`value_of_skip`).
-/

@[expose] public section

namespace CoreFi.Ring

open Cslib

variable {prog : Program} {env : FnEnv} {gs₀ : GlobalState}

-- ───────────────────────────────────────────────────────────────────
-- The park's invariant, read of the machine
-- ───────────────────────────────────────────────────────────────────

/-- The machine as MicroKit's machine with notifications sees it: the
    configuration and the sleep. No PD waits on a reply. The notification
    fields are constants: the notifications are the rings', and the park's
    invariant reads neither field (`ParkInv.of_eq`). -/
def Machine.toPark (m : Machine) : ParkState where
  gs := m.gs
  awake := m.awake
  signalled := fun _ => true
  pend := fun _ => false
  waiting := fun _ => none

/-- The park's invariant reads only the configuration, the sleep and the
    waits. -/
theorem _root_.CoreFi.ParkInv.of_eq {m₁ m₂ : ParkState} (h : ParkInv prog m₁)
    (hgs : m₂.gs = m₁.gs) (ha : m₂.awake = m₁.awake) (hw : m₂.waiting = m₁.waiting) :
    ParkInv prog m₂ := by
  obtain ⟨gs₁, a₁, s₁, p₁, w₁⟩ := m₁
  obtain ⟨gs₂, a₂, s₂, p₂, w₂⟩ := m₂
  simp only at hgs ha hw
  subst hgs ha hw
  exact ⟨h.inv, h.df, h.settled, h.undeclared, h.ended, h.calls⟩

/-- A step of the llts of an awake PD keeps the park's invariant. -/
private theorem parkInv_ileave (hwf : WellFormed prog) {m m' : Machine} {p : PDId}
    {l : LocalLabel} {sp' : LocalState} (h : ParkInv prog m.toPark) (hawake : m.awake p = true)
    (hstep : LocalTr env prog.capacity (m.gs.invocationState prog p) l sp')
    (hgs : m'.gs = (m.gs.setLocalFrom p sp').settle prog) (ha : m'.awake = m.awake) :
    ParkInv prog m'.toPark :=
  ((ParkTr.ileave (prog := prog) (env := env) (m := m.toPark) hawake
    ⟨rfl, fun _ ⟨_, hq⟩ => by simp [Machine.toPark] at hq⟩ hstep).parkInv hwf h).of_eq hgs ha rfl

/-- In its event loop, a PD waits on the same channels, whatever the store
    and the buffers: its body's head receives are unguarded. -/
theorem waits_skip_iff (hwf : WellFormed prog) {gs gs' : GlobalState} {p : PDId} {c : ChanId}
    (h : gs.proc p = .skip) (h' : gs'.proc p = .skip) :
    gs'.waits prog p c ↔ gs.waits prog p c := by
  unfold GlobalState.waits
  rw [GlobalState.invocation_of_skip h, GlobalState.invocation_of_skip h']
  by_cases hp : p ∈ prog.pds
  · obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
    exact recvHeaded_waitsOn_iff _ (by rw [bodyOf_eq hpd]; exact hwf.recvHeadedBodies p pd hpd) c
  · rw [bodyOf_undeclared hp]
    exact Iff.rfl

/-- The receiver of an async channel is the PD that is its receiver. -/
private theorem ringReceiver_eq {c : ChanId} {p q : PDId} (hr : prog.ringReceiver c p)
    (hq : ∃ ch, prog.channels.lookup c = some ch ∧ ch.receiver = q) : p = q := by
  obtain ⟨ch, hch, -, rfl⟩ := hr
  obtain ⟨ch', hch', rfl⟩ := hq
  rw [hch] at hch'
  cases hch'
  rfl

-- ───────────────────────────────────────────────────────────────────
-- The request
-- ───────────────────────────────────────────────────────────────────

/-- A step of a ring that leaves the receiver's pc and sleep leaves its
    request. -/
theorem EndsTr.requested_eq {N : ℕ} {s s' : Ends Val} {μ : Op Val} (h : EndsTr N s μ s')
    (hrpc : s'.rpc = s.rpc) (hawake : s'.awake = s.awake) :
    s'.ghost.requested = s.ghost.requested := by
  cases h <;> simp_all

/-- A send that goes in, or is lost, leaves the receiver's request. -/
theorem EndsTr.requested_of_send {N : ℕ} {s s' : Ends Val} {μ : Op Val} {v : Val}
    (h : EndsTr N s μ s') (hμ : μ = .send v ∨ μ = .loss v) :
    s'.ghost.requested = s.ghost.requested := by
  cases h <;> simp_all

-- ───────────────────────────────────────────────────────────────────
-- The invariant
-- ───────────────────────────────────────────────────────────────────

/-- **What no lost wake-up rests on.** -/
structure WInv (prog : Program) (m : Machine) : Prop where
  minv : MInv prog m
  park : ParkInv prog m.toPark
  signalling : ∀ c ∈ prog.asyncChans, Signalling (m.rings c)
  /-- A parked PD's request stands on every channel it waits on. -/
  requested : ∀ p, m.awake p = false → ∀ c, m.gs.waits prog p c →
    (m.rings c).ghost.requested = true

/-- **Every step of the machine keeps the invariant.** -/
theorem MachineTr.winv (hwf : WellFormed prog) {m m' : Machine} {μ : ParkLabel}
    (h : MachineTr prog env m μ m') (hw : WInv prog m) : WInv prog m' := by
  have hminv := h.minv hwf hw.minv
  have hsig : ∀ c ∈ prog.asyncChans, Signalling (m'.rings c) := fun c hc => by
    obtain ⟨μs, hrun⟩ := h.ring_run hw.minv.coherent c
    exact (run_invariants (capacity_pos hwf hc) hrun (hw.minv.coupled c hc).2.tracks
      (hw.signalling c hc)).2
  -- A PD parked before and after a step waits on what it waited on.
  have hstay : ∀ {q c}, ParkInv prog m'.toPark → m'.awake q = false → m.awake q = false →
      m'.gs.waits prog q c → m.gs.waits prog q c := fun hp' hq' hq hwait =>
    (waits_skip_iff hwf (hw.park.ended _ hq) (hp'.ended _ hq')).mp hwait
  cases h with
  | @comp p l sp' hawake _ _ hstep =>
    have hp' := parkInv_ileave (m' := { m with gs := _ }) hwf hw.park hawake hstep rfl rfl
    exact ⟨hminv, hp', hsig, fun q hq c hwait => hw.requested q hq c (hstay hp' hq hq hwait)⟩
  | @loss p c₀ v r l sp' hs hawake _ hstep _ hlt =>
    have hp' := parkInv_ileave (m' := { m.setRing c₀ r with gs := _ }) hwf hw.park hawake hlt
      rfl rfl
    refine ⟨hminv, hp', hsig, fun q hq c hwait => ?_⟩
    have hreq := hw.requested q hq c (hstay hp' hq hq hwait)
    by_cases hc : c = c₀
    · subst hc
      simpa [Machine.setRing, hreq] using hstep.requested_of_send (.inr rfl)
    · simpa [Machine.setRing, hc] using hreq
  | @publish p c₀ v r l sp' hs hawake _ hstep _ hlt =>
    have hp' := parkInv_ileave (m' := { m.setRing c₀ r with gs := _ }) hwf hw.park hawake hlt
      rfl rfl
    refine ⟨hminv, hp', hsig, fun q hq c hwait => ?_⟩
    have hreq := hw.requested q hq c (hstay hp' hq hq hwait)
    by_cases hc : c = c₀
    · subst hc
      simpa [Machine.setRing, hreq] using hstep.requested_of_send (.inl rfl)
    · simpa [Machine.setRing, hc] using hreq
  | @take p c₀ v r l sp' hr hawake _ hstep _ hlt =>
    have hp' := parkInv_ileave (m' := { m.setRing c₀ r with gs := _ }) hwf hw.park hawake hlt
      rfl rfl
    refine ⟨hminv, hp', hsig, fun q hq c hwait => ?_⟩
    have hwait₀ := hstay hp' hq hq hwait
    by_cases hc : c = c₀
    · subst hc
      obtain rfl := ringReceiver_eq hr (hw.park.receives hwf hwait₀)
      cases hawake.symm.trans hq
    · simpa [Machine.setRing, hc] using hw.requested q hq c hwait₀
  | @send p c₀ r _ _ _ hstep hrpc hring _ =>
    refine ⟨hminv, hw.park, hsig, fun q hq c hwait => ?_⟩
    have hreq := hw.requested q hq c hwait
    by_cases hc : c = c₀
    · subst hc
      simpa [Machine.setRing, hreq] using hstep.requested_eq hrpc hring
    · simpa [Machine.setRing, hc] using hreq
  | @recv p c₀ μ r hr hawake _ _ _ _ _ _ =>
    refine ⟨hminv, hw.park, hsig, fun q hq c hwait => ?_⟩
    by_cases hc : c = c₀
    · subst hc
      obtain rfl := ringReceiver_eq hr (hw.park.receives hwf hwait)
      cases hawake.symm.trans hq
    · simpa [Machine.setRing, hc] using hw.requested q hq c hwait
  | @park p hawake _ hskip hdrained =>
    have hring : ∀ c, ((m.parkPD prog p).rings c).ghost.requested = (m.rings c).ghost.requested :=
      fun c => by by_cases hcp : prog.ringReceiver c p <;> simp [Machine.parkPD, hcp]
    refine ⟨hminv, ⟨hw.park.inv, hw.park.df, hw.park.settled, hw.park.undeclared,
      fun q hq => ?_, hw.park.calls⟩, hsig, fun q hq c hwait => ?_⟩
    · by_cases hqp : q = p
      · subst hqp
        exact hskip
      · exact hw.park.ended q (by simpa [Machine.toPark, Machine.parkPD, hqp] using hq)
    · rw [hring]
      by_cases hqp : q = p
      · subst hqp
        exact hdrained c hwait
      · exact hw.requested q (by simpa [Machine.parkPD, hqp] using hq) c hwait
  | @wake p c₀ hawake hr hpend =>
    have hring : ∀ c, c ≠ c₀ →
        ((m.wakePD prog p c₀).rings c).ghost.requested = (m.rings c).ghost.requested :=
      fun c hc => by by_cases hcp : prog.ringReceiver c p <;> simp [Machine.wakePD, hc, hcp]
    refine ⟨hminv, ⟨hw.park.inv, hw.park.df, hw.park.settled, hw.park.undeclared,
      fun q hq => ?_, hw.park.calls⟩, hsig, fun q hq c hwait => ?_⟩
    · have hqp : q ≠ p := by
        rintro rfl
        simp [Machine.toPark, Machine.wakePD] at hq
      exact hw.park.ended q (by simpa [Machine.toPark, Machine.wakePD, hqp] using hq)
    · have hqp : q ≠ p := by
        rintro rfl
        simp [Machine.wakePD] at hq
      have hc : c ≠ c₀ := by
        rintro rfl
        exact hqp (ringReceiver_eq hr (hw.park.receives hwf hwait)).symm
      rw [hring c hc]
      exact hw.requested q (by simpa [Machine.wakePD, hqp] using hq) c hwait

/-- **Along a run of the machine** the invariant holds. -/
theorem machine_run (hwf : WellFormed prog) {m₀ m : Machine} {μs : List ParkLabel}
    (hrun : (machineLTS prog env).MTr m₀ μs m) (h₀ : WInv prog m₀) : WInv prog m := by
  induction hrun with
  | refl => exact h₀
  | stepL htr _ ih => exact ih (MachineTr.winv hwf htr h₀)

/-- **The invariant holds after the boot.** Every PD is parked, its request
    standing on every channel: no receive has run yet. -/
theorem _root_.CoreFi.Boot.winv (hwf : WellFormed prog) (hboot : Boot prog env gs₀) :
    WInv prog (Machine.boot gs₀) where
  minv := hboot.minv hwf
  park := hboot.parkInv.of_eq rfl rfl rfl
  signalling c hc := by
    obtain ⟨S, μs, h⟩ := hboot.ring_reachable hc
    exact (run_invariants (capacity_pos hwf hc) h (Tracks.init S) (Signalling.init S)).2
  requested _ _ _ _ := by simp [Machine.boot, bootRing, ringAfter]

-- ───────────────────────────────────────────────────────────────────
-- No lost wake-up
-- ───────────────────────────────────────────────────────────────────

/-- What a ring owes its parked receiver: the notification is pending, or
    the sender is on its way to raise it. -/
def Owed (s : Ends Val) : Prop :=
  s.pend = true ∨ s.spc = .notify ∨ (s.spc = .require ∧ s.signalled = false)

/-- **A value owes a notification.** A parked PD with a value on a channel it
    waits on is owed a notification by the channel's ring. -/
theorem WInv.owes {m : Machine} {p : PDId} {c : ChanId} (hw : WInv prog m)
    (hpark : m.awake p = false) (hwait : m.gs.waits prog p c) (hv : hasValue m.gs.chan c) :
    Owed (m.rings c) := by
  obtain ⟨v, q, hq⟩ := hv
  have hc : c ∈ prog.asyncChans := hw.minv.inv.gamWf.async_of_lookup hq
  have hlen := congrArg (Option.map List.length) (hq.symm.trans (hw.minv.coupled c hc).1)
  simp [contents] at hlen
  exact (hw.signalling c hc).owes (hw.requested p hpark c hwait) (by omega)

/-- **No lost wake-up.** A parked PD that the glts lets step has a channel it
    receives on whose ring owes it a notification. -/
theorem WInv.no_lost_wakeup (hwf : WellFormed prog) {m : Machine} {p : PDId}
    (hw : WInv prog m) (hpark : m.awake p = false) (hcan : ¬ m.gs.quiet prog p) :
    ∃ c, prog.ringReceiver c p ∧ Owed (m.rings c) := by
  have hskip : m.gs.proc p = .skip := hw.park.ended p hpark
  by_cases hp : p ∈ prog.pds
  · obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
    obtain ⟨c, hwait, hv⟩ := value_of_skip hskip
      (by rw [bodyOf_eq hpd]; exact hwf.recvHeadedBodies p pd hpd) hcan
    obtain ⟨ch, hch, hrecv⟩ := hw.park.receives hwf hwait
    have hkind : ch.kind = .async := by
      obtain ⟨v, q, hq⟩ := hv
      have hc := hw.minv.inv.gamWf.async_of_lookup hq
      cases hk : ch.kind
      · rfl
      · exact absurd hc (Program.not_mem_asyncChans_of_sync hch hk)
    exact ⟨c, ⟨ch, hch, hkind, hrecv⟩, hw.owes hpark hwait hv⟩
  · exfalso
    apply hcan
    show ¬ canStep _ _ _ (m.gs.invocation prog p)
    rw [GlobalState.invocation_of_skip hskip, bodyOf_undeclared hp]
    exact id

/-- A pending notification wakes its parked receiver, the configuration
    unchanged. -/
theorem wake_of_pend {m : Machine} {p : PDId} {c : ChanId} (hpark : m.awake p = false)
    (hr : prog.ringReceiver c p) (hpend : (m.rings c).pend = true) :
    ∃ m', MachineTr prog env m .τ m' ∧ m'.awake p = true ∧ m'.gs = m.gs :=
  ⟨_, .wake hpark hr hpend, by simp [Machine.wakePD], rfl⟩

/-- **No wake-up is lost, from the boot.** In every state the machine reaches
    from the boot, a parked PD that the glts lets step has a channel it
    receives on whose notification is pending, so that a wake runs it, or
    whose sender is on its way to raise it. -/
theorem boot_no_lost_wakeup (hwf : WellFormed prog) (hboot : Boot prog env gs₀)
    {m : Machine} {μs : List ParkLabel} (hrun : (machineLTS prog env).MTr (Machine.boot gs₀) μs m)
    {p : PDId} (hpark : m.awake p = false) (hcan : ¬ m.gs.quiet prog p) :
    ∃ c, prog.ringReceiver c p ∧
      ((∃ m', MachineTr prog env m .τ m' ∧ m'.awake p = true ∧ m'.gs = m.gs) ∨
        (m.rings c).spc = .notify ∨
        ((m.rings c).spc = .require ∧ (m.rings c).signalled = false)) := by
  obtain ⟨c, hr, hpend | hrest⟩ :=
    (machine_run hwf hrun (hboot.winv hwf)).no_lost_wakeup hwf hpark hcan
  · exact ⟨c, hr, .inl (wake_of_pend hpark hr hpend)⟩
  · exact ⟨c, hr, .inr hrest⟩

end CoreFi.Ring
