module

public import CoreFi.Ring.MachineEnabled

/-!
# The machine with rings is deadlock-free

**The machine stops only where the glts does** (`machine_enabled`): wherever
the glts on MicroKit can step, the machine with rings can. With the glts's
deadlock freedom, from the boot, the machine can always step, or some PD
waits on a channel of the environment (`boot_machine_deadlock_free`). Async
channels only, as the machine is.

Where the glts's step is a step of PD `p`'s llts:
* `p` parked: the glts's step says it can step, so a wake is owed it and the
  machine delivers it (`WInv.no_lost_wakeup`, `owed_wakes`);
* `p` in a send: its next access to the ring (`SendInv` frees it to send,
  `SendOfferInv` keeps the glts's step for the publish);
* `p` in a receive: its next access to the ring (`RecvInv`); at the take, the
  buffer holds the value the receiver read (`Linked`), so the glts's
  receive is there (`localTr_recv_of_waitsOn`);
* `p` in no channel operation: the computation event, or the start of the
  send or the receive the glts's step is.
-/

@[expose] public section

namespace CoreFi.Ring

open Cslib

variable {prog : Program} {env : FnEnv}

-- ───────────────────────────────────────────────────────────────────
-- A receive in progress
-- ───────────────────────────────────────────────────────────────────

/-- A step that leaves the configuration and the receivers' pcs keeps
    `RecvInv`. -/
private theorem recvInv_of_rpc {m m' : Machine} (hr : RecvInv prog m) (hgs : m'.gs = m.gs)
    (hrpc : ∀ c, (m'.rings c).rpc = (m.rings c).rpc) : RecvInv prog m' := by
  intro c p hrc hne
  obtain ⟨h₁, h₂, h₃⟩ := hr c p hrc (by rwa [← hrpc c])
  exact ⟨hgs ▸ h₁, hgs ▸ h₂, fun c' hc' hrc' => (hrpc c').trans (h₃ c' hc' hrc')⟩

/-- **Every step keeps the receive's invariant.** -/
theorem MachineTr.recvInv (hwf : WellFormed prog) {m m' : Machine} {μ : ParkLabel}
    (h : MachineTr prog env m μ m') (hw : WInv prog m) (hr : RecvInv prog m) :
    RecvInv prog m' := by
  -- Another PD's visible step leaves `p` in its event loop, waiting on `c`.
  have hother : ∀ {p q : PDId} {c : ChanId} {sp' : LocalState}, p ≠ q →
      m.gs.proc p = .skip → m.gs.waits prog p c →
      ((m.gs.setLocalFrom q sp').settle prog).proc p = .skip ∧
        ((m.gs.setLocalFrom q sp').settle prog).waits prog p c :=
    @fun p q c sp' hqp hskip hwait => by
    have h₁ := (proc_settle_ne (prog := prog) (sp' := sp') hqp (.inl hskip)).trans hskip
    exact ⟨h₁, (waits_skip_iff hwf hskip h₁).mpr hwait⟩
  cases h with
  | @comp q l sp' _ hidle _ _ =>
    intro c p hrc hne
    obtain ⟨hskip, hwait, hone⟩ := hr c p hrc hne
    have hqp : p ≠ q := by rintro rfl; exact hidle c (.inr ⟨hrc, hne⟩)
    exact ⟨(hother hqp hskip hwait).1, (hother hqp hskip hwait).2, hone⟩
  | @loss q c₀ v₀ r l sp' _ _ hidle hstep _ _ =>
    have hring : ∀ c, ((m.setRing c₀ r).rings c).rpc = (m.rings c).rpc := fun c => by
      by_cases hcc : c = c₀
      · subst hcc; cases hstep; simp [Machine.setRing]
      · simp [Machine.setRing, hcc]
    intro c p hrc hne
    obtain ⟨hskip, hwait, hone⟩ := hr c p hrc (by rwa [← hring c])
    have hqp : p ≠ q := by rintro rfl; exact hidle c (.inr ⟨hrc, by rwa [← hring c]⟩)
    exact ⟨(hother hqp hskip hwait).1, (hother hqp hskip hwait).2,
      fun c' hc' hrc' => (hring c').trans (hone c' hc' hrc')⟩
  | @publish q c₀ v₀ r l sp' _ _ hfree hstep _ _ =>
    have hring : ∀ c, ((m.setRing c₀ r).rings c).rpc = (m.rings c).rpc := fun c => by
      by_cases hcc : c = c₀
      · subst hcc; cases hstep; simp [Machine.setRing]
      · simp [Machine.setRing, hcc]
    intro c p hrc hne
    have hne₀ : (m.rings c).rpc ≠ .idle := by rwa [← hring c]
    obtain ⟨hskip, hwait, hone⟩ := hr c p hrc hne₀
    have hqp : p ≠ q := by
      rintro rfl
      by_cases hcc : c = c₀
      · subst hcc; exact hne₀ (hfree.2 hrc)
      · exact hfree.1 c hcc (.inr ⟨hrc, hne₀⟩)
    exact ⟨(hother hqp hskip hwait).1, (hother hqp hskip hwait).2,
      fun c' hc' hrc' => (hring c').trans (hone c' hc' hrc')⟩
  | @take q c₀ v₀ r l sp' hr₀ _ hfree hstep _ _ =>
    intro c p hrc hne
    by_cases hcc : c = c₀
    · subst hcc
      obtain rfl := Program.ringReceiver_unique hr₀ hrc
      have : r.rpc = .idle := by cases hstep; rfl
      simp [Machine.setRing, this] at hne
    · have hne₀ : (m.rings c).rpc ≠ .idle := by simpa [Machine.setRing, hcc] using hne
      obtain ⟨hskip, hwait, hone⟩ := hr c p hrc hne₀
      have hqp : p ≠ q := by rintro rfl; exact hfree.1 c hcc (.inr ⟨hrc, hne₀⟩)
      refine ⟨(hother hqp hskip hwait).1, (hother hqp hskip hwait).2, fun c' hc' hrc' => ?_⟩
      by_cases hc'₀ : c' = c₀
      · subst hc'₀; exact absurd (Program.ringReceiver_unique hr₀ hrc') (Ne.symm hqp)
      · simpa [Machine.setRing, hc'₀] using hone c' hc' hrc'
  | @send q c₀ r _ _ _ _ hrpc₀ _ _ =>
    exact recvInv_of_rpc hr rfl fun c => by
      by_cases hcc : c = c₀
      · subst hcc; simpa [Machine.setRing] using hrpc₀
      · simp [Machine.setRing, hcc]
  | @recv q c₀ μ r hr₀ _ hfree _ _ _ _ hstart =>
    intro c p hrc hne
    by_cases hcc : c = c₀
    · subst hcc
      obtain rfl := Program.ringReceiver_unique hr₀ hrc
      -- The others are as they were, and idle: the receiver was free.
      have hone : ∀ c', c' ≠ c → prog.ringReceiver c' q →
          ((m.setRing c r).rings c').rpc = .idle := fun c' hc' hrc' => by
        simp only [Machine.setRing, Function.update_of_ne hc']
        by_contra h'
        exact hfree.1 c' hc' (.inr ⟨hrc', h'⟩)
      by_cases hidle₀ : (m.rings c).rpc = .idle
      · have hwait := hstart hidle₀
        exact ⟨proc_skip_of_waits (m := m) hw hwait, hwait, hone⟩
      · obtain ⟨hskip, hwait, -⟩ := hr c q hrc hidle₀
        exact ⟨hskip, hwait, hone⟩
    · have hne₀ : (m.rings c).rpc ≠ .idle := by simpa [Machine.setRing, hcc] using hne
      obtain ⟨hskip, hwait, hone⟩ := hr c p hrc hne₀
      refine ⟨hskip, hwait, fun c' hc' hrc' => ?_⟩
      by_cases hc'₀ : c' = c₀
      · subst hc'₀
        obtain rfl := Program.ringReceiver_unique hr₀ hrc'
        exact absurd (.inr ⟨hrc, hne₀⟩) (hfree.1 c hcc)
      · simpa [Machine.setRing, hc'₀] using hone c' hc' hrc'
  | @park q _ _ _ _ =>
    exact recvInv_of_rpc hr rfl fun c => by
      by_cases hcp : prog.ringReceiver c q <;> simp [Machine.parkPD, hcp]
  | @wake q c₀ _ _ _ =>
    exact recvInv_of_rpc hr rfl fun c => by
      by_cases hcc : c = c₀
      · subst hcc; simp [Machine.wakePD]
      · by_cases hcp : prog.ringReceiver c q <;> simp [Machine.wakePD, hcc, hcp]

-- ───────────────────────────────────────────────────────────────────
-- The next step
-- ───────────────────────────────────────────────────────────────────

/-- A sender in a send takes its next access to the ring. -/
private theorem sender_next {m : Machine} {c : ChanId} {p : PDId} (hs : SendInv prog m)
    (ho : SendOfferInv prog env m) (hsnd : prog.ringSender c p)
    (hspc : (m.rings c).spc ≠ .idle) : ∃ μ m', MachineTr prog env m μ m' := by
  obtain ⟨hawake, hfree⟩ := hs c p hsnd hspc
  cases hpc : (m.rings c).spc with
  | idle => exact absurd hpc hspc
  | write v => exact ⟨_, _, .send hsnd hawake hfree (.write hpc) rfl rfl (fun h => absurd h hspc)⟩
  | publish v =>
    obtain ⟨l, sp', hl, hlt⟩ := ho c p v hsnd (.inr hpc)
    exact ⟨_, _, .publish hsnd hawake hfree (.publish hpc) hl hlt⟩
  | require =>
    cases hsig : (m.rings c).signalled
    · exact ⟨_, _, .send hsnd hawake hfree (.required hpc hsig) rfl rfl (fun h => absurd h hspc)⟩
    · exact ⟨_, _, .send hsnd hawake hfree (.notRequired hpc hsig) rfl rfl (fun h => absurd h hspc)⟩
  | notify => exact ⟨_, _, .send hsnd hawake hfree (.notify hpc) rfl rfl (fun h => absurd h hspc)⟩

/-- A receiver in a receive takes its next access to the ring; at the take,
    the glts's receive of the value it read. -/
private theorem receiver_next (hwf : WellFormed prog) {m : Machine} {c : ChanId} {p : PDId}
    (hw : WInv prog m) (hs : SendInv prog m) (hr : RecvInv prog m)
    (hrc : prog.ringReceiver c p) (hrpc : (m.rings c).rpc ≠ .idle) :
    ∃ μ m', MachineTr prog env m μ m' := by
  have hc := Program.ringReceiver.async hrc
  obtain ⟨hskip, hwait, hone⟩ := hr c p hrc hrpc
  have hlink := (hw.minv.coupled c hc).2
  have hawake : m.awake p = true := by
    rw [← hw.minv.coherent c p hrc]
    exact (hw.signalling c hc).busy hrpc
  have hfree : m.freeToRecv prog p c := by
    refine ⟨fun c' hc' hb => ?_, fun hsnd => ?_⟩
    · rcases hb with ⟨hsnd', hspc'⟩ | ⟨hrc', hrpc'⟩
      · exact (hs c' p hsnd' hspc').2.1 c (Ne.symm hc') (.inr ⟨hrc, hrpc⟩)
      · exact hrpc' (hone c' hc' hrc')
    · by_contra hspc
      exact hrpc ((hs c p hsnd hspc).2.2 hrc)
  have hstart : (m.rings c).rpc = .idle → m.gs.waits prog p c := fun h => absurd h hrpc
  cases hpc : (m.rings c).rpc with
  | idle => exact absurd hpc hrpc
  | request => exact ⟨_, _, .recv hrc hawake hfree (.request hpc) (.inl rfl) rfl rfl hstart⟩
  | recheck =>
    by_cases h0 : len (prog.capacity c) (m.rings c).tail (m.rings c).head = 0
    · exact ⟨_, _, .recv hrc hawake hfree (.recheckEmpty hpc h0) (.inr rfl) rfl rfl hstart⟩
    · exact ⟨_, _, .recv hrc hawake hfree (.recheckFound hpc h0) (.inl rfl) rfl rfl hstart⟩
  | cancel => exact ⟨_, _, .recv hrc hawake hfree (.cancel hpc) (.inl rfl) rfl rfl hstart⟩
  | reprocess =>
    by_cases h0 : len (prog.capacity c) (m.rings c).tail (m.rings c).head = 0
    · exact ⟨_, _, .recv hrc hawake hfree (.reprocessEmpty hpc h0) (.inr rfl) rfl rfl hstart⟩
    · exact ⟨_, _, .recv hrc hawake hfree (.reprocessFound hpc h0) (.inl rfl) rfl rfl hstart⟩
  | copy => exact ⟨_, _, .recv hrc hawake hfree (.copy hpc) (.inl rfl) rfl rfl hstart⟩
  | take v =>
    -- The buffer holds first the value the receiver read.
    have hsome : (m.rings c).ghost.deqs < (m.rings c).ghost.enqs :=
      hlink.tracks.some (by simp [hpc])
    obtain ⟨k, hk⟩ : ∃ k, (m.rings c).ghost.enqs - (m.rings c).ghost.deqs = k + 1 :=
      ⟨_, (Nat.sub_add_cancel
        (by omega : 1 ≤ (m.rings c).ghost.enqs - (m.rings c).ghost.deqs)).symm⟩
    have hbuf : m.gs.chan.lookup c =
        some (v :: window (m.rings c).slots (prog.capacity c) ((m.rings c).ghost.deqs + 1) k) := by
      rw [(hw.minv.coupled c hc).1, contents, hk, window_cons, hlink.read v hpc]
    have hp : p ∈ prog.pds := by
      by_contra hp
      have h₀ := hwait
      unfold GlobalState.waits at h₀
      rw [GlobalState.invocation_of_skip hskip, bodyOf_undeclared hp] at h₀
      exact h₀
    obtain ⟨hcl, hag, hmc, -⟩ := hw.park.df.invocation_localWf hwf hp
    obtain ⟨l, sp', hlt, hl⟩ := localTr_recv_of_waitsOn (env := env)
      (recGuarded_of_closed_allMuGuarded _ hcl hag) hag hmc hwait hbuf
    exact ⟨_, _, .take hrc hawake hfree (.take hpc) hl hlt⟩

/-- A PD in no channel operation takes the step the glts's is: its
    computation event, or the start of its send or its receive. -/
private theorem idle_next (hwf : WellFormed prog) (hasync : prog.asyncOnly) {m : Machine}
    (hw : WInv prog m) {p : PDId} (hpa : m.awake p = true) (hidle : m.idle prog p)
    {l : LocalLabel} {sp' : LocalState}
    (h : LocalTr env prog.capacity (m.gs.invocationState prog p) l sp') :
    ∃ μ m', MachineTr prog env m μ m' := by
  have hp : p ∈ prog.pds := by
    by_contra hp
    have h₀ := h
    have hinv₀ : m.gs.invocation prog p = .skip := hw.park.invocation_undeclared hp
    unfold GlobalState.invocationState at h₀
    rw [hinv₀] at h₀
    cases h₀
  have hmb := hw.park.df.invocation_mentionsBounded hwf hp
  have hrpc : ∀ c, prog.ringReceiver c p → (m.rings c).rpc = .idle := fun c hrc => by
    by_contra hne
    exact hidle c (.inr ⟨hrc, hne⟩)
  have hspc : ∀ c, prog.ringSender c p → (m.rings c).spc = .idle := fun c hsnd => by
    by_contra hne
    exact hidle c (.inl ⟨hsnd, hne⟩)
  cases hb : l.base with
  | comp a => exact ⟨_, _, .comp hpa hidle ⟨a, hb⟩ h⟩
  | send c v =>
    obtain ⟨ch, hch, hsender⟩ := hmb.1 c (localTr_send_mentions h hb)
    have hsnd : prog.ringSender c p := ⟨ch, hch, hasync c ch hch, hsender⟩
    have hfree : m.freeToSend prog p c := ⟨fun c' _ => hidle c', hrpc c⟩
    by_cases hroom : len (prog.capacity c) (m.rings c).tail (m.rings c).head < prog.capacity c
    · exact ⟨_, _, .send hsnd hpa hfree (.room (v := v) (hspc c hsnd) hroom) rfl rfl
        (fun _ => ⟨v, l, sp', rfl, hb, h⟩)⟩
    · exact ⟨_, _, .loss hsnd hpa hidle (.full (hspc c hsnd) (by omega)) hb h⟩
  | recv c v =>
    obtain ⟨ch, hch, hrecv⟩ := hmb.2 c (localTr_recv_mentions h hb)
    have hrc : prog.ringReceiver c p := ⟨ch, hch, hasync c ch hch, hrecv⟩
    have hwait : m.gs.waits prog p c := localTr_recv_waitsOn h hb (hw.park.guarded hwf p)
    have hfree : m.freeToRecv prog p c := ⟨fun c' _ => hidle c', hspc c⟩
    have hring : (m.rings c).awake = true := by rw [hw.minv.coherent c p hrc, hpa]
    by_cases h0 : len (prog.capacity c) (m.rings c).tail (m.rings c).head = 0
    · exact ⟨_, _, .recv hrc hpa hfree (.loadEmpty (hrpc c hrc) hring h0) (.inl rfl) rfl rfl
        (fun _ => hwait)⟩
    · exact ⟨_, _, .recv hrc hpa hfree (.loadFound (hrpc c hrc) hring h0) (.inl rfl) rfl rfl
        (fun _ => hwait)⟩

/-- **The machine stops only where the glts does.** Wherever the glts on
    MicroKit can step, the machine with rings can. -/
theorem machine_enabled (hwf : WellFormed prog) (hasync : prog.asyncOnly) {m : Machine}
    (hw : WInv prog m) (hs : SendInv prog m) (ho : SendOfferInv prog env m)
    (hr : RecvInv prog m) {α : GlobalLabel} {gs' : GlobalState}
    (hg : GlobalTr MicroKit prog env m.gs α gs') : ∃ μ m', MachineTr prog env m μ m' := by
  cases hg with
  | gSync hch hkind => exact absurd (hasync _ _ hch) (fun h => by rw [hkind] at h; cases h)
  | @ileave p l sp' _ h =>
    have h' : LocalTr env prog.capacity (m.gs.invocationState prog p) l sp' := h
    by_cases hpa : m.awake p = true
    · by_cases hbusy : ∃ c, m.busyOn prog p c
      · obtain ⟨c, ⟨hsnd, hspc⟩ | ⟨hrc, hrpc⟩⟩ := hbusy
        · exact sender_next hs ho hsnd hspc
        · exact receiver_next hwf hw hs hr hrc hrpc
      · exact idle_next hwf hasync hw hpa (fun c hb => hbusy ⟨c, hb⟩) h'
    · have hpark : m.awake p = false := by simpa using hpa
      have hcan : ¬ m.gs.quiet prog p := fun hq =>
        hq (canStep_of_localTr h' (hw.park.guarded hwf p))
      obtain ⟨c, hrc, howed⟩ := hw.no_lost_wakeup hwf hpark hcan
      obtain ⟨m', hrun, -, ha⟩ := owed_wakes (env := env) hs hpark hrc howed
      rcases Relation.ReflTransGen.cases_head hrun with rfl | ⟨m₁, h₁, -⟩
      · rw [hpark] at ha
        cases ha
      · exact ⟨_, _, h₁⟩

-- ───────────────────────────────────────────────────────────────────
-- From the boot
-- ───────────────────────────────────────────────────────────────────

/-- What the machine's deadlock freedom rests on. -/
structure DInv (prog : Program) (env : FnEnv) (m : Machine) : Prop where
  wake  : WInv prog m
  send  : SendInv prog m
  offer : SendOfferInv prog env m
  recv  : RecvInv prog m

theorem MachineTr.dInv (hwf : WellFormed prog) {m m' : Machine} {μ : ParkLabel}
    (h : MachineTr prog env m μ m') (hd : DInv prog env m) : DInv prog env m' :=
  ⟨h.winv hwf hd.wake, h.sendInv hd.send, h.sendOfferInv hwf hd.wake hd.offer,
    h.recvInv hwf hd.wake hd.recv⟩

/-- At the boot no PD is in a channel operation. -/
theorem dInv_boot {gs₀ : GlobalState} (hwf : WellFormed prog) (hboot : Boot prog env gs₀) :
    DInv prog env (Machine.boot gs₀) :=
  ⟨hboot.winv hwf, sendInv_boot gs₀,
    fun _ _ _ _ h => by simp [Machine.boot, bootRing, ringAfter, Ends.init] at h,
    fun _ _ _ h => absurd (by simp [Machine.boot, bootRing, ringAfter, Ends.init]) h⟩

theorem machine_run_dInv (hwf : WellFormed prog) {m₀ m : Machine} {μs : List ParkLabel}
    (hrun : (machineLTS prog env).MTr m₀ μs m) (h₀ : DInv prog env m₀) : DInv prog env m := by
  induction hrun with
  | refl => exact h₀
  | stepL htr _ ih => exact ih (MachineTr.dInv hwf htr h₀)

/-- A run of the machine is a run of the glts, internal steps dropped. -/
theorem machine_run_reachable {m₀ m : Machine} {μs : List ParkLabel}
    (hrun : (machineLTS prog env).MTr m₀ μs m) : Reachable MicroKit prog env m₀.gs m.gs := by
  induction hrun with
  | refl => exact ⟨[], .refl⟩
  | stepL htr _ ih =>
    obtain ⟨μs', h'⟩ := ih
    rcases MachineTr.forget htr with ⟨α, -, hg⟩ | ⟨-, hgs⟩
    · exact ⟨α :: μs', .stepL hg h'⟩
    · exact ⟨μs', by rw [← hgs]; exact h'⟩

/-- **The machine with rings is deadlock-free, from the boot.** In every state
    the machine reaches from the boot, it can step, or some PD waits on a
    channel of the environment: the glts's deadlock freedom
    (`deadlock_freedom_boot`), for the machine. -/
theorem boot_machine_deadlock_free {gs₀ : GlobalState} (hwf : WellFormed prog)
    (hne : prog.pds.Nonempty) (hasync : prog.asyncOnly) (hboot : Boot prog env gs₀)
    {m : Machine} {μs : List ParkLabel} (hrun : (machineLTS prog env).MTr (Machine.boot gs₀) μs m) :
    (∃ μ m', MachineTr prog env m μ m') ∨ (∃ p ∈ prog.pds, ∃ c, WaitsOnEnv prog m.gs p c) := by
  have hd := machine_run_dInv hwf hrun (dInv_boot hwf hboot)
  rcases deadlock_freedom_boot hwf hne hboot (machine_run_reachable hrun) with ⟨α, gs', hg⟩ | henv
  · exact .inl (machine_enabled hwf hasync hd.wake hd.send hd.offer hd.recv hg)
  · exact .inr henv

end CoreFi.Ring
