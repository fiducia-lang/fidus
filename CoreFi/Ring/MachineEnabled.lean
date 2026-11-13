module

public import CoreFi.Ring.MachineProgress

/-!
# What stays enabled on the machine with rings

A channel operation on the machine runs over many steps. The glts's step it
stands for is taken at its end: the store of `tail` for a send, the store of
`head` for a receive. In between, every other PD runs. What the operation
needs of the glts's step at its end holds there too:

* **A send keeps its step** (`localTr_send_view`, `Llts.lean`). Guards and the sent value
  read the store alone (`BExpr.eval_view`), so whatever the other PDs do to
  the buffers, the sender still offers the send it started, of the same
  value. `SendOfferInv` carries it through every step.
* **A receive is the PD's only one, from its event loop, on a channel it
  waits on** (`RecvInv`). Receives are at the head of `notified` and nowhere
  else (`recvAtHead`). So when the value is taken, the receive's step is
  there (`localTr_recv_of_waitsOn`, `WaitsOn.lean`). `MachineTr.recvInv`
  carries it through every step.
-/

@[expose] public section

namespace CoreFi.Ring

open Cslib

variable {prog : Program} {env : FnEnv} {N : ChanId → ℕ}

-- ───────────────────────────────────────────────────────────────────
-- A PD the others' steps leave alone
-- ───────────────────────────────────────────────────────────────────

/-- The invocation's state, the process and store as they were and the
    buffers new. -/
private theorem invocationState_eq {gs gs' : GlobalState} {p : PDId}
    (hproc : gs'.proc p = gs.proc p) (hstore : gs'.store p = gs.store p) :
    gs'.invocationState prog p =
      ⟨(gs.invocationState prog p).proc, (gs.invocationState prog p).store, gs'.chan⟩ := by
  simp [GlobalState.invocationState, GlobalState.invocation, hproc, hstore]

-- ───────────────────────────────────────────────────────────────────
-- The invariants
-- ───────────────────────────────────────────────────────────────────

/-- **A send in progress keeps its step.** A sender that has found room
    offers the send it started, of the value it is writing. -/
def SendOfferInv (prog : Program) (env : FnEnv) (m : Machine) : Prop :=
  ∀ c p v, prog.ringSender c p → ((m.rings c).spc = .write v ∨ (m.rings c).spc = .publish v) →
    ∃ l sp', l.base = .send c v ∧ LocalTr env prog.capacity (m.gs.invocationState prog p) l sp'

/-- **A receive in progress is its PD's only one, from its event loop, on a
    channel it waits on.** -/
def RecvInv (prog : Program) (m : Machine) : Prop :=
  ∀ c p, prog.ringReceiver c p → (m.rings c).rpc ≠ .idle →
    m.gs.proc p = .skip ∧ m.gs.waits prog p c ∧
      ∀ c', c' ≠ c → prog.ringReceiver c' p → (m.rings c').rpc = .idle

/-- The offer, kept by a step that leaves the sender's process and store. -/
private theorem sendOffer_keep {m m' : Machine} {c : ChanId} {p : PDId} {v : Val}
    (hinv' : Invariants prog prog.capacity m'.gs) (hc : c ∈ prog.asyncChans)
    (hproc : m'.gs.proc p = m.gs.proc p) (hstore : m'.gs.store p = m.gs.store p)
    (h : ∃ l sp', l.base = .send c v ∧
      LocalTr env prog.capacity (m.gs.invocationState prog p) l sp') :
    ∃ l sp', l.base = .send c v ∧
      LocalTr env prog.capacity (m'.gs.invocationState prog p) l sp' := by
  obtain ⟨l, sp', hl, hlt⟩ := h
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp ((hinv'.gamWf.1 c).mpr hc)
  have hle : q.length ≤ prog.capacity c := by simpa [ChanState.qlen, hq] using hinv'.gamWf.2 c hc
  obtain ⟨l', s'', hlt', hl'⟩ := localTr_send_view hlt hl hq hle
  exact ⟨l', s'', hl', by rw [invocationState_eq hproc hstore]; exact hlt'⟩

/-- **Every step keeps the offer.** -/
theorem MachineTr.sendOfferInv (hwf : WellFormed prog) {m m' : Machine} {μ : ParkLabel}
    (h : MachineTr prog env m μ m') (hw : WInv prog m) (ho : SendOfferInv prog env m) :
    SendOfferInv prog env m' := by
  have hinv' := (h.winv hwf hw).minv.inv
  intro c p v hsnd hspc'
  have hc := Program.ringSender.async hsnd
  -- `p` is in a send on `c`, so in no other channel operation.
  have hbusy : ∀ {r : Ends Val}, (r.spc = .write v ∨ r.spc = .publish v) → r.spc ≠ .idle := by
    rintro r (h | h) <;> simp [h]
  -- Another PD's visible step leaves `p`'s process and store.
  have hother : ∀ {q : PDId} {sp' : LocalState}, p ≠ q →
      (m.gs.proc p = .skip ∨ ¬ returned prog.capacity (m.gs.store p) m.gs.chan (m.gs.proc p)) →
      ((m.gs.setLocalFrom q sp').settle prog).proc p = m.gs.proc p ∧
        ((m.gs.setLocalFrom q sp').settle prog).store p = m.gs.store p :=
    fun hqp hset => ⟨proc_settle_ne hqp hset, store_settle_ne hqp⟩
  cases h with
  | @comp q l sp' _ hidle _ _ =>
    have hspc : (m.rings c).spc = .write v ∨ (m.rings c).spc = .publish v := hspc'
    have hqp : p ≠ q := by rintro rfl; exact hidle c (.inl ⟨hsnd, hbusy hspc⟩)
    obtain ⟨h₁, h₂⟩ := hother (sp' := sp') hqp (hw.park.settled p)
    exact sendOffer_keep hinv' hc h₁ h₂ (ho c p v hsnd hspc)
  | @loss q c₀ v₀ r l sp' _ _ hidle hstep _ _ =>
    have hring : (m.setRing c₀ r).rings c = m.rings c := by
      by_cases hcc : c = c₀
      · subst hcc; cases hstep; simp [Machine.setRing]
      · simp [Machine.setRing, hcc]
    have hspc : (m.rings c).spc = .write v ∨ (m.rings c).spc = .publish v := by
      rw [← hring]; exact hspc'
    have hqp : p ≠ q := by rintro rfl; exact hidle c (.inl ⟨hsnd, hbusy hspc⟩)
    obtain ⟨h₁, h₂⟩ := hother (sp' := sp') hqp (hw.park.settled p)
    exact sendOffer_keep hinv' hc h₁ h₂ (ho c p v hsnd hspc)
  | @publish q c₀ v₀ r l sp' hs₀ _ hfree hstep _ _ =>
    by_cases hcc : c = c₀
    · subst hcc
      have : r.spc = .require := by cases hstep; rfl
      simp [Machine.setRing, this] at hspc'
    · have hspc : (m.rings c).spc = .write v ∨ (m.rings c).spc = .publish v := by
        simpa [Machine.setRing, hcc] using hspc'
      have hqp : p ≠ q := by rintro rfl; exact hfree.1 c hcc (.inl ⟨hsnd, hbusy hspc⟩)
      obtain ⟨h₁, h₂⟩ := hother (sp' := sp') hqp (hw.park.settled p)
      exact sendOffer_keep hinv' hc h₁ h₂ (ho c p v hsnd hspc)
  | @take q c₀ v₀ r l sp' _ _ hfree hstep _ _ =>
    have hring : ((m.setRing c₀ r).rings c).spc = (m.rings c).spc := by
      by_cases hcc : c = c₀
      · subst hcc; cases hstep; simp [Machine.setRing]
      · simp [Machine.setRing, hcc]
    have hspc : (m.rings c).spc = .write v ∨ (m.rings c).spc = .publish v := by
      rw [← hring]; exact hspc'
    have hqp : p ≠ q := by
      rintro rfl
      by_cases hcc : c = c₀
      · subst hcc; exact hbusy hspc (hfree.2 hsnd)
      · exact hfree.1 c hcc (.inl ⟨hsnd, hbusy hspc⟩)
    obtain ⟨h₁, h₂⟩ := hother (sp' := sp') hqp (hw.park.settled p)
    exact sendOffer_keep hinv' hc h₁ h₂ (ho c p v hsnd hspc)
  | @send q c₀ r hs₀ _ _ hstep _ _ hstart =>
    by_cases hcc : c = c₀
    · subst hcc
      obtain rfl := Program.ringSender_unique hs₀ hsnd
      have hr : r.spc = .write v ∨ r.spc = .publish v := by simpa [Machine.setRing] using hspc'
      rcases EndsTr.spc_writing hstep hr with hidle | hsame | ⟨hw₀, -⟩
      · obtain ⟨v', l, sp', hv', hl, hlt⟩ := hstart hidle
        rcases hr with hr | hr <;> rw [hv'] at hr <;> cases hr
        exact ⟨l, sp', hl, hlt⟩
      · exact ho c q v hs₀ (by rw [hsame]; exact hr)
      · exact ho c q v hs₀ (.inl hw₀)
    · exact ho c p v hsnd (by simpa [Machine.setRing, hcc] using hspc')
  | @recv q c₀ μ r _ _ _ _ _ hspc₀ _ _ =>
    have hspc : (m.rings c).spc = .write v ∨ (m.rings c).spc = .publish v := by
      by_cases hcc : c = c₀
      · subst hcc; simpa [Machine.setRing, hspc₀] using hspc'
      · simpa [Machine.setRing, hcc] using hspc'
    exact ho c p v hsnd hspc
  | @park q _ _ _ _ =>
    have hspc : (m.rings c).spc = .write v ∨ (m.rings c).spc = .publish v := by
      by_cases hcp : prog.ringReceiver c q <;> simpa [Machine.parkPD, hcp] using hspc'
    exact ho c p v hsnd hspc
  | @wake q c₀ _ _ _ =>
    have hspc : (m.rings c).spc = .write v ∨ (m.rings c).spc = .publish v := by
      by_cases hcc : c = c₀
      · subst hcc; simpa [Machine.wakePD] using hspc'
      · by_cases hcp : prog.ringReceiver c q <;> simpa [Machine.wakePD, hcc, hcp] using hspc'
    exact ho c p v hsnd hspc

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
        exact ⟨hw.park.skip_of_waits hwait, hwait, hone⟩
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

end CoreFi.Ring
