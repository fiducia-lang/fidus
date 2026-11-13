module

public import CoreFi.Ring.MachineProgress
public import CoreFi.Ccfg.Offers
public import CoreFi.Metatheory.DeterminismGlobal

/-!
# What stays enabled on the machine with rings

A channel operation on the machine runs over many steps. The glts's step it
stands for is taken at its end: the store of `tail` for a send, the store of
`head` for a receive. In between, every other PD runs. What the operation
needs of the glts's step at its end holds there too:

* **A send keeps its step** (`localTr_send_view`). Guards and the sent value
  read the store alone (`BExpr.eval_view`), so whatever the other PDs do to
  the buffers, the sender still offers the send it started, of the same
  value. `SendOfferInv` carries it through every step.
* **A receive is the PD's only one, from its event loop, on a channel it
  waits on** (`RecvInv`). Receives are at the head of `notified` and nowhere
  else (`recvAtHead`). So when the value is taken, the receive's step is
  there (`localTr_recv_of_waitsOn`).
-/

@[expose] public section

namespace CoreFi.Ring

open Cslib

variable {prog : Program} {env : FnEnv} {N : ChanId → ℕ}

-- ───────────────────────────────────────────────────────────────────
-- What does not read the buffers
-- ───────────────────────────────────────────────────────────────────

/-- Termination reads the guards, which read the store alone. -/
theorem terminated_view {σ : LocalStore} (γ γ' : ChanView) :
    ∀ ρ : Proc, terminated N σ γ ρ ↔ terminated N σ γ' ρ
  | .skip | .div | .rvar _ | .evtPfx _ _ => Iff.rfl
  | .guard b ρ => and_congr (by rw [BExpr.eval_view σ γ γ' b]) (terminated_view γ γ' ρ)
  | .extChoice ρ₁ ρ₂ => or_congr (terminated_view γ γ' ρ₁) (terminated_view γ γ' ρ₂)
  | .seq ρ₁ ρ₂ => and_congr (terminated_view γ γ' ρ₁) (terminated_view γ γ' ρ₂)
  | .mu _ ρ => terminated_view γ γ' ρ

/-- What a term waits on reads the guards alone. -/
theorem waitsOn_view {σ : LocalStore} (γ γ' : ChanView) (c : ChanId) :
    ∀ ρ : Proc, waitsOn N σ γ ρ c ↔ waitsOn N σ γ' ρ c
  | .skip | .div | .rvar _ => Iff.rfl
  | .evtPfx e _ => by cases e <;> exact Iff.rfl
  | .guard b ρ => and_congr (by rw [BExpr.eval_view σ γ γ' b]) (waitsOn_view γ γ' c ρ)
  | .extChoice ρ₁ ρ₂ => or_congr (waitsOn_view γ γ' c ρ₁) (waitsOn_view γ γ' c ρ₂)
  | .seq ρ₁ ρ₂ =>
      or_congr (waitsOn_view γ γ' c ρ₁)
        (and_congr (terminated_view γ γ' ρ₁) (waitsOn_view γ γ' c ρ₂))
  | .mu _ ρ => waitsOn_view γ γ' c ρ

/-- Whether a run is over does not read the buffers. -/
theorem returned_view {σ : LocalStore} (γ γ' : ChanView) (ρ : Proc) :
    returned N σ γ ρ ↔ returned N σ γ' ρ :=
  or_congr (terminated_view γ γ' ρ) (exists_congr fun c => waitsOn_view γ γ' c ρ)

/-- **A send keeps its step, whatever the buffers.** A term that sends `v` on
    `c` sends `v` on `c` over any buffers that hold `c`'s, its step a Send or
    a Loss as `c`'s buffer has room or not. -/
theorem localTr_send_view {s s' : LocalState} {l : LocalLabel} (h : LocalTr env N s l s')
    {c : ChanId} {v : Val} (hl : l.base = .send c v) {δ : ChanView} {q : List Val}
    (hq : δ.lookup c = some q) (hle : q.length ≤ N c) :
    ∃ l' s'', LocalTr env N ⟨s.proc, s.store, δ⟩ l' s'' ∧ l'.base = .send c v := by
  induction h with
  | divStep | evtComp | evtRecv _ => simp [LocalLabel.base] at hl
  | @evtSend c₀ e k σ γ q₀ _ _ | @evtLoss c₀ e k σ γ q₀ _ _ =>
    simp only [LocalLabel.base, PrimEvent.send.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    rw [Expr.eval_view σ γ δ]
    rcases hle.lt_or_eq with hlt | heq
    · exact ⟨_, _, .evtSend hq hlt, rfl⟩
    · exact ⟨_, _, .evtLoss hq heq, rfl⟩
  | @guardT b ρ ρ' σ σ' γ γ' l hb _ ih =>
    obtain ⟨l', ⟨_, _, _⟩, h', hl'⟩ := ih (by rwa [gmerge_base] at hl)
    exact ⟨_, _, .guardT (by rwa [BExpr.eval_view σ δ γ]) h', by rw [gmerge_base, hl']⟩
  | extL _ ih =>
    obtain ⟨l', ⟨_, _, _⟩, h', hl'⟩ := ih hl
    exact ⟨_, _, .extL h', hl'⟩
  | extR _ ih =>
    obtain ⟨l', ⟨_, _, _⟩, h', hl'⟩ := ih hl
    exact ⟨_, _, .extR h', hl'⟩
  | seqStep _ ih =>
    obtain ⟨l', ⟨_, _, _⟩, h', hl'⟩ := ih hl
    exact ⟨_, _, .seqStep h', hl'⟩
  | @seqTerm ρ₁ ρ₂ ρ₂' σ σ' γ γ' l hterm _ ih =>
    obtain ⟨l', ⟨_, _, _⟩, h', hl'⟩ := ih hl
    exact ⟨_, _, .seqTerm ((terminated_view γ δ ρ₁).mp hterm) h', hl'⟩
  | muUnfold _ ih =>
    obtain ⟨l', ⟨_, _, _⟩, h', hl'⟩ := ih hl
    exact ⟨_, _, .muUnfold h', hl'⟩

/-- A receive offered on a buffer that holds `v` first is a step that
    receives `v`. -/
theorem _root_.CoreFi.EvtOffer.recv_localTr {c : ChanId} {v : Val} {s s' : LocalState}
    (h : EvtOffer N (recvFire c v) s s') {q : List Val}
    (hq : s.view.lookup c = some (v :: q)) :
    ∃ l s'', LocalTr env N s l s'' ∧ l.base = .recv c v := by
  induction h with
  | here hf =>
    obtain ⟨x, rfl, -⟩ := hf
    exact ⟨_, _, .evtRecv hq, rfl⟩
  | guardT hb _ ih =>
    obtain ⟨l, ⟨_, _, _⟩, h', hl⟩ := ih hq
    exact ⟨_, _, .guardT hb h', by rw [gmerge_base, hl]⟩
  | extL _ ih =>
    obtain ⟨l, ⟨_, _, _⟩, h', hl⟩ := ih hq
    exact ⟨_, _, .extL h', hl⟩
  | extR _ ih =>
    obtain ⟨l, ⟨_, _, _⟩, h', hl⟩ := ih hq
    exact ⟨_, _, .extR h', hl⟩
  | seqStep _ ih =>
    obtain ⟨l, ⟨_, _, _⟩, h', hl⟩ := ih hq
    exact ⟨_, _, .seqStep h', hl⟩
  | seqTerm ht _ ih =>
    obtain ⟨l, ⟨_, _, _⟩, h', hl⟩ := ih hq
    exact ⟨_, _, .seqTerm ht h', hl⟩
  | muUnfold _ ih =>
    obtain ⟨l, ⟨_, _, _⟩, h', hl⟩ := ih hq
    exact ⟨_, _, .muUnfold h', hl⟩

/-- **A receive waited on, its buffer holding `v` first, is a step that
    receives `v`.** -/
theorem localTr_recv_of_waitsOn {ρ : Proc} {σ : LocalStore} {γ : ChanView} {c : ChanId}
    {v : Val} {q : List Val} (hr : ρ.recGuarded) (hg : ρ.allMuGuarded) (hm : ρ.musClosed)
    (hw : waitsOn N σ γ ρ c) (hq : γ.lookup c = some (v :: q)) :
    ∃ l s', LocalTr env N ⟨ρ, σ, γ⟩ l s' ∧ l.base = .recv c v :=
  let ⟨_, ho⟩ := EvtOffer.of_waitsOn v ρ hr hg hm hw
  ho.recv_localTr hq

/-- A term that receives on `c` waits on `c`. -/
theorem localTr_recv_waitsOn {s s' : LocalState} {l : LocalLabel} (h : LocalTr env N s l s')
    {c : ChanId} {v : Val} (hl : l.base = .recv c v) :
    s.proc.recGuarded → waitsOn N s.store s.view s.proc c := by
  induction h with
  | divStep | evtComp | evtSend _ _ | evtLoss _ _ => simp [LocalLabel.base] at hl
  | evtRecv _ =>
    simp only [LocalLabel.base, PrimEvent.recv.injEq] at hl
    exact fun _ => hl.1
  | guardT hb _ ih => exact fun hr => ⟨hb, ih (by rwa [gmerge_base] at hl) hr⟩
  | extL _ ih => exact fun hr => .inl (ih hl hr.1)
  | extR _ ih => exact fun hr => .inr (ih hl hr.2)
  | seqStep _ ih => exact fun hr => .inl (ih hl hr.1)
  | seqTerm ht _ ih => exact fun hr => .inr ⟨ht, ih hl (hr.right ht)⟩
  | @muUnfold y ρ _ _ _ _ _ _ _ ih =>
    exact fun hr => (waitsOn_subst ρ hr).mp (ih hl (recGuarded_subst ρ hr))

-- ───────────────────────────────────────────────────────────────────
-- A PD the others' steps leave alone
-- ───────────────────────────────────────────────────────────────────

/-- Another PD's step leaves `p`'s process: in its event loop it stays there,
    and a run that is not over stays not over, whatever the buffers. -/
theorem proc_settle_ne {gs : GlobalState} {p q : PDId} {sp' : LocalState} (hqp : p ≠ q)
    (hset : gs.proc p = .skip ∨ ¬ returned prog.capacity (gs.store p) gs.chan (gs.proc p)) :
    ((gs.setLocalFrom q sp').settle prog).proc p = gs.proc p := by
  have hproc : (gs.setLocalFrom q sp').proc p = gs.proc p := gs.setLocalFrom_proc_ne sp' hqp
  have hstore : (gs.setLocalFrom q sp').store p = gs.store p := by
    simp [GlobalState.setLocalFrom, hqp]
  simp only [GlobalState.settle]
  rw [hproc, hstore]
  split
  · rename_i hret
    rcases hset with h | h
    · exact h.symm
    · exact absurd ((returned_view _ _ _).mp hret) h
  · rfl

theorem store_settle_ne {gs : GlobalState} {p q : PDId} {sp' : LocalState} (hqp : p ≠ q) :
    ((gs.setLocalFrom q sp').settle prog).store p = gs.store p := by
  simp [GlobalState.setLocalFrom, hqp]

/-- A PD that waits on a channel is in its event loop: a run that waits is
    over. -/
theorem proc_skip_of_waits {m : Machine} {p : PDId} {c : ChanId} (hw : WInv prog m)
    (hwait : m.gs.waits prog p c) : m.gs.proc p = .skip := by
  rcases hw.park.settled p with h | h
  · exact h
  · by_contra hne
    exact h (.inr ⟨c, by
      have := hwait
      unfold GlobalState.waits at this
      rwa [GlobalState.invocation_of_ne_skip hne] at this⟩)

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

/-- A step of a ring's sender that leaves it writing, or publishing, came
    from its writing, from its idling, or left its pc alone. -/
private theorem EndsTr.spc_writing {M : ℕ} {s r : Ends Val} {v : Val} (h : EndsTr M s .τ r)
    (hr : r.spc = .write v ∨ r.spc = .publish v) :
    s.spc = .idle ∨ s.spc = r.spc ∨ (s.spc = .write v ∧ r.spc = .publish v) := by
  cases h <;> simp_all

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
      obtain rfl := ringSender_unique hs₀ hsnd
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

end CoreFi.Ring
