module

public import CoreFi.Metatheory.SyncDeterminismWf

/-!
# thm:determinism: per-label determinism of the glts

The paper states (thm:determinism): in a well-formed system, for every
reachable global configuration and every label `ℓ ∈ Σ_g`, at most one
`ℓ`-successor. Its proof has two ingredients: *routing* (a computation-event
label names its PD; a channel label's channel identifies the unique stepping
PD or endpoint pair) and *(Wf3) branch disjointness* (at most one branch of
that PD fires).

* **Routing** — `localTr_send_mentions` / `localTr_recv_mentions`: a
  channel-labelled local step starts from a term mentioning that channel;
  with the mentions' bounds and `ChanUsageWf` (`RunFacts`) this pins the PD
  whose code ran to the channel's declared endpoint. That PD's code runs on
  one thread (`thread_unique`): its own, in `notified`, or the one that is
  calling it, by the invariant of the calls (`CallInv`). `UndeclaredSkip`
  dismisses steps attributed to PDs outside `prog.pds` (they sit at `Skip`,
  and so does their invocation, which has no step and no offer), and is
  carried along `GlobalTr` runs.
* **Local determinism from well-formedness** — `local_det_wf`
  (`Metatheory/DeterminismWf.lean`) for steps and `sendOffer_det_wf` /
  `recvOffer_det_wf` (`Metatheory/SyncDeterminismWf.lean`) for the offers of
  a call, applied to what the thread runs and to the callee's protected
  body, whose bundle and sync clause `DFInv`, `DetInv` and `WellFormed`
  provide at every reachable configuration.
* **`global_det_local` / `global_det_sync`** — the statements for a local
  step and for a call, and **`global_det`** for every label.
  **`determinism`** discharges the runtime invariants from the initial
  configuration: the theorem's only hypotheses are `WellFormed` and
  reachability.
-/

@[expose] public section

namespace CoreFi

open Cslib

-- ───────────────────────────────────────────────────────────────────
-- Routing: a channel-labelled step mentions its channel
-- ───────────────────────────────────────────────────────────────────

section Routing

variable {env : FnEnv} {N : ChanId → ℕ}

/-- A local step whose label is a (possibly guarded) send on `c` starts from
    a process that syntactically mentions a send on `c`. -/
theorem localTr_send_mentions {s s' : LocalState} {l : LocalLabel} {c : ChanId}
    {v : Val} (h : LocalTr env N s l s') (hbase : l.base = .send c v) :
    mentionsSend c s.proc := by
  induction h with
  | divStep => simp [LocalLabel.base] at hbase
  | evtComp => simp [LocalLabel.base] at hbase
  | evtSend _ _ =>
      simp only [LocalLabel.base, PrimEvent.send.injEq] at hbase
      exact Or.inl hbase.1
  | evtLoss _ _ =>
      simp only [LocalLabel.base, PrimEvent.send.injEq] at hbase
      exact Or.inl hbase.1
  | evtRecv _ => simp [LocalLabel.base] at hbase
  | guardT _ _ ih => exact ih (by rwa [gmerge_base] at hbase)
  | extL _ ih => exact Or.inl (ih hbase)
  | extR _ ih => exact Or.inr (ih hbase)
  | extDefaultL _ ih => exact Or.inl (ih hbase)
  | extDefaultR _ ih => exact Or.inr (Or.inl (ih hbase))
  | extDefault _ _ _ ih => exact Or.inr (Or.inr (ih hbase))
  | seqStep _ ih => exact Or.inl (ih hbase)
  | seqTerm _ _ ih => exact Or.inr (ih hbase)
  | @muUnfold x ρ _ _ _ _ _ _ _ ih =>
      rcases mentions_substProc ρ (ih hbase) with h | h
      · exact h
      · exact h

/-- Likewise for receives. -/
theorem localTr_recv_mentions {s s' : LocalState} {l : LocalLabel} {c : ChanId}
    {v : Val} (h : LocalTr env N s l s') (hbase : l.base = .recv c v) :
    mentionsRecv c s.proc := by
  induction h with
  | divStep => simp [LocalLabel.base] at hbase
  | evtComp => simp [LocalLabel.base] at hbase
  | evtSend _ _ => simp [LocalLabel.base] at hbase
  | evtLoss _ _ => simp [LocalLabel.base] at hbase
  | evtRecv _ =>
      simp only [LocalLabel.base, PrimEvent.recv.injEq] at hbase
      exact Or.inl hbase.1
  | guardT _ _ ih => exact ih (by rwa [gmerge_base] at hbase)
  | extL _ ih => exact Or.inl (ih hbase)
  | extR _ ih => exact Or.inr (ih hbase)
  | extDefaultL _ ih => exact Or.inl (ih hbase)
  | extDefaultR _ ih => exact Or.inr (Or.inl (ih hbase))
  | extDefault _ _ _ ih => exact Or.inr (Or.inr (ih hbase))
  | seqStep _ ih => exact Or.inl (ih hbase)
  | seqTerm _ _ ih => exact Or.inr (ih hbase)
  | @muUnfold x ρ _ _ _ _ _ _ _ ih =>
      rcases mentions_substProc ρ (ih hbase) with h | h
      · exact h
      · exact h

end Routing

-- ───────────────────────────────────────────────────────────────────
-- Skip processes never step
-- ───────────────────────────────────────────────────────────────────

variable {env : FnEnv} {N : ChanId → ℕ} in
/-- `Skip` has no local transition (it is terminal — no rule matches it). -/
theorem skip_no_localTr {σ : LocalStore} {γ : ChanView} {l : LocalLabel}
    {s' : LocalState} (h : LocalTr env N ⟨.skip, σ, γ⟩ l s') : False := by
  cases h

section GlobalDet

/-- Undeclared PDs sit at `Skip`: the runtime invariant that lets the routing
    argument dismiss steps attributed to PDs outside `prog.pds`. -/
def UndeclaredSkip (prog : Program) (gs : GlobalState) : Prop :=
  ∀ p, p ∉ prog.pds → gs.proc p = .skip

/-- `UndeclaredSkip` holds initially: every PD starts at `Skip`. -/
theorem undeclaredSkip_init (prog : Program) (initStore : InitStoreFn)
    (Γ₀ : ChanState) :
    UndeclaredSkip prog (initGlobalState initStore Γ₀) :=
  fun _ _ => rfl

/-- An undeclared PD's invocation is `Skip` too: it is in its event loop, and
    its body lookup misses. -/
theorem UndeclaredSkip.invocation {prog : Program} {gs : GlobalState}
    (hus : UndeclaredSkip prog gs) {p : PDId} (hp : p ∉ prog.pds) :
    gs.invocation prog p = .skip := by
  have hnone : prog.orchestrations.lookup p = none :=
    Finmap.lookup_eq_none.mpr (fun hmem => hp (Finmap.mem_keys.mpr hmem))
  rw [gs.invocation_of_skip (hus p hp)]
  simp [bodyOf, hnone]

theorem UndeclaredSkip.invocationState {prog : Program} {gs : GlobalState}
    (hus : UndeclaredSkip prog gs) {p : PDId} (hp : p ∉ prog.pds) :
    gs.invocationState prog p = ⟨.skip, gs.store p, gs.chan⟩ := by
  rw [GlobalState.invocationState, hus.invocation hp]

/-- `UndeclaredSkip` is preserved by every global transition: a step moves a
    residual only when it is a step or an offer of that PD's own invocation,
    which for an undeclared PD is `Skip` and has neither (`skip_no_localTr`,
    `skip_no_sendOffer`). -/
theorem undeclaredSkip_step {prog : Program} {env : FnEnv}
    {gs gs' : GlobalState} {α : GlobalLabel}
    (h : GlobalTr prog env gs α gs') (hus : UndeclaredSkip prog gs) :
    UndeclaredSkip prog gs' := by
  cases h with
  | @ileave p₀ l sp' gs hruns hloc =>
      intro q hq
      refine GlobalState.settle_proc_of_skip ?_
      cases hc : gs.calls p₀ with
      | cons f rest => rw [GlobalState.setRun_proc_of_cons hc]; exact hus q hq
      | nil =>
        rw [GlobalState.setRun_of_nil hc]
        rw [GlobalState.runState_of_nil hc] at hloc
        by_cases hqp : q = p₀
        · subst hqp
          exfalso
          rw [hus.invocationState hq] at hloc
          exact skip_no_localTr hloc
        · rw [gs.setLocalFrom_proc_ne sp' hqp]
          exact hus q hq
  | @gSync c ch v p₀ ss' sr' gs hch hkind hΓ hne hruns hsender hidle hs hr =>
      intro q hq
      refine GlobalState.settle_proc_of_skip ?_
      show (gs.setRun p₀ ss').proc q = .skip
      cases hc : gs.calls p₀ with
      | cons f rest => rw [GlobalState.setRun_proc_of_cons hc]; exact hus q hq
      | nil =>
        rw [GlobalState.setRun_of_nil hc]
        rw [GlobalState.runState_of_nil hc] at hs
        by_cases hqp : q = p₀
        · subst hqp
          exfalso
          rw [hus.invocationState hq] at hs
          exact skip_no_sendOffer hs
        · rw [gs.setLocalFrom_proc_ne ss' hqp]
          exact hus q hq

/-- `UndeclaredSkip` holds at every reachable configuration. -/
theorem undeclaredSkip_reachable {prog : Program} {env : FnEnv}
    {gs₀ gs : GlobalState}
    (hus₀ : UndeclaredSkip prog gs₀) (hreach : Reachable prog env gs₀ gs) :
    UndeclaredSkip prog gs := by
  obtain ⟨μs, hsteps⟩ := hreach
  revert hus₀
  induction hsteps with
  | refl => exact id
  | stepL hstep _ ih => exact fun h => ih (undeclaredSkip_step hstep h)

-- ───────────────────────────────────────────────────────────────────
-- What a thread runs: the facts, and the one thread
-- ───────────────────────────────────────────────────────────────────

/-- What the invariants give of the code PD `p`'s thread runs: the PD whose
    code it is is declared, the term has the bundle and the sync clause, and
    it sends and receives on that PD's channels only. -/
structure RunFacts (prog : Program) (gs : GlobalState) (p : PDId) : Prop where
  declared : gs.runner p ∈ prog.pds
  localWf : LocalWf (gs.runState prog p).proc
  syncFree : SyncFree prog (gs.runState prog p).proc
  sends : ∀ c, mentionsSend c (gs.runState prog p).proc →
    ∃ ch, prog.channels.lookup c = some ch ∧ ch.sender = gs.runner p
  recvs : ∀ c, mentionsRecv c (gs.runState prog p).proc →
    ∃ ch, prog.channels.lookup c = some ch ∧ ch.receiver = gs.runner p

/-- The facts of a thread in its `notified` (declared), or in a call. -/
theorem runFacts {prog : Program} {gs : GlobalState} (hwf : WellFormed prog)
    (hdf : DFInv prog gs) (hdet : DetInv prog gs) (hcall : CallInv prog gs) {p : PDId}
    (hp : gs.calls p = [] → p ∈ prog.pds) : RunFacts prog gs p := by
  cases hc : gs.calls p with
  | nil =>
    have hp := hp hc
    obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
    have hmb := hdf.invocation_mentionsBounded hp
    have hrun : gs.runner p = p := GlobalState.runner_of_nil hc
    have hst : gs.runState prog p = gs.invocationState prog p := GlobalState.runState_of_nil hc
    refine ⟨by rw [hrun]; exact hp, by rw [hst]; exact (hdet.invocation hwf hp).1,
      by rw [hst]; exact (hdet.invocation hwf hp).2, fun c hm => ?_, fun c hm => ?_⟩
    · rw [hst] at hm
      rw [hrun]
      have := hmb.1 c hm
      rw [bodyOf_eq hpd] at this
      exact (hwf.chanUsage p pd hpd).1 c this
    · rw [hst] at hm
      rw [hrun]
      have := hmb.2 c hm
      rw [bodyOf_eq hpd] at this
      exact (hwf.chanUsage p pd hpd).2 c this
  | cons f rest =>
    have hf : f ∈ gs.calls p := by rw [hc]; exact List.mem_cons_self
    obtain ⟨hmem, hlw, hm⟩ := hcall.frames p f hf
    obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hmem
    rw [protectedOf_eq hpd] at hm
    have hrun : gs.runner p = f.pd := GlobalState.runner_of_cons hc
    have hst : gs.runState prog p = ⟨f.proc, gs.store f.pd, gs.chan⟩ :=
      GlobalState.runState_of_cons hc
    refine ⟨by rw [hrun]; exact hmem, by rw [hst]; exact hlw,
      by rw [hst]; exact (hdet.frames p f hf).2, fun c hc' => ?_, fun c hc' => ?_⟩
    · rw [hst] at hc'
      rw [hrun]
      exact (hwf.protectedWf.chanUsage f.pd pd hpd).1 c (hm.1 c hc')
    · rw [hst] at hc'
      rw [hrun]
      obtain ⟨ch, hch, hr, -⟩ := (hwf.protectedWf.chanUsage f.pd pd hpd).2 c (hm.2 c hc')
      exact ⟨ch, hch, hr⟩

/-- A thread in its `notified` that takes a step is its declared PD's (an
    undeclared PD's invocation is `Skip`, which has no step). -/
theorem mem_pds_of_localTr {prog : Program} {env : FnEnv} {gs : GlobalState}
    {p : PDId} {l : LocalLabel} {sp' : LocalState}
    (hus : UndeclaredSkip prog gs)
    (hloc : LocalTr env prog.capacity (gs.runState prog p) l sp') :
    gs.calls p = [] → p ∈ prog.pds := by
  intro hc
  by_contra hp
  rw [GlobalState.runState_of_nil hc, hus.invocationState hp] at hloc
  exact skip_no_localTr hloc

/-- A thread in its `notified` that makes a send offer is its declared PD's
    (`Skip` offers nothing). -/
theorem mem_pds_of_sendOffer {prog : Program} {env : FnEnv} {gs : GlobalState}
    {p : PDId} {c : ChanId} {v : Val} {sp' : LocalState}
    (hus : UndeclaredSkip prog gs)
    (h : SendOffer env prog.capacity (gs.runState prog p) c v sp') :
    gs.calls p = [] → p ∈ prog.pds := by
  intro hc
  by_contra hp
  rw [GlobalState.runState_of_nil hc, hus.invocationState hp] at h
  exact skip_no_sendOffer h

/-- **A PD's code runs on one thread**: its own, in `notified`, while it
    serves no call; or the thread of the caller it serves. -/
theorem thread_unique {prog : Program} {gs : GlobalState} (hcall : CallInv prog gs)
    {p₁ p₂ : PDId} (hr₁ : gs.runs p₁) (hr₂ : gs.runs p₂)
    (h : gs.runner p₁ = gs.runner p₂) : p₁ = p₂ := by
  cases hc₁ : gs.calls p₁ with
  | nil =>
    cases hc₂ : gs.calls p₂ with
    | nil => rwa [GlobalState.runner_of_nil hc₁, GlobalState.runner_of_nil hc₂] at h
    | cons f₂ rest₂ =>
      rw [GlobalState.runner_of_nil hc₁, GlobalState.runner_of_cons hc₂] at h
      exact absurd (h ▸ GlobalState.serving_runner hc₂) (hr₁ hc₁)
  | cons f₁ rest₁ =>
    cases hc₂ : gs.calls p₂ with
    | nil =>
      rw [GlobalState.runner_of_cons hc₁, GlobalState.runner_of_nil hc₂] at h
      exact absurd (h ▸ GlobalState.serving_runner hc₁) (hr₂ hc₂)
    | cons f₂ rest₂ =>
      rw [GlobalState.runner_of_cons hc₁, GlobalState.runner_of_cons hc₂] at h
      exact hcall.unique p₁ p₂ f₁ (by rw [hc₁]; exact List.mem_cons_self)
        f₂ (by rw [hc₂]; exact List.mem_cons_self) h

-- ───────────────────────────────────────────────────────────────────
-- Inversions
-- ───────────────────────────────────────────────────────────────────

/-- Inversion of a transition whose label is not a call: it is an `Ileave`
    step of some thread. -/
theorem globalTr_local_inv {prog : Program} {env : FnEnv} {gs gs' : GlobalState}
    {α : GlobalLabel} (h : GlobalTr prog env gs α gs') (hα : ∀ c v, α ≠ .sync c v) :
    ∃ (p : PDId) (l : LocalLabel) (sp' : LocalState),
      gs.runs p ∧ α = liftLabel (gs.runner p) l ∧
      LocalTr env prog.capacity (gs.runState prog p) l sp' ∧
      gs' = (gs.setRun p sp').settle prog := by
  cases h with
  | @ileave p l sp' gs hruns hloc => exact ⟨p, l, sp', hruns, rfl, hloc, rfl⟩
  | gSync => exact absurd rfl (hα _ _)

/-- Inversion of a sync-labelled global transition: it is a `G-Sync` call on
    the labelled channel (`Ileave` never emits a sync label,
    `liftLabel_ne_sync`). -/
theorem globalTr_sync_inv {prog : Program} {env : FnEnv} {gs gs' : GlobalState}
    {α : GlobalLabel} {c : ChanId} {v : Val}
    (h : GlobalTr prog env gs α gs') (hα : α = .sync c v) :
    ∃ (ch : Chan) (p : PDId) (ss' sr' : LocalState),
      prog.channels.lookup c = some ch ∧ ch.kind = .sync ∧
      gs.runs p ∧ gs.runner p = ch.sender ∧
      SendOffer env prog.capacity (gs.runState prog p) c v ss' ∧
      RecvOffer env prog.capacity
        ⟨protectedOf prog ch.receiver, gs.store ch.receiver, gs.chan⟩ c v sr' ∧
      gs' = ((gs.setRun p ss').enter p ch.receiver sr').settle prog := by
  cases h with
  | @ileave p l _ _ _ _ => exact absurd hα (liftLabel_ne_sync _ l c v)
  | @gSync c' ch v' p ss' sr' gs hch hkind hΓ hne hruns hsender hidle hs hr =>
      obtain ⟨rfl, rfl⟩ : c' = c ∧ v' = v := by
        constructor <;> [exact (GlobalLabel.sync.injEq .. ▸ hα).1;
                         exact (GlobalLabel.sync.injEq .. ▸ hα).2]
      exact ⟨ch, p, ss', sr', hch, hkind, hruns, hsender, hs, hr, rfl⟩

-- ───────────────────────────────────────────────────────────────────
-- thm:determinism, per label
-- ───────────────────────────────────────────────────────────────────

/-- Two steps of threads that run the same PD's code, with the same event,
    have the same successor: it is one thread (`thread_unique`), and its
    step is unique (`local_det_wf`). -/
theorem global_det_local {prog : Program} {env : FnEnv} {gs : GlobalState}
    (hwf : WellFormed prog) (hdf : DFInv prog gs) (hdet : DetInv prog gs)
    (hus : UndeclaredSkip prog gs) (hcall : CallInv prog gs)
    {p₁ p₂ : PDId} {l₁ l₂ : LocalLabel} {sp₁ sp₂ : LocalState}
    (hr₁ : gs.runs p₁) (hr₂ : gs.runs p₂) (hrunner : gs.runner p₁ = gs.runner p₂)
    (hbase : l₁.base = l₂.base)
    (hloc₁ : LocalTr env prog.capacity (gs.runState prog p₁) l₁ sp₁)
    (hloc₂ : LocalTr env prog.capacity (gs.runState prog p₂) l₂ sp₂) :
    (gs.setRun p₁ sp₁).settle prog = (gs.setRun p₂ sp₂).settle prog := by
  obtain rfl := thread_unique hcall hr₁ hr₂ hrunner
  have hf := runFacts hwf hdf hdet hcall (mem_pds_of_localTr hus hloc₁)
  rw [local_det_wf hf.localWf hbase hloc₁ hloc₂]

/-- **Per-label determinism, the labels of a local step** (`thm:determinism`,
    cases `α`, `c!v`, `c?v`). A computation event names the PD whose code
    ran. A channel event's channel has one declared sender and one receiver,
    and the code that ran is theirs (`RunFacts`). -/
theorem global_det_ileave {prog : Program} {env : FnEnv} {gs gs₁ gs₂ : GlobalState}
    {α : GlobalLabel} (hα : ∀ c v, α ≠ .sync c v)
    (hwf : WellFormed prog) (hdf : DFInv prog gs) (hdet : DetInv prog gs)
    (hus : UndeclaredSkip prog gs) (hcall : CallInv prog gs)
    (h₁ : GlobalTr prog env gs α gs₁) (h₂ : GlobalTr prog env gs α gs₂) : gs₁ = gs₂ := by
  obtain ⟨p₁, l₁, sp₁, hr₁, hα₁, hloc₁, rfl⟩ := globalTr_local_inv h₁ hα
  obtain ⟨p₂, l₂, sp₂, hr₂, hα₂, hloc₂, rfl⟩ := globalTr_local_inv h₂ hα
  have hf₁ := runFacts hwf hdf hdet hcall (mem_pds_of_localTr hus hloc₁)
  have hf₂ := runFacts hwf hdf hdet hcall (mem_pds_of_localTr hus hloc₂)
  cases α with
  | comp q a =>
    obtain ⟨hq₁, hb₁⟩ := liftLabel_eq_comp hα₁.symm
    obtain ⟨hq₂, hb₂⟩ := liftLabel_eq_comp hα₂.symm
    exact global_det_local hwf hdf hdet hus hcall hr₁ hr₂ (hq₁.trans hq₂.symm)
      (hb₁.trans hb₂.symm) hloc₁ hloc₂
  | send c v =>
    have hb₁ := liftLabel_eq_send hα₁.symm
    have hb₂ := liftLabel_eq_send hα₂.symm
    obtain ⟨ch₁, hch₁, hs₁⟩ := hf₁.sends c (localTr_send_mentions hloc₁ hb₁)
    obtain ⟨ch₂, hch₂, hs₂⟩ := hf₂.sends c (localTr_send_mentions hloc₂ hb₂)
    obtain rfl : ch₁ = ch₂ := Option.some.inj (hch₁.symm.trans hch₂)
    exact global_det_local hwf hdf hdet hus hcall hr₁ hr₂ (hs₁.symm.trans hs₂)
      (hb₁.trans hb₂.symm) hloc₁ hloc₂
  | recv c v =>
    have hb₁ := liftLabel_eq_recv hα₁.symm
    have hb₂ := liftLabel_eq_recv hα₂.symm
    obtain ⟨ch₁, hch₁, hs₁⟩ := hf₁.recvs c (localTr_recv_mentions hloc₁ hb₁)
    obtain ⟨ch₂, hch₂, hs₂⟩ := hf₂.recvs c (localTr_recv_mentions hloc₂ hb₂)
    obtain rfl : ch₁ = ch₂ := Option.some.inj (hch₁.symm.trans hch₂)
    exact global_det_local hwf hdf hdet hus hcall hr₁ hr₂ (hs₁.symm.trans hs₂)
      (hb₁.trans hb₂.symm) hloc₁ hloc₂
  | sync c v => exact absurd rfl (hα c v)

/-- **Per-label determinism, sync labels** (`thm:determinism`, case `c.v`): a
    call's label names its channel, whose declared sender is the PD whose
    code offers the send. That code runs on one thread (`thread_unique`),
    and has the bundle and the sync clause (`RunFacts`), as the receiver's
    protected body has; so both offers are unique on a sync channel
    (`sendOffer_det_wf`, `recvOffer_det_wf`). -/
theorem global_det_sync {prog : Program} {env : FnEnv} {gs gs₁ gs₂ : GlobalState}
    {c : ChanId} {v : Val}
    (hwf : WellFormed prog) (hdf : DFInv prog gs) (hdet : DetInv prog gs)
    (hus : UndeclaredSkip prog gs) (hcall : CallInv prog gs)
    (h₁ : GlobalTr prog env gs (.sync c v) gs₁)
    (h₂ : GlobalTr prog env gs (.sync c v) gs₂) : gs₁ = gs₂ := by
  obtain ⟨ch₁, p₁, ss₁, sr₁, hch₁, hk₁, hr₁, hsd₁, hs₁, hrv₁, rfl⟩ := globalTr_sync_inv h₁ rfl
  obtain ⟨ch₂, p₂, ss₂, sr₂, hch₂, _, hr₂, hsd₂, hs₂, hrv₂, rfl⟩ := globalTr_sync_inv h₂ rfl
  obtain rfl : ch₁ = ch₂ := Option.some.inj (hch₁.symm.trans hch₂)
  obtain rfl := thread_unique hcall hr₁ hr₂ (hsd₁.trans hsd₂.symm)
  have hc : c ∈ prog.syncChans := Program.mem_syncChans_of_lookup hch₁ hk₁
  have hf := runFacts hwf hdf hdet hcall (mem_pds_of_sendOffer hus hs₁)
  obtain ⟨hkr, hsfr⟩ := hwf.protected_det (hwf.chanEp c ch₁ hch₁)
  obtain ⟨-, rfl⟩ := sendOffer_det_wf hf.localWf hf.syncFree hc hs₁ hs₂
  obtain rfl := recvOffer_det_wf hkr hsfr hc hrv₁ hrv₂
  rfl

-- ───────────────────────────────────────────────────────────────────
-- thm:determinism
-- ───────────────────────────────────────────────────────────────────

/-- **Per-label determinism at a configuration.** For every label `α ∈ Σ_g`,
    a configuration satisfying the runtime invariants has at most one
    `α`-successor. -/
theorem global_det {prog : Program} {env : FnEnv} {gs gs₁ gs₂ : GlobalState}
    {α : GlobalLabel}
    (hwf : WellFormed prog) (hdf : DFInv prog gs) (hdet : DetInv prog gs)
    (hus : UndeclaredSkip prog gs) (hcall : CallInv prog gs)
    (h₁ : GlobalTr prog env gs α gs₁) (h₂ : GlobalTr prog env gs α gs₂) :
    gs₁ = gs₂ := by
  cases α with
  | comp q a => exact global_det_ileave (by simp) hwf hdf hdet hus hcall h₁ h₂
  | send c v => exact global_det_ileave (by simp) hwf hdf hdet hus hcall h₁ h₂
  | recv c v => exact global_det_ileave (by simp) hwf hdf hdet hus hcall h₁ h₂
  | sync c v => exact global_det_sync hwf hdf hdet hus hcall h₁ h₂

/-- **thm:determinism.** In a well-formed system, every reachable configuration
    has at most one `α`-successor for every label `α ∈ Σ_g`. The runtime
    invariants (`DFInv`, `DetInv`, `UndeclaredSkip`, `CallInv`) are carried
    from the start configuration, where they are assumed. -/
theorem determinism {prog : Program} {env : FnEnv} {gs₀ gs gs₁ gs₂ : GlobalState}
    {α : GlobalLabel}
    (hwf : WellFormed prog)
    (hdf₀ : DFInv prog gs₀) (hdet₀ : DetInv prog gs₀) (hus₀ : UndeclaredSkip prog gs₀)
    (hcall₀ : CallInv prog gs₀)
    (hreach : Reachable prog env gs₀ gs)
    (h₁ : GlobalTr prog env gs α gs₁) (h₂ : GlobalTr prog env gs α gs₂) :
    gs₁ = gs₂ :=
  global_det hwf (dfInv_reachable hwf hdf₀ hreach) (detInv_reachable hwf hdet₀ hreach)
    (undeclaredSkip_reachable hus₀ hreach) (callInv_reachable hwf hcall₀ hreach) h₁ h₂

/-- `thm:determinism` anchored at the initial configuration, where all four
    runtime invariants hold by construction: the only hypotheses are
    well-formedness and reachability. -/
theorem determinism_init {prog : Program} {env : FnEnv} {initStore : InitStoreFn}
    {Γ₀ : ChanState} {gs gs₁ gs₂ : GlobalState} {α : GlobalLabel}
    (hwf : WellFormed prog)
    (hreach : Reachable prog env (initGlobalState initStore Γ₀) gs)
    (h₁ : GlobalTr prog env gs α gs₁) (h₂ : GlobalTr prog env gs α gs₂) :
    gs₁ = gs₂ :=
  determinism hwf (dfInv_init prog initStore Γ₀) (detInv_init prog initStore Γ₀)
    (undeclaredSkip_init prog initStore Γ₀) (callInv_init prog initStore Γ₀) hreach h₁ h₂

end GlobalDet

end CoreFi
