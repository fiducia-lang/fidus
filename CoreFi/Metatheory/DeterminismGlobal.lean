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
  with the bound on a residual's channels (`DFInv`, `RunFacts`) this pins
  the stepping PD to the channel's declared endpoint. `UndeclaredSkip`
  dismisses steps attributed to PDs outside `prog.pds` (they sit at `Skip`,
  and so does their invocation, which has no step and no offer), and is
  carried along runs.
* **Local determinism from well-formedness** — `local_det_wf`
  (`Metatheory/DeterminismWf.lean`) for steps and `sendOffer_det_wf` /
  `recvOffer_det_wf` (`Metatheory/SyncDeterminismWf.lean`) for the offers of
  a rendezvous, applied to the sender's invocation and to the receiver's
  `protected` body, whose bundle and sync clause `DFInv`, `DetInv` and
  `WellFormed` provide at every reachable configuration.
* **`global_det_local` / `global_det_sync`** — the statements for a local
  step and for a rendezvous, and **`global_det`** for every label.
  **`determinism`** discharges the runtime invariants from the initial
  configuration: the theorem's only hypotheses are `WellFormed` and
  reachability.

The theorems are stated for the glts on MicroKit (`GlobalTr MicroKit`).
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

/-- `UndeclaredSkip` is preserved by every step of the glts on MicroKit: a
    step moves a residual only when it is a step or an offer of that PD's
    invocation, which for an undeclared PD is `Skip` and has neither
    (`skip_no_localTr`, `skip_no_sendOffer`), or when the PD is the receiver
    of a rendezvous, which is declared (`ChanEndpointsWf`). -/
theorem undeclaredSkip_step {prog : Program} {env : FnEnv}
    {gs gs' : GlobalState} {α : GlobalLabel} (hwf : WellFormed prog)
    (h : GlobalTr MicroKit prog env gs α gs') (hus : UndeclaredSkip prog gs) :
    UndeclaredSkip prog gs' := by
  cases h with
  | @ileave p₀ l sp' gs hloc =>
      intro q hq
      refine GlobalState.settle_proc_of_skip ?_
      by_cases hqp : q = p₀
      · subst hqp
        exfalso
        have hloc' : LocalTr env prog.capacity (gs.invocationState prog q) l sp' := hloc
        rw [hus.invocationState hq] at hloc'
        exact skip_no_localTr hloc'
      · rw [gs.setLocalFrom_proc_ne sp' hqp]
        exact hus q hq
  | @gSync c ch v ss' sr' gs hch hkind hΓ hne hready hs hr =>
      intro q hq
      refine GlobalState.settle_proc_of_skip ?_
      have hqr : q ≠ ch.receiver := fun h => hq (h ▸ hwf.chanEp c ch hch)
      rw [GlobalState.setLocalFrom_proc_ne _ sr' hqr]
      by_cases hqs : q = ch.sender
      · subst hqs
        exfalso
        have hs' : SendOffer env prog.capacity (gs.invocationState prog ch.sender) c v ss' := hs
        rw [hus.invocationState hq] at hs'
        exact skip_no_sendOffer hs'
      · rw [gs.setLocalFrom_proc_ne ss' hqs]
        exact hus q hq

/-- `UndeclaredSkip` holds at every reachable configuration. -/
theorem undeclaredSkip_reachable {prog : Program} {env : FnEnv}
    {gs₀ gs : GlobalState} (hwf : WellFormed prog)
    (hus₀ : UndeclaredSkip prog gs₀) (hreach : Reachable MicroKit prog env gs₀ gs) :
    UndeclaredSkip prog gs := by
  obtain ⟨μs, hsteps⟩ := hreach
  revert hus₀
  induction hsteps with
  | refl => exact id
  | stepL hstep _ ih => exact fun h => ih (undeclaredSkip_step hwf hstep h)

-- ───────────────────────────────────────────────────────────────────
-- What a PD runs: the facts
-- ───────────────────────────────────────────────────────────────────

/-- What the invariants give of what a declared PD runs: the term has the
    bundle and the sync clause, and it sends and receives on that PD's
    channels only. -/
structure RunFacts (prog : Program) (gs : GlobalState) (p : PDId) : Prop where
  localWf : LocalWf (gs.invocation prog p)
  syncFree : SyncFree prog (gs.invocation prog p)
  sends : ∀ c, mentionsSend c (gs.invocation prog p) →
    ∃ ch, prog.channels.lookup c = some ch ∧ ch.sender = p
  recvs : ∀ c, mentionsRecv c (gs.invocation prog p) →
    ∃ ch, prog.channels.lookup c = some ch ∧ ch.receiver = p

/-- The facts of a declared PD. -/
theorem runFacts {prog : Program} {gs : GlobalState} (hwf : WellFormed prog)
    (hdf : DFInv prog gs) (hdet : DetInv prog gs) {p : PDId} (hp : p ∈ prog.pds) :
    RunFacts prog gs p :=
  ⟨(hdet.invocation hwf hp).1, (hdet.invocation hwf hp).2,
    (hdf.invocation_mentionsBounded hwf hp).1, (hdf.invocation_mentionsBounded hwf hp).2⟩

/-- A PD that takes a step is declared (an undeclared PD's invocation is
    `Skip`, which has no step). -/
theorem mem_pds_of_localTr {prog : Program} {env : FnEnv} {gs : GlobalState}
    {p : PDId} {l : LocalLabel} {sp' : LocalState}
    (hus : UndeclaredSkip prog gs)
    (hloc : LocalTr env prog.capacity (gs.invocationState prog p) l sp') : p ∈ prog.pds := by
  by_contra hp
  rw [hus.invocationState hp] at hloc
  exact skip_no_localTr hloc

/-- A PD that makes a send offer is declared (`Skip` offers nothing). -/
theorem mem_pds_of_sendOffer {prog : Program} {env : FnEnv} {gs : GlobalState}
    {p : PDId} {c : ChanId} {v : Val} {sp' : LocalState}
    (hus : UndeclaredSkip prog gs)
    (h : SendOffer env prog.capacity (gs.invocationState prog p) c v sp') : p ∈ prog.pds := by
  by_contra hp
  rw [hus.invocationState hp] at h
  exact skip_no_sendOffer h

-- ───────────────────────────────────────────────────────────────────
-- Inversions
-- ───────────────────────────────────────────────────────────────────

/-- Inversion of a transition whose label is not a sync: it is an `Ileave`
    step of some PD. -/
theorem globalTr_local_inv {prog : Program} {env : FnEnv} {gs gs' : GlobalState}
    {α : GlobalLabel} (h : GlobalTr MicroKit prog env gs α gs') (hα : ∀ c v, α ≠ .sync c v) :
    ∃ (p : PDId) (l : LocalLabel) (sp' : LocalState),
      α = liftLabel p l ∧
      LocalTr env prog.capacity (gs.invocationState prog p) l sp' ∧
      gs' = (gs.setLocalFrom p sp').settle prog := by
  cases h with
  | @ileave p l sp' gs hloc => exact ⟨p, l, sp', rfl, hloc, rfl⟩
  | gSync => exact absurd rfl (hα _ _)

/-- Inversion of a sync-labelled transition: it is a `G-Sync` rendezvous on
    the labelled channel (`Ileave` never emits a sync label,
    `liftLabel_ne_sync`). -/
theorem globalTr_sync_inv {prog : Program} {env : FnEnv} {gs gs' : GlobalState}
    {α : GlobalLabel} {c : ChanId} {v : Val}
    (h : GlobalTr MicroKit prog env gs α gs') (hα : α = .sync c v) :
    ∃ (ch : Chan) (ss' sr' : LocalState),
      prog.channels.lookup c = some ch ∧ ch.kind = .sync ∧
      SendOffer env prog.capacity (gs.invocationState prog ch.sender) c v ss' ∧
      RecvOffer env prog.capacity
        ⟨protectedOf prog ch.receiver, gs.store ch.receiver, gs.chan⟩ c v sr' ∧
      gs' = ((gs.setLocalFrom ch.sender ss').setLocalFrom ch.receiver sr').settle prog := by
  cases h with
  | @ileave p l _ _ _ => exact absurd hα (liftLabel_ne_sync _ l c v)
  | @gSync c' ch v' ss' sr' gs hch hkind hΓ hne hready hs hr =>
      obtain ⟨rfl, rfl⟩ : c' = c ∧ v' = v := by
        constructor <;> [exact (GlobalLabel.sync.injEq .. ▸ hα).1;
                         exact (GlobalLabel.sync.injEq .. ▸ hα).2]
      exact ⟨ch, ss', sr', hch, hkind, hs, hr, rfl⟩

-- ───────────────────────────────────────────────────────────────────
-- thm:determinism, per label
-- ───────────────────────────────────────────────────────────────────

/-- Two steps of the same PD with the same event have the same successor: its
    step is unique (`local_det_wf`). -/
theorem global_det_local {prog : Program} {env : FnEnv} {gs : GlobalState}
    (hwf : WellFormed prog) (hdf : DFInv prog gs) (hdet : DetInv prog gs)
    (hus : UndeclaredSkip prog gs)
    {p : PDId} {l₁ l₂ : LocalLabel} {sp₁ sp₂ : LocalState}
    (hbase : l₁.base = l₂.base)
    (hloc₁ : LocalTr env prog.capacity (gs.invocationState prog p) l₁ sp₁)
    (hloc₂ : LocalTr env prog.capacity (gs.invocationState prog p) l₂ sp₂) :
    (gs.setLocalFrom p sp₁).settle prog = (gs.setLocalFrom p sp₂).settle prog := by
  have hf := runFacts hwf hdf hdet (mem_pds_of_localTr hus hloc₁)
  rw [local_det_wf hf.localWf hbase hloc₁ hloc₂]

/-- **Per-label determinism, the labels of a local step** (`thm:determinism`,
    cases `α`, `c!v`, `c?v`). A computation event names its PD. A channel
    event's channel has one declared sender and one receiver, and the PD that
    stepped is that endpoint (`RunFacts`). -/
theorem global_det_ileave {prog : Program} {env : FnEnv} {gs gs₁ gs₂ : GlobalState}
    {α : GlobalLabel} (hα : ∀ c v, α ≠ .sync c v)
    (hwf : WellFormed prog) (hdf : DFInv prog gs) (hdet : DetInv prog gs)
    (hus : UndeclaredSkip prog gs)
    (h₁ : GlobalTr MicroKit prog env gs α gs₁) (h₂ : GlobalTr MicroKit prog env gs α gs₂) :
    gs₁ = gs₂ := by
  obtain ⟨p₁, l₁, sp₁, hα₁, hloc₁, rfl⟩ := globalTr_local_inv h₁ hα
  obtain ⟨p₂, l₂, sp₂, hα₂, hloc₂, rfl⟩ := globalTr_local_inv h₂ hα
  have hf₁ := runFacts hwf hdf hdet (mem_pds_of_localTr hus hloc₁)
  have hf₂ := runFacts hwf hdf hdet (mem_pds_of_localTr hus hloc₂)
  cases α with
  | comp q a =>
    obtain ⟨hq₁, hb₁⟩ := liftLabel_eq_comp hα₁.symm
    obtain ⟨hq₂, hb₂⟩ := liftLabel_eq_comp hα₂.symm
    obtain rfl : p₁ = p₂ := hq₁.trans hq₂.symm
    exact global_det_local hwf hdf hdet hus (hb₁.trans hb₂.symm) hloc₁ hloc₂
  | send c v =>
    have hb₁ := liftLabel_eq_send hα₁.symm
    have hb₂ := liftLabel_eq_send hα₂.symm
    obtain ⟨ch₁, hch₁, hs₁⟩ := hf₁.sends c (localTr_send_mentions hloc₁ hb₁)
    obtain ⟨ch₂, hch₂, hs₂⟩ := hf₂.sends c (localTr_send_mentions hloc₂ hb₂)
    obtain rfl : ch₁ = ch₂ := Option.some.inj (hch₁.symm.trans hch₂)
    obtain rfl : p₁ = p₂ := hs₁.symm.trans hs₂
    exact global_det_local hwf hdf hdet hus (hb₁.trans hb₂.symm) hloc₁ hloc₂
  | recv c v =>
    have hb₁ := liftLabel_eq_recv hα₁.symm
    have hb₂ := liftLabel_eq_recv hα₂.symm
    obtain ⟨ch₁, hch₁, hs₁⟩ := hf₁.recvs c (localTr_recv_mentions hloc₁ hb₁)
    obtain ⟨ch₂, hch₂, hs₂⟩ := hf₂.recvs c (localTr_recv_mentions hloc₂ hb₂)
    obtain rfl : ch₁ = ch₂ := Option.some.inj (hch₁.symm.trans hch₂)
    obtain rfl : p₁ = p₂ := hs₁.symm.trans hs₂
    exact global_det_local hwf hdf hdet hus (hb₁.trans hb₂.symm) hloc₁ hloc₂
  | sync c v => exact absurd rfl (hα c v)

/-- **Per-label determinism, sync labels** (`thm:determinism`, case `c.v`): a
    rendezvous's label names its channel, whose declared sender offers the
    send. Its invocation has the bundle and the sync clause (`RunFacts`), as
    the receiver's protected body has; so both offers are unique on a sync
    channel (`sendOffer_det_wf`, `recvOffer_det_wf`). -/
theorem global_det_sync {prog : Program} {env : FnEnv} {gs gs₁ gs₂ : GlobalState}
    {c : ChanId} {v : Val}
    (hwf : WellFormed prog) (hdf : DFInv prog gs) (hdet : DetInv prog gs)
    (hus : UndeclaredSkip prog gs)
    (h₁ : GlobalTr MicroKit prog env gs (.sync c v) gs₁)
    (h₂ : GlobalTr MicroKit prog env gs (.sync c v) gs₂) : gs₁ = gs₂ := by
  obtain ⟨ch₁, ss₁, sr₁, hch₁, hk₁, hs₁, hrv₁, rfl⟩ := globalTr_sync_inv h₁ rfl
  obtain ⟨ch₂, ss₂, sr₂, hch₂, _, hs₂, hrv₂, rfl⟩ := globalTr_sync_inv h₂ rfl
  obtain rfl : ch₁ = ch₂ := Option.some.inj (hch₁.symm.trans hch₂)
  have hc : c ∈ prog.syncChans := Program.mem_syncChans_of_lookup hch₁ hk₁
  have hf := runFacts hwf hdf hdet (mem_pds_of_sendOffer hus hs₁)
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
    (hus : UndeclaredSkip prog gs)
    (h₁ : GlobalTr MicroKit prog env gs α gs₁) (h₂ : GlobalTr MicroKit prog env gs α gs₂) :
    gs₁ = gs₂ := by
  cases α with
  | comp q a => exact global_det_ileave (by simp) hwf hdf hdet hus h₁ h₂
  | send c v => exact global_det_ileave (by simp) hwf hdf hdet hus h₁ h₂
  | recv c v => exact global_det_ileave (by simp) hwf hdf hdet hus h₁ h₂
  | sync c v => exact global_det_sync hwf hdf hdet hus h₁ h₂

/-- **thm:determinism.** In a well-formed system, every reachable configuration
    of the glts on MicroKit has at most one `α`-successor for every label
    `α ∈ Σ_g`. The runtime invariants (`DFInv`, `DetInv`, `UndeclaredSkip`)
    are carried from the start configuration, where they are assumed. -/
theorem determinism {prog : Program} {env : FnEnv} {gs₀ gs gs₁ gs₂ : GlobalState}
    {α : GlobalLabel}
    (hwf : WellFormed prog)
    (hdf₀ : DFInv prog gs₀) (hdet₀ : DetInv prog gs₀) (hus₀ : UndeclaredSkip prog gs₀)
    (hreach : Reachable MicroKit prog env gs₀ gs)
    (h₁ : GlobalTr MicroKit prog env gs α gs₁) (h₂ : GlobalTr MicroKit prog env gs α gs₂) :
    gs₁ = gs₂ :=
  global_det hwf (dfInv_reachable hwf hdf₀ hreach) (detInv_reachable hwf hdet₀ hreach)
    (undeclaredSkip_reachable hwf hus₀ hreach) h₁ h₂

/-- `thm:determinism` anchored at the initial configuration, where the runtime
    invariants hold by construction: the only hypotheses are well-formedness
    and reachability. -/
theorem determinism_init {prog : Program} {env : FnEnv} {initStore : InitStoreFn}
    {Γ₀ : ChanState} {gs gs₁ gs₂ : GlobalState} {α : GlobalLabel}
    (hwf : WellFormed prog)
    (hreach : Reachable MicroKit prog env (initGlobalState initStore Γ₀) gs)
    (h₁ : GlobalTr MicroKit prog env gs α gs₁) (h₂ : GlobalTr MicroKit prog env gs α gs₂) :
    gs₁ = gs₂ :=
  determinism hwf (dfInv_init prog initStore Γ₀) (detInv_init prog initStore Γ₀)
    (undeclaredSkip_init prog initStore Γ₀) hreach h₁ h₂

end GlobalDet

end CoreFi
