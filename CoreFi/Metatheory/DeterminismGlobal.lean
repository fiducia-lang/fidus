import CoreFi.Metatheory.SyncDeterminismWf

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
  with `DFInv`'s `MentionsBounded` and `ChanUsageWf` this pins the stepping
  PD to the channel's declared endpoint. `UndeclaredSkip` dismisses steps
  attributed to PDs outside `prog.pds` (they sit at `Skip`, and so does their
  invocation, which has no step and no offer), and is carried along
  `GlobalTr` runs.
* **Local determinism from well-formedness** — `local_det_wf`
  (`Metatheory/DeterminismWf.lean`) for steps and `sendOffer_det_wf` /
  `recvOffer_det_wf` (`Metatheory/SyncDeterminismWf.lean`) for rendezvous offers,
  applied to the stepping PD's invocation, whose bundle and sync clause
  `DFInv` and `DetInv` provide at every reachable configuration.
* **`global_det_comp` / `global_det_send` / `global_det_recv` /
  `global_det_sync`** — the per-label statements, and **`global_det`** for
  every label. **`determinism`** discharges the runtime invariants from the
  initial configuration: the theorem's only hypotheses are `WellFormed` and
  reachability.
-/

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

/-- An undeclared PD's invocation is `Skip` too: its residual is `Skip`, which
    is terminated, and its body lookup misses. -/
theorem UndeclaredSkip.invocation {prog : Program} {gs : GlobalState}
    (hus : UndeclaredSkip prog gs) {p : PDId} (hp : p ∉ prog.pds) :
    gs.invocation prog p = .skip := by
  have hnone : prog.orchestrations.lookup p = none :=
    Finmap.lookup_eq_none.mpr (fun hmem => hp (Finmap.mem_keys.mpr hmem))
  rw [gs.invocation_of_terminated (by rw [hus p hp]; trivial)]
  simp [bodyOf, hnone]

theorem UndeclaredSkip.invocationState {prog : Program} {gs : GlobalState}
    (hus : UndeclaredSkip prog gs) {p : PDId} (hp : p ∉ prog.pds) :
    gs.invocationState prog p = ⟨.skip, gs.store p, gs.chan⟩ := by
  rw [GlobalState.invocationState, hus.invocation hp]

/-- `UndeclaredSkip` is preserved by every global transition: a step of PD
    `p₀` either leaves an undeclared PD's process untouched, or — if `p₀`
    itself were undeclared — would be a local step of a `Skip` invocation,
    which is impossible (`skip_no_localTr`). -/
theorem undeclaredSkip_step {prog : Program} {env : FnEnv}
    {gs gs' : GlobalState} {α : GlobalLabel}
    (h : GlobalTr prog env gs α gs') (hus : UndeclaredSkip prog gs) :
    UndeclaredSkip prog gs' := by
  cases h with
  | @ileave p₀ l sp' gs hloc =>
      intro q hq
      by_cases hqp : q = p₀
      · subst hqp
        exfalso
        rw [hus.invocationState hq] at hloc
        exact skip_no_localTr hloc
      · rw [gs.setLocalFrom_proc_ne sp' hqp]
        exact hus q hq
  | @gSync c ch v ss' sr' gs hch hkind hΓ hne hs hr =>
      -- An undeclared endpoint would have to offer from `Skip` — impossible.
      intro q hq
      by_cases hqr : q = ch.receiver
      · subst hqr
        exfalso
        rw [hus.invocationState hq] at hr
        exact skip_no_recvOffer hr
      · rw [(gs.setLocalFrom ch.sender ss').setLocalFrom_proc_ne sr' hqr]
        by_cases hqs : q = ch.sender
        · subst hqs
          exfalso
          rw [hus.invocationState hq] at hs
          exact skip_no_sendOffer hs
        · rw [gs.setLocalFrom_proc_ne ss' hqs]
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
-- thm:determinism over the direct glts: per-label successor uniqueness
-- for computation-event, send and recv labels
-- ───────────────────────────────────────────────────────────────────

/-- Inversion of a computation-event-labelled transition: it is an `Ileave`
    step of the PD named in the label, whose local label has base `α`. -/
theorem globalTr_comp_inv {prog : Program} {env : FnEnv} {gs gs' : GlobalState}
    {α : GlobalLabel} {q : PDId} {a : Var}
    (h : GlobalTr prog env gs α gs') (hα : α = .comp q a) :
    ∃ (l : LocalLabel) (sp' : LocalState),
      l.base = .comp a ∧
      LocalTr env prog.capacity (gs.invocationState prog q) l sp' ∧
      gs' = gs.setLocalFrom q sp' := by
  cases h with
  | @ileave p l sp' gs hloc =>
      obtain ⟨rfl, hb⟩ := liftLabel_eq_comp hα
      exact ⟨l, sp', hb, hloc, rfl⟩
  | gSync _ _ _ _ _ _ => simp at hα

/-- Inversion of a send-labelled transition: an `Ileave` step of some PD
    whose local label has base `c!v`. -/
theorem globalTr_send_inv {prog : Program} {env : FnEnv} {gs gs' : GlobalState}
    {α : GlobalLabel} {c : ChanId} {v : Val}
    (h : GlobalTr prog env gs α gs') (hα : α = .send c v) :
    ∃ (p : PDId) (l : LocalLabel) (sp' : LocalState),
      l.base = .send c v ∧
      LocalTr env prog.capacity (gs.invocationState prog p) l sp' ∧
      gs' = gs.setLocalFrom p sp' := by
  cases h with
  | @ileave p l sp' gs hloc => exact ⟨p, l, sp', liftLabel_eq_send hα, hloc, rfl⟩
  | gSync _ _ _ _ _ _ => simp at hα

/-- Inversion of a recv-labelled transition: an `Ileave` step of some PD
    whose local label has base `c?v`. -/
theorem globalTr_recv_inv {prog : Program} {env : FnEnv} {gs gs' : GlobalState}
    {α : GlobalLabel} {c : ChanId} {v : Val}
    (h : GlobalTr prog env gs α gs') (hα : α = .recv c v) :
    ∃ (p : PDId) (l : LocalLabel) (sp' : LocalState),
      l.base = .recv c v ∧
      LocalTr env prog.capacity (gs.invocationState prog p) l sp' ∧
      gs' = gs.setLocalFrom p sp' := by
  cases h with
  | @ileave p l sp' gs hloc => exact ⟨p, l, sp', liftLabel_eq_recv hα, hloc, rfl⟩
  | gSync _ _ _ _ _ _ => simp at hα

/-- A PD whose invocation takes a local step is declared (an undeclared PD's
    invocation is `Skip`, which has no step). -/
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

/-- A PD that makes a receive offer is declared. -/
theorem mem_pds_of_recvOffer {prog : Program} {env : FnEnv} {gs : GlobalState}
    {p : PDId} {c : ChanId} {v : Val} {sp' : LocalState}
    (hus : UndeclaredSkip prog gs)
    (h : RecvOffer env prog.capacity (gs.invocationState prog p) c v sp') : p ∈ prog.pds := by
  by_contra hp
  rw [hus.invocationState hp] at h
  exact skip_no_recvOffer h

/-- Inversion of a sync-labelled global transition: it is a `G-Sync`
    rendezvous on the labelled channel (`Ileave` never emits a rendezvous
    label, `liftLabel_ne_sync`). -/
theorem globalTr_sync_inv {prog : Program} {env : FnEnv} {gs gs' : GlobalState}
    {α : GlobalLabel} {c : ChanId} {v : Val}
    (h : GlobalTr prog env gs α gs') (hα : α = .sync c v) :
    ∃ (ch : Chan) (ss' sr' : LocalState),
      prog.channels.lookup c = some ch ∧ ch.kind = .sync ∧
      gs.chan.lookup c = none ∧ ch.sender ≠ ch.receiver ∧
      SendOffer env prog.capacity (gs.invocationState prog ch.sender) c v ss' ∧
      RecvOffer env prog.capacity (gs.invocationState prog ch.receiver) c v sr' ∧
      gs' = (gs.setLocalFrom ch.sender ss').setLocalFrom ch.receiver sr' := by
  cases h with
  | @ileave p l _ _ _ => exact absurd hα (liftLabel_ne_sync p l c v)
  | @gSync c' ch v' ss' sr' gs hch hkind hΓ hne hs hr =>
      obtain ⟨rfl, rfl⟩ : c' = c ∧ v' = v := by
        constructor <;> [exact (GlobalLabel.sync.injEq .. ▸ hα).1;
                         exact (GlobalLabel.sync.injEq .. ▸ hα).2]
      exact ⟨ch, ss', sr', hch, hkind, hΓ, hne, hs, hr, rfl⟩

-- ───────────────────────────────────────────────────────────────────
-- thm:determinism, per label
-- ───────────────────────────────────────────────────────────────────

/-- **Per-label determinism, computation events** (`thm:determinism`, case
    `α`): the label names the stepping PD, so two `p.α`-transitions from one
    configuration are two local steps of `p`'s invocation with the same base
    label, and `local_det_wf` makes their successors coincide. -/
theorem global_det_comp {prog : Program} {env : FnEnv} {gs gs₁ gs₂ : GlobalState}
    {q : PDId} {a : Var}
    (hwf : WellFormed prog) (hdf : DFInv prog gs) (hus : UndeclaredSkip prog gs)
    (h₁ : GlobalTr prog env gs (.comp q a) gs₁)
    (h₂ : GlobalTr prog env gs (.comp q a) gs₂) : gs₁ = gs₂ := by
  obtain ⟨l₁, sp₁, hb₁, hloc₁, rfl⟩ := globalTr_comp_inv h₁ rfl
  obtain ⟨l₂, sp₂, hb₂, hloc₂, rfl⟩ := globalTr_comp_inv h₂ rfl
  have hq := mem_pds_of_localTr hus hloc₁
  rw [local_det_wf (hdf.invocation_localWf hwf hq) (hb₁.trans hb₂.symm) hloc₁ hloc₂]

/-- **Per-label determinism, send labels** (`thm:determinism`, case `c!v`):
    endpoint routing — the mention lemma plus `DFInv`'s `MentionsBounded` and
    `ChanUsageWf` — pins both stepping PDs to `c`'s unique declared sender;
    `local_det_wf` then forces the same successor. -/
theorem global_det_send {prog : Program} {env : FnEnv} {gs gs₁ gs₂ : GlobalState}
    {c : ChanId} {v : Val}
    (hwf : WellFormed prog) (hdf : DFInv prog gs) (hus : UndeclaredSkip prog gs)
    (h₁ : GlobalTr prog env gs (.send c v) gs₁)
    (h₂ : GlobalTr prog env gs (.send c v) gs₂) : gs₁ = gs₂ := by
  obtain ⟨p₁, l₁, sp₁, hb₁, hloc₁, rfl⟩ := globalTr_send_inv h₁ rfl
  obtain ⟨p₂, l₂, sp₂, hb₂, hloc₂, rfl⟩ := globalTr_send_inv h₂ rfl
  have hsender : ∀ (p : PDId) (l : LocalLabel) (sp : LocalState),
      l.base = .send c v →
      LocalTr env prog.capacity (gs.invocationState prog p) l sp →
      p ∈ prog.pds ∧ ∃ ch, prog.channels.lookup c = some ch ∧ ch.sender = p := by
    intro p l sp hb hloc
    have hp : p ∈ prog.pds := mem_pds_of_localTr hus hloc
    have hm : mentionsSend c (gs.invocation prog p) := localTr_send_mentions hloc hb
    obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
    have hbody : mentionsSend c pd.notifiedBody := by
      have := (hdf.invocation_mentionsBounded hp).1 c hm
      rwa [bodyOf_eq hpd] at this
    exact ⟨hp, (hwf.chanUsage p pd hpd).1 c hbody⟩
  obtain ⟨hp₁, ch₁, hch₁, hs₁⟩ := hsender p₁ l₁ sp₁ hb₁ hloc₁
  obtain ⟨hp₂, ch₂, hch₂, hs₂⟩ := hsender p₂ l₂ sp₂ hb₂ hloc₂
  have hch : ch₁ = ch₂ := by
    have := hch₁.symm.trans hch₂
    injection this
  have hpp : p₁ = p₂ := by rw [← hs₁, ← hs₂, hch]
  subst hpp
  rw [local_det_wf (hdf.invocation_localWf hwf hp₁) (hb₁.trans hb₂.symm) hloc₁ hloc₂]

/-- **Per-label determinism, recv labels** (`thm:determinism`, case `c?v`):
    as for sends, with routing to `c`'s unique declared receiver. -/
theorem global_det_recv {prog : Program} {env : FnEnv} {gs gs₁ gs₂ : GlobalState}
    {c : ChanId} {v : Val}
    (hwf : WellFormed prog) (hdf : DFInv prog gs) (hus : UndeclaredSkip prog gs)
    (h₁ : GlobalTr prog env gs (.recv c v) gs₁)
    (h₂ : GlobalTr prog env gs (.recv c v) gs₂) : gs₁ = gs₂ := by
  obtain ⟨p₁, l₁, sp₁, hb₁, hloc₁, rfl⟩ := globalTr_recv_inv h₁ rfl
  obtain ⟨p₂, l₂, sp₂, hb₂, hloc₂, rfl⟩ := globalTr_recv_inv h₂ rfl
  have hreceiver : ∀ (p : PDId) (l : LocalLabel) (sp : LocalState),
      l.base = .recv c v →
      LocalTr env prog.capacity (gs.invocationState prog p) l sp →
      p ∈ prog.pds ∧ ∃ ch, prog.channels.lookup c = some ch ∧ ch.receiver = p := by
    intro p l sp hb hloc
    have hp : p ∈ prog.pds := mem_pds_of_localTr hus hloc
    have hm : mentionsRecv c (gs.invocation prog p) := localTr_recv_mentions hloc hb
    obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
    have hbody : mentionsRecv c pd.notifiedBody := by
      have := (hdf.invocation_mentionsBounded hp).2 c hm
      rwa [bodyOf_eq hpd] at this
    exact ⟨hp, (hwf.chanUsage p pd hpd).2 c hbody⟩
  obtain ⟨hp₁, ch₁, hch₁, hr₁⟩ := hreceiver p₁ l₁ sp₁ hb₁ hloc₁
  obtain ⟨hp₂, ch₂, hch₂, hr₂⟩ := hreceiver p₂ l₂ sp₂ hb₂ hloc₂
  have hch : ch₁ = ch₂ := by
    have := hch₁.symm.trans hch₂
    injection this
  have hpp : p₁ = p₂ := by rw [← hr₁, ← hr₂, hch]
  subst hpp
  rw [local_det_wf (hdf.invocation_localWf hwf hp₁) (hb₁.trans hb₂.symm) hloc₁ hloc₂]

/-- **Per-label determinism, sync labels** (`thm:determinism`, case `c.v`):
    a rendezvous label names its channel, whose declared endpoints are the
    two stepping PDs; both are declared (an undeclared PD offers nothing),
    their invocations carry the bundle and the sync clause (`DetInv`), and
    their offers are unique on a sync channel (`sendOffer_det_wf`,
    `recvOffer_det_wf`). -/
theorem global_det_sync {prog : Program} {env : FnEnv} {gs gs₁ gs₂ : GlobalState}
    {c : ChanId} {v : Val}
    (hwf : WellFormed prog) (hdet : DetInv prog gs) (hus : UndeclaredSkip prog gs)
    (h₁ : GlobalTr prog env gs (.sync c v) gs₁)
    (h₂ : GlobalTr prog env gs (.sync c v) gs₂) : gs₁ = gs₂ := by
  obtain ⟨ch₁, ss₁, sr₁, hch₁, hk₁, _, _, hs₁, hr₁, rfl⟩ := globalTr_sync_inv h₁ rfl
  obtain ⟨ch₂, ss₂, sr₂, hch₂, _, _, _, hs₂, hr₂, rfl⟩ := globalTr_sync_inv h₂ rfl
  obtain rfl : ch₁ = ch₂ := Option.some.inj (hch₁.symm.trans hch₂)
  have hc : c ∈ prog.syncChans := Program.mem_syncChans_of_lookup hch₁ hk₁
  have hps : ch₁.sender ∈ prog.pds := mem_pds_of_sendOffer hus hs₁
  have hpr : ch₁.receiver ∈ prog.pds := mem_pds_of_recvOffer hus hr₁
  obtain ⟨hks, hsfs⟩ := hdet.invocation hwf hps
  obtain ⟨hkr, hsfr⟩ := hdet.invocation hwf hpr
  obtain ⟨-, rfl⟩ := sendOffer_det_wf hks hsfs hc hs₁ hs₂
  obtain rfl := recvOffer_det_wf hkr hsfr hc hr₁ hr₂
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
    (h₁ : GlobalTr prog env gs α gs₁) (h₂ : GlobalTr prog env gs α gs₂) :
    gs₁ = gs₂ := by
  cases α with
  | comp q a => exact global_det_comp hwf hdf hus h₁ h₂
  | send c v => exact global_det_send hwf hdf hus h₁ h₂
  | recv c v => exact global_det_recv hwf hdf hus h₁ h₂
  | sync c v => exact global_det_sync hwf hdet hus h₁ h₂

/-- **thm:determinism.** In a well-formed system, every reachable configuration
    has at most one `α`-successor for every label `α ∈ Σ_g`. The runtime
    invariants (`DFInv`, `DetInv`, `UndeclaredSkip`) are carried from the start
    configuration, where they are assumed. -/
theorem determinism {prog : Program} {env : FnEnv} {gs₀ gs gs₁ gs₂ : GlobalState}
    {α : GlobalLabel}
    (hwf : WellFormed prog)
    (hdf₀ : DFInv prog gs₀) (hdet₀ : DetInv prog gs₀) (hus₀ : UndeclaredSkip prog gs₀)
    (hreach : Reachable prog env gs₀ gs)
    (h₁ : GlobalTr prog env gs α gs₁) (h₂ : GlobalTr prog env gs α gs₂) :
    gs₁ = gs₂ :=
  global_det hwf (dfInv_reachable hwf hdf₀ hreach) (detInv_reachable hwf hdet₀ hreach)
    (undeclaredSkip_reachable hus₀ hreach) h₁ h₂

/-- `thm:determinism` anchored at the initial configuration, where all three
    runtime invariants hold by construction: the only hypotheses are
    well-formedness and reachability. -/
theorem determinism_init {prog : Program} {env : FnEnv} {initStore : InitStoreFn}
    {Γ₀ : ChanState} {gs gs₁ gs₂ : GlobalState} {α : GlobalLabel}
    (hwf : WellFormed prog)
    (hreach : Reachable prog env (initGlobalState initStore Γ₀) gs)
    (h₁ : GlobalTr prog env gs α gs₁) (h₂ : GlobalTr prog env gs α gs₂) :
    gs₁ = gs₂ :=
  determinism hwf (dfInv_init prog initStore Γ₀) (detInv_init prog initStore Γ₀)
    (undeclaredSkip_init prog initStore Γ₀) hreach h₁ h₂

end GlobalDet

end CoreFi
