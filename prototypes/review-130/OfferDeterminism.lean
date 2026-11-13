import CoreFi
open CoreFi

namespace T6

variable {env : FnEnv} {N : ChanId → ℕ}

-- ── 1. Local determinism per head (the label's channel or name), not per base label ──

theorem no_two_steps_head {σ : LocalStore} {γ : ChanView} {p q : BExpr × Proc}
    {l₁ l₂ : LocalLabel} {s₁ s₂ : LocalState} (hap : BranchesApart σ γ p q)
    (hp : p.1.eval σ γ = true) (hq : q.1.eval σ γ = true)
    (h₁ : LocalTr env N ⟨p.2, σ, γ⟩ l₁ s₁) (h₂ : LocalTr env N ⟨q.2, σ, γ⟩ l₂ s₂)
    (hhead : l₁.base.head = l₂.base.head) : False := by
  obtain ⟨c, d, hcd, hc, hd⟩ := hap.recv_of_eval hp hq
  obtain ⟨v₁, hv₁⟩ := localTr_recv_head hc h₁
  obtain ⟨v₂, hv₂⟩ := localTr_recv_head hd h₂
  rw [hv₁, hv₂] at hhead
  exact hcd (EvtHead.recv.inj hhead)

/-- `localTr_det_apart` with the labels compared by head: two steps on one channel (or of one
    computation event) are one step, with one label. -/
theorem localTr_det_head {s s₁ s₂ : LocalState} {l₁ l₂ : LocalLabel}
    (h₁ : LocalTr env N s l₁ s₁) :
    s.proc.closed → s.proc.allMuGuarded → s.proc.musClosed →
    ApartAt s.store s.view s.proc → l₁.base.head = l₂.base.head →
    LocalTr env N s l₂ s₂ → l₁.base = l₂.base ∧ s₁ = s₂ := by
  induction h₁ generalizing l₂ s₂ with
  | divStep => intro _ _ _ _ _ h₂; cases h₂ with | divStep => exact ⟨rfl, rfl⟩
  | evtComp => intro _ _ _ _ _ h₂; cases h₂ with | evtComp => exact ⟨rfl, rfl⟩
  | @evtSend c e k σ γ q hq hlt =>
      intro _ _ _ _ _ h₂
      cases h₂ with
      | evtSend hq' _ => rw [hq] at hq'; injection hq' with hq'; rw [hq']; exact ⟨rfl, rfl⟩
      | evtLoss hq' hfull => rw [hq] at hq'; injection hq' with hq'; subst hq'; omega
  | @evtLoss c e k σ γ q hq hfull =>
      intro _ _ _ _ _ h₂
      cases h₂ with
      | evtSend hq' hlt' => rw [hq] at hq'; injection hq' with hq'; subst hq'; omega
      | evtLoss _ _ => exact ⟨rfl, rfl⟩
  | @evtRecv c x k σ γ v q' hq =>
      intro _ _ _ _ _ h₂
      cases h₂ with
      | evtRecv hq₂ =>
          rw [hq] at hq₂
          injection hq₂ with hq₂
          injection hq₂ with hv hq₂
          rw [hv, hq₂]; exact ⟨rfl, rfl⟩
  | guardT hb _ ih =>
      intro hc hg hm hw hbase h₂
      cases h₂ with
      | guardT _ hstep₂ =>
          rw [gmerge_base, gmerge_base] at hbase ⊢
          exact ih hc hg hm (hw.guard hb) hbase hstep₂
  | extL hstep ih =>
      intro hc hg hm hw hbase h₂
      cases h₂ with
      | extL hstep₂ => exact ih hc.1 hg.1 hm.1 hw.left hbase hstep₂
      | extR hstep₂ =>
          obtain ⟨p, hp, hgp, l₁', hb₁, hs₁⟩ := localTr_branch hstep
          obtain ⟨q, hq, hgq, l₂', hb₂, hs₂⟩ := localTr_branch hstep₂
          exact (no_two_steps_head (hw.cross hp hq) hgp hgq hs₁ hs₂ (by rw [hb₁, hb₂, hbase])).elim
  | extR hstep ih =>
      intro hc hg hm hw hbase h₂
      cases h₂ with
      | extR hstep₂ => exact ih hc.2 hg.2 hm.2 hw.right hbase hstep₂
      | extL hstep₂ =>
          obtain ⟨p, hp, hgp, l₁', hb₁, hs₁⟩ := localTr_branch hstep
          obtain ⟨q, hq, hgq, l₂', hb₂, hs₂⟩ := localTr_branch hstep₂
          exact (no_two_steps_head (hw.cross hq hp).symm hgp hgq hs₁ hs₂
            (by rw [hb₁, hb₂, hbase])).elim
  | seqStep hstep ih =>
      intro hc hg hm hw hbase h₂
      cases h₂ with
      | seqStep hstep₂ =>
          obtain ⟨hl, hs⟩ := ih hc.1 hg.1 hm.1 (Or.inl hw.seq.1) hbase hstep₂
          injection hs with e₁ e₂ e₃
          subst e₁; subst e₂; subst e₃
          exact ⟨hl, rfl⟩
      | seqTerm hterm₂ _ =>
          exact (terminated_no_localTr (Or.inl hw.seq.1) hterm₂
            (recGuarded_of_closed_allMuGuarded _ hc.1 hg.1) hstep).elim
  | seqTerm hterm hstep ih =>
      intro hc hg hm hw hbase h₂
      cases h₂ with
      | seqStep hstep₂ =>
          exact (terminated_no_localTr (Or.inl hw.seq.1) hterm
            (recGuarded_of_closed_allMuGuarded _ hc.1 hg.1) hstep₂).elim
      | seqTerm _ hstep₂ => exact ih hc.2 hg.2 hm.2 (Or.inl hw.seq.2) hbase hstep₂
  | @muUnfold x ρ ρ' σ σ' γ γ' l hstep ih =>
      intro hc hg hm hw hbase h₂
      cases h₂ with
      | muUnfold hstep₂ =>
          exact ih (Proc.closed_substProc hc hc) (allMuGuarded_subst hg ρ hm.2 hg.2)
            (musClosed_subst hm ρ hm.2) (Or.inl (choicesWf_subst hw.mu hm ρ hm.2 hw.mu))
            hbase hstep₂

theorem local_det_head {s s₁ s₂ : LocalState} {l₁ l₂ : LocalLabel}
    (hwf : LocalWf s.proc) (hhead : l₁.base.head = l₂.base.head)
    (h₁ : LocalTr env N s l₁ s₁) (h₂ : LocalTr env N s l₂ s₂) : l₁.base = l₂.base ∧ s₁ = s₂ :=
  localTr_det_head h₁ hwf.1 hwf.2.1 hwf.2.2.1 (Or.inl hwf.2.2.2) hhead h₂

-- today's statement is the special case
example {s s₁ s₂ : LocalState} {l₁ l₂ : LocalLabel}
    (hwf : LocalWf s.proc) (hbase : l₁.base = l₂.base)
    (h₁ : LocalTr env N s l₁ s₁) (h₂ : LocalTr env N s l₂ s₂) : s₁ = s₂ :=
  (local_det_head hwf (congrArg _ hbase) h₁ h₂).2

-- ── 2. An offer is the step the term takes over buffers where the channel is ready ──

/-- A send offer is the term's Loss step over any buffers where `c` is full. -/
theorem _root_.CoreFi.SendOffer.localTr {s s' : LocalState} {c : ChanId} {v : Val}
    (h : SendOffer env N s c v s') {δ : ChanView} {q : List Val}
    (hq : δ.lookup c = some q) (hfull : q.length = N c) :
    ∃ l, l.base = .send c v ∧ LocalTr env N ⟨s.proc, s.store, δ⟩ l ⟨s'.proc, s'.store, δ⟩ := by
  induction h with
  | @here c e k σ γ => exact ⟨_, by rw [Expr.eval_view σ γ δ]; rfl, .evtLoss hq hfull⟩
  | @guardT b ρ σ γ c v s' hb _ ih =>
      obtain ⟨l, hl, t⟩ := ih hq hfull
      exact ⟨_, by rw [gmerge_base, hl], .guardT (by rwa [BExpr.eval_view σ δ γ]) t⟩
  | extL _ ih => obtain ⟨l, hl, t⟩ := ih hq hfull; exact ⟨l, hl, .extL t⟩
  | extR _ ih => obtain ⟨l, hl, t⟩ := ih hq hfull; exact ⟨l, hl, .extR t⟩
  | seqStep _ ih => obtain ⟨l, hl, t⟩ := ih hq hfull; exact ⟨l, hl, .seqStep t⟩
  | @seqTerm ρ₁ ρ₂ σ γ c v s' ht _ ih =>
      obtain ⟨l, hl, t⟩ := ih hq hfull
      exact ⟨l, hl, .seqTerm ((terminated_view γ δ ρ₁).mp ht) t⟩
  | muUnfold _ ih => obtain ⟨l, hl, t⟩ := ih hq hfull; exact ⟨l, hl, .muUnfold t⟩

/-- A receive offer of `v` is the term's Recv step over any buffers where `c` holds `v` first. -/
theorem _root_.CoreFi.RecvOffer.localTr {s s' : LocalState} {c : ChanId} {v : Val}
    (h : RecvOffer env N s c v s') {δ : ChanView} {q : List Val}
    (hq : δ.lookup c = some (v :: q)) :
    ∃ l, l.base = .recv c v ∧
      LocalTr env N ⟨s.proc, s.store, δ⟩ l ⟨s'.proc, s'.store, δ.insert c q⟩ := by
  induction h with
  | here => exact ⟨_, rfl, .evtRecv hq⟩
  | @guardT b ρ σ γ c v s' hb _ ih =>
      obtain ⟨l, hl, t⟩ := ih hq
      exact ⟨_, by rw [gmerge_base, hl], .guardT (by rwa [BExpr.eval_view σ δ γ]) t⟩
  | extL _ ih => obtain ⟨l, hl, t⟩ := ih hq; exact ⟨l, hl, .extL t⟩
  | extR _ ih => obtain ⟨l, hl, t⟩ := ih hq; exact ⟨l, hl, .extR t⟩
  | seqStep _ ih => obtain ⟨l, hl, t⟩ := ih hq; exact ⟨l, hl, .seqStep t⟩
  | @seqTerm ρ₁ ρ₂ σ γ c v s' ht _ ih =>
      obtain ⟨l, hl, t⟩ := ih hq
      exact ⟨l, hl, .seqTerm ((terminated_view γ δ ρ₁).mp ht) t⟩
  | muUnfold _ ih => obtain ⟨l, hl, t⟩ := ih hq; exact ⟨l, hl, .muUnfold t⟩

-- ── 3. Offer determinism, from local determinism ──

/-- `sendOffer_det_wf`, with no induction of its own. -/
theorem sendOffer_det_wf' {s s₁ s₂ : LocalState} {c : ChanId} {v₁ v₂ : Val}
    (hw : LocalWf s.proc)
    (h₁ : SendOffer env N s c v₁ s₁) (h₂ : SendOffer env N s c v₂ s₂) :
    v₁ = v₂ ∧ s₁ = s₂ := by
  have hq : (s.view.insert c (List.replicate (N c) "")).lookup c = _ := Finmap.lookup_insert _
  obtain ⟨l₁, hl₁, t₁⟩ := h₁.localTr hq List.length_replicate
  obtain ⟨l₂, hl₂, t₂⟩ := h₂.localTr hq List.length_replicate
  have hhead : l₁.base.head = l₂.base.head := by rw [hl₁, hl₂]; rfl
  obtain ⟨hb, hs⟩ := localTr_det_head t₁ hw.1 hw.2.1 hw.2.2.1 (Or.inl hw.2.2.2) hhead t₂
  rw [hl₁, hl₂] at hb
  have e₁ := h₁.toEvtOffer.view_eq
  have e₂ := h₂.toEvtOffer.view_eq
  obtain ⟨p₁, σ₁, γ₁⟩ := s₁
  obtain ⟨p₂, σ₂, γ₂⟩ := s₂
  simp only [LocalState.mk.injEq] at hs ⊢
  exact ⟨(PrimEvent.send.inj hb).2, hs.1, hs.2.1, e₁.trans e₂.symm⟩

/-- `recvOffer_det_wf`, with no induction of its own. -/
theorem recvOffer_det_wf' {s s₁ s₂ : LocalState} {c : ChanId} {v : Val}
    (hw : LocalWf s.proc)
    (h₁ : RecvOffer env N s c v s₁) (h₂ : RecvOffer env N s c v s₂) : s₁ = s₂ := by
  have hq : (s.view.insert c [v]).lookup c = _ := Finmap.lookup_insert _
  obtain ⟨l₁, hl₁, t₁⟩ := h₁.localTr hq
  obtain ⟨l₂, hl₂, t₂⟩ := h₂.localTr hq
  have hs := localTr_det_apart t₁ hw.1 hw.2.1 hw.2.2.1 (Or.inl hw.2.2.2) (hl₁.trans hl₂.symm) t₂
  have e₁ := h₁.toEvtOffer.view_eq
  have e₂ := h₂.toEvtOffer.view_eq
  obtain ⟨p₁, σ₁, γ₁⟩ := s₁
  obtain ⟨p₂, σ₂, γ₂⟩ := s₂
  simp only [LocalState.mk.injEq] at hs ⊢
  exact ⟨hs.1, hs.2.1, e₁.trans e₂.symm⟩

-- ── 4. The other offer lemmas, from the step's ──

example {s s' : LocalState} {c : ChanId} {v : Val}
    (h : SendOffer env N s c v s') (hw : LocalWf s.proc) : LocalWf s'.proc := by
  obtain ⟨_, _, t⟩ := h.localTr (δ := s.view.insert c (List.replicate (N c) ""))
    (Finmap.lookup_insert _) List.length_replicate
  have h' := localWf_preserved t hw.1 hw.2.1 hw.2.2.1 (Or.inl hw.2.2.2)
  exact h'

example {s s' : LocalState} {c : ChanId} {v : Val}
    (h : RecvOffer env N s c v s') (hw : LocalWf s.proc) : LocalWf s'.proc := by
  obtain ⟨_, _, t⟩ := h.localTr (δ := s.view.insert c [v]) (Finmap.lookup_insert _)
  have h' := localWf_preserved t hw.1 hw.2.1 hw.2.2.1 (Or.inl hw.2.2.2)
  exact h'

-- the statements of today's theorems, from the primed ones
example {s s₁ s₂ : LocalState} {c : ChanId} {v₁ v₂ : Val} (hw : LocalWf s.proc)
    (h₁ : SendOffer env N s c v₁ s₁) (h₂ : SendOffer env N s c v₂ s₂) : v₁ = v₂ ∧ s₁ = s₂ :=
  sendOffer_det_wf' hw h₁ h₂

end T6
