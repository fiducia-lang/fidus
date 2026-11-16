module

public import CoreFi.Metatheory.DeterminismWf

/-!
# Offer determinism from well-formedness

`G-Sync` fires a rendezvous from a `SendOffer` of the sender and a
`RecvOffer` of the receiver. Per-label determinism of rendezvous labels
therefore needs offer determinism: two send offers on the same sync channel
from one local state agree on the value and the continuation, and two
receive offers of the same value agree on the continuation.

Offer determinism follows from local determinism
(`Metatheory/DeterminismWf.lean`), with no induction of its own. An offer is
the step the term takes over buffers where the channel is ready: a send
offer is its Loss step over a full buffer (`SendOffer.localTr`), and a
receive offer of `v` is its Recv step over a buffer that holds `v` first
(`RecvOffer.localTr`). Neither a term's offers nor its guards read the
buffers, so the buffers can be chosen. Two offers on one channel are then
two steps with one head, which are one step (`localTr_det_apart`).

`LocalWf` is carried along runs by `DFInv` (`Metatheory/DeadlockFree.lean`:
every declared PD's residual has it, and so its invocation,
`DFInv.invocation_localWf`).
-/

@[expose] public section

namespace CoreFi

variable {env : FnEnv} {N : ChanId → ℕ}

-- ───────────────────────────────────────────────────────────────────
-- An offer is a step over buffers where the channel is ready
-- ───────────────────────────────────────────────────────────────────

/-- A send offer is the term's Loss step over any buffers where `c` is full. -/
theorem SendOffer.localTr {s s' : LocalState} {c : ChanId} {v : Val}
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
theorem RecvOffer.localTr {s s' : LocalState} {c : ChanId} {v : Val}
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

-- ───────────────────────────────────────────────────────────────────
-- Offer determinism
-- ───────────────────────────────────────────────────────────────────

/-- **Send-offer determinism from well-formedness**: two send offers on one
    channel from a `LocalWf` state agree on the value and the continuation.
    Over a full buffer the two offers are two Loss steps on the channel. -/
theorem sendOffer_det_wf {s s₁ s₂ : LocalState} {c : ChanId} {v₁ v₂ : Val}
    (hw : LocalWf s.proc)
    (h₁ : SendOffer env N s c v₁ s₁) (h₂ : SendOffer env N s c v₂ s₂) :
    v₁ = v₂ ∧ s₁ = s₂ := by
  have hq : (s.view.insert c (List.replicate (N c) "")).lookup c = _ := Finmap.lookup_insert _
  obtain ⟨l₁, hl₁, t₁⟩ := h₁.localTr hq List.length_replicate
  obtain ⟨l₂, hl₂, t₂⟩ := h₂.localTr hq List.length_replicate
  have hhead : l₁.base.head = l₂.base.head := by rw [hl₁, hl₂]; rfl
  obtain ⟨hb, hs⟩ := localTr_det_apart t₁ hw.1 hw.2.1 hw.2.2.1 (Or.inl hw.2.2.2) hhead t₂
  rw [hl₁, hl₂] at hb
  have e₁ := h₁.toEvtOffer.view_eq
  have e₂ := h₂.toEvtOffer.view_eq
  obtain ⟨p₁, σ₁, γ₁⟩ := s₁
  obtain ⟨p₂, σ₂, γ₂⟩ := s₂
  simp only [LocalState.mk.injEq] at hs ⊢
  exact ⟨(PrimEvent.send.inj hb).2, hs.1, hs.2.1, e₁.trans e₂.symm⟩

/-- **Receive-offer determinism from well-formedness**: two receive offers
    of one value on one channel from a `LocalWf` state agree on the
    continuation. Over a buffer holding the value the two offers are two
    Recv steps. -/
theorem recvOffer_det_wf {s s₁ s₂ : LocalState} {c : ChanId} {v : Val}
    (hw : LocalWf s.proc)
    (h₁ : RecvOffer env N s c v s₁) (h₂ : RecvOffer env N s c v s₂) : s₁ = s₂ := by
  have hq : (s.view.insert c [v]).lookup c = _ := Finmap.lookup_insert _
  obtain ⟨l₁, hl₁, t₁⟩ := h₁.localTr hq
  obtain ⟨l₂, hl₂, t₂⟩ := h₂.localTr hq
  have hs := local_det_wf (s := ⟨s.proc, s.store, s.view.insert c [v]⟩) hw (hl₁.trans hl₂.symm) t₁ t₂
  have e₁ := h₁.toEvtOffer.view_eq
  have e₂ := h₂.toEvtOffer.view_eq
  obtain ⟨p₁, σ₁, γ₁⟩ := s₁
  obtain ⟨p₂, σ₂, γ₂⟩ := s₂
  simp only [LocalState.mk.injEq] at hs ⊢
  exact ⟨hs.1, hs.2.1, e₁.trans e₂.symm⟩

-- ───────────────────────────────────────────────────────────────────
-- The bundle of a `protected` body
-- ───────────────────────────────────────────────────────────────────

/-- The bundle of a declared PD's protected body. -/
theorem WellFormed.protected_det {prog : Program} (hwf : WellFormed prog) {p : PDId}
    (hp : p ∈ prog.pds) : LocalWf (protectedOf prog p) := by
  obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
  rw [protectedOf_eq hpd]
  exact hwf.protectedLocalWf hpd

end CoreFi
