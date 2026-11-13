module

public import CoreFi.Metatheory.DeterminismWf

/-!
# Offer determinism from well-formedness, and the bundle along runs

`G-Sync` fires a rendezvous from a `SendOffer` of the sender and a
`RecvOffer` of the receiver. Per-label determinism of rendezvous labels
therefore needs offer determinism: two send offers on the same sync channel
from one local state agree on the value and the continuation, and two
receive offers of the same value agree on the continuation.

Offer determinism is proved here from `LocalWf`, as local determinism is
(`Metatheory/DeterminismWf.lean`): an offer of a choice is an offer of one
of its branches, and two enabled branches on the two sides of a choice both
receive, on different channels. `LocalWf` is carried along
runs (`DetInv`, for every declared PD's residual; a PD's invocation then has
it, `DetInv.invocation`).
-/

@[expose] public section

namespace CoreFi

variable {env : FnEnv} {N : ChanId → ℕ}

section Offers

-- ───────────────────────────────────────────────────────────────────
-- An offer of a choice is an offer of one of its branches
-- ───────────────────────────────────────────────────────────────────

/-- A send offer of a term is a send offer of one of its collected branches
    whose guard holds. -/
theorem sendOffer_branch :
    ∀ {ρ : Proc} {σ : LocalStore} {γ : ChanView} {c : ChanId} {v : Val} {s' : LocalState},
      SendOffer env N ⟨ρ, σ, γ⟩ c v s' →
      ∃ pr ∈ branchesOf ρ, pr.1.eval σ γ = true ∧ SendOffer env N ⟨pr.2, σ, γ⟩ c v s'
  | .guard b ρ, _, _, _, _, _, h => by
      cases h with
      | guardT hbt hoff =>
          obtain ⟨pr, hpr, hg, hoff'⟩ := sendOffer_branch hoff
          exact ⟨(.and b pr.1, pr.2), List.mem_map.mpr ⟨pr, hpr, rfl⟩,
            by simp [BExpr.eval, hbt, hg], hoff'⟩
  | .extChoice ρ₁ ρ₂, _, _, _, _, _, h => by
      cases h with
      | extL hoff =>
          obtain ⟨pr, hpr, hrest⟩ := sendOffer_branch hoff
          exact ⟨pr, List.mem_append_left _ hpr, hrest⟩
      | extR hoff =>
          obtain ⟨pr, hpr, hrest⟩ := sendOffer_branch hoff
          exact ⟨pr, List.mem_append_right _ hpr, hrest⟩
  | .skip, _, _, _, _, _, h | .div, _, _, _, _, _, h | .rvar _, _, _, _, _, _, h
  | .evtPfx _ _, _, _, _, _, _, h | .seq _ _, _, _, _, _, _, h | .mu _ _, _, _, _, _, _, h =>
      ⟨_, List.mem_singleton_self _, rfl, h⟩

/-- Receive-offer analogue of `sendOffer_branch`. -/
theorem recvOffer_branch :
    ∀ {ρ : Proc} {σ : LocalStore} {γ : ChanView} {c : ChanId} {v : Val} {s' : LocalState},
      RecvOffer env N ⟨ρ, σ, γ⟩ c v s' →
      ∃ pr ∈ branchesOf ρ, pr.1.eval σ γ = true ∧ RecvOffer env N ⟨pr.2, σ, γ⟩ c v s'
  | .guard b ρ, _, _, _, _, _, h => by
      cases h with
      | guardT hbt hoff =>
          obtain ⟨pr, hpr, hg, hoff'⟩ := recvOffer_branch hoff
          exact ⟨(.and b pr.1, pr.2), List.mem_map.mpr ⟨pr, hpr, rfl⟩,
            by simp [BExpr.eval, hbt, hg], hoff'⟩
  | .extChoice ρ₁ ρ₂, _, _, _, _, _, h => by
      cases h with
      | extL hoff =>
          obtain ⟨pr, hpr, hrest⟩ := recvOffer_branch hoff
          exact ⟨pr, List.mem_append_left _ hpr, hrest⟩
      | extR hoff =>
          obtain ⟨pr, hpr, hrest⟩ := recvOffer_branch hoff
          exact ⟨pr, List.mem_append_right _ hpr, hrest⟩
  | .skip, _, _, _, _, _, h | .div, _, _, _, _, _, h | .rvar _, _, _, _, _, _, h
  | .evtPfx _ _, _, _, _, _, _, h | .seq _ _, _, _, _, _, _, h | .mu _ _, _, _, _, _, _, h =>
      ⟨_, List.mem_singleton_self _, rfl, h⟩

/-- A term that begins with a receive offers no send. -/
theorem sendOffer_of_recv_head :
    ∀ {ρ : Proc} {c' : ChanId} {σ : LocalStore} {γ : ChanView} {c : ChanId} {v : Val}
      {s' : LocalState}, evtHead ρ = some (.recv c') → ¬ SendOffer env N ⟨ρ, σ, γ⟩ c v s'
  | .evtPfx (.recv _ _) _, _, _, _, _, _, _, _, h => by cases h
  | .evtPfx (.comp _ _) _, _, _, _, _, _, _, hh, _ | .evtPfx (.send _ _) _, _, _, _, _, _, _, hh, _
  | .skip, _, _, _, _, _, _, hh, _ | .div, _, _, _, _, _, _, hh, _
  | .rvar _, _, _, _, _, _, _, hh, _ | .guard _ _, _, _, _, _, _, _, hh, _
  | .extChoice _ _, _, _, _, _, _, _, hh, _ | .seq _ _, _, _, _, _, _, _, hh, _
  | .mu _ _, _, _, _, _, _, _, hh, _ => by simp [evtHead, hangName] at hh

/-- A term that begins with a receive on `c'` offers a receive on `c'` only. -/
theorem recvOffer_of_recv_head :
    ∀ {ρ : Proc} {c' : ChanId} {σ : LocalStore} {γ : ChanView} {c : ChanId} {v : Val}
      {s' : LocalState}, evtHead ρ = some (.recv c') → RecvOffer env N ⟨ρ, σ, γ⟩ c v s' → c' = c
  | .evtPfx (.recv _ _) _, _, _, _, _, _, _, hh, h => by
      simp only [evtHead, Option.some.injEq, EvtHead.recv.injEq] at hh
      subst hh
      cases h; rfl
  | .evtPfx (.comp _ _) _, _, _, _, _, _, _, hh, _ | .evtPfx (.send _ _) _, _, _, _, _, _, _, hh, _
  | .skip, _, _, _, _, _, _, hh, _ | .div, _, _, _, _, _, _, hh, _
  | .rvar _, _, _, _, _, _, _, hh, _ | .guard _ _, _, _, _, _, _, _, hh, _
  | .extChoice _ _, _, _, _, _, _, _, hh, _ | .seq _ _, _, _, _, _, _, _, hh, _
  | .mu _ _, _, _, _, _, _, _, hh, _ => by simp [evtHead, hangName] at hh

-- ───────────────────────────────────────────────────────────────────
-- Terminated terms offer nothing
-- ───────────────────────────────────────────────────────────────────

/-- A terminated well-formed term makes no send offer (offer analogue of
    `terminated_no_localTr`). -/
theorem terminated_no_sendOffer {s : LocalState} {c : ChanId} {v : Val} {s' : LocalState}
    (h : SendOffer env N s c v s') :
    s.proc.closed → s.proc.allMuGuarded → s.proc.musClosed →
    ApartAt s.store s.view s.proc → terminated N s.store s.view s.proc → False := by
  induction h with
  | here => intro _ _ _ _ ht; exact ht
  | guardT hb _ ih => intro hc hg hm hw ht; exact ih hc hg hm (hw.guard hb) ht.2
  | extL hoff ih =>
      intro hc hg hm hw ht
      rcases ht with ht | ht
      · exact ih hc.1 hg.1 hm.1 hw.left ht
      · obtain ⟨p, hp, hgp, hop⟩ := sendOffer_branch hoff
        obtain ⟨q, hq, hgq, htq⟩ := terminated_branch ht
        obtain ⟨-, d, -, -, hd⟩ := (hw.cross hp hq).recv_of_eval hgp hgq
        exact not_terminated_of_recv_head hd htq
  | extR hoff ih =>
      intro hc hg hm hw ht
      rcases ht with ht | ht
      · obtain ⟨p, hp, hgp, hop⟩ := sendOffer_branch hoff
        obtain ⟨q, hq, hgq, htq⟩ := terminated_branch ht
        obtain ⟨-, d, -, -, hd⟩ := (hw.cross hq hp).symm.recv_of_eval hgp hgq
        exact not_terminated_of_recv_head hd htq
      · exact ih hc.2 hg.2 hm.2 hw.right ht
  | seqStep _ ih => intro hc hg hm hw ht; exact ih hc.1 hg.1 hm.1 (Or.inl hw.seq.1) ht.1
  | seqTerm _ _ ih => intro hc hg hm hw ht; exact ih hc.2 hg.2 hm.2 (Or.inl hw.seq.2) ht.2
  | @muUnfold x ρ _ _ _ _ _ _ ih =>
      intro hc hg hm hw ht
      exact ih (Proc.closed_substProc hc hc) (allMuGuarded_subst hg ρ hm.2 hg.2)
        (musClosed_subst hm ρ hm.2) (Or.inl (choicesWf_subst hw.mu hm ρ hm.2 hw.mu))
        (by rw [terminated_subst hg.1]; exact ht)

/-- Receive-offer analogue of `terminated_no_sendOffer`. -/
theorem terminated_no_recvOffer {s : LocalState} {c : ChanId} {v : Val} {s' : LocalState}
    (h : RecvOffer env N s c v s') :
    s.proc.closed → s.proc.allMuGuarded → s.proc.musClosed →
    ApartAt s.store s.view s.proc → terminated N s.store s.view s.proc → False := by
  induction h with
  | here => intro _ _ _ _ ht; exact ht
  | guardT hb _ ih => intro hc hg hm hw ht; exact ih hc hg hm (hw.guard hb) ht.2
  | extL hoff ih =>
      intro hc hg hm hw ht
      rcases ht with ht | ht
      · exact ih hc.1 hg.1 hm.1 hw.left ht
      · obtain ⟨p, hp, hgp, hop⟩ := recvOffer_branch hoff
        obtain ⟨q, hq, hgq, htq⟩ := terminated_branch ht
        obtain ⟨-, d, -, -, hd⟩ := (hw.cross hp hq).recv_of_eval hgp hgq
        exact not_terminated_of_recv_head hd htq
  | extR hoff ih =>
      intro hc hg hm hw ht
      rcases ht with ht | ht
      · obtain ⟨p, hp, hgp, hop⟩ := recvOffer_branch hoff
        obtain ⟨q, hq, hgq, htq⟩ := terminated_branch ht
        obtain ⟨-, d, -, -, hd⟩ := (hw.cross hq hp).symm.recv_of_eval hgp hgq
        exact not_terminated_of_recv_head hd htq
      · exact ih hc.2 hg.2 hm.2 hw.right ht
  | seqStep _ ih => intro hc hg hm hw ht; exact ih hc.1 hg.1 hm.1 (Or.inl hw.seq.1) ht.1
  | seqTerm _ _ ih => intro hc hg hm hw ht; exact ih hc.2 hg.2 hm.2 (Or.inl hw.seq.2) ht.2
  | @muUnfold x ρ _ _ _ _ _ _ ih =>
      intro hc hg hm hw ht
      exact ih (Proc.closed_substProc hc hc) (allMuGuarded_subst hg ρ hm.2 hg.2)
        (musClosed_subst hm ρ hm.2) (Or.inl (choicesWf_subst hw.mu hm ρ hm.2 hw.mu))
        (by rw [terminated_subst hg.1]; exact ht)

-- ───────────────────────────────────────────────────────────────────
-- Offer determinism
-- ───────────────────────────────────────────────────────────────────

/-- Send-offer determinism below a choice, as `localTr_det_apart`: across
    the sides of a choice two enabled branches both receive, and a receive
    offers no send. -/
theorem sendOffer_det_apart {s s₁ s₂ : LocalState} {c : ChanId} {v₁ v₂ : Val}
    (h₁ : SendOffer env N s c v₁ s₁) :
    s.proc.closed → s.proc.allMuGuarded → s.proc.musClosed →
    ApartAt s.store s.view s.proc → SendOffer env N s c v₂ s₂ → v₁ = v₂ ∧ s₁ = s₂ := by
  induction h₁ generalizing v₂ s₂ with
  | here => intro _ _ _ _ h₂; cases h₂ with | here => exact ⟨rfl, rfl⟩
  | guardT hb _ ih =>
      intro hc hg hm hw h₂
      cases h₂ with | guardT _ h₂ => exact ih hc hg hm (hw.guard hb) h₂
  | extL hoff ih =>
      intro hc hg hm hw h₂
      cases h₂ with
      | extL h₂ => exact ih hc.1 hg.1 hm.1 hw.left h₂
      | extR h₂ =>
          obtain ⟨p, hp, hgp, hop⟩ := sendOffer_branch hoff
          obtain ⟨q, hq, hgq, -⟩ := sendOffer_branch h₂
          obtain ⟨_, _, _, hc', -⟩ := (hw.cross hp hq).recv_of_eval hgp hgq
          exact (sendOffer_of_recv_head hc' hop).elim
  | extR hoff ih =>
      intro hc hg hm hw h₂
      cases h₂ with
      | extR h₂ => exact ih hc.2 hg.2 hm.2 hw.right h₂
      | extL h₂ =>
          obtain ⟨p, hp, hgp, hop⟩ := sendOffer_branch hoff
          obtain ⟨q, hq, hgq, -⟩ := sendOffer_branch h₂
          obtain ⟨_, _, _, hc', -⟩ := (hw.cross hq hp).symm.recv_of_eval hgp hgq
          exact (sendOffer_of_recv_head hc' hop).elim
  | seqStep hoff ih =>
      intro hc hg hm hw h₂
      cases h₂ with
      | seqStep h₂ =>
          obtain ⟨hv, hs⟩ := ih hc.1 hg.1 hm.1 (Or.inl hw.seq.1) h₂
          injection hs with e₁ e₂ e₃
          subst e₁; subst e₂; subst e₃
          exact ⟨hv, rfl⟩
      | seqTerm hterm₂ _ =>
          exact (terminated_no_sendOffer hoff hc.1 hg.1 hm.1 (Or.inl hw.seq.1) hterm₂).elim
  | seqTerm hterm _ ih =>
      intro hc hg hm hw h₂
      cases h₂ with
      | seqStep h₂ =>
          exact (terminated_no_sendOffer h₂ hc.1 hg.1 hm.1 (Or.inl hw.seq.1) hterm).elim
      | seqTerm _ h₂ => exact ih hc.2 hg.2 hm.2 (Or.inl hw.seq.2) h₂
  | @muUnfold x ρ _ _ _ _ _ _ ih =>
      intro hc hg hm hw h₂
      cases h₂ with
      | muUnfold h₂ =>
          exact ih (Proc.closed_substProc hc hc) (allMuGuarded_subst hg ρ hm.2 hg.2)
            (musClosed_subst hm ρ hm.2) (Or.inl (choicesWf_subst hw.mu hm ρ hm.2 hw.mu)) h₂

/-- Receive-offer determinism below a choice: across the sides of a choice
    two enabled branches receive on different channels, so not both on `c`. -/
theorem recvOffer_det_apart {s s₁ s₂ : LocalState} {c : ChanId} {v : Val}
    (h₁ : RecvOffer env N s c v s₁) :
    s.proc.closed → s.proc.allMuGuarded → s.proc.musClosed →
    ApartAt s.store s.view s.proc → RecvOffer env N s c v s₂ → s₁ = s₂ := by
  induction h₁ generalizing s₂ with
  | here => intro _ _ _ _ h₂; cases h₂ with | here => rfl
  | guardT hb _ ih =>
      intro hc hg hm hw h₂
      cases h₂ with | guardT _ h₂ => exact ih hc hg hm (hw.guard hb) h₂
  | extL hoff ih =>
      intro hc hg hm hw h₂
      cases h₂ with
      | extL h₂ => exact ih hc.1 hg.1 hm.1 hw.left h₂
      | extR h₂ =>
          obtain ⟨p, hp, hgp, hop⟩ := recvOffer_branch hoff
          obtain ⟨q, hq, hgq, hoq⟩ := recvOffer_branch h₂
          obtain ⟨c₁, c₂, hne, h₁', h₂'⟩ := (hw.cross hp hq).recv_of_eval hgp hgq
          exact (hne ((recvOffer_of_recv_head h₁' hop).trans
            (recvOffer_of_recv_head h₂' hoq).symm)).elim
  | extR hoff ih =>
      intro hc hg hm hw h₂
      cases h₂ with
      | extR h₂ => exact ih hc.2 hg.2 hm.2 hw.right h₂
      | extL h₂ =>
          obtain ⟨p, hp, hgp, hop⟩ := recvOffer_branch hoff
          obtain ⟨q, hq, hgq, hoq⟩ := recvOffer_branch h₂
          obtain ⟨c₁, c₂, hne, h₁', h₂'⟩ := (hw.cross hq hp).symm.recv_of_eval hgp hgq
          exact (hne ((recvOffer_of_recv_head h₁' hop).trans
            (recvOffer_of_recv_head h₂' hoq).symm)).elim
  | seqStep hoff ih =>
      intro hc hg hm hw h₂
      cases h₂ with
      | seqStep h₂ =>
          have hs := ih hc.1 hg.1 hm.1 (Or.inl hw.seq.1) h₂
          injection hs with e₁ e₂ e₃
          subst e₁; subst e₂; subst e₃
          rfl
      | seqTerm hterm₂ _ =>
          exact (terminated_no_recvOffer hoff hc.1 hg.1 hm.1 (Or.inl hw.seq.1) hterm₂).elim
  | seqTerm hterm _ ih =>
      intro hc hg hm hw h₂
      cases h₂ with
      | seqStep h₂ =>
          exact (terminated_no_recvOffer h₂ hc.1 hg.1 hm.1 (Or.inl hw.seq.1) hterm).elim
      | seqTerm _ h₂ => exact ih hc.2 hg.2 hm.2 (Or.inl hw.seq.2) h₂
  | @muUnfold x ρ _ _ _ _ _ _ ih =>
      intro hc hg hm hw h₂
      cases h₂ with
      | muUnfold h₂ =>
          exact ih (Proc.closed_substProc hc hc) (allMuGuarded_subst hg ρ hm.2 hg.2)
            (musClosed_subst hm ρ hm.2) (Or.inl (choicesWf_subst hw.mu hm ρ hm.2 hw.mu)) h₂

/-- **Send-offer determinism from well-formedness**: two send offers on one
    channel from a `LocalWf` state agree on the value and the continuation. -/
theorem sendOffer_det_wf {s s₁ s₂ : LocalState} {c : ChanId} {v₁ v₂ : Val}
    (hw : LocalWf s.proc)
    (h₁ : SendOffer env N s c v₁ s₁) (h₂ : SendOffer env N s c v₂ s₂) :
    v₁ = v₂ ∧ s₁ = s₂ :=
  sendOffer_det_apart h₁ hw.1 hw.2.1 hw.2.2.1 (Or.inl hw.2.2.2) h₂

/-- **Receive-offer determinism from well-formedness**: two receive offers
    of one value on one channel from a `LocalWf` state agree on the
    continuation. -/
theorem recvOffer_det_wf {s s₁ s₂ : LocalState} {c : ChanId} {v : Val}
    (hw : LocalWf s.proc)
    (h₁ : RecvOffer env N s c v s₁) (h₂ : RecvOffer env N s c v s₂) : s₁ = s₂ :=
  recvOffer_det_apart h₁ hw.1 hw.2.1 hw.2.2.1 (Or.inl hw.2.2.2) h₂

end Offers

-- ───────────────────────────────────────────────────────────────────
-- The determinism invariant along global runs
-- ───────────────────────────────────────────────────────────────────

/-- Every declared PD's residual — of a `notified` run, or of a `protected`
    run after a rendezvous — satisfies the bundle. -/
structure DetInv (prog : Program) (gs : GlobalState) : Prop where
  procs : ∀ p ∈ prog.pds, LocalWf (gs.proc p)

/-- The bundle of a declared PD's invocation: the residual's, or the body's. -/
theorem DetInv.invocation {prog : Program} {gs : GlobalState}
    (hwf : WellFormed prog) (hdet : DetInv prog gs) {p : PDId} (hp : p ∈ prog.pds) :
    LocalWf (gs.invocation prog p) := by
  obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
  rcases gs.invocation_cases prog p with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h]
  · rw [bodyOf_eq hpd]; exact hwf.bodyWf hpd
  · exact hdet.procs p hp

/-- The bundle of a declared PD's protected body. -/
theorem WellFormed.protected_det {prog : Program} (hwf : WellFormed prog) {p : PDId}
    (hp : p ∈ prog.pds) : LocalWf (protectedOf prog p) := by
  obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
  rw [protectedOf_eq hpd]
  exact hwf.protectedLocalWf hpd

/-- `DetInv` holds at the initial configuration: every PD is in its event
    loop, at `Skip`. -/
theorem detInv_init (prog : Program) (initStore : InitStoreFn) (Γ₀ : ChanState) :
    DetInv prog (initGlobalState initStore Γ₀) :=
  ⟨fun _ _ => localWf_skip⟩

/-- `DetInv` is preserved by every step of the glts on MicroKit: a residual
    that moves is the target of a step, or of an offer, of a term that has
    the bundle — the PD's invocation, or, for the
    receiver of a rendezvous, its `protected` body. -/
theorem detInv_step {prog : Program} {env : FnEnv} {gs gs' : GlobalState}
    {α : GlobalLabel} (hwf : WellFormed prog)
    (h : GlobalTr MicroKit prog env gs α gs') (hinv : DetInv prog gs) : DetInv prog gs' := by
  -- Settling leaves a residual as it is or resets it to `Skip`.
  have hsettle : ∀ (gs₁ : GlobalState) (q : PDId),
      LocalWf (gs₁.proc q) → LocalWf ((gs₁.settle prog).proc q) := by
    intro gs₁ q hq
    rcases GlobalState.settle_proc_cases prog gs₁ q with h | h <;> rw [h]
    · exact localWf_skip
    · exact hq
  cases h with
  | @ileave p₀ l sp' gs hloc =>
    refine ⟨fun q hq => hsettle _ q ?_⟩
    by_cases hqp : q = p₀
    · subst hqp
      rw [GlobalState.setLocalFrom_proc_self]
      exact localWf_step hloc (hinv.invocation hwf hq)
    · rw [gs.setLocalFrom_proc_ne sp' hqp]
      exact hinv.procs q hq
  | @gSync c ch v ss' sr' gs hch hkind hΓ hne hready hs hr =>
    refine ⟨fun q hq => hsettle _ q ?_⟩
    by_cases hqr : q = ch.receiver
    · subst hqr
      rw [GlobalState.setLocalFrom_proc_self]
      exact localWf_recvOffer' hr (hwf.protected_det hq)
    · rw [GlobalState.setLocalFrom_proc_ne _ sr' hqr]
      by_cases hqs : q = ch.sender
      · subst hqs
        rw [GlobalState.setLocalFrom_proc_self]
        exact localWf_sendOffer' hs (hinv.invocation hwf hq)
      · rw [gs.setLocalFrom_proc_ne ss' hqs]
        exact hinv.procs q hq

/-- `DetInv` holds at every reachable configuration. -/
theorem detInv_reachable {prog : Program} {env : FnEnv} {gs₀ gs : GlobalState}
    (hwf : WellFormed prog) (hinv₀ : DetInv prog gs₀)
    (hreach : Reachable MicroKit prog env gs₀ gs) : DetInv prog gs := by
  obtain ⟨μs, hsteps⟩ := hreach
  revert hinv₀
  induction hsteps with
  | refl => exact id
  | stepL hstep _ ih => exact fun h => ih (detInv_step hwf hstep h)

end CoreFi
