module

public import CoreFi.Metatheory.DeterminismWf

/-!
# Offer determinism from well-formedness, and the bundle along runs

`G-Sync` fires a rendezvous from a `SendOffer` of the sender and a
`RecvOffer` of the receiver. Per-label determinism of rendezvous labels
therefore needs offer determinism: two send offers on the same sync channel
from one local state agree on the value and the continuation, and two
receive offers of the same value agree on the continuation.

Offer determinism is proved here from `LocalWf`, which is carried along
runs (`DetInv`, for every declared PD's residual; a PD's invocation then has
it, `DetInv.invocation`).
-/

@[expose] public section

namespace CoreFi

variable {env : FnEnv} {N : ChanId → ℕ}

section Offers

-- ───────────────────────────────────────────────────────────────────
-- Offers from branch trees
-- ───────────────────────────────────────────────────────────────────

/-- A send offer from an event-headed branch tree comes from exactly one
    collected branch: merged guard true, head `c!`, and the offer is the
    leaf's own. -/
theorem branchWf_sendOffer :
    ∀ {ρ : Proc}, branchWf ρ →
      ∀ {σ : LocalStore} {γ : ChanView} {c : ChanId} {v : Val} {s' : LocalState},
        SendOffer env N ⟨ρ, σ, γ⟩ c v s' →
        ∃ i, ∃ hi : i < (branchesOf ρ).length,
          ((branchesOf ρ)[i]).1.eval σ γ = true ∧
          evtHead ((branchesOf ρ)[i]).2 = some (.send c) ∧
          SendOffer env N ⟨((branchesOf ρ)[i]).2, σ, γ⟩ c v s'
  | .evtPfx e k, _, σ, γ, c, v, s', h => by
      refine ⟨0, by simp [branchesOf], rfl, ?_, h⟩
      cases h; rfl
  | .div, _, _, _, _, _, _, h => by cases h
  | .guard b ρ, hb, σ, γ, c, v, s', h => by
      cases h with
      | guardT hbt hoff =>
          obtain ⟨i, hi, hg, hh, hoff'⟩ := branchWf_sendOffer (ρ := ρ) hb hoff
          refine ⟨i, by simpa [branchesOf] using hi, ?_, ?_, ?_⟩
          · simp only [branchesOf, List.getElem_map, BExpr.eval]
            rw [hbt, hg]; rfl
          · simpa only [branchesOf, List.getElem_map] using hh
          · simpa only [branchesOf, List.getElem_map] using hoff'
  | .extChoice ρ₁ ρ₂, hb, σ, γ, c, v, s', h => by
      cases h with
      | extL hoff =>
          obtain ⟨i, hi, hg, hh, hoff'⟩ := branchWf_sendOffer hb.1 hoff
          refine ⟨i, ?_, ?_, ?_, ?_⟩
          · simp only [branchesOf, List.length_append]; omega
          · simpa only [branchesOf, List.getElem_append_left hi] using hg
          · simpa only [branchesOf, List.getElem_append_left hi] using hh
          · simpa only [branchesOf, List.getElem_append_left hi] using hoff'
      | extR hoff =>
          obtain ⟨i, hi, hg, hh, hoff'⟩ := branchWf_sendOffer hb.2 hoff
          refine ⟨i + (branchesOf ρ₁).length, ?_, ?_, ?_, ?_⟩
          · simp only [branchesOf, List.length_append]; omega
          · simpa only [branchesOf, List.getElem_append_right' (branchesOf ρ₁) hi] using hg
          · simpa only [branchesOf, List.getElem_append_right' (branchesOf ρ₁) hi] using hh
          · simpa only [branchesOf, List.getElem_append_right' (branchesOf ρ₁) hi] using hoff'
  | .skip, h, _, _, _, _, _, _ => h.elim
  | .seq _ _, h, _, _, _, _, _, _ => h.elim
  | .mu _ _, h, _, _, _, _, _, _ => h.elim
  | .rvar _, h, _, _, _, _, _, _ => h.elim

/-- Receive-offer analogue of `branchWf_sendOffer`. -/
theorem branchWf_recvOffer :
    ∀ {ρ : Proc}, branchWf ρ →
      ∀ {σ : LocalStore} {γ : ChanView} {c : ChanId} {v : Val} {s' : LocalState},
        RecvOffer env N ⟨ρ, σ, γ⟩ c v s' →
        ∃ i, ∃ hi : i < (branchesOf ρ).length,
          ((branchesOf ρ)[i]).1.eval σ γ = true ∧
          evtHead ((branchesOf ρ)[i]).2 = some (.recv c) ∧
          RecvOffer env N ⟨((branchesOf ρ)[i]).2, σ, γ⟩ c v s'
  | .evtPfx e k, _, σ, γ, c, v, s', h => by
      refine ⟨0, by simp [branchesOf], rfl, ?_, h⟩
      cases h; rfl
  | .div, _, _, _, _, _, _, h => by cases h
  | .guard b ρ, hb, σ, γ, c, v, s', h => by
      cases h with
      | guardT hbt hoff =>
          obtain ⟨i, hi, hg, hh, hoff'⟩ := branchWf_recvOffer (ρ := ρ) hb hoff
          refine ⟨i, by simpa [branchesOf] using hi, ?_, ?_, ?_⟩
          · simp only [branchesOf, List.getElem_map, BExpr.eval]
            rw [hbt, hg]; rfl
          · simpa only [branchesOf, List.getElem_map] using hh
          · simpa only [branchesOf, List.getElem_map] using hoff'
  | .extChoice ρ₁ ρ₂, hb, σ, γ, c, v, s', h => by
      cases h with
      | extL hoff =>
          obtain ⟨i, hi, hg, hh, hoff'⟩ := branchWf_recvOffer hb.1 hoff
          refine ⟨i, ?_, ?_, ?_, ?_⟩
          · simp only [branchesOf, List.length_append]; omega
          · simpa only [branchesOf, List.getElem_append_left hi] using hg
          · simpa only [branchesOf, List.getElem_append_left hi] using hh
          · simpa only [branchesOf, List.getElem_append_left hi] using hoff'
      | extR hoff =>
          obtain ⟨i, hi, hg, hh, hoff'⟩ := branchWf_recvOffer hb.2 hoff
          refine ⟨i + (branchesOf ρ₁).length, ?_, ?_, ?_, ?_⟩
          · simp only [branchesOf, List.length_append]; omega
          · simpa only [branchesOf, List.getElem_append_right' (branchesOf ρ₁) hi] using hg
          · simpa only [branchesOf, List.getElem_append_right' (branchesOf ρ₁) hi] using hh
          · simpa only [branchesOf, List.getElem_append_right' (branchesOf ρ₁) hi] using hoff'
  | .skip, h, _, _, _, _, _, _ => h.elim
  | .seq _ _, h, _, _, _, _, _, _ => h.elim
  | .mu _ _, h, _, _, _, _, _, _ => h.elim
  | .rvar _, h, _, _, _, _, _, _ => h.elim

/-- Two send offers on one channel from a Wf3-disjoint branch tree agree on
    value and continuation: same leaf (a `here`), or two branches with head
    `c!` and both guards true, against `branchesDisjoint`. -/
theorem branchTree_sendOffer_det {ρ : Proc} (hb : branchWf ρ)
    (hd : branchesDisjoint (branchesOf ρ))
    {σ : LocalStore} {γ : ChanView} {c : ChanId} {v₁ v₂ : Val} {s₁ s₂ : LocalState}
    (h₁ : SendOffer env N ⟨ρ, σ, γ⟩ c v₁ s₁) (h₂ : SendOffer env N ⟨ρ, σ, γ⟩ c v₂ s₂) :
    v₁ = v₂ ∧ s₁ = s₂ := by
  obtain ⟨i, hi, hg₁, hh₁, ho₁⟩ := branchWf_sendOffer hb h₁
  obtain ⟨j, hj, hg₂, hh₂, ho₂⟩ := branchWf_sendOffer hb h₂
  by_cases hij : i = j
  · subst hij
    rcases branchesOf_shape ρ hb _ (List.getElem_mem hi) with ⟨e, k, hleaf⟩ | hleaf
    · rw [hleaf] at ho₁ ho₂
      cases ho₁ with
      | here => cases ho₂ with | here => exact ⟨rfl, rfl⟩
    · rw [hleaf] at ho₁; cases ho₁
  · exfalso
    have hR := List.pairwise_iff_getElem.mp hd
    have hheads : evtHead ((branchesOf ρ)[i]).2 = evtHead ((branchesOf ρ)[j]).2 := by
      rw [hh₁, hh₂]
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · exact hR i j hi hj hlt hheads σ γ ⟨hg₁, hg₂⟩
    · exact hR j i hj hi hgt hheads.symm σ γ ⟨hg₂, hg₁⟩

/-- Receive-offer analogue: same value in, same continuation out. -/
theorem branchTree_recvOffer_det {ρ : Proc} (hb : branchWf ρ)
    (hd : branchesDisjoint (branchesOf ρ))
    {σ : LocalStore} {γ : ChanView} {c : ChanId} {v : Val} {s₁ s₂ : LocalState}
    (h₁ : RecvOffer env N ⟨ρ, σ, γ⟩ c v s₁) (h₂ : RecvOffer env N ⟨ρ, σ, γ⟩ c v s₂) :
    s₁ = s₂ := by
  obtain ⟨i, hi, hg₁, hh₁, ho₁⟩ := branchWf_recvOffer hb h₁
  obtain ⟨j, hj, hg₂, hh₂, ho₂⟩ := branchWf_recvOffer hb h₂
  by_cases hij : i = j
  · subst hij
    rcases branchesOf_shape ρ hb _ (List.getElem_mem hi) with ⟨e, k, hleaf⟩ | hleaf
    · rw [hleaf] at ho₁ ho₂
      cases ho₁ with
      | here => cases ho₂ with | here => rfl
    · rw [hleaf] at ho₁; cases ho₁
  · exfalso
    have hR := List.pairwise_iff_getElem.mp hd
    have hheads : evtHead ((branchesOf ρ)[i]).2 = evtHead ((branchesOf ρ)[j]).2 := by
      rw [hh₁, hh₂]
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · exact hR i j hi hj hlt hheads σ γ ⟨hg₁, hg₂⟩
    · exact hR j i hj hi hgt hheads.symm σ γ ⟨hg₂, hg₁⟩

-- ───────────────────────────────────────────────────────────────────
-- Terminated terms offer nothing
-- ───────────────────────────────────────────────────────────────────

/-- A terminated `LocalWf` term makes no send offer (offer analogue of
    `terminated_no_localTr`, from Wf3 alone). -/
theorem terminated_no_sendOffer_wf {s : LocalState} {c : ChanId} {v : Val} {s' : LocalState}
    (h : SendOffer env N s c v s') :
    LocalWf s.proc → terminated N s.store s.view s.proc → False := by
  induction h with
  | here => intro _ ht; exact ht
  | guardT _ _ _ => intro hw _; exact (hw.2.2.2 : choicesWf (.guard _ _)).elim
  | extL _ _ => intro _ ht; exact ht
  | extR _ _ => intro _ ht; exact ht
  | seqStep _ ih => intro hw ht; exact ih (LocalWf.seq_left hw) ht.1
  | seqTerm _ _ ih => intro hw ht; exact ih (LocalWf.seq_right hw) ht.2
  | @muUnfold x ρ _ _ _ _ _ _ ih =>
      intro hw ht
      exact ih (LocalWf.unfold hw) (by rw [terminated_subst hw.2.1.1]; exact ht)

/-- Receive-offer analogue of `terminated_no_sendOffer_wf`. -/
theorem terminated_no_recvOffer_wf {s : LocalState} {c : ChanId} {v : Val} {s' : LocalState}
    (h : RecvOffer env N s c v s') :
    LocalWf s.proc → terminated N s.store s.view s.proc → False := by
  induction h with
  | here => intro _ ht; exact ht
  | guardT _ _ _ => intro hw _; exact (hw.2.2.2 : choicesWf (.guard _ _)).elim
  | extL _ _ => intro _ ht; exact ht
  | extR _ _ => intro _ ht; exact ht
  | seqStep _ ih => intro hw ht; exact ih (LocalWf.seq_left hw) ht.1
  | seqTerm _ _ ih => intro hw ht; exact ih (LocalWf.seq_right hw) ht.2
  | @muUnfold x ρ _ _ _ _ _ _ ih =>
      intro hw ht
      exact ih (LocalWf.unfold hw) (by rw [terminated_subst hw.2.1.1]; exact ht)

-- ───────────────────────────────────────────────────────────────────
-- Offer determinism from `LocalWf`
-- ───────────────────────────────────────────────────────────────────

/-- **Send-offer determinism from well-formedness**: two send offers on one
    channel from a `LocalWf` state agree on the value and the continuation. -/
theorem sendOffer_det_wf {s s₁ s₂ : LocalState} {c : ChanId} {v₁ v₂ : Val}
    (hw : LocalWf s.proc)
    (h₁ : SendOffer env N s c v₁ s₁) (h₂ : SendOffer env N s c v₂ s₂) :
    v₁ = v₂ ∧ s₁ = s₂ := by
  induction h₁ generalizing v₂ s₂ with
  | here => cases h₂ with | here => exact ⟨rfl, rfl⟩
  | guardT _ _ _ => exact (hw.2.2.2 : choicesWf (.guard _ _)).elim
  | @extL ρ₁ ρ₂ _ _ _ _ _ hoff _ =>
      obtain ⟨hb₁, hb₂, hdis, -⟩ : choicesWf (.extChoice ρ₁ ρ₂) := hw.2.2.2
      exact branchTree_sendOffer_det (ρ := .extChoice ρ₁ ρ₂) ⟨hb₁, hb₂⟩ hdis (.extL hoff) h₂
  | @extR ρ₁ ρ₂ _ _ _ _ _ hoff _ =>
      obtain ⟨hb₁, hb₂, hdis, -⟩ : choicesWf (.extChoice ρ₁ ρ₂) := hw.2.2.2
      exact branchTree_sendOffer_det (ρ := .extChoice ρ₁ ρ₂) ⟨hb₁, hb₂⟩ hdis (.extR hoff) h₂
  | seqStep hoff ih =>
      cases h₂ with
      | seqStep hoff₂ =>
          obtain ⟨hv, hs⟩ := ih (LocalWf.seq_left hw) hoff₂
          injection hs with e₁ e₂ e₃
          subst e₁; subst e₂; subst e₃
          exact ⟨hv, rfl⟩
      | seqTerm hterm₂ _ =>
          exact (terminated_no_sendOffer_wf hoff (LocalWf.seq_left hw) hterm₂).elim
  | seqTerm hterm hoff ih =>
      cases h₂ with
      | seqStep hoff₂ =>
          exact (terminated_no_sendOffer_wf hoff₂ (LocalWf.seq_left hw) hterm).elim
      | seqTerm _ hoff₂ => exact ih (LocalWf.seq_right hw) hoff₂
  | @muUnfold x ρ _ _ _ _ _ _ ih =>
      cases h₂ with
      | muUnfold hoff₂ =>
          exact ih (LocalWf.unfold hw) hoff₂

/-- **Receive-offer determinism from well-formedness**: two receive offers
    of one value on one channel from a `LocalWf` state agree on the
    continuation. -/
theorem recvOffer_det_wf {s s₁ s₂ : LocalState} {c : ChanId} {v : Val}
    (hw : LocalWf s.proc)
    (h₁ : RecvOffer env N s c v s₁) (h₂ : RecvOffer env N s c v s₂) : s₁ = s₂ := by
  induction h₁ generalizing s₂ with
  | here => cases h₂ with | here => rfl
  | guardT _ _ _ => exact (hw.2.2.2 : choicesWf (.guard _ _)).elim
  | @extL ρ₁ ρ₂ _ _ _ _ _ hoff _ =>
      obtain ⟨hb₁, hb₂, hdis, -⟩ : choicesWf (.extChoice ρ₁ ρ₂) := hw.2.2.2
      exact branchTree_recvOffer_det (ρ := .extChoice ρ₁ ρ₂) ⟨hb₁, hb₂⟩ hdis (.extL hoff) h₂
  | @extR ρ₁ ρ₂ _ _ _ _ _ hoff _ =>
      obtain ⟨hb₁, hb₂, hdis, -⟩ : choicesWf (.extChoice ρ₁ ρ₂) := hw.2.2.2
      exact branchTree_recvOffer_det (ρ := .extChoice ρ₁ ρ₂) ⟨hb₁, hb₂⟩ hdis (.extR hoff) h₂
  | seqStep hoff ih =>
      cases h₂ with
      | seqStep hoff₂ =>
          have hs := ih (LocalWf.seq_left hw) hoff₂
          injection hs with e₁ e₂ e₃
          subst e₁; subst e₂; subst e₃
          rfl
      | seqTerm hterm₂ _ =>
          exact (terminated_no_recvOffer_wf hoff (LocalWf.seq_left hw) hterm₂).elim
  | seqTerm hterm hoff ih =>
      cases h₂ with
      | seqStep hoff₂ =>
          exact (terminated_no_recvOffer_wf hoff₂ (LocalWf.seq_left hw) hterm).elim
      | seqTerm _ hoff₂ => exact ih (LocalWf.seq_right hw) hoff₂
  | @muUnfold x ρ _ _ _ _ _ _ ih =>
      cases h₂ with
      | muUnfold hoff₂ =>
          exact ih (LocalWf.unfold hw) hoff₂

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
