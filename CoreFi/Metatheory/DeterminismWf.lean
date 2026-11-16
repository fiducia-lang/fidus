module

public import CoreFi.Glts
public import CoreFi.WellFormed
public import CoreFi.Metatheory.SubjectReduction
public import CoreFi.Metatheory.DeadlockFree

/-!
# Local determinism from well-formedness

Per-base-label determinism of local steps, proved from the *syntactic*
well-formedness bundle `LocalWf` — closed, μ-guarded, μ-closed, `choicesWf`
(Wf3) — which is what `WellFormed` gives of every notified body and what
subject reduction (`localWf_step`) carries along every run.

Wf3 says that in every state the branches of a choice are pairwise apart:
their guards do not both hold, or both receive, on different channels. A
step of a choice is a step of one of its collected branches (`branchesOf`),
whose guard holds (`localTr_branch`). Two steps with one base label from the
two sides of a choice would be steps of two branches enabled together, which
receive on different channels, so their labels differ. Two steps from one
side are compared there, by induction: below a choice the rule is not
checked again, but the branches of a side are still apart in the current
state (`ApartAt`), and that is what the induction carries; under a guard
that holds, the guard conjoined to every branch below it drops out.

The induction (`localTr_det_apart`) compares the two labels by their head —
the channel, or the computation event — and concludes that the base labels
agree as well. Two steps on one channel are one step, whatever value each
was taken to carry. Offer determinism is this, read over buffers where the
channel is ready (`Metatheory/SyncDeterminismWf.lean`).

A choice has terminated when one of its branches has (`terminated`), and by
the same argument no well-formed term both has terminated and can step
(`terminated_not_canStep`): Seq and Seq-Term never both apply.

At a reachable configuration a declared PD's invocation — its residual, or
the fresh body when the PD is in its event loop (`GlobalState.invocation`) —
satisfies `LocalWf` (`DFInv.invocation_localWf`, `Metatheory/DeadlockFree.lean`),
so `local_det_wf` applies to it directly.
-/

@[expose] public section

namespace CoreFi

variable {env : FnEnv} {N : ChanId → ℕ}

-- ───────────────────────────────────────────────────────────────────
-- A choice acts through one of its branches
-- ───────────────────────────────────────────────────────────────────

/-- **The branch lemma.** A step of a term is a step, with the same base
    label and successor, of one of its collected branches whose guard holds. -/
theorem localTr_branch :
    ∀ {ρ : Proc} {σ : LocalStore} {γ : ChanView} {l : LocalLabel} {s' : LocalState},
      LocalTr env N ⟨ρ, σ, γ⟩ l s' →
      ∃ pr ∈ branchesOf ρ, pr.1.eval σ γ = true ∧
        ∃ l' : LocalLabel, l'.base = l.base ∧ LocalTr env N ⟨pr.2, σ, γ⟩ l' s'
  | .guard b ρ, σ, γ, l, s', h => by
      cases h with
      | guardT hbt hstep =>
          obtain ⟨pr, hpr, hg, l', hl', hstep'⟩ := localTr_branch hstep
          refine ⟨(.and b pr.1, pr.2), List.mem_map.mpr ⟨pr, hpr, rfl⟩, ?_, l', ?_, hstep'⟩
          · simp [BExpr.eval, hbt, hg]
          · rw [hl', gmerge_base]
  | .extChoice ρ₁ ρ₂, σ, γ, l, s', h => by
      cases h with
      | extL hstep =>
          obtain ⟨pr, hpr, hrest⟩ := localTr_branch hstep
          exact ⟨pr, List.mem_append_left _ hpr, hrest⟩
      | extR hstep =>
          obtain ⟨pr, hpr, hrest⟩ := localTr_branch hstep
          exact ⟨pr, List.mem_append_right _ hpr, hrest⟩
  | .skip, _, _, _, _, h | .div, _, _, _, _, h | .rvar _, _, _, _, _, h
  | .evtPfx _ _, _, _, _, _, h | .seq _ _, _, _, _, _, h | .mu _ _, _, _, _, _, h =>
      ⟨_, List.mem_singleton_self _, rfl, _, rfl, h⟩

/-- A terminated term has a collected branch, its guard holding, that has
    terminated. -/
theorem terminated_branch {σ : LocalStore} {γ : ChanView} :
    ∀ {ρ : Proc}, terminated N σ γ ρ →
      ∃ pr ∈ branchesOf ρ, pr.1.eval σ γ = true ∧ terminated N σ γ pr.2
  | .guard b ρ, ht => by
      rw [terminated] at ht
      obtain ⟨pr, hpr, hg, ht'⟩ := terminated_branch ht.2
      exact ⟨(.and b pr.1, pr.2), List.mem_map.mpr ⟨pr, hpr, rfl⟩,
        by simp [BExpr.eval, ht.1, hg], ht'⟩
  | .extChoice ρ₁ ρ₂, ht => by
      rw [terminated] at ht
      rcases ht with ht | ht
      · obtain ⟨pr, hpr, hrest⟩ := terminated_branch ht
        exact ⟨pr, List.mem_append_left _ hpr, hrest⟩
      · obtain ⟨pr, hpr, hrest⟩ := terminated_branch ht
        exact ⟨pr, List.mem_append_right _ hpr, hrest⟩
  | .skip, ht | .div, ht | .rvar _, ht | .evtPfx _ _, ht | .seq _ _, ht | .mu _ _, ht =>
      ⟨_, List.mem_singleton_self _, rfl, ht⟩

/-- An enabled term has a collected branch, its guard holding, that is
    enabled. -/
theorem canStep_branch {σ : LocalStore} {γ : ChanView} :
    ∀ {ρ : Proc}, canStep N σ γ ρ →
      ∃ pr ∈ branchesOf ρ, pr.1.eval σ γ = true ∧ canStep N σ γ pr.2
  | .guard b ρ, hc => by
      rw [canStep] at hc
      obtain ⟨pr, hpr, hg, hc'⟩ := canStep_branch hc.2
      exact ⟨(.and b pr.1, pr.2), List.mem_map.mpr ⟨pr, hpr, rfl⟩,
        by simp [BExpr.eval, hc.1, hg], hc'⟩
  | .extChoice ρ₁ ρ₂, hc => by
      rw [canStep] at hc
      rcases hc with hc | hc
      · obtain ⟨pr, hpr, hrest⟩ := canStep_branch hc
        exact ⟨pr, List.mem_append_left _ hpr, hrest⟩
      · obtain ⟨pr, hpr, hrest⟩ := canStep_branch hc
        exact ⟨pr, List.mem_append_right _ hpr, hrest⟩
  | .skip, hc | .div, hc | .rvar _, hc | .evtPfx _ _, hc | .seq _ _, hc | .mu _ _, hc =>
      ⟨_, List.mem_singleton_self _, rfl, hc⟩

-- ───────────────────────────────────────────────────────────────────
-- Branches apart in a state
-- ───────────────────────────────────────────────────────────────────

/-- What determinism reads of a term in a state: its choices meet Wf3, or it
    is a branch below a choice — guards and nested choices over leaves that
    meet Wf3 — whose collected branches are apart in this state. -/
def ApartAt (σ : LocalStore) (γ : ChanView) (ρ : Proc) : Prop :=
  choicesWf ρ ∨ (branchWf ρ ∧ (branchesOf ρ).Pairwise (BranchesApart σ γ))

namespace ApartAt

variable {σ : LocalStore} {γ : ChanView}

/-- At a choice, the collected branches are apart in this state. -/
theorem choice {ρ₁ ρ₂ : Proc} (h : ApartAt σ γ (.extChoice ρ₁ ρ₂)) :
    (branchesOf ρ₁ ++ branchesOf ρ₂).Pairwise (BranchesApart σ γ) :=
  h.elim (fun h => h.2.2.1 σ γ) (·.2)

theorem left {ρ₁ ρ₂ : Proc} (h : ApartAt σ γ (.extChoice ρ₁ ρ₂)) : ApartAt σ γ ρ₁ :=
  Or.inr ⟨h.elim (·.1) (·.1.1), (List.pairwise_append.mp h.choice).1⟩

theorem right {ρ₁ ρ₂ : Proc} (h : ApartAt σ γ (.extChoice ρ₁ ρ₂)) : ApartAt σ γ ρ₂ :=
  Or.inr ⟨h.elim (·.2.1) (·.1.2), (List.pairwise_append.mp h.choice).2.1⟩

/-- Two collected branches from the two sides of a choice are apart. -/
theorem cross {ρ₁ ρ₂ : Proc} (h : ApartAt σ γ (.extChoice ρ₁ ρ₂))
    {p q : BExpr × Proc} (hp : p ∈ branchesOf ρ₁) (hq : q ∈ branchesOf ρ₂) :
    BranchesApart σ γ p q :=
  (List.pairwise_append.mp h.choice).2.2 p hp q hq

/-- Under a guard that holds, the branches below it are apart: the guard,
    conjoined to each of them, drops out. -/
theorem guard {b : BExpr} {ρ : Proc} (h : ApartAt σ γ (.guard b ρ))
    (hb : b.eval σ γ = true) : ApartAt σ γ ρ := by
  obtain ⟨hbr, hap⟩ : branchWf ρ ∧ (branchesOf (.guard b ρ)).Pairwise (BranchesApart σ γ) :=
    h.elim (fun h => ⟨h.1, h.2.1 σ γ⟩) id
  refine Or.inr ⟨hbr, ?_⟩
  rw [branchesOf, List.pairwise_map] at hap
  refine List.Pairwise.imp (fun {p q} hpq => ?_) hap
  rcases hpq with hn | hr
  · exact Or.inl fun ⟨hp, hq⟩ =>
      hn ⟨by simp [BExpr.eval, hb, hp], by simp [BExpr.eval, hb, hq]⟩
  · exact Or.inr hr

theorem seq {ρ₁ ρ₂ : Proc} (h : ApartAt σ γ (.seq ρ₁ ρ₂)) : choicesWf ρ₁ ∧ choicesWf ρ₂ :=
  h.elim id (·.1)

theorem mu {x : Var} {ρ : Proc} (h : ApartAt σ γ (.mu x ρ)) : choicesWf (.mu x ρ) :=
  h.elim id (·.1)

end ApartAt

/-- Two branches apart in a state and both enabled in it receive, on
    different channels. -/
theorem BranchesApart.recv_of_eval {σ : LocalStore} {γ : ChanView} {p q : BExpr × Proc}
    (h : BranchesApart σ γ p q) (hp : p.1.eval σ γ = true) (hq : q.1.eval σ γ = true) :
    ∃ c d, c ≠ d ∧ evtHead p.2 = some (.recv c) ∧ evtHead q.2 = some (.recv d) :=
  h.resolve_left fun hn => hn ⟨hp, hq⟩

/-- A term that begins with a receive has not terminated. -/
theorem not_terminated_of_recv_head {σ : LocalStore} {γ : ChanView} :
    ∀ {ρ : Proc} {c : ChanId}, evtHead ρ = some (.recv c) → ¬ terminated N σ γ ρ
  | .evtPfx _ _, _, _, ht => ht
  | .skip, _, hh, _ | .div, _, hh, _ | .rvar _, _, hh, _ | .guard _ _, _, hh, _
  | .extChoice _ _, _, hh, _ | .seq _ _, _, hh, _ | .mu _ _, _, hh, _ => by
      simp [evtHead, hangName] at hh

/-- A term that begins with a receive on `c` steps by receiving on `c`. -/
theorem localTr_recv_head :
    ∀ {ρ : Proc} {c : ChanId} {σ : LocalStore} {γ : ChanView} {l : LocalLabel}
      {s' : LocalState}, evtHead ρ = some (.recv c) → LocalTr env N ⟨ρ, σ, γ⟩ l s' →
      ∃ v, l.base = .recv c v
  | .evtPfx (.recv c' _) _, c, _, _, _, _, hh, h => by
      simp only [evtHead, Option.some.injEq, EvtHead.recv.injEq] at hh
      subst hh
      cases h with | evtRecv _ => exact ⟨_, rfl⟩
  | .evtPfx (.comp _ _) _, _, _, _, _, _, hh, _ | .evtPfx (.send _ _) _, _, _, _, _, _, hh, _
  | .skip, _, _, _, _, _, hh, _ | .div, _, _, _, _, _, hh, _ | .rvar _, _, _, _, _, _, hh, _
  | .guard _ _, _, _, _, _, _, hh, _ | .extChoice _ _, _, _, _, _, _, hh, _
  | .seq _ _, _, _, _, _, _, hh, _ | .mu _ _, _, _, _, _, _, hh, _ => by
      simp [evtHead, hangName] at hh

-- ───────────────────────────────────────────────────────────────────
-- Terminated or enabled, never both
-- ───────────────────────────────────────────────────────────────────

/-- **A well-formed term is never both terminated and enabled.** Within a
    side of a choice, by induction; across the sides, the terminated branch
    and the enabled one would both be enabled, so both receive — and a
    receive has not terminated. -/
theorem terminated_not_canStep {σ : LocalStore} {γ : ChanView} :
    ∀ ρ : Proc, ApartAt σ γ ρ → terminated N σ γ ρ → ¬ canStep N σ γ ρ
  | .skip, _, _, hc => hc
  | .div, _, ht, _ => ht
  | .rvar _, _, ht, _ => ht
  | .evtPfx _ _, _, ht, _ => ht
  | .guard b ρ, hw, ht, hc => by
      rw [terminated] at ht
      rw [canStep] at hc
      exact terminated_not_canStep ρ (hw.guard ht.1) ht.2 hc.2
  | .extChoice ρ₁ ρ₂, hw, ht, hc => by
      rw [terminated] at ht
      rw [canStep] at hc
      rcases ht with ht | ht <;> rcases hc with hc | hc
      · exact terminated_not_canStep ρ₁ hw.left ht hc
      · obtain ⟨p, hp, hgp, htp⟩ := terminated_branch ht
        obtain ⟨q, hq, hgq, -⟩ := canStep_branch hc
        obtain ⟨c, -, -, hh, -⟩ := (hw.cross hp hq).recv_of_eval hgp hgq
        exact not_terminated_of_recv_head hh htp
      · obtain ⟨p, hp, hgp, htp⟩ := terminated_branch ht
        obtain ⟨q, hq, hgq, -⟩ := canStep_branch hc
        obtain ⟨c, -, -, hh, -⟩ := (hw.cross hq hp).symm.recv_of_eval hgp hgq
        exact not_terminated_of_recv_head hh htp
      · exact terminated_not_canStep ρ₂ hw.right ht hc
  | .seq ρ₁ ρ₂, hw, ht, hc => by
      rw [terminated] at ht
      rw [canStep] at hc
      rcases hc with hc | ⟨-, hc⟩
      · exact terminated_not_canStep ρ₁ (Or.inl hw.seq.1) ht.1 hc
      · exact terminated_not_canStep ρ₂ (Or.inl hw.seq.2) ht.2 hc
  | .mu _ ρ, hw, ht, hc => by
      rw [terminated] at ht
      rw [canStep] at hc
      exact terminated_not_canStep ρ (Or.inl hw.mu) ht hc

/-- A terminated well-formed term has no step: the derivation-level form of
    `terminated_not_canStep`, via `canStep_of_localTr`. -/
theorem terminated_no_localTr {s : LocalState} {l : LocalLabel} {s' : LocalState}
    (hw : ApartAt s.store s.view s.proc) (hterm : terminated N s.store s.view s.proc)
    (hg : s.proc.recGuarded) (h : LocalTr env N s l s') : False :=
  terminated_not_canStep s.proc hw hterm (canStep_of_localTr h hg)

-- ───────────────────────────────────────────────────────────────────
-- Local determinism
-- ───────────────────────────────────────────────────────────────────

/-- Steps on one channel (labels with one head) from two branches enabled
    together: none, as such branches receive on different channels. -/
theorem BranchesApart.no_two_steps {σ : LocalStore} {γ : ChanView} {p q : BExpr × Proc}
    {l₁ l₂ : LocalLabel} {s₁ s₂ : LocalState} (hap : BranchesApart σ γ p q)
    (hp : p.1.eval σ γ = true) (hq : q.1.eval σ γ = true)
    (h₁ : LocalTr env N ⟨p.2, σ, γ⟩ l₁ s₁) (h₂ : LocalTr env N ⟨q.2, σ, γ⟩ l₂ s₂)
    (hhead : l₁.base.head = l₂.base.head) : False := by
  obtain ⟨c, d, hcd, hc, hd⟩ := hap.recv_of_eval hp hq
  obtain ⟨v₁, hv₁⟩ := localTr_recv_head hc h₁
  obtain ⟨v₂, hv₂⟩ := localTr_recv_head hd h₂
  rw [hv₁, hv₂] at hhead
  exact hcd (EvtHead.recv.inj hhead)

/-- Determinism, below a choice: two steps whose labels have one head — one
    channel, or one computation event — from a closed, μ-guarded, μ-closed
    term whose branches are apart in its state are one step: one base label,
    one successor. The labels are compared by head, and not by base label, so
    that the same lemma gives the determinism of offers
    (`SyncDeterminismWf.lean`), where the two values sent are not known to
    agree. -/
theorem localTr_det_apart {s s₁ s₂ : LocalState} {l₁ l₂ : LocalLabel}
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
          exact ((hw.cross hp hq).no_two_steps hgp hgq hs₁ hs₂ (by rw [hb₁, hb₂, hbase])).elim
  | extR hstep ih =>
      intro hc hg hm hw hbase h₂
      cases h₂ with
      | extR hstep₂ => exact ih hc.2 hg.2 hm.2 hw.right hbase hstep₂
      | extL hstep₂ =>
          obtain ⟨p, hp, hgp, l₁', hb₁, hs₁⟩ := localTr_branch hstep
          obtain ⟨q, hq, hgq, l₂', hb₂, hs₂⟩ := localTr_branch hstep₂
          exact ((hw.cross hq hp).symm.no_two_steps hgp hgq hs₁ hs₂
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

/-- **Local determinism from well-formedness** (`thm:determinism`, local
    ingredient): from a `LocalWf` state, two steps with the same base label
    have the same successor (`localTr_det_apart`: at a choice the two steps
    come from one side, Wf3; Seq and Seq-Term never clash,
    `terminated_no_localTr`; μ-unfolding preserves the bundle). -/
theorem local_det_wf {s s₁ s₂ : LocalState} {l₁ l₂ : LocalLabel}
    (hwf : LocalWf s.proc) (hbase : l₁.base = l₂.base)
    (h₁ : LocalTr env N s l₁ s₁) (h₂ : LocalTr env N s l₂ s₂) : s₁ = s₂ :=
  (localTr_det_apart h₁ hwf.1 hwf.2.1 hwf.2.2.1 (Or.inl hwf.2.2.2)
    (congrArg PrimEvent.head hbase) h₂).2

end CoreFi
