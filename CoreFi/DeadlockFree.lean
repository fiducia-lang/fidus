import CoreFi.Glts
import CoreFi.WellTyped
import CoreFi.Invariants
import CoreFi.Preservation
import CoreFi.SubjectReduction
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-!
# §6 Deadlock Freedom (thm:deadlock-freedom)

## Execution model
Single-processor system with pure interleaving.  Receiver PDs' handlers are
**external choices of recv-headed branches** (Wf4).  Non-receiver PDs have
`noRecv` handlers (Wf4NonRecv).

The kernel provides the event loop: when a handler terminates (reaches `.skip`),
the G-Restart rule re-invokes the handler.

## Proof structure
1. **Skip case**: some declared PD is at `.skip` → G-Restart fires → done.
2. **Non-skip case**: no declared PD is at `.skip`.
   a. **Case A**: some PD has a non-recv step → lift → global step → done.
   b. **Case B**: ALL PDs have only-recv steps → DAG argument → contradiction.
      Non-receiver PDs have `noRecv` runtime processes → any step is non-recv
      → contradicts Case B. So all stepping PDs are receiver PDs → all have
      dependency edges → DAG has sink → contradiction.
-/

namespace CoreFi

-- ── Termination ──────────────────────────────────────────────────────

def terminated (gs : GlobalState) (p : PDId) : Prop :=
  (gs.localStates p).proc = .skip

def fullyTerminated (prog : Program) (gs : GlobalState) : Prop :=
  ∀ p ∈ prog.pds, terminated gs p

def stuck (prog : Program) (N : CapacityFn) (gs : GlobalState) : Prop :=
  ¬ fullyTerminated prog gs ∧ ¬ ∃ α gs', GlobalTr prog N gs α gs'

-- ── DAG sink lemma ───────────────────────────────────────────────────

/-- In a finite non-empty set with a globally acyclic relation,
    there exists a **sink**: an element with no R-successor within the set. -/
theorem dag_has_sink [DecidableEq α] {R : α → α → Prop}
    (S : Finset α) (hne : S.Nonempty)
    (hacyclic : ∀ x, ¬ Relation.TransGen R x x) :
    ∃ p ∈ S, ∀ q ∈ S, ¬ R p q := by
  by_contra hall
  push_neg at hall
  choose f hfmem hfR using
    show ∀ p, p ∈ S → ∃ q, q ∈ S ∧ R p q from
      fun p hp => let ⟨q, hq, hr⟩ := hall p hp; ⟨q, hq, hr⟩
  obtain ⟨p₀, hp₀⟩ := hne
  let g : ℕ → ↑S := fun n => n.rec ⟨p₀, hp₀⟩ fun _ ⟨x, hx⟩ => ⟨f x hx, hfmem x hx⟩
  have hgR : ∀ n, R (g n).val (g (n + 1)).val := fun n => hfR (g n).val (g n).prop
  have hchain : ∀ i j, i < j → Relation.TransGen R (g i).val (g j).val := by
    intro i j hij; induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
      · exact .single (hgR i)
      · exact (ih hlt).tail (hgR j)
  have hcard : Fintype.card ↑S < Fintype.card (Fin (S.card + 1)) := by
    simp [Fintype.card_fin, Fintype.card_coe]
  obtain ⟨⟨i, _⟩, ⟨j, _⟩, hne_ij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (f := fun i : Fin (S.card + 1) => g i.val) hcard
  have heq' : (g i).val = (g j).val := congr_arg Subtype.val heq
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with hij | hij
  · exact hacyclic _ (heq' ▸ hchain i j hij)
  · exact hacyclic _ (heq'.symm ▸ hchain j i hij)

-- ── Lifting lemmas ───────────────────────────────────────────────────

/-- Lift a non-recv local step to a global transition. -/
private theorem liftNonRecv (prog : Program) (N : CapacityFn)
    (gs : GlobalState) (p : PDId) {α : LocalLabel} {s' : LocalState}
    (hstep     : LocalTr (gs.localStates p) α s')
    (hnotrecv  : ∀ c v, α ≠ .recv c v)
    (hinv      : Invariants prog N gs)
    (hSendChan : ∀ c v, α = .send c v →
        ∃ pr, prog.chanDecl.lookup c = some ⟨c, .async, p, pr⟩) :
    ∃ gα gs', GlobalTr prog N gs gα gs' := by
  match α with
  | .tau =>
    exact ⟨_, _, GlobalTr.gTau (p := p) (localTr_tau_to_alts hstep)⟩
  | .comp _ =>
    exact ⟨_, _, GlobalTr.gTau (p := p) (localTr_comp_to_alts hstep)⟩
  | .send c v =>
    obtain ⟨pr, hchan⟩ := hSendChan c v rfl
    have hqle := hinv.gamWf.1 c (Program.mem_asyncChans_of_lookup hchan rfl)
    rcases Nat.lt_or_eq_of_le hqle with hlt | heq
    · exact ⟨_, _, GlobalTr.ileaveAsyncSend hchan hlt (localTr_send_to_alts hstep)⟩
    · exact ⟨_, _, GlobalTr.ileaveAsyncLoss hchan heq (localTr_send_to_alts hstep)⟩
  | .recv c v => exact absurd rfl (hnotrecv c v)

-- ── Initial state well-formedness ────────────────────────────────────

/-- The initial global state is well-formed: each PD's process matches
    its declared handler (post-constructor phase). -/
def InitialStateWf (prog : Program) (gs₀ : GlobalState) : Prop :=
  ∀ p pd, prog.pdDecl.lookup p = some pd →
    (gs₀.localStates p).proc = pd.handler

/-- `.skip` has no enabled `LocalTr` step. -/
private theorem skip_no_localTr {σ : LocalStore} {α : LocalLabel} {s' : LocalState}
    (h : LocalTr ⟨.skip, σ⟩ α s') : False := nomatch h

-- ── Recv parametricity ──────────────────────────────────────────────

private theorem recv_any_value_aux {s s' : LocalState} {α : LocalLabel}
    (hstep : LocalTr s α s') {c : ChanId} {v : Val} (heq : α = .recv c v)
    (v' : Val) :
    ∃ s'', LocalTr s (.recv c v') s'' := by
  induction hstep with
  | evtPfxRecv =>
    cases heq; exact ⟨_, LocalTr.evtPfxRecv⟩
  | seqStep _ ih =>
    obtain ⟨t, ht⟩ := ih heq; exact ⟨_, LocalTr.seqStep ht⟩
  | seqSkip _ ih =>
    obtain ⟨t, ht⟩ := ih heq; exact ⟨_, LocalTr.seqSkip ht⟩
  | muUnfold _ ih =>
    obtain ⟨t, ht⟩ := ih heq; exact ⟨_, LocalTr.muUnfold ht⟩
  | guardTrue hb _ ih =>
    obtain ⟨t, ht⟩ := ih heq; exact ⟨_, LocalTr.guardTrue hb ht⟩
  | extChoiceL _ ih =>
    obtain ⟨t, ht⟩ := ih heq; exact ⟨_, LocalTr.extChoiceL ht⟩
  | extChoiceR _ ih =>
    obtain ⟨t, ht⟩ := ih heq; exact ⟨_, LocalTr.extChoiceR ht⟩
  | extDefaultL _ ih =>
    obtain ⟨t, ht⟩ := ih heq; exact ⟨_, LocalTr.extDefaultL ht⟩
  | extDefaultR _ ih =>
    obtain ⟨t, ht⟩ := ih heq; exact ⟨_, LocalTr.extDefaultR ht⟩
  | extDefaultFall _ ih =>
    obtain ⟨t, ht⟩ := ih heq; exact ⟨_, LocalTr.extDefaultFall ht⟩
  | evtPfxComp => cases heq
  | evtPfxSend => cases heq
  | divStep => cases heq

private theorem recv_any_value {s : LocalState} {c : ChanId} {v : Val}
    (h : ∃ s', LocalTr s (.recv c v) s') (v' : Val) :
    ∃ s'', LocalTr s (.recv c v') s'' :=
  let ⟨_, hstep⟩ := h; recv_any_value_aux hstep rfl v'

-- ── Stepping lemmas for recv-choice handlers ───────────────────────

private theorem recvBranch_step (ρ : Proc) (σ : LocalStore)
    (hrb : recvBranch ρ) :
    ∃ α s', LocalTr ⟨ρ, σ⟩ α s' := by
  match ρ with
  | .evtPfx (.recv c n) k => exact ⟨.recv c "", _, LocalTr.evtPfxRecv⟩
  | .evtPfx (.comp _) _ | .evtPfx (.send _ _) _ => exact absurd hrb (by simp [recvBranch])
  | .skip | .div | .rvar _ | .seq _ _ | .guard _ _
  | .extChoice _ _ | .extChoiceDefault _ _ _ | .mu _ _ => exact absurd hrb (by simp [recvBranch])

private theorem recvChoice_step (ρ : Proc) (σ : LocalStore)
    (hrc : recvChoice ρ) :
    ∃ α s', LocalTr ⟨ρ, σ⟩ α s' := by
  induction ρ with
  | extChoice ρ₁ ρ₂ ih₁ _ =>
    have hrc₁ : recvChoice ρ₁ := hrc.1
    obtain ⟨α, s', hstep⟩ := ih₁ hrc₁
    exact ⟨α, s', LocalTr.extChoiceL hstep⟩
  | extChoiceDefault ρ₁ ρ₂ ρ_d ih₁ _ _ =>
    have hrc₁ : recvChoice ρ₁ := hrc.1
    obtain ⟨α, s', hstep⟩ := ih₁ hrc₁
    exact ⟨α, s', LocalTr.extDefaultL hstep⟩
  | _ =>
    exact recvBranch_step _ σ hrc

private lemma recvBranch_mentionsRecv {ρ : Proc} (h : recvBranch ρ) :
    ∃ c, mentionsRecv c ρ := by
  match ρ with
  | .evtPfx (.recv c _) _ => exact ⟨c, Or.inl rfl⟩
  | .evtPfx (.comp _) _ | .evtPfx (.send _ _) _ => exact absurd h (by simp [recvBranch])
  | .skip | .div | .rvar _ | .seq _ _ | .guard _ _
  | .extChoice _ _ | .extChoiceDefault _ _ _ | .mu _ _ => exact absurd h (by simp [recvBranch])

private lemma recvChoice_mentionsRecv {ρ : Proc} (h : recvChoice ρ) :
    ∃ c, mentionsRecv c ρ := by
  induction ρ with
  | extChoice ρ₁ _ ih₁ _ =>
    obtain ⟨c, hc⟩ := ih₁ h.1
    exact ⟨c, Or.inl hc⟩
  | extChoiceDefault ρ₁ _ _ ih₁ _ _ =>
    obtain ⟨c, hc⟩ := ih₁ h.1
    exact ⟨c, Or.inl hc⟩
  | _ => exact recvBranch_mentionsRecv h

-- ── mentionsSend/Recv through substProc ──────────────────────────────

private theorem mentionsSend_substProc (c : ChanId) (x : Var) (sub ρ : Proc) :
    mentionsSend c (substProc x sub ρ) → mentionsSend c sub ∨ mentionsSend c ρ := by
  induction ρ with
  | skip | div => simp [substProc, mentionsSend]
  | rvar y =>
    simp only [substProc]; split
    · intro h; exact Or.inl h
    · intro h; exact Or.inr h
  | seq ρ₁ ρ₂ ih₁ ih₂ =>
    simp only [substProc, mentionsSend]
    intro h
    rcases h with h | h
    · exact (ih₁ h).elim Or.inl (fun h' => Or.inr (Or.inl h'))
    · exact (ih₂ h).elim Or.inl (fun h' => Or.inr (Or.inr h'))
  | evtPfx e k ih =>
    cases e with
    | send c' e' =>
      simp only [substProc, mentionsSend]
      intro h; rcases h with h | h
      · exact Or.inr (Or.inl h)
      · exact (ih h).elim Or.inl (fun h' => Or.inr (Or.inr h'))
    | recv c' n =>
      simp only [substProc, mentionsSend]
      exact fun h => (ih h).elim Or.inl (fun h' => Or.inr h')
    | comp _ =>
      simp only [substProc, mentionsSend]
      exact fun h => (ih h).elim Or.inl (fun h' => Or.inr h')
  | guard _ _ ih =>
    simp only [substProc, mentionsSend]
    exact fun h => (ih h).elim Or.inl (fun h' => Or.inr h')
  | extChoice ρ₁ ρ₂ ih₁ ih₂ =>
    simp only [substProc, mentionsSend]
    intro h; rcases h with h | h
    · exact (ih₁ h).elim Or.inl (fun h' => Or.inr (Or.inl h'))
    · exact (ih₂ h).elim Or.inl (fun h' => Or.inr (Or.inr h'))
  | extChoiceDefault ρ₁ ρ₂ ρ_d ih₁ ih₂ ih₃ =>
    simp only [substProc, mentionsSend]
    intro h; rcases h with h | h | h
    · exact (ih₁ h).elim Or.inl (fun h' => Or.inr (Or.inl h'))
    · exact (ih₂ h).elim Or.inl (fun h' => Or.inr (Or.inr (Or.inl h')))
    · exact (ih₃ h).elim Or.inl (fun h' => Or.inr (Or.inr (Or.inr h')))
  | mu y _ ih =>
    simp only [substProc]; split
    · simp only [mentionsSend]; exact fun h => Or.inr h
    · simp only [mentionsSend]; exact fun h => (ih h).elim Or.inl (fun h' => Or.inr h')

private theorem mentionsRecv_substProc (c : ChanId) (x : Var) (sub ρ : Proc) :
    mentionsRecv c (substProc x sub ρ) → mentionsRecv c sub ∨ mentionsRecv c ρ := by
  induction ρ with
  | skip | div => simp [substProc, mentionsRecv]
  | rvar y =>
    simp only [substProc]; split
    · intro h; exact Or.inl h
    · intro h; exact Or.inr h
  | seq ρ₁ ρ₂ ih₁ ih₂ =>
    simp only [substProc, mentionsRecv]
    intro h; rcases h with h | h
    · exact (ih₁ h).elim Or.inl (fun h' => Or.inr (Or.inl h'))
    · exact (ih₂ h).elim Or.inl (fun h' => Or.inr (Or.inr h'))
  | evtPfx e k ih =>
    cases e with
    | recv c' n =>
      simp only [substProc, mentionsRecv]
      intro h; rcases h with h | h
      · exact Or.inr (Or.inl h)
      · exact (ih h).elim Or.inl (fun h' => Or.inr (Or.inr h'))
    | send c' e' =>
      simp only [substProc, mentionsRecv]
      exact fun h => (ih h).elim Or.inl (fun h' => Or.inr h')
    | comp _ =>
      simp only [substProc, mentionsRecv]
      exact fun h => (ih h).elim Or.inl (fun h' => Or.inr h')
  | guard _ _ ih =>
    simp only [substProc, mentionsRecv]
    exact fun h => (ih h).elim Or.inl (fun h' => Or.inr h')
  | extChoice ρ₁ ρ₂ ih₁ ih₂ =>
    simp only [substProc, mentionsRecv]
    intro h; rcases h with h | h
    · exact (ih₁ h).elim Or.inl (fun h' => Or.inr (Or.inl h'))
    · exact (ih₂ h).elim Or.inl (fun h' => Or.inr (Or.inr h'))
  | extChoiceDefault ρ₁ ρ₂ ρ_d ih₁ ih₂ ih₃ =>
    simp only [substProc, mentionsRecv]
    intro h; rcases h with h | h | h
    · exact (ih₁ h).elim Or.inl (fun h' => Or.inr (Or.inl h'))
    · exact (ih₂ h).elim Or.inl (fun h' => Or.inr (Or.inr (Or.inl h')))
    · exact (ih₃ h).elim Or.inl (fun h' => Or.inr (Or.inr (Or.inr h')))
  | mu y _ ih =>
    simp only [substProc]; split
    · simp only [mentionsRecv]; exact fun h => Or.inr h
    · simp only [mentionsRecv]; exact fun h => (ih h).elim Or.inl (fun h' => Or.inr h')

-- ── Channel mention from LocalTr labels ──────────────────────────────

/-- If `LocalTr s α s'` and `α = .send c v`, then `mentionsSend c s.proc`. -/
private theorem localTr_send_implies_mentionsSend_aux {α : LocalLabel}
    (hstep : LocalTr s α s') {c : ChanId} {v : Val} (heq : α = .send c v) :
    mentionsSend c s.proc := by
  induction hstep with
  | evtPfxSend =>
    -- heq : LocalLabel.send c' (eval e σ) = LocalLabel.send c v
    simp [LocalLabel.send.injEq] at heq; simp [mentionsSend]; exact Or.inl heq.1
  | seqStep _ ih => exact Or.inl (ih heq)
  | seqSkip _ ih => exact Or.inr (ih heq)
  | muUnfold _ ih =>
    exact (mentionsSend_substProc c _ _ _ (ih heq)).elim id id
  | guardTrue _ _ ih => exact ih heq
  | extChoiceL _ ih => exact Or.inl (ih heq)
  | extChoiceR _ ih => exact Or.inr (ih heq)
  | extDefaultL _ ih => exact Or.inl (ih heq)
  | extDefaultR _ ih => exact Or.inr (Or.inl (ih heq))
  | extDefaultFall _ ih => exact Or.inr (Or.inr (ih heq))
  | evtPfxComp => cases heq
  | evtPfxRecv => cases heq
  | divStep => cases heq

private theorem localTr_send_implies_mentionsSend {c : ChanId} {v : Val}
    (hstep : LocalTr s (.send c v) s') :
    mentionsSend c s.proc :=
  localTr_send_implies_mentionsSend_aux hstep rfl

/-- If `LocalTr s α s'` and `α = .recv c v`, then `mentionsRecv c s.proc`. -/
private theorem localTr_recv_implies_mentionsRecv_aux {α : LocalLabel}
    (hstep : LocalTr s α s') {c : ChanId} {v : Val} (heq : α = .recv c v) :
    mentionsRecv c s.proc := by
  induction hstep with
  | evtPfxRecv =>
    simp [LocalLabel.recv.injEq] at heq; simp [mentionsRecv]; exact Or.inl heq.1
  | seqStep _ ih => exact Or.inl (ih heq)
  | seqSkip _ ih => exact Or.inr (ih heq)
  | muUnfold _ ih =>
    exact (mentionsRecv_substProc c _ _ _ (ih heq)).elim id id
  | guardTrue _ _ ih => exact ih heq
  | extChoiceL _ ih => exact Or.inl (ih heq)
  | extChoiceR _ ih => exact Or.inr (ih heq)
  | extDefaultL _ ih => exact Or.inl (ih heq)
  | extDefaultR _ ih => exact Or.inr (Or.inl (ih heq))
  | extDefaultFall _ ih => exact Or.inr (Or.inr (ih heq))
  | evtPfxComp => cases heq
  | evtPfxSend => cases heq
  | divStep => cases heq

private theorem localTr_recv_implies_mentionsRecv {c : ChanId} {v : Val}
    (hstep : LocalTr s (.recv c v) s') :
    mentionsRecv c s.proc :=
  localTr_recv_implies_mentionsRecv_aux hstep rfl

-- ── mentionsSend/Recv backward preservation through LocalTr ──────────

/-- If a process transitions and the successor mentions send on c,
    then the original process also mentions send on c. -/
private theorem localTr_preserves_mentionsSend_back {c : ChanId}
    (hstep : LocalTr s α s') (h : mentionsSend c s'.proc) :
    mentionsSend c s.proc := by
  induction hstep with
  | divStep => exact h
  | seqStep _ ih =>
    -- s.proc = .seq ρ₁ ρ₂, s'.proc = .seq ρ₁' ρ₂
    -- h : mentionsSend c (.seq ρ₁' ρ₂) = mentionsSend c ρ₁' ∨ mentionsSend c ρ₂
    -- Need: mentionsSend c ρ₁ ∨ mentionsSend c ρ₂
    change mentionsSend c _ at h ⊢
    simp only [mentionsSend] at h ⊢
    rcases h with h₁ | h₂
    · exact Or.inl (ih h₁)
    · exact Or.inr h₂
  | seqSkip _ ih => change mentionsSend c _ at h ⊢; simp only [mentionsSend]; exact Or.inr (ih h)
  | muUnfold _ ih =>
    -- s.proc = .mu x ρ, substProc applied, IH goes backward through substProc
    have h_sub := ih h
    exact (mentionsSend_substProc c _ _ _ h_sub).elim id id
  | guardTrue _ _ ih => exact ih h
  | extChoiceL _ ih => change mentionsSend c _ at h ⊢; simp only [mentionsSend]; exact Or.inl (ih h)
  | extChoiceR _ ih => change mentionsSend c _ at h ⊢; simp only [mentionsSend]; exact Or.inr (ih h)
  | extDefaultL _ ih =>
    change mentionsSend c _ at h ⊢; simp only [mentionsSend]; exact Or.inl (ih h)
  | extDefaultR _ ih =>
    change mentionsSend c _ at h ⊢; simp only [mentionsSend]; exact Or.inr (Or.inl (ih h))
  | extDefaultFall _ ih =>
    change mentionsSend c _ at h ⊢; simp only [mentionsSend]; exact Or.inr (Or.inr (ih h))
  | evtPfxComp =>
    change mentionsSend c _ at h ⊢; simp only [mentionsSend]; exact h
  | evtPfxSend =>
    change mentionsSend c _ at h ⊢; simp only [mentionsSend]; exact Or.inr h
  | evtPfxRecv =>
    change mentionsSend c _ at h ⊢; simp only [mentionsSend]; exact h

/-- If a process transitions and the successor mentions recv on c,
    then the original process also mentions recv on c. -/
private theorem localTr_preserves_mentionsRecv_back {c : ChanId}
    (hstep : LocalTr s α s') (h : mentionsRecv c s'.proc) :
    mentionsRecv c s.proc := by
  induction hstep with
  | divStep => exact h
  | seqStep _ ih =>
    change mentionsRecv c _ at h ⊢; simp only [mentionsRecv] at h ⊢
    rcases h with h₁ | h₂
    · exact Or.inl (ih h₁)
    · exact Or.inr h₂
  | seqSkip _ ih => change mentionsRecv c _ at h ⊢; simp only [mentionsRecv]; exact Or.inr (ih h)
  | muUnfold _ ih =>
    have h_sub := ih h
    exact (mentionsRecv_substProc c _ _ _ h_sub).elim id id
  | guardTrue _ _ ih => exact ih h
  | extChoiceL _ ih => change mentionsRecv c _ at h ⊢; simp only [mentionsRecv]; exact Or.inl (ih h)
  | extChoiceR _ ih => change mentionsRecv c _ at h ⊢; simp only [mentionsRecv]; exact Or.inr (ih h)
  | extDefaultL _ ih =>
    change mentionsRecv c _ at h ⊢; simp only [mentionsRecv]; exact Or.inl (ih h)
  | extDefaultR _ ih =>
    change mentionsRecv c _ at h ⊢; simp only [mentionsRecv]; exact Or.inr (Or.inl (ih h))
  | extDefaultFall _ ih =>
    change mentionsRecv c _ at h ⊢; simp only [mentionsRecv]; exact Or.inr (Or.inr (ih h))
  | evtPfxComp =>
    change mentionsRecv c _ at h ⊢; simp only [mentionsRecv]; exact h
  | evtPfxSend =>
    change mentionsRecv c _ at h ⊢; simp only [mentionsRecv]; exact h
  | evtPfxRecv =>
    change mentionsRecv c _ at h ⊢; simp only [mentionsRecv]; exact Or.inr h

-- ── noRecv preservation ──────────────────────────────────────────────

/-- noRecv ρ implies ¬ mentionsRecv c ρ for any c. -/
private theorem noRecv_not_mentionsRecv (c : ChanId) :
    ∀ ρ : Proc, noRecv ρ → ¬ mentionsRecv c ρ := by
  intro ρ; induction ρ with
  | skip | div | rvar _ => simp [noRecv, mentionsRecv]
  | seq _ _ ih₁ ih₂ =>
    intro ⟨h₁, h₂⟩ h; rcases h with h | h
    · exact ih₁ h₁ h
    · exact ih₂ h₂ h
  | evtPfx e _ ih =>
    cases e with
    | recv _ _ => intro h; exact absurd h id
    | send _ _ => intro h hm; exact ih h hm
    | comp _ => intro h hm; exact ih h hm
  | guard _ _ ih => exact ih
  | extChoice _ _ ih₁ ih₂ =>
    intro ⟨h₁, h₂⟩ h; rcases h with h | h
    · exact ih₁ h₁ h
    · exact ih₂ h₂ h
  | extChoiceDefault _ _ _ ih₁ ih₂ ih₃ =>
    intro ⟨h₁, h₂, h₃⟩ h; rcases h with h | h | h
    · exact ih₁ h₁ h
    · exact ih₂ h₂ h
    · exact ih₃ h₃ h
  | mu _ _ ih => exact ih

/-- noRecv implies no recv-label LocalTr step. -/
private theorem noRecv_no_recv_step {c : ChanId} {v : Val}
    (hstep : LocalTr s (.recv c v) s') (hnr : noRecv s.proc) : False := by
  exact noRecv_not_mentionsRecv c s.proc hnr (localTr_recv_implies_mentionsRecv hstep)

/-- noRecv is preserved through substProc. -/
private theorem noRecv_substProc {x : Var} {sub ρ : Proc}
    (hsub : noRecv sub) (hρ : noRecv ρ) :
    noRecv (substProc x sub ρ) := by
  induction ρ with
  | skip | div => simp [substProc, noRecv]
  | rvar y => simp [substProc]; split <;> simp [noRecv, *]
  | seq _ _ ih₁ ih₂ =>
    simp [noRecv] at hρ; simp [substProc, noRecv]; exact ⟨ih₁ hρ.1, ih₂ hρ.2⟩
  | evtPfx e k ih =>
    cases e with
    | recv _ _ => simp [noRecv] at hρ
    | send _ _ => simp [noRecv] at hρ; simp [substProc, noRecv]; exact ih hρ
    | comp _ => simp [noRecv] at hρ; simp [substProc, noRecv]; exact ih hρ
  | guard _ _ ih => simp [noRecv] at hρ; simp [substProc, noRecv]; exact ih hρ
  | extChoice _ _ ih₁ ih₂ =>
    simp [noRecv] at hρ; simp [substProc, noRecv]; exact ⟨ih₁ hρ.1, ih₂ hρ.2⟩
  | extChoiceDefault _ _ _ ih₁ ih₂ ih₃ =>
    simp [noRecv] at hρ; simp [substProc, noRecv]; exact ⟨ih₁ hρ.1, ih₂ hρ.2.1, ih₃ hρ.2.2⟩
  | mu y _ ih =>
    simp [noRecv] at hρ; simp [substProc]; split
    · simp [noRecv]; exact hρ
    · simp [noRecv]; exact ih hρ

/-- noRecv is preserved by local transitions. -/
private theorem localTr_preserves_noRecv
    (hstep : LocalTr s α s') (h : noRecv s.proc) :
    noRecv s'.proc := by
  induction hstep with
  | divStep => simp [noRecv]
  | seqStep _ ih => simp [noRecv] at h ⊢; exact ⟨ih h.1, h.2⟩
  | seqSkip _ ih => simp [noRecv] at h; exact ih h
  | muUnfold _ ih => exact ih (noRecv_substProc h h)
  | guardTrue _ _ ih => simp [noRecv] at h; exact ih h
  | extChoiceL _ ih => simp [noRecv] at h; exact ih h.1
  | extChoiceR _ ih => simp [noRecv] at h; exact ih h.2
  | extDefaultL _ ih => simp [noRecv] at h; exact ih h.1
  | extDefaultR _ ih => simp [noRecv] at h; exact ih h.2.1
  | extDefaultFall _ ih => simp [noRecv] at h; exact ih h.2.2
  | evtPfxComp => simp [noRecv] at h; exact h
  | evtPfxSend => simp [noRecv] at h; exact h
  | evtPfxRecv => simp [noRecv] at h

-- ── Runtime invariant ─────────────────────────────────────────────────

/-- The channel-mention invariant: for every declared PD, channel mentions
    in the runtime process trace back to the handler.  This connects runtime
    behaviour to the static ChanUsageWf condition.

    For non-stepping PDs, GlobalTr does not modify their local state.
    For the stepping PD, backward preservation through LocalTr/HideTr/STr
    ensures the invariant is maintained.  G-Restart resets to the handler.  -/
private def ChanMentionInv (prog : Program) (gs : GlobalState) : Prop :=
  ∀ (p : PDId) (pd : PDDecl), prog.pdDecl.lookup p = some pd →
    (∀ c, mentionsSend c (gs.localStates p).proc → mentionsSend c pd.handler) ∧
    (∀ c, mentionsRecv c (gs.localStates p).proc → mentionsRecv c pd.handler)

/-- ChanMentionInv holds at the initial state. -/
private theorem chanMentionInv_init (prog : Program) (gs₀ : GlobalState)
    (hinit : InitialStateWf prog gs₀) : ChanMentionInv prog gs₀ := by
  intro p pd hpd
  have heq := hinit p pd hpd
  exact ⟨fun c h => heq ▸ h, fun c h => heq ▸ h⟩

/-- Helper: BEq on PDId is equivalent to equality. -/
private lemma pdid_beq_iff (a b : PDId) : (a == b) = true ↔ a = b := by
  constructor
  · intro h; simp only [BEq.beq] at h
    have := of_decide_eq_true h
    exact PDId.mk.injEq .. ▸ congrArg PDId.mk this
  · intro h; subst h; simp only [BEq.beq]; exact decide_eq_true rfl

/-- Helper: updLocal at the same PD gives the new state. -/
private lemma updLocal_same (gs : GlobalState) (p : PDId) (s : LocalState) :
    (gs.updLocal p s).localStates p = s := by
  simp [GlobalState.updLocal, pdid_beq_iff]

/-- Helper: updLocal at a different PD gives the old state. -/
private lemma updLocal_ne (gs : GlobalState) (p q : PDId) (s : LocalState) (hne : q ≠ p) :
    (gs.updLocal p s).localStates q = gs.localStates q := by
  simp [GlobalState.updLocal]
  have : ¬ (q == p) = true := by rwa [pdid_beq_iff]
  simp [this]

/-- Backward preservation of mentionsSend through a single HideTr step. -/
private theorem hideTr_preserves_mentionsSend_back {c : ChanId}
    (hstep : HideTr s ℓ s') (h : mentionsSend c s'.proc) :
    mentionsSend c s.proc := by
  obtain ⟨ℓ', hloc, _⟩ := hstep
  exact localTr_preserves_mentionsSend_back hloc h

/-- Backward preservation of mentionsRecv through a single HideTr step. -/
private theorem hideTr_preserves_mentionsRecv_back {c : ChanId}
    (hstep : HideTr s ℓ s') (h : mentionsRecv c s'.proc) :
    mentionsRecv c s.proc := by
  obtain ⟨ℓ', hloc, _⟩ := hstep
  exact localTr_preserves_mentionsRecv_back hloc h

open Cslib in
/-- Backward preservation of mentionsSend through hideLTS.STr. -/
private theorem str_preserves_mentionsSend_back {c : ChanId}
    {s s' : LocalState} {ℓ : LocalLabel}
    (hstr : LTS.STr hideLTS s ℓ s') (h : mentionsSend c s'.proc) :
    mentionsSend c s.proc := by
  induction hstr with
  | refl => exact h
  | tr _ htr _ ih₁ ih₂ =>
    exact ih₁ (hideTr_preserves_mentionsSend_back htr (ih₂ h))

open Cslib in
/-- Backward preservation of mentionsSend through an altsLTS (saturated) step. -/
private theorem altsTr_preserves_mentionsSend_back {c : ChanId}
    (hstep : altsLTS.Tr s ℓ s') (h : mentionsSend c s'.proc) :
    mentionsSend c s.proc :=
  str_preserves_mentionsSend_back hstep h

open Cslib in
/-- Backward preservation of mentionsRecv through hideLTS.STr. -/
private theorem str_preserves_mentionsRecv_back {c : ChanId}
    {s s' : LocalState} {ℓ : LocalLabel}
    (hstr : LTS.STr hideLTS s ℓ s') (h : mentionsRecv c s'.proc) :
    mentionsRecv c s.proc := by
  induction hstr with
  | refl => exact h
  | tr _ htr _ ih₁ ih₂ =>
    exact ih₁ (hideTr_preserves_mentionsRecv_back htr (ih₂ h))

open Cslib in
/-- Backward preservation of mentionsRecv through an altsLTS (saturated) step. -/
private theorem altsTr_preserves_mentionsRecv_back {c : ChanId}
    (hstep : altsLTS.Tr s ℓ s') (h : mentionsRecv c s'.proc) :
    mentionsRecv c s.proc :=
  str_preserves_mentionsRecv_back hstep h

/-- ChanMentionInv transfer: if the old invariant holds and the new local state
    for PD q is obtained from the old one by an altsLTS step, the invariant
    transfers. -/
private theorem cmi_transfer_alts {prog : Program} {gs : GlobalState}
    {q : PDId} {qd : PDDecl} {s' : LocalState} {ℓ : LocalLabel}
    (hinv : ChanMentionInv prog gs) (hqd : prog.pdDecl.lookup q = some qd)
    (hstep : altsLTS.Tr (gs.localStates q) ℓ s') :
    (∀ c, mentionsSend c s'.proc → mentionsSend c qd.handler) ∧
    (∀ c, mentionsRecv c s'.proc → mentionsRecv c qd.handler) := by
  obtain ⟨hsb, hrb⟩ := hinv q qd hqd
  exact ⟨fun c h => hsb c (altsTr_preserves_mentionsSend_back hstep h),
         fun c h => hrb c (altsTr_preserves_mentionsRecv_back hstep h)⟩

/-- Helper: updBuf preserves localStates. -/
private lemma updBuf_localStates (gs : GlobalState) (Γ' : ChanState) (q : PDId) :
    (gs.updBuf Γ').localStates q = gs.localStates q := rfl

/-- ChanMentionInv is preserved by GlobalTr. -/
private theorem chanMentionInv_step (prog : Program) (N : CapacityFn)
    (gs gs' : GlobalState) (α : GlobalLabel)
    (hinv : ChanMentionInv prog gs)
    (htr : GlobalTr prog N gs α gs') :
    ChanMentionInv prog gs' := by
  intro q qd hqd
  cases htr with
  | gTau hstep =>
    -- gs' = gs.updLocal p sp'; stepping PD is p
    rename_i p sp'
    by_cases hpq : q = p
    · subst hpq; rw [updLocal_same]; exact cmi_transfer_alts hinv hqd hstep
    · rw [updLocal_ne _ _ _ _ hpq]; exact hinv q qd hqd
  | ileaveAsyncSend hchan hroom hstep =>
    -- gs' = (gs.updLocal p sp').updBuf ...; stepping PD is p
    rename_i p pr c sp' v
    by_cases hpq : q = p
    · subst hpq
      constructor
      · intro ch h
        rw [updBuf_localStates, updLocal_same] at h
        exact (cmi_transfer_alts hinv hqd hstep).1 ch h
      · intro ch h
        rw [updBuf_localStates, updLocal_same] at h
        exact (cmi_transfer_alts hinv hqd hstep).2 ch h
    · constructor
      · intro ch h
        rw [updBuf_localStates, updLocal_ne _ _ _ _ hpq] at h
        exact (hinv q qd hqd).1 ch h
      · intro ch h
        rw [updBuf_localStates, updLocal_ne _ _ _ _ hpq] at h
        exact (hinv q qd hqd).2 ch h
  | ileaveAsyncLoss hchan hfull hstep =>
    -- gs' = gs.updLocal p sp'; stepping PD is p
    rename_i p pr c sp' v
    by_cases hpq : q = p
    · subst hpq; rw [updLocal_same]; exact cmi_transfer_alts hinv hqd hstep
    · rw [updLocal_ne _ _ _ _ hpq]; exact hinv q qd hqd
  | ileaveAsyncRecv hchan hbuf hstep =>
    -- gs' = (gs.updLocal p sp').updBuf ...; stepping PD is p
    rename_i ps p c sp' v q'
    by_cases hpq : q = p
    · subst hpq
      constructor
      · intro ch h
        rw [updBuf_localStates, updLocal_same] at h
        exact (cmi_transfer_alts hinv hqd hstep).1 ch h
      · intro ch h
        rw [updBuf_localStates, updLocal_same] at h
        exact (cmi_transfer_alts hinv hqd hstep).2 ch h
    · constructor
      · intro ch h
        rw [updBuf_localStates, updLocal_ne _ _ _ _ hpq] at h
        exact (hinv q qd hqd).1 ch h
      · intro ch h
        rw [updBuf_localStates, updLocal_ne _ _ _ _ hpq] at h
        exact (hinv q qd hqd).2 ch h
  | gSync hchan hnotΓ hstepS hstepR =>
    -- gs' = (gs.updLocal ps ss').updLocal pr sr'; two stepping PDs: ps and pr
    rename_i ps pr c ss' sr' v
    by_cases hpq_r : q = pr
    · subst hpq_r; rw [updLocal_same]; exact cmi_transfer_alts hinv hqd hstepR
    · rw [updLocal_ne _ _ _ _ hpq_r]
      by_cases hpq_s : q = ps
      · subst hpq_s; rw [updLocal_same]; exact cmi_transfer_alts hinv hqd hstepS
      · rw [updLocal_ne _ _ _ _ hpq_s]; exact hinv q qd hqd
  | gRestart hpd hterm =>
    -- gs' = gs.updLocal p ⟨pd'.handler, (gs.localStates p).store⟩
    rename_i p pd'
    by_cases hpq : q = p
    · subst hpq
      rw [updLocal_same]
      -- The proc is reset to pd'.handler. But pd' comes from prog.pdDecl.lookup p = some pd'
      -- and qd comes from prog.pdDecl.lookup q = some qd with q = p
      -- so pd' = qd
      have : pd' = qd := by
        have h1 := hpd; rw [hqd] at h1; exact (Option.some.inj h1).symm
      subst this
      exact ⟨fun _ h => h, fun _ h => h⟩
    · rw [updLocal_ne _ _ _ _ hpq]; exact hinv q qd hqd

/-- ChanMentionInv is preserved through reachability. -/
private theorem chanMentionInv_reachable (prog : Program) (N : CapacityFn)
    (gs₀ gs : GlobalState)
    (hinv₀ : ChanMentionInv prog gs₀)
    (hreach : Reachable prog N gs₀ gs) :
    ChanMentionInv prog gs := by
  obtain ⟨αs, hsteps⟩ := hreach
  induction hsteps with
  | refl => exact hinv₀
  | step hone _ ih => exact ih (chanMentionInv_step prog N _ _ _ hinv₀ hone)

-- ── Local-reachability from handler ──────────────────────────────────

/-- A HideTr step entails a LocalTr step (the underlying local step). -/
private theorem hideTr_to_localTr_step {s s' : LocalState} {ℓ : LocalLabel}
    (h : HideTr s ℓ s') : ∃ α, LocalTr s α s' := by
  obtain ⟨ℓ', hloc, _⟩ := h; exact ⟨ℓ', hloc⟩

/-- ReflTransGen of LocalTr steps is preserved through a single HideTr step. -/
private theorem hideTr_extends_rtc {s s' : LocalState} {ℓ : LocalLabel}
    (h : HideTr s ℓ s') {s₀ : LocalState}
    (hrtc : Relation.ReflTransGen (fun a b => ∃ α, LocalTr a α b) s₀ s) :
    Relation.ReflTransGen (fun a b => ∃ α, LocalTr a α b) s₀ s' := by
  obtain ⟨α, hloc⟩ := hideTr_to_localTr_step h
  exact hrtc.tail ⟨α, hloc⟩

open Cslib in
/-- hideLTS.STr implies ReflTransGen of LocalTr steps. -/
private theorem str_to_localTr_rtc {s s' : LocalState} {ℓ : LocalLabel}
    (hstr : LTS.STr hideLTS s ℓ s') {s₀ : LocalState}
    (hrtc : Relation.ReflTransGen (fun a b => ∃ α, LocalTr a α b) s₀ s) :
    Relation.ReflTransGen (fun a b => ∃ α, LocalTr a α b) s₀ s' := by
  induction hstr with
  | refl => exact hrtc
  | tr _ htr _ ih₁ ih₂ =>
    exact ih₂ (hideTr_extends_rtc htr (ih₁ hrtc))

/-- altsLTS.Tr extends LocalTr-reachability. -/
private theorem altsTr_extends_localTr_rtc {s s' : LocalState} {ℓ : LocalLabel}
    (hstep : altsLTS.Tr s ℓ s') {s₀ : LocalState}
    (hrtc : Relation.ReflTransGen (fun a b => ∃ α, LocalTr a α b) s₀ s) :
    Relation.ReflTransGen (fun a b => ∃ α, LocalTr a α b) s₀ s' :=
  str_to_localTr_rtc hstep hrtc

/-- The handler-reachability invariant: at any reachable state, each declared PD's
    local state is LocalTr-reachable from its handler. -/
private def HandlerReachInv (prog : Program) (gs : GlobalState) : Prop :=
  ∀ (p : PDId) (pd : PDDecl), prog.pdDecl.lookup p = some pd →
    ∃ s₀ : LocalState, s₀.proc = pd.handler ∧
      Relation.ReflTransGen (fun a b => ∃ α, LocalTr a α b) s₀ (gs.localStates p)

/-- HandlerReachInv holds at the initial state. -/
private theorem handlerReachInv_init (prog : Program) (gs₀ : GlobalState)
    (hinit : InitialStateWf prog gs₀) : HandlerReachInv prog gs₀ := by
  intro p pd hpd
  exact ⟨gs₀.localStates p, hinit p pd hpd, .refl⟩

/-- HandlerReachInv is preserved by GlobalTr. -/
private theorem handlerReachInv_step (prog : Program) (N : CapacityFn)
    (gs gs' : GlobalState) (α : GlobalLabel)
    (hinv : HandlerReachInv prog gs)
    (htr : GlobalTr prog N gs α gs') :
    HandlerReachInv prog gs' := by
  intro q qd hqd
  cases htr with
  | gTau hstep =>
    rename_i p sp'
    by_cases hpq : q = p
    · subst hpq
      obtain ⟨s₀, hs₀, hrtc⟩ := hinv q qd hqd
      rw [updLocal_same]
      exact ⟨s₀, hs₀, altsTr_extends_localTr_rtc hstep hrtc⟩
    · rw [updLocal_ne _ _ _ _ hpq]; exact hinv q qd hqd
  | ileaveAsyncSend hchan hroom hstep =>
    rename_i p pr c sp' v
    by_cases hpq : q = p
    · subst hpq
      obtain ⟨s₀, hs₀, hrtc⟩ := hinv q qd hqd
      refine ⟨s₀, hs₀, ?_⟩
      have : ((gs.updLocal q sp').updBuf (gs.chanBuf.enqueue c v)).localStates q = sp' := by
        rw [updBuf_localStates, updLocal_same]
      rw [this]; exact altsTr_extends_localTr_rtc hstep hrtc
    · obtain ⟨s₀, hs₀, hrtc⟩ := hinv q qd hqd
      refine ⟨s₀, hs₀, ?_⟩
      have : ((gs.updLocal p sp').updBuf (gs.chanBuf.enqueue c v)).localStates q = gs.localStates q := by
        rw [updBuf_localStates, updLocal_ne _ _ _ _ hpq]
      rw [this]; exact hrtc
  | ileaveAsyncLoss hchan hfull hstep =>
    rename_i p pr c sp' v
    by_cases hpq : q = p
    · subst hpq
      obtain ⟨s₀, hs₀, hrtc⟩ := hinv q qd hqd
      rw [updLocal_same]
      exact ⟨s₀, hs₀, altsTr_extends_localTr_rtc hstep hrtc⟩
    · rw [updLocal_ne _ _ _ _ hpq]; exact hinv q qd hqd
  | ileaveAsyncRecv hchan hbuf hstep =>
    rename_i ps p c sp' v q'
    by_cases hpq : q = p
    · subst hpq
      obtain ⟨s₀, hs₀, hrtc⟩ := hinv q qd hqd
      refine ⟨s₀, hs₀, ?_⟩
      have : ((gs.updLocal q sp').updBuf (gs.chanBuf.insert c q')).localStates q = sp' := by
        rw [updBuf_localStates, updLocal_same]
      rw [this]; exact altsTr_extends_localTr_rtc hstep hrtc
    · obtain ⟨s₀, hs₀, hrtc⟩ := hinv q qd hqd
      refine ⟨s₀, hs₀, ?_⟩
      have : ((gs.updLocal p sp').updBuf (gs.chanBuf.insert c q')).localStates q = gs.localStates q := by
        rw [updBuf_localStates, updLocal_ne _ _ _ _ hpq]
      rw [this]; exact hrtc
  | gSync hchan hnotΓ hstepS hstepR =>
    rename_i ps pr c ss' sr' v
    by_cases hpq_r : q = pr
    · subst hpq_r
      obtain ⟨s₀, hs₀, hrtc⟩ := hinv q qd hqd
      rw [updLocal_same]
      exact ⟨s₀, hs₀, altsTr_extends_localTr_rtc hstepR hrtc⟩
    · rw [updLocal_ne _ _ _ _ hpq_r]
      by_cases hpq_s : q = ps
      · subst hpq_s
        obtain ⟨s₀, hs₀, hrtc⟩ := hinv q qd hqd
        rw [updLocal_same]
        exact ⟨s₀, hs₀, altsTr_extends_localTr_rtc hstepS hrtc⟩
      · rw [updLocal_ne _ _ _ _ hpq_s]; exact hinv q qd hqd
  | gRestart hpd hterm =>
    rename_i p pd'
    by_cases hpq : q = p
    · subst hpq
      rw [updLocal_same]
      have heq : qd = pd' := by
        have h1 := hpd; rw [hqd] at h1; exact Option.some.inj h1
      subst heq
      exact ⟨⟨qd.handler, (gs.localStates q).store⟩, rfl, .refl⟩
    · rw [updLocal_ne _ _ _ _ hpq]; exact hinv q qd hqd

/-- HandlerReachInv is preserved through reachability. -/
private theorem handlerReachInv_reachable (prog : Program) (N : CapacityFn)
    (gs₀ gs : GlobalState)
    (hinv₀ : HandlerReachInv prog gs₀)
    (hreach : Reachable prog N gs₀ gs) :
    HandlerReachInv prog gs := by
  obtain ⟨αs, hsteps⟩ := hreach
  induction hsteps with
  | refl => exact hinv₀
  | step hone _ ih => exact ih (handlerReachInv_step prog N _ _ _ hinv₀ hone)

/-- **Runtime channel-safety invariant** (parts 2 and 3).

    In any reachable state of a well-typed CoreFi system, each non-terminated
    declared PD satisfies:
    2. Send labels match declared channel endpoints (sender = p).
    3. Recv labels match declared channel endpoints (receiver = p).

    Part (1) — step existence — is stated separately as it requires
    additional subject reduction infrastructure (preservation of
    noStandaloneGuard and closedness through transitions). -/
theorem runtime_invariant
    (prog : Program) (N : CapacityFn) (gs₀ gs : GlobalState)
    (hwt : WellTyped prog N) (hinit : InitialStateWf prog gs₀)
    (hreach : Reachable prog N gs₀ gs)
    (p : PDId) (hp : p ∈ prog.pds) (hnt : ¬ terminated gs p) :
    (∃ α s', LocalTr (gs.localStates p) α s') ∧
    (∀ c v s', LocalTr (gs.localStates p) (.send c v) s' →
      ∃ pr, prog.chanDecl.lookup c = some ⟨c, .async, p, pr⟩) ∧
    (∀ c v s', LocalTr (gs.localStates p) (.recv c v) s' →
      ∃ ps, prog.chanDecl.lookup c = some ⟨c, .async, ps, p⟩) := by
  obtain ⟨pd, hpd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hp)
  have hcmi := chanMentionInv_reachable prog N gs₀ gs
    (chanMentionInv_init prog gs₀ hinit) hreach
  obtain ⟨hsb, hrb⟩ := hcmi p pd hpd
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1): step existence for non-terminated PDs.
    -- Use the handlerLocalProgress well-formedness condition together with
    -- the HandlerReachInv invariant (each PD's state is LocalTr-reachable
    -- from its handler) to conclude that a non-skip process has a step.
    have hri := handlerReachInv_reachable prog N gs₀ gs
      (handlerReachInv_init prog gs₀ hinit) hreach
    obtain ⟨s₀, hs₀, hrtc⟩ := hri p pd hpd
    exact hwt.handlerLocalProgress p pd hpd s₀ (gs.localStates p) hs₀ hrtc hnt
  · -- Part (2): send labels match declarations
    intro c v s' hstep
    have hms := localTr_send_implies_mentionsSend hstep
    have hms_handler := hsb c hms
    obtain ⟨ch, hch, hch_sender⟩ := (hwt.chanUsage p pd hpd).1 c hms_handler
    obtain ⟨ch_a, hch_a, hch_a_kind⟩ := (hwt.chanUsageAsync p pd hpd).1 c hms_handler
    have hch_eq : ch = ch_a := by rw [hch] at hch_a; exact Option.some.inj hch_a
    subst hch_eq
    have hid := hwt.chanDeclIdWf c ch hch
    refine ⟨ch.receiver, ?_⟩
    cases ch with | mk id kind sender receiver =>
    simp only at hch_sender hch_a_kind hid
    subst hid; subst hch_sender; subst hch_a_kind
    exact hch
  · -- Part (3): recv labels match declarations
    intro c v s' hstep
    have hmr := localTr_recv_implies_mentionsRecv hstep
    have hmr_handler := hrb c hmr
    obtain ⟨ch, hch, hch_receiver⟩ := (hwt.chanUsage p pd hpd).2 c hmr_handler
    obtain ⟨ch_a, hch_a, hch_a_kind⟩ := (hwt.chanUsageAsync p pd hpd).2 c hmr_handler
    have hch_eq : ch = ch_a := by rw [hch] at hch_a; exact Option.some.inj hch_a
    subst hch_eq
    have hid := hwt.chanDeclIdWf c ch hch
    refine ⟨ch.sender, ?_⟩
    cases ch with | mk id kind sender receiver =>
    simp only at hch_receiver hch_a_kind hid
    subst hid; subst hch_receiver; subst hch_a_kind
    exact hch

private theorem has_local_step
    (prog : Program) (N : CapacityFn) (gs₀ gs : GlobalState)
    (hwt : WellTyped prog N) (hinit : InitialStateWf prog gs₀)
    (hreach : Reachable prog N gs₀ gs)
    (p : PDId) (hp : p ∈ prog.pds) (hnt : ¬ terminated gs p) :
    ∃ α s', LocalTr (gs.localStates p) α s' :=
  (runtime_invariant prog N gs₀ gs hwt hinit hreach p hp hnt).1

/-- In any reachable state, a non-terminated PD either has a non-recv local step
    or ALL its local steps are recvs. Pure classical logic. -/
private theorem has_nonrecv_or_all_recv
    (gs : GlobalState) (p : PDId)
    (_hstep : ∃ α s', LocalTr (gs.localStates p) α s') :
    (∃ α s', LocalTr (gs.localStates p) α s' ∧ ∀ c v, α ≠ .recv c v) ∨
    (∀ α s', LocalTr (gs.localStates p) α s' → ∃ c v, α = .recv c v) := by
  by_cases h : ∃ α s', LocalTr (gs.localStates p) α s' ∧ ∀ c v, α ≠ .recv c v
  · exact Or.inl h
  · right; intro α s' hstep'
    push_neg at h
    by_contra habs; push_neg at habs
    obtain ⟨c, v, hcv⟩ := h α s' hstep'
    exact habs c v hcv

private theorem send_step_channel_decl
    (prog : Program) (N : CapacityFn) (gs₀ gs : GlobalState)
    (hwt : WellTyped prog N) (hinit : InitialStateWf prog gs₀)
    (hreach : Reachable prog N gs₀ gs)
    (p : PDId) (hp : p ∈ prog.pds) (hnt : ¬ terminated gs p)
    (c : ChanId) (v : Val) (s' : LocalState)
    (_hstep : LocalTr (gs.localStates p) (.send c v) s') :
    ∃ pr, prog.chanDecl.lookup c = some ⟨c, .async, p, pr⟩ :=
  (runtime_invariant prog N gs₀ gs hwt hinit hreach p hp hnt).2.1 c v s' _hstep

private theorem recv_step_channel_decl
    (prog : Program) (N : CapacityFn) (gs₀ gs : GlobalState)
    (hwt : WellTyped prog N) (hinit : InitialStateWf prog gs₀)
    (hreach : Reachable prog N gs₀ gs)
    (p : PDId) (hp : p ∈ prog.pds) (hnt : ¬ terminated gs p)
    (c : ChanId) (v : Val) (s' : LocalState)
    (_hstep : LocalTr (gs.localStates p) (.recv c v) s') :
    ∃ ps, prog.chanDecl.lookup c = some ⟨c, .async, ps, p⟩ :=
  (runtime_invariant prog N gs₀ gs hwt hinit hreach p hp hnt).2.2 c v s' _hstep

-- ── Receiver PD helpers ──────────────────────────────────────────────

/-- A PD is a receiver if it appears as ch.receiver for some declared channel. -/
def isReceiver (prog : Program) (p : PDId) : Prop :=
  ∃ c ch, prog.chanDecl.lookup c = some ch ∧ ch.receiver = p

/-- If PD p has only-recv local steps, then `dependsOn prog p q` holds for some q. -/
private theorem recv_only_has_dependency
    (prog : Program) (N : CapacityFn) (gs₀ gs : GlobalState)
    (hwt : WellTyped prog N) (hinit : InitialStateWf prog gs₀)
    (hreach : Reachable prog N gs₀ gs)
    (p : PDId) (hp : p ∈ prog.pds) (hnt : ¬ terminated gs p)
    (hallrecv : ∀ α s', LocalTr (gs.localStates p) α s' → ∃ c v, α = .recv c v)
    (hstep : ∃ α s', LocalTr (gs.localStates p) α s') :
    ∃ q, dependsOn prog p q := by
  obtain ⟨α, s', hstep'⟩ := hstep
  obtain ⟨c, v, rfl⟩ := hallrecv α s' hstep'
  obtain ⟨ps, hchan⟩ := recv_step_channel_decl prog N gs₀ gs hwt hinit hreach p hp hnt c v s' hstep'
  refine ⟨ps, c, ?_, ?_⟩
  · exact Finmap.mem_keys.mpr (Finmap.mem_iff.mpr ⟨_, hchan⟩)
  · simp only [hchan]
    have : ∀ (x : PDId), (x == x) = true := fun x => by
      simp only [BEq.beq]; exact if_pos rfl
    simp [this]

/-- Channel endpoints (senders) are declared PDs. -/
private theorem dep_target_in_pds
    (prog : Program) (hwt : WellTyped prog N)
    (p q : PDId)
    (hdep : dependsOn prog p q) :
    q ∈ prog.pds := by
  obtain ⟨c, _, hmatch⟩ := hdep
  match hlook : prog.chanDecl.lookup c with
  | some ch =>
    simp only [hlook] at hmatch
    have hand := Bool.and_eq_true_iff.mp hmatch
    have hq : q = ch.sender := by
      have h := hand.2
      simp only [BEq.beq] at h
      exact PDId.mk.injEq .. ▸ (of_decide_eq_true h : q.id = ch.sender.id) ▸ rfl
    have ⟨hsender, _⟩ := hwt.chanEp c ch hlook
    exact hq ▸ hsender
  | none => simp [hlook] at hmatch

-- ── Buffer helper ────────────────────────────────────────────────────

private lemma qlen_pos_to_nonempty {Γ : ChanState} {c : ChanId}
    (h : 0 < Γ.qlen c) :
    ∃ v q', Γ.lookup c = some (v :: q') := by
  simp only [ChanState.qlen] at h
  match hlook : Γ.lookup c with
  | none => simp [hlook] at h
  | some q =>
    simp [hlook] at h
    match hq : q with
    | [] => simp at h
    | v :: q' => exact ⟨v, q', by simp_all⟩

-- ── Deadlock Freedom ─────────────────────────────────────────────────

/-- Helper: find a PDDecl for a PD id that is in prog.pds. -/
private theorem pd_exists_of_mem (prog : Program) (p : PDId) (hp : p ∈ prog.pds) :
    ∃ pd, prog.pdDecl.lookup p = some pd :=
  Finmap.mem_iff.mp (Finmap.mem_keys.mp hp)

/-- **thm:deadlock-freedom**: a well-typed program is deadlock-free.

    Every reachable non-fully-terminated configuration has an enabled global transition.

    With G-Restart, no PD is permanently stuck at `.skip`:
    - If any declared PD is at `.skip`, G-Restart fires → global step exists.
    - If no declared PD is at `.skip`, all PDs are non-terminated → use runtime
      invariant and DAG argument. -/
theorem deadlock_freedom
    (prog : Program) (N : CapacityFn)
    (gs₀ : GlobalState)
    (hwt    : WellTyped prog N)
    (hinv₀  : Invariants prog N gs₀)
    (hinit  : InitialStateWf prog gs₀) :
    ∀ gs, Reachable prog N gs₀ gs → ¬ stuck prog N gs := by
  intro gs hreach ⟨hnotFullyTerm, hnostep⟩
  apply hnostep
  have hinv_gs := invariants_reachable prog N gs₀ gs hinv₀ hreach
  -- Find a non-terminated PD (not fully terminated ⇒ at least one exists)
  obtain ⟨p₀, hp₀, hnt₀⟩ : ∃ p ∈ prog.pds, ¬ terminated gs p := by
    simpa [fullyTerminated] using hnotFullyTerm
  -- ── Case 1: Does any declared PD have .skip? If so, G-Restart fires.
  by_cases hSkip : ∃ p ∈ prog.pds, terminated gs p
  · obtain ⟨p, hp, hterm⟩ := hSkip
    obtain ⟨pd, hpd⟩ := pd_exists_of_mem prog p hp
    exact ⟨_, _, GlobalTr.gRestart hpd hterm⟩
  · -- ── Case 2: No declared PD is at .skip → every declared PD is non-terminated.
    push_neg at hSkip
    have hnt_all : ∀ p ∈ prog.pds, ¬ terminated gs p := hSkip
    -- p₀ has a local step
    obtain ⟨α₀, s₀', hstep₀⟩ := has_local_step prog N gs₀ gs hwt hinit hreach p₀ hp₀ hnt₀
    -- Classify — does p₀ have a non-recv step?
    rcases has_nonrecv_or_all_recv gs p₀ ⟨α₀, s₀', hstep₀⟩ with
      ⟨α, s', hstep, hnotrecv⟩ | hallrecv₀
    · -- Case A: p₀ has a non-recv step → lift to global
      exact liftNonRecv prog N gs p₀ hstep hnotrecv hinv_gs
        (fun c v hαv => send_step_channel_decl prog N gs₀ gs hwt hinit hreach p₀ hp₀ hnt₀ c v s'
          (hαv ▸ hstep))
    · -- Case B: ALL of p₀'s steps are recv.
      by_cases hAllRecv : ∀ p ∈ prog.pds,
          ∀ α s', LocalTr (gs.localStates p) α s' → ∃ c v, α = .recv c v
      · -- Case B.2: ALL declared PDs have only-recv steps.
        -- Every non-terminated PD has a step (runtime_invariant)
        have hnt_step : ∀ p ∈ prog.pds, ¬ terminated gs p →
            ∃ α s', LocalTr (gs.localStates p) α s' :=
          fun p hp hnt => has_local_step prog N gs₀ gs hwt hinit hreach p hp hnt
        -- Every such PD has a recv-only step → dependency edge
        have hdep : ∀ p ∈ prog.pds, ¬ terminated gs p → ∃ q, dependsOn prog p q :=
          fun p hp hnt => recv_only_has_dependency prog N gs₀ gs hwt hinit hreach p hp hnt
            (hAllRecv p hp) (hnt_step p hp hnt)
        -- In Case 2, all PDs are non-terminated, so every PD has a dependency edge
        have hdep_all : ∀ p ∈ prog.pds, ∃ q, dependsOn prog p q :=
          fun p hp => hdep p hp (hnt_all p hp)
        -- DAG sink among all declared PDs
        obtain ⟨pstar, hpstar, hsink⟩ := dag_has_sink prog.pds ⟨p₀, hp₀⟩ hwt.wf2
        -- p★ has a dependency edge
        obtain ⟨r, hdep_star⟩ := hdep_all pstar hpstar
        -- r ∈ prog.pds (by ChanEndpointsWf)
        have hr : r ∈ prog.pds := dep_target_in_pds prog hwt pstar r hdep_star
        -- But sink property: p★ has no outgoing edge within prog.pds
        exact absurd hdep_star (hsink r hr)
      · -- Case B.1: some PD has a non-recv step → lift to global.
        push_neg at hAllRecv
        obtain ⟨p, hp, α, s', hstep', hnotrecv'⟩ := hAllRecv
        -- Need p to be non-terminated for send_step_channel_decl
        have hnt : ¬ terminated gs p := by
          intro hterm
          have hproc : (gs.localStates p).proc = .skip := hterm
          cases hs : gs.localStates p with
          | mk proc store =>
            simp only [hs] at hproc
            subst hproc; simp only [hs] at hstep'
            exact skip_no_localTr hstep'
        exact liftNonRecv prog N gs p hstep' hnotrecv' hinv_gs
          (fun c v hαv => send_step_channel_decl prog N gs₀ gs hwt hinit hreach p hp hnt c v s'
            (hαv ▸ hstep'))

-- ── Progress ─────────────────────────────────────────────────────────

/-- Progress: every reachable non-fully-terminated configuration has a global step. -/
theorem progress
    (prog : Program) (N : CapacityFn)
    (gs₀ gs : GlobalState)
    (hwt    : WellTyped prog N)
    (hinv₀  : Invariants prog N gs₀)
    (hinit  : InitialStateWf prog gs₀)
    (hreach : Reachable prog N gs₀ gs)
    (hnotTerm : ¬ fullyTerminated prog gs) :
    ∃ α gs', GlobalTr prog N gs α gs' := by
  by_contra hall
  push_neg at hall
  exact (deadlock_freedom prog N gs₀ hwt hinv₀ hinit gs hreach)
    ⟨hnotTerm, by intro ⟨α, gs', h⟩; exact hall α gs' h⟩

end CoreFi
