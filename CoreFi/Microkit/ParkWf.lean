import CoreFi.Microkit.Park

/-!
# What the park asks

**Of a configuration** (`ParkWf`), for no wake-up to be lost
(`ParkSound.lean`):

* `ParkStable`: a parked PD is enabled only by a value arriving on a channel
  it waits on, and comes to wait on nothing new.
* A PD waits only on channels it is the receiver of. `waits_receiver`: a
  declared PD of a well-formed system does.

**Of a program** (`GuardsBufFree`), for `ParkStable` (`ParkStable.lean`): no
guard reads a buffer. A guard that reads one can turn true with nobody
notified, in two places:

* in front of a receive the PD is blocked at;
* under a `default` the invocation ended through. `terminated` depends on
  the state, so with the guard true the ended invocation is enabled again.

`guardsBufFree_localTr`: a step keeps the condition, so every residual meets
it.
-/

namespace CoreFi

-- ───────────────────────────────────────────────────────────────────
-- Of a configuration
-- ───────────────────────────────────────────────────────────────────

/-- The configuration with other buffers. -/
def GlobalState.withChan (gs : GlobalState) (Γ : ChanState) : GlobalState :=
  { gs with chan := Γ }

/-- **Park-stable.** With `p`'s process and store as they are and any other
    buffers `Γ'`: a quiet `p` is enabled only by a value arriving on a channel
    it waits on, and while quiet it comes to wait on nothing new. -/
def ParkStable (prog : Program) (gs : GlobalState) (p : PDId) : Prop :=
  ∀ Γ', gs.quiet prog p →
    (¬ (gs.withChan Γ').quiet prog p →
      ∃ c, gs.waits prog p c ∧ ¬ hasValue gs.chan c ∧ hasValue Γ' c) ∧
    ((gs.withChan Γ').quiet prog p →
      ∀ c, (gs.withChan Γ').waits prog p c → gs.waits prog p c)

/-- What the park asks of a configuration: its parked PDs are park-stable
    and wait only on channels they are the receivers of. -/
structure ParkWf (prog : Program) (m : ParkState) : Prop where
  stable : ∀ p, m.awake p = false → ParkStable prog m.gs p
  receives : ∀ p c, m.awake p = false → m.gs.waits prog p c →
    ∃ ch, prog.channels.lookup c = some ch ∧ ch.receiver = p

/-- **A declared PD waits only on channels it is the receiver of**, in a
    well-formed system (`ChanUsageWf`, through the mentions' bound). -/
theorem waits_receiver {prog : Program} {gs : GlobalState} {p : PDId} {c : ChanId}
    (hwf : WellFormed prog) (hdf : DFInv prog gs) (hp : p ∈ prog.pds)
    (hw : gs.waits prog p c) : ∃ ch, prog.channels.lookup c = some ch ∧ ch.receiver = p := by
  have hb := (hdf.invocation_mentionsBounded hp).2 c (waitsOn_mentionsRecv _ c hw)
  obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
  rw [bodyOf_eq hpd] at hb
  exact (hwf.chanUsage p pd hpd).2 c hb

-- ───────────────────────────────────────────────────────────────────
-- Of a program: no guard reads a buffer
-- ───────────────────────────────────────────────────────────────────

/-- The expression reads no buffer. -/
def Expr.bufFree : Expr → Prop
  | .bufNth _ _ => False
  | _ => True

/-- The guard reads no buffer. -/
def BExpr.bufFree : BExpr → Prop
  | .tt | .ff => True
  | .eq e₁ e₂ => e₁.bufFree ∧ e₂.bufFree
  | .not b => b.bufFree
  | .and b₁ b₂ => b₁.bufFree ∧ b₂.bufFree
  | .or b₁ b₂ => b₁.bufFree ∧ b₂.bufFree

theorem Expr.eval_bufFree {σ : LocalStore} {γ γ' : ChanView} :
    ∀ e : Expr, e.bufFree → e.eval σ γ' = e.eval σ γ
  | .const _, _ => rfl
  | .var _, _ => rfl
  | .bufNth _ _, h => h.elim

/-- A guard that reads no buffer has the same value under any buffers. -/
theorem BExpr.eval_bufFree {σ : LocalStore} {γ γ' : ChanView} :
    ∀ b : BExpr, b.bufFree → b.eval σ γ' = b.eval σ γ
  | .tt, _ => rfl
  | .ff, _ => rfl
  | .eq e₁ e₂, h => by
      simp only [BExpr.eval, Expr.eval_bufFree (γ := γ) (γ' := γ') e₁ h.1,
        Expr.eval_bufFree (γ := γ) (γ' := γ') e₂ h.2]
  | .not b, h => by simp only [BExpr.eval, BExpr.eval_bufFree (γ := γ) (γ' := γ') b h]
  | .and b₁ b₂, h => by
      simp only [BExpr.eval, BExpr.eval_bufFree (γ := γ) (γ' := γ') b₁ h.1,
        BExpr.eval_bufFree (γ := γ) (γ' := γ') b₂ h.2]
  | .or b₁ b₂, h => by
      simp only [BExpr.eval, BExpr.eval_bufFree (γ := γ) (γ' := γ') b₁ h.1,
        BExpr.eval_bufFree (γ := γ) (γ' := γ') b₂ h.2]

/-- No guard of the term reads a buffer. -/
def Proc.guardsBufFree : Proc → Prop
  | .skip | .div | .rvar _ => True
  | .seq ρ₁ ρ₂ => ρ₁.guardsBufFree ∧ ρ₂.guardsBufFree
  | .evtPfx _ k => k.guardsBufFree
  | .guard b ρ => b.bufFree ∧ ρ.guardsBufFree
  | .extChoice ρ₁ ρ₂ => ρ₁.guardsBufFree ∧ ρ₂.guardsBufFree
  | .extChoiceDefault ρ₁ ρ₂ ρ_d => ρ₁.guardsBufFree ∧ ρ₂.guardsBufFree ∧ ρ_d.guardsBufFree
  | .mu _ ρ => ρ.guardsBufFree

/-- **What the park asks of a program**: no guard of a notified body reads a
    buffer. -/
def GuardsBufFree (prog : Program) : Prop :=
  prog.allPDs fun pd => pd.notifiedBody.guardsBufFree

/-- Substitution keeps the condition. -/
theorem guardsBufFree_subst {x : Var} {A : Proc} (hA : A.guardsBufFree) :
    ∀ ρ : Proc, ρ.guardsBufFree → (substProc x A ρ).guardsBufFree
  | .skip, _ | .div, _ => trivial
  | .rvar y, _ => by
      by_cases hxy : x == y
      · simp only [substProc, if_pos hxy]; exact hA
      · simp only [substProc, if_neg hxy]; trivial
  | .seq ρ₁ ρ₂, h => ⟨guardsBufFree_subst hA ρ₁ h.1, guardsBufFree_subst hA ρ₂ h.2⟩
  | .evtPfx _ k, h => guardsBufFree_subst hA k h
  | .guard _ ρ, h => ⟨h.1, guardsBufFree_subst hA ρ h.2⟩
  | .extChoice ρ₁ ρ₂, h => ⟨guardsBufFree_subst hA ρ₁ h.1, guardsBufFree_subst hA ρ₂ h.2⟩
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, h =>
      ⟨guardsBufFree_subst hA ρ₁ h.1, guardsBufFree_subst hA ρ₂ h.2.1,
       guardsBufFree_subst hA ρ_d h.2.2⟩
  | .mu y ρ, h => by
      by_cases hxy : x == y
      · simp only [substProc, if_pos hxy]; exact h
      · simp only [substProc, if_neg hxy]; exact guardsBufFree_subst hA ρ h

/-- **A step keeps the condition**, so every residual meets it. -/
theorem guardsBufFree_localTr {env : FnEnv} {N : ChanId → ℕ} {s s' : LocalState}
    {l : LocalLabel} (h : LocalTr env N s l s') :
    s.proc.guardsBufFree → s'.proc.guardsBufFree := by
  induction h with
  | divStep | evtComp | evtSend | evtLoss | evtRecv => exact id
  | guardT _ _ ih => exact fun hg => ih hg.2
  | extL _ ih => exact fun hg => ih hg.1
  | extR _ ih => exact fun hg => ih hg.2
  | extDefaultL _ ih => exact fun hg => ih hg.1
  | extDefaultR _ ih => exact fun hg => ih hg.2.1
  | extDefault _ _ _ ih => exact fun hg => ih hg.2.2
  | seqStep _ ih => exact fun hg => ⟨ih hg.1, hg.2⟩
  | seqTerm _ _ ih => exact fun hg => ih hg.2
  | @muUnfold x ρ _ _ _ _ _ _ _ ih => exact fun hg => ih (guardsBufFree_subst hg ρ hg)

-- ───────────────────────────────────────────────────────────────────
-- At the head
-- ───────────────────────────────────────────────────────────────────

/-- A PD whose invocation has ended is in a fresh run of its body. -/
theorem GlobalState.invocation_of_skip {prog : Program} {gs : GlobalState} {p : PDId}
    (hproc : gs.proc p = .skip) : gs.invocation prog p = bodyOf prog p :=
  gs.invocation_of_terminated (by rw [hproc]; trivial)

/-- A receive-headed term that can step has a value on a channel it waits
    on. -/
theorem recvHeaded_value {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView} :
    ∀ ρ : Proc, recvHeaded ρ → canStep N σ γ ρ → ∃ c, waitsOn N σ γ ρ c ∧ hasValue γ c
  | .evtPfx (.recv c _) _, _, hc => ⟨c, rfl, hc⟩
  | .extChoice ρ₁ ρ₂, hr, hc => by
      rcases hc with hc | hc
      · obtain ⟨c, hw, hv⟩ := recvHeaded_value ρ₁ hr.1 hc
        exact ⟨c, Or.inl hw, hv⟩
      · obtain ⟨c, hw, hv⟩ := recvHeaded_value ρ₂ hr.2 hc
        exact ⟨c, Or.inr hw, hv⟩
  | .seq ρ₁ ρ₂, hr, hc => by
      rcases hc with hc | ⟨ht, -⟩
      · obtain ⟨c, hw, hv⟩ := recvHeaded_value ρ₁ hr hc
        exact ⟨c, Or.inl hw, hv⟩
      · exact absurd ht (recvHeaded_not_terminated ρ₁ hr)
  | .mu _ ρ, hr, hc => recvHeaded_value ρ hr hc
  | .skip, hr, _ | .div, hr, _ | .rvar _, hr, _ => hr.elim
  | .evtPfx (.comp _ _) _, hr, _ => hr.elim
  | .evtPfx (.send _ _) _, hr, _ => hr.elim
  | .guard _ _, hr, _ => hr.elim
  | .extChoiceDefault _ _ _, hr, _ => hr.elim

/-- At a receive-headed body, a PD whose invocation has ended and that can
    step has a value on a channel it waits on. -/
theorem value_of_skip {prog : Program} {gs : GlobalState} {p : PDId}
    (hproc : gs.proc p = .skip) (hbody : recvHeaded (bodyOf prog p))
    (hcan : ¬ gs.quiet prog p) : ∃ c, gs.waits prog p c ∧ hasValue gs.chan c := by
  unfold GlobalState.quiet GlobalState.waits at *
  rw [GlobalState.invocation_of_skip hproc] at hcan ⊢
  exact recvHeaded_value _ hbody (not_not.mp hcan)

end CoreFi
