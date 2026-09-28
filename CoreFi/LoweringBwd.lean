import CoreFi.LoweringFwd

/-!
# Backward simulation: graph steps are llts steps

The converse of `LoweringFwd`: every run-once step of the graph from a
located term is a local step of the term, or the term is terminated and the
step belongs to whatever follows its exit (`Located.bwd`); a silent path out
of a term's footprint means the term is terminated (`Located.silent_terminated`).

## Steps by their first edge

A run-once step starts with one edge of the current location (`StepVia`,
`Step.via`); the backward proof is by induction on the located derivation,
routing that edge to the rule that owns it. A looping step is a run-once step
or a silent path to an exit followed by a run-once step from the head
(`step_loop_decomp`), since silent moves and re-entries leave the data state
unchanged.

## Open terms

Under a loop head the derivation is about the body with its variable free, so
the backward lemma is stated for open terms (`OpenWf`: guarded, not closed),
and a residual may be a bare variable, located at its loop head. Unfolding
then gives the closed step (`localTr_subst_exact`) and the located closed
residual (`Located.subst`).
-/

namespace CoreFi

-- ───────────────────────────────────────────────────────────────────
-- Steps by their first edge
-- ───────────────────────────────────────────────────────────────────

/-- A run-once step whose first edge is `e`. -/
inductive Ccfg.StepVia (G : Ccfg) (env : FnEnv) (N : ChanId → ℕ) (e : Edge) :
    LocalStore → ChanView → LocalLabel → CcfgState → Prop
  | comp {a blk σ γ} (hev : e.evt = some (.comp a blk)) (hg : guardHolds σ γ e.guard) :
      Ccfg.StepVia G env N e σ γ (edgeLabel e.guard (.comp a))
        ⟨e.target, Block.effect env blk σ γ, γ⟩
  | send {c ex σ γ q} (hev : e.evt = some (.send c ex)) (hg : guardHolds σ γ e.guard)
      (hq : γ.lookup c = some q) (hlt : q.length < N c) :
      Ccfg.StepVia G env N e σ γ (edgeLabel e.guard (.send c (ex.eval σ γ)))
        ⟨e.target, σ, γ.insert c (q ++ [ex.eval σ γ])⟩
  | loss {c ex σ γ q} (hev : e.evt = some (.send c ex)) (hg : guardHolds σ γ e.guard)
      (hq : γ.lookup c = some q) (hfull : q.length = N c) :
      Ccfg.StepVia G env N e σ γ (edgeLabel e.guard (.send c (ex.eval σ γ))) ⟨e.target, σ, γ⟩
  | recv {c x σ γ v q'} (hev : e.evt = some (.recv c x)) (hg : guardHolds σ γ e.guard)
      (hq : γ.lookup c = some (v :: q')) :
      Ccfg.StepVia G env N e σ γ (edgeLabel e.guard (.recv c v))
        ⟨e.target, storeUpdate σ x v, γ.insert c q'⟩
  | eps {σ γ l s'} (hev : e.evt = none) (hg : guardHolds σ γ e.guard)
      (hnext : Ccfg.Step G false env N ⟨e.target, σ, γ⟩ l s') :
      Ccfg.StepVia G env N e σ γ l s'

namespace Ccfg

variable {G : Ccfg} {env : FnEnv} {N : ChanId → ℕ}

theorem Step.via {ℓ σ γ l s'} (h : Step G false env N ⟨ℓ, σ, γ⟩ l s') :
    ∃ e ∈ G.edges, e.src = ℓ ∧ StepVia G env N e σ γ l s' := by
  generalize hs : (⟨ℓ, σ, γ⟩ : CcfgState) = s at h
  cases h with
  | comp he hev hg => cases hs; exact ⟨_, he, rfl, .comp hev hg⟩
  | send he hev hg hq hlt => cases hs; exact ⟨_, he, rfl, .send hev hg hq hlt⟩
  | loss he hev hg hq hfull => cases hs; exact ⟨_, he, rfl, .loss hev hg hq hfull⟩
  | recv he hev hg hq => cases hs; exact ⟨_, he, rfl, .recv hev hg hq⟩
  | eps he hev hg hnext => cases hs; exact ⟨_, he, rfl, .eps hev hg hnext⟩
  | reenter hloop => cases hloop

theorem StepVia.toStep {e σ γ l s'} (he : e ∈ G.edges) (h : StepVia G env N e σ γ l s') :
    Step G false env N ⟨e.src, σ, γ⟩ l s' := by
  cases h with
  | comp hev hg => exact .comp he hev hg
  | send hev hg hq hlt => exact .send he hev hg hq hlt
  | loss hev hg hq hfull => exact .loss he hev hg hq hfull
  | recv hev hg hq => exact .recv he hev hg hq
  | eps hev hg hnext => exact .eps he hev hg hnext

/-- A looping step is a run-once step, or a silent path to an exit and then a
    run-once step from the head: re-entries change nothing, so any number of
    them collapses to one. -/
theorem step_loop_decomp {ℓ σ γ l s'} (h : Step G true env N ⟨ℓ, σ, γ⟩ l s') :
    Step G false env N ⟨ℓ, σ, γ⟩ l s' ∨
      (AtExit G ℓ σ γ ∧ Step G false env N ⟨G.init, σ, γ⟩ l s') := by
  generalize hs : (⟨ℓ, σ, γ⟩ : CcfgState) = s at h
  induction h generalizing ℓ σ γ with
  | comp he hev hg => cases hs; exact Or.inl (.comp he hev hg)
  | send he hev hg hq hlt => cases hs; exact Or.inl (.send he hev hg hq hlt)
  | loss he hev hg hq hfull => cases hs; exact Or.inl (.loss he hev hg hq hfull)
  | recv he hev hg hq => cases hs; exact Or.inl (.recv he hev hg hq)
  | eps he hev hg _ ih =>
    cases hs
    rcases ih rfl with h | ⟨hex, h⟩
    · exact Or.inl (.eps he hev hg h)
    · exact Or.inr ⟨.eps he hev hg hex, h⟩
  | reenter _ hex _ ih =>
    cases hs
    rcases ih rfl with h | ⟨_, h⟩ <;> exact Or.inr ⟨.here hex, h⟩

theorem Silent.via {ℓ ℓ' σ γ} (h : Silent G ℓ ℓ' σ γ) :
    ℓ = ℓ' ∨ ∃ e ∈ G.edges, e.src = ℓ ∧ e.evt = none ∧ guardHolds σ γ e.guard ∧
      Silent G e.target ℓ' σ γ := by
  cases h with
  | refl => exact Or.inl rfl
  | eps he hev hg hnext => exact Or.inr ⟨_, he, rfl, hev, hg, hnext⟩

end Ccfg

-- ───────────────────────────────────────────────────────────────────
-- Well-formedness of open terms and its preservation
-- ───────────────────────────────────────────────────────────────────

/-- The bundle for a possibly open term (a loop body under its binder):
    `LowerWf` with `recGuarded` in place of `closed`. -/
structure OpenWf (isSync : ChanId → Prop) (ρ : Proc) : Prop where
  recG    : ρ.recGuarded
  guarded : ρ.allMuGuarded
  mus     : ρ.musClosed
  choices : choicesWf ρ ∨ branchWf ρ
  tail    : ρ.tailRec
  drf     : ρ.defaultRecvFree
  dsf     : defaultSyncFree isSync ρ

theorem LowerWf.toOpen {isSync : ChanId → Prop} {ρ : Proc} (h : LowerWf isSync ρ) :
    OpenWf isSync ρ :=
  ⟨recGuarded_of_closed_allMuGuarded ρ h.closed h.guarded, h.guarded, h.mus, h.choices, h.tail,
    h.drf, h.dsf⟩

/-- Substitution commutes with a local step, residual included. -/
theorem localTr_subst_exact {env : FnEnv} {N : ChanId → ℕ} {x : Var} {A : Proc} :
    ∀ {s s' : LocalState} {l : LocalLabel}, LocalTr env N s l s' →
      s.proc.recGuarded → s.proc.allMuGuarded → s.proc.musClosed →
      (choicesWf s.proc ∨ branchWf s.proc) →
      LocalTr env N ⟨substProc x A s.proc, s.store, s.view⟩ l
        ⟨substProc x A s'.proc, s'.store, s'.view⟩ := by
  intro s s' l h
  induction h with
  | divStep => intros; exact .divStep
  | evtComp => intros; exact .evtComp
  | evtSend hq hlt => intros; exact .evtSend hq hlt
  | evtLoss hq hfull => intros; exact .evtLoss hq hfull
  | evtRecv hq => intros; exact .evtRecv hq
  | guardT hb _ ih =>
    intro hr hg hm hw
    exact .guardT hb (ih hr hg hm (Or.inr (hw.elim (fun h => h.elim) id)))
  | extL _ ih =>
    intro hr hg hm hw
    exact .extL (ih hr.1 hg.1 hm.1 (Or.inr (hw.elim (fun h => h.1) (fun h => h.1))))
  | extR _ ih =>
    intro hr hg hm hw
    exact .extR (ih hr.2 hg.2 hm.2 (Or.inr (hw.elim (fun h => h.2.1) (fun h => h.2))))
  | extDefaultL _ ih =>
    intro hr hg hm hw
    exact .extDefaultL (ih hr.1 hg.1 hm.1 (Or.inr (hw.elim (fun h => h.1) (fun h => h.elim))))
  | extDefaultR _ ih =>
    intro hr hg hm hw
    exact .extDefaultR (ih hr.2.1 hg.2.1 hm.2.1 (Or.inr (hw.elim (fun h => h.2.1) (fun h => h.elim))))
  | extDefault h₁ h₂ _ ih =>
    intro hr hg hm hw
    refine .extDefault ?_ ?_ (ih hr.2.2 hg.2.2 hm.2.2 (Or.inl (hw.elim (fun h => h.2.2.2) (fun h => h.elim))))
    · rw [canStep_subst hr.1]; exact h₁
    · rw [canStep_subst hr.2.1]; exact h₂
  | seqStep _ ih =>
    intro hr hg hm hw
    have hw' := hw.elim id (fun h => h.elim)
    exact .seqStep (ih hr.1 hg.1 hm.1 (Or.inl hw'.1))
  | seqTerm hterm _ ih =>
    intro hr hg hm hw
    have hw' := hw.elim id (fun h => h.elim)
    refine .seqTerm ?_ (ih hr.2 hg.2 hm.2 (Or.inl hw'.2))
    rw [terminated_subst hr.1]; exact hterm
  | @muUnfold z ρ ρ'' σ σ' γ γ' l hstep _ =>
    intro _ hg hm hw
    have hw' : choicesWf (Proc.mu z ρ) := hw.elim id (fun h => h.elim)
    have hcl : (Proc.mu z ρ).closed := hm.1
    have hcl' : ρ''.closed :=
      (localWf_preserved hstep (Proc.closed_substProc hcl hcl) (allMuGuarded_subst hg ρ hm.2 hg.2)
        (musClosed_subst hm ρ hm.2) (Or.inl (choicesWf_subst hw' hm ρ hm.2 hw'))).1
    show LocalTr env N ⟨substProc x A (.mu z ρ), σ, γ⟩ l ⟨substProc x A ρ'', σ', γ'⟩
    rw [substProc_closed_id hcl, substProc_closed_id hcl']
    exact .muUnfold hstep

/-- Tail recursion is preserved by a local step. -/
theorem tailRec_localTr {env : FnEnv} {N : ChanId → ℕ} :
    ∀ {s s' : LocalState} {l : LocalLabel}, LocalTr env N s l s' →
      s.proc.tailRec → s.proc.allMuGuarded → s.proc.musClosed →
      (choicesWf s.proc ∨ branchWf s.proc) → s'.proc.tailRec := by
  intro s s' l h
  induction h with
  | divStep => intros; trivial
  | evtComp => intro ht _ _ _; exact ht
  | evtSend _ _ => intro ht _ _ _; exact ht
  | evtLoss _ _ => intro ht _ _ _; exact ht
  | evtRecv _ => intro ht _ _ _; exact ht
  | guardT _ _ ih =>
    intro ht hg hm hw
    exact ih ht hg hm (Or.inr (hw.elim (fun h => h.elim) id))
  | extL _ ih =>
    intro ht hg hm hw
    exact ih ht.1 hg.1 hm.1 (Or.inr (hw.elim (fun h => h.1) (fun h => h.1)))
  | extR _ ih =>
    intro ht hg hm hw
    exact ih ht.2 hg.2 hm.2 (Or.inr (hw.elim (fun h => h.2.1) (fun h => h.2)))
  | extDefaultL _ ih =>
    intro ht hg hm hw
    exact ih ht.1 hg.1 hm.1 (Or.inr (hw.elim (fun h => h.1) (fun h => h.elim)))
  | extDefaultR _ ih =>
    intro ht hg hm hw
    exact ih ht.2.1 hg.2.1 hm.2.1 (Or.inr (hw.elim (fun h => h.2.1) (fun h => h.elim)))
  | extDefault _ _ _ ih =>
    intro ht hg hm hw
    exact ih ht.2.2 hg.2.2 hm.2.2 (Or.inl (hw.elim (fun h => h.2.2.2) (fun h => h.elim)))
  | seqStep hstep ih =>
    intro ht hg hm hw
    have hw' := hw.elim id (fun h => h.elim)
    obtain ⟨hcl, ht₁, ht₂⟩ := ht
    exact ⟨(localWf_preserved hstep hcl hg.1 hm.1 (Or.inl hw'.1)).1,
      ih ht₁ hg.1 hm.1 (Or.inl hw'.1), ht₂⟩
  | seqTerm _ _ ih =>
    intro ht hg hm hw
    have hw' := hw.elim id (fun h => h.elim)
    exact ih ht.2.2 hg.2 hm.2 (Or.inl hw'.2)
  | @muUnfold z ρ _ _ _ _ _ _ _ ih =>
    intro ht hg hm hw
    have hw' : choicesWf (Proc.mu z ρ) := hw.elim id (fun h => h.elim)
    exact ih (Proc.tailRec_subst ht ρ ht) (allMuGuarded_subst hg ρ hm.2 hg.2)
      (musClosed_subst hm ρ hm.2) (Or.inl (choicesWf_subst hw' hm ρ hm.2 hw'))

/-- No receive under a default is preserved by a local step. -/
theorem defaultRecvFree_localTr {env : FnEnv} {N : ChanId → ℕ} :
    ∀ {s s' : LocalState} {l : LocalLabel}, LocalTr env N s l s' →
      s.proc.closed → s.proc.allMuGuarded → s.proc.musClosed →
      (choicesWf s.proc ∨ branchWf s.proc) →
      s.proc.defaultRecvFree → s'.proc.defaultRecvFree := by
  intro s s' l h
  induction h with
  | divStep => intro _ _ _ _ hd; exact hd
  | evtComp => intro _ _ _ _ hd; exact hd
  | evtSend _ _ => intro _ _ _ _ hd; exact hd
  | evtLoss _ _ => intro _ _ _ _ hd; exact hd
  | evtRecv _ => intro _ _ _ _ hd; exact hd
  | guardT _ _ ih =>
    intro hc hg hm hw hd
    exact ih hc hg hm (Or.inr (hw.elim (fun h => h.elim) id)) hd
  | extL _ ih =>
    intro hc hg hm hw hd
    exact ih hc.1 hg.1 hm.1 (Or.inr (hw.elim (fun h => h.1) (fun h => h.1))) hd.1
  | extR _ ih =>
    intro hc hg hm hw hd
    exact ih hc.2 hg.2 hm.2 (Or.inr (hw.elim (fun h => h.2.1) (fun h => h.2))) hd.2
  | extDefaultL _ ih =>
    intro hc hg hm hw hd
    exact ih hc.1 hg.1 hm.1 (Or.inr (hw.elim (fun h => h.1) (fun h => h.elim))) hd.2.1
  | extDefaultR _ ih =>
    intro hc hg hm hw hd
    exact ih hc.2.1 hg.2.1 hm.2.1 (Or.inr (hw.elim (fun h => h.2.1) (fun h => h.elim))) hd.2.2.1
  | extDefault _ _ _ ih =>
    intro hc hg hm hw hd
    exact ih hc.2.2 hg.2.2 hm.2.2 (Or.inl (hw.elim (fun h => h.2.2.2) (fun h => h.elim))) hd.2.2.2
  | seqStep _ ih =>
    intro hc hg hm hw hd
    have hw' := hw.elim id (fun h => h.elim)
    exact ⟨ih hc.1 hg.1 hm.1 (Or.inl hw'.1) hd.1, hd.2⟩
  | seqTerm _ _ ih =>
    intro hc hg hm hw hd
    have hw' := hw.elim id (fun h => h.elim)
    exact ih hc.2 hg.2 hm.2 (Or.inl hw'.2) hd.2
  | @muUnfold y ρ _ _ _ _ _ _ _ ih =>
    intro hc hg hm hw hd
    have hw' : choicesWf (Proc.mu y ρ) := hw.elim id (fun h => h.elim)
    exact ih (Proc.closed_substProc hc hc) (allMuGuarded_subst hg ρ hm.2 hg.2)
      (musClosed_subst hm ρ hm.2) (Or.inl (choicesWf_subst hw' hm ρ hm.2 hw'))
      (Proc.defaultRecvFree_subst hd ρ (Or.inl hw') hd)

theorem defaultSyncFree_mono {isSync isSync' : ChanId → Prop} (h : ∀ c, isSync' c → isSync c) :
    ∀ ρ : Proc, defaultSyncFree isSync ρ → defaultSyncFree isSync' ρ
  | .skip, _ | .div, _ | .rvar _, _ => trivial
  | .seq ρ₁ ρ₂, hd => ⟨defaultSyncFree_mono h ρ₁ hd.1, defaultSyncFree_mono h ρ₂ hd.2⟩
  | .evtPfx _ k, hd => defaultSyncFree_mono h k hd
  | .guard _ ρ, hd => defaultSyncFree_mono h ρ hd
  | .extChoice ρ₁ ρ₂, hd => ⟨defaultSyncFree_mono h ρ₁ hd.1, defaultSyncFree_mono h ρ₂ hd.2⟩
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, hd =>
      ⟨fun pr hpr c hc => hd.1 pr hpr c (h c hc), defaultSyncFree_mono h ρ₁ hd.2.1,
        defaultSyncFree_mono h ρ₂ hd.2.2.1, defaultSyncFree_mono h ρ_d hd.2.2.2⟩
  | .mu _ ρ, hd => defaultSyncFree_mono h ρ hd

/-- A local step never changes which channels the view holds. -/
theorem localTr_view_dom {env : FnEnv} {N : ChanId → ℕ} {s s' : LocalState} {l : LocalLabel}
    (h : LocalTr env N s l s') : ∀ c, s'.view.lookup c = none ↔ s.view.lookup c = none := by
  induction h with
  | divStep => intro c; exact Iff.rfl
  | evtComp => intro c; exact Iff.rfl
  | @evtSend c' _ _ _ γ q hq _ =>
    intro c
    by_cases hc : c = c'
    · subst hc; simp [Finmap.lookup_insert, hq]
    · simp [Finmap.lookup_insert_of_ne _ hc]
  | evtLoss _ _ => intro c; exact Iff.rfl
  | @evtRecv c' _ _ _ γ v q' hq =>
    intro c
    by_cases hc : c = c'
    · subst hc; simp [Finmap.lookup_insert, hq]
    · simp [Finmap.lookup_insert_of_ne _ hc]
  | guardT _ _ ih => exact ih
  | extL _ ih => exact ih
  | extR _ ih => exact ih
  | extDefaultL _ ih => exact ih
  | extDefaultR _ ih => exact ih
  | extDefault _ _ _ ih => exact ih
  | seqStep _ ih => exact ih
  | seqTerm _ _ ih => exact ih
  | muUnfold _ ih => exact ih

/-- Buffers stay within capacity along a local step. -/
theorem hcap_localTr {env : FnEnv} {N : ChanId → ℕ} {s s' : LocalState} {l : LocalLabel}
    (h : LocalTr env N s l s') (hcap : ∀ c q, s.view.lookup c = some q → q.length ≤ N c) :
    ∀ c q, s'.view.lookup c = some q → q.length ≤ N c := by
  induction h with
  | divStep => exact hcap
  | evtComp => exact hcap
  | @evtSend c' ex _ σ γ q hq hlt =>
    intro c q' hq'
    by_cases hc : c = c'
    · subst hc
      rw [Finmap.lookup_insert] at hq'
      cases hq'
      simp only [List.length_append, List.length_singleton]
      omega
    · rw [Finmap.lookup_insert_of_ne _ hc] at hq'
      exact hcap c q' hq'
  | evtLoss _ _ => exact hcap
  | @evtRecv c' x _ σ γ v q₀ hq =>
    intro c q' hq'
    by_cases hc : c = c'
    · subst hc
      rw [Finmap.lookup_insert] at hq'
      cases hq'
      have := hcap _ _ hq
      simp only [List.length_cons] at this
      omega
    · rw [Finmap.lookup_insert_of_ne _ hc] at hq'
      exact hcap c q' hq'
  | guardT _ _ ih => exact ih hcap
  | extL _ ih => exact ih hcap
  | extR _ ih => exact ih hcap
  | extDefaultL _ ih => exact ih hcap
  | extDefaultR _ ih => exact ih hcap
  | extDefault _ _ _ ih => exact ih hcap
  | seqStep _ ih => exact ih hcap
  | seqTerm _ _ ih => exact ih hcap
  | muUnfold _ ih => exact ih hcap

/-- The bundle is preserved by a local step of a closed term, with the sync
    predicate read in the new view. -/
theorem LowerWf.step {env : FnEnv} {N : ChanId → ℕ} {s s' : LocalState} {l : LocalLabel}
    (h : LocalTr env N s l s') (hw : LowerWf (fun c => s.view.lookup c = none) s.proc) :
    LowerWf (fun c => s'.view.lookup c = none) s'.proc := by
  have hl := localWf_preserved h hw.closed hw.guarded hw.mus hw.choices
  exact {
    closed := hl.1
    guarded := hl.2.1
    mus := hl.2.2.1
    choices := Or.inl hl.2.2.2
    tail := tailRec_localTr h hw.tail hw.guarded hw.mus hw.choices
    drf := defaultRecvFree_localTr h hw.closed hw.guarded hw.mus hw.choices hw.drf
    dsf := defaultSyncFree_mono (fun c hc => (localTr_view_dom h c).mp hc) _
      (defaultSyncFree_localTr h hw.closed hw.guarded hw.mus hw.choices hw.dsf) }

/-- A choice branch is never terminated. -/
theorem branchWf_not_terminated {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView} :
    ∀ ρ : Proc, branchWf ρ → ¬ terminated N σ γ ρ
  | .evtPfx _ _, _, ht => by rw [terminated] at ht; exact ht
  | .div, _, ht => by rw [terminated] at ht; exact ht
  | .guard _ ρ, h, ht => by rw [terminated] at ht; exact branchWf_not_terminated ρ h ht.2
  | .extChoice _ _, _, ht => by rw [terminated] at ht; exact ht
  | .skip, h, _ | .rvar _, h, _ | .seq _ _, h, _ | .mu _ _, h, _
  | .extChoiceDefault _ _ _, h, _ => h.elim

-- ───────────────────────────────────────────────────────────────────
-- A silent path out of a term is through its exit
-- ───────────────────────────────────────────────────────────────────

/-- `OpenWf` of the sub-terms. -/
theorem OpenWf.guard_body {isSync b ρ} (h : OpenWf isSync (.guard b ρ)) : OpenWf isSync ρ :=
  ⟨h.recG, h.guarded, h.mus, Or.inr (h.choices.elim (fun h => h.elim) id), h.tail, h.drf, h.dsf⟩

theorem OpenWf.choice_left {isSync ρ₁ ρ₂} (h : OpenWf isSync (.extChoice ρ₁ ρ₂)) :
    OpenWf isSync ρ₁ :=
  ⟨h.recG.1, h.guarded.1, h.mus.1, Or.inr (h.choices.elim (fun h => h.1) (fun h => h.1)),
    h.tail.1, h.drf.1, h.dsf.1⟩

theorem OpenWf.choice_right {isSync ρ₁ ρ₂} (h : OpenWf isSync (.extChoice ρ₁ ρ₂)) :
    OpenWf isSync ρ₂ :=
  ⟨h.recG.2, h.guarded.2, h.mus.2, Or.inr (h.choices.elim (fun h => h.2.1) (fun h => h.2)),
    h.tail.2, h.drf.2, h.dsf.2⟩

theorem OpenWf.default_choices {isSync ρ₁ ρ₂ ρ_d} (h : OpenWf isSync (.extChoiceDefault ρ₁ ρ₂ ρ_d)) :
    choicesWf (.extChoiceDefault ρ₁ ρ₂ ρ_d) := h.choices.elim id (fun h => h.elim)

theorem OpenWf.default_left {isSync ρ₁ ρ₂ ρ_d} (h : OpenWf isSync (.extChoiceDefault ρ₁ ρ₂ ρ_d)) :
    OpenWf isSync ρ₁ :=
  ⟨h.recG.1, h.guarded.1, h.mus.1, Or.inr h.default_choices.1, h.tail.1, h.drf.2.1, h.dsf.2.1⟩

theorem OpenWf.default_right {isSync ρ₁ ρ₂ ρ_d} (h : OpenWf isSync (.extChoiceDefault ρ₁ ρ₂ ρ_d)) :
    OpenWf isSync ρ₂ :=
  ⟨h.recG.2.1, h.guarded.2.1, h.mus.2.1, Or.inr h.default_choices.2.1, h.tail.2.1, h.drf.2.2.1,
    h.dsf.2.2.1⟩

theorem OpenWf.default_arm {isSync ρ₁ ρ₂ ρ_d} (h : OpenWf isSync (.extChoiceDefault ρ₁ ρ₂ ρ_d)) :
    OpenWf isSync ρ_d :=
  ⟨h.recG.2.2, h.guarded.2.2, h.mus.2.2, Or.inl h.default_choices.2.2.2, h.tail.2.2, h.drf.2.2.2,
    h.dsf.2.2.2⟩

theorem OpenWf.seq_choices {isSync ρ₁ ρ₂} (h : OpenWf isSync (.seq ρ₁ ρ₂)) :
    choicesWf (.seq ρ₁ ρ₂) := h.choices.elim id (fun h => h.elim)

theorem OpenWf.seq_left {isSync ρ₁ ρ₂} (h : OpenWf isSync (.seq ρ₁ ρ₂)) : OpenWf isSync ρ₁ :=
  ⟨h.recG.1, h.guarded.1, h.mus.1, Or.inl h.seq_choices.1, h.tail.2.1, h.drf.1, h.dsf.1⟩

theorem OpenWf.seq_right {isSync ρ₁ ρ₂} (h : OpenWf isSync (.seq ρ₁ ρ₂)) : OpenWf isSync ρ₂ :=
  ⟨h.recG.2, h.guarded.2, h.mus.2, Or.inl h.seq_choices.2, h.tail.2.2, h.drf.2, h.dsf.2⟩

theorem OpenWf.mu_body {isSync y ρ} (h : OpenWf isSync (.mu y ρ)) : OpenWf isSync ρ :=
  ⟨h.guarded.1, h.guarded.2, h.mus.2, Or.inl (h.choices.elim id (fun h => h.elim)), h.tail, h.drf,
    h.dsf⟩

theorem OpenWf.mu_closed {isSync y ρ} (h : OpenWf isSync (.mu y ρ)) : (Proc.mu y ρ).closed :=
  h.mus.1

/-- The silent-path lemma, by the first edge: from a term's own edge `e`, an
    event-less one, a silent path to a location outside the footprint goes
    through the exit, and the term is terminated with its guard holding. -/
theorem Located.silent_terminated_via {G : Ccfg} {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView}
    {X : ℕ} :
    ∀ {env ρ ℓᵢ ℓₒ g E L}, Located G env ρ ℓᵢ ℓₒ g E L →
      OpenWf (fun c => γ.lookup c = none) ρ →
      (∀ c q, γ.lookup c = some q → q.length ≤ N c) →
      ∀ e ∈ E, e.evt = none → guardHolds σ γ e.guard → Ccfg.Silent G e.target X σ γ → ¬ L X →
      guardHolds σ γ g ∧ terminated N σ γ ρ ∧ Ccfg.Silent G ℓₒ X σ γ := by
  intro env ρ ℓᵢ ℓₒ g E L h
  -- following a silent path from an exactly owned location
  have helper : ∀ {env ρ ℓ ℓₒ g E L}, Located G env ρ ℓ ℓₒ g E L → G.Owns ℓ E →
      (choicesWf ρ ∨ branchWf ρ) →
      (∀ e ∈ E, e.evt = none → guardHolds σ γ e.guard → Ccfg.Silent G e.target X σ γ → ¬ L X →
        guardHolds σ γ g ∧ terminated N σ γ ρ ∧ Ccfg.Silent G ℓₒ X σ γ) →
      Ccfg.Silent G ℓ X σ γ → ¬ L X →
      guardHolds σ γ g ∧ terminated N σ γ ρ ∧ Ccfg.Silent G ℓₒ X σ γ := by
    intro env ρ ℓ ℓₒ g E L h hown hwf ih hs hX
    rcases hs.via with rfl | ⟨e, he, hsrc, hev, hg, hs'⟩
    · rcases h.start_mem hwf with hst | ⟨hsk, rfl, rfl, -⟩
      · exact absurd hst hX
      · exact ⟨trivial, Proc.isSkip_terminated _ hsk, .refl⟩
    · exact ih e (hown e he hsrc) hev hg hs' hX
  induction h with
  | skip hne he hL =>
    intro _ _ e he hev hg hs hX
    simp only [List.mem_singleton] at he; subst he
    exact ⟨hg, trivial, hs⟩
  | skip_here _ => intro _ _ e he; simp at he
  | div _ _ _ _ _ _ => intro _ _ e he hev; simp only [List.mem_singleton] at he; subst he; simp at hev
  | rvar => intro hwf; exact (show False from hwf.recG).elim
  | evtPfx_skip _ _ _ => intro _ _ e he hev; simp only [List.mem_singleton] at he; subst he; simp at hev
  | evtPfx_rvar _ _ _ _ => intro _ _ e he hev; simp only [List.mem_singleton] at he; subst he; simp at hev
  | evtPfx _ _ _ _ _ => intro _ _ e he hev; simp only [List.mem_singleton] at he; subst he; simp at hev
  | eps hne he hk hown hL ih =>
    intro hwf hcap e he' hev hg hs hX
    simp only [List.mem_singleton] at he'; subst he'
    obtain ⟨-, ht, hs'⟩ := helper hk hown hwf.choices (ih hwf hcap) hs
      (fun h => hX ((hL _).mpr (Or.inr h)))
    exact ⟨hg, ht, hs'⟩
  | @guard _ b ρ _ _ g _ _ _ ih =>
    intro hwf hcap e he hev hg hs hX
    obtain ⟨hpg, ht, hs'⟩ := ih hwf.guard_body hcap e he hev hg hs hX
    obtain ⟨hg', hb⟩ := (guardHolds_pendGuard g b).mp hpg
    refine ⟨hg', ?_, hs'⟩
    rw [terminated]; exact ⟨hb, ht⟩
  | @extChoice _ ρ₁ ρ₂ _ _ _ _ _ _ _ _ _ _ hL ih₁ ih₂ =>
    intro hwf hcap e he hev hg hs hX
    have hb : branchWf ρ₁ ∧ branchWf ρ₂ := hwf.choices.elim (fun h => ⟨h.1, h.2.1⟩) id
    rcases List.mem_append.mp he with he | he
    · obtain ⟨-, ht, -⟩ := ih₁ hwf.choice_left hcap e he hev hg hs (fun h => hX ((hL _).mpr (Or.inl h)))
      exact absurd ht (branchWf_not_terminated ρ₁ hb.1)
    · obtain ⟨-, ht, -⟩ := ih₂ hwf.choice_right hcap e he hev hg hs (fun h => hX ((hL _).mpr (Or.inr h)))
      exact absurd ht (branchWf_not_terminated ρ₂ hb.2)
  | @default_skip _ ρ₁ ρ₂ _ _ g _ _ _ _ _ _ _ _ _ hL ih₁ ih₂ =>
    intro hwf hcap e he hev hg hs hX
    obtain ⟨hb₁, hb₂, -, -⟩ := hwf.default_choices
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨-, ht, -⟩ := ih₁ hwf.default_left hcap e he hev hg hs
          (fun h => hX ((hL _).mpr (Or.inr (Or.inl h))))
        exact absurd ht (branchWf_not_terminated ρ₁ hb₁)
      · obtain ⟨-, ht, -⟩ := ih₂ hwf.default_right hcap e he hev hg hs
          (fun h => hX ((hL _).mpr (Or.inr (Or.inr h))))
        exact absurd ht (branchWf_not_terminated ρ₂ hb₂)
    · simp only [List.mem_singleton] at he; subst he
      obtain ⟨hg', hd⟩ := (guardHolds_pendGuard g _).mp hg
      obtain ⟨h₁, h₂⟩ := (default_fallthrough_iff hb₁ hb₂ hwf.drf.1 hwf.dsf.1 hcap).mp hd
      refine ⟨hg', ?_, hs⟩
      rw [terminated]; exact ⟨h₁, h₂, trivial⟩
  | @default _ ρ₁ ρ₂ ρ_d _ _ g _ _ _ _ _ _ _ _ _ _ _ _ hd hown hL ih₁ ih₂ ih_d =>
    intro hwf hcap e he hev hg hs hX
    obtain ⟨hb₁, hb₂, -, hwd⟩ := hwf.default_choices
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨-, ht, -⟩ := ih₁ hwf.default_left hcap e he hev hg hs
          (fun h => hX ((hL _).mpr (Or.inr (Or.inl h))))
        exact absurd ht (branchWf_not_terminated ρ₁ hb₁)
      · obtain ⟨-, ht, -⟩ := ih₂ hwf.default_right hcap e he hev hg hs
          (fun h => hX ((hL _).mpr (Or.inr (Or.inr (Or.inl h)))))
        exact absurd ht (branchWf_not_terminated ρ₂ hb₂)
    · simp only [List.mem_singleton] at he; subst he
      obtain ⟨h₁, h₂⟩ := (default_fallthrough_iff hb₁ hb₂ hwf.drf.1 hwf.dsf.1 hcap).mp hg
      obtain ⟨hg', ht, hs'⟩ := helper hd hown (Or.inl hwd) (ih_d hwf.default_arm hcap) hs
        (fun h => hX ((hL _).mpr (Or.inr (Or.inr (Or.inr h)))))
      refine ⟨hg', ?_, hs'⟩
      rw [terminated]; exact ⟨h₁, h₂, ht⟩
  | @seq _ ρ₁ ρ₂ _ _ _ _ _ _ _ _ _ _ _ _ h₂ hown _ hL ih₁ ih₂ =>
    intro hwf hcap e he hev hg hs hX
    obtain ⟨hg', ht₁, hs₁⟩ := ih₁ hwf.seq_left hcap e he hev hg hs (fun h => hX ((hL _).mpr (Or.inl h)))
    obtain ⟨-, ht₂, hs₂⟩ := helper h₂ hown (Or.inl hwf.seq_choices.2) (ih₂ hwf.seq_right hcap) hs₁
      (fun h => hX ((hL _).mpr (Or.inr h)))
    refine ⟨hg', ?_, hs₂⟩
    rw [terminated]; exact ⟨ht₁, ht₂⟩
  | @seq_skipL _ ρ₁ ρ₂ _ _ _ _ _ hsk _ ih₂ =>
    intro hwf hcap e he hev hg hs hX
    obtain ⟨hg', ht₂, hs₂⟩ := ih₂ hwf.seq_right hcap e he hev hg hs hX
    refine ⟨hg', ?_, hs₂⟩
    rw [terminated]; exact ⟨Proc.isSkip_terminated _ hsk, ht₂⟩
  | @seq_skipR _ ρ₁ ρ₂ _ _ _ _ _ hsk _ ih₁ =>
    intro hwf hcap e he hev hg hs hX
    obtain ⟨hg', ht₁, hs₁⟩ := ih₁ hwf.seq_left hcap e he hev hg hs hX
    refine ⟨hg', ?_, hs₁⟩
    rw [terminated]; exact ⟨ht₁, Proc.isSkip_terminated _ hsk⟩
  | seq_rvar => intro hwf; exact (show False from hwf.recG.2).elim
  | @mu _ y ρ _ _ _ _ _ _ ih =>
    intro hwf hcap e he hev hg hs hX
    obtain ⟨-, ht, hs'⟩ := ih hwf.mu_body hcap e he hev hg hs hX
    refine ⟨trivial, ?_, hs'⟩
    rw [terminated]; exact ht

/-- **A silent path out of a located term goes through its exit.** -/
theorem Located.silent_terminated {G : Ccfg} {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView}
    {X : ℕ} {env ρ ℓᵢ ℓₒ g E L} (h : Located G env ρ ℓᵢ ℓₒ g E L) (hown : G.Owns ℓᵢ E)
    (hwf : OpenWf (fun c => γ.lookup c = none) ρ)
    (hcap : ∀ c q, γ.lookup c = some q → q.length ≤ N c)
    (hs : Ccfg.Silent G ℓᵢ X σ γ) (hX : ¬ L X) :
    guardHolds σ γ g ∧ terminated N σ γ ρ ∧ Ccfg.Silent G ℓₒ X σ γ := by
  rcases hs.via with rfl | ⟨e, he, hsrc, hev, hg, hs'⟩
  · rcases h.start_mem hwf.choices with hst | ⟨hsk, rfl, rfl, -⟩
    · exact absurd hst hX
    · exact ⟨trivial, Proc.isSkip_terminated _ hsk, .refl⟩
  · exact h.silent_terminated_via hwf hcap e (hown e he hsrc) hev hg hs' hX

-- ───────────────────────────────────────────────────────────────────
-- Backward simulation
-- ───────────────────────────────────────────────────────────────────

/-- Where a residual sits after a step: located at `ℓ'` (exactly and within the
    footprint, or skip-like at the exit), or a bare loop variable whose head
    is `ℓ'`. -/
def Residual (G : Ccfg) (env : LoopEnv) (ρ' : Proc) (ℓ' ℓₒ : ℕ) (L : ℕ → Prop) : Prop :=
  (∃ E' L', Located G env ρ' ℓ' ℓₒ none E' L' ∧ (∀ ℓ, L' ℓ → L ℓ) ∧
    ((G.Owns ℓ' E' ∧ L' ℓ') ∨ (ℓ' = ℓₒ ∧ ρ'.isSkip = true ∧ E' = []))) ∨
  (∃ z, ρ' = .rvar z ∧ env z = some ℓ')

theorem Residual.mono {G env ρ' ℓ' ℓₒ} {L L₂ : ℕ → Prop} (hsub : ∀ ℓ, L ℓ → L₂ ℓ)
    (h : Residual G env ρ' ℓ' ℓₒ L) : Residual G env ρ' ℓ' ℓₒ L₂ := by
  rcases h with ⟨E', L', hloc, hL, hres⟩ | h
  · exact Or.inl ⟨E', L', hloc, fun ℓ hℓ => hsub ℓ (hL ℓ hℓ), hres⟩
  · exact Or.inr h

/-- A residual of a closed term is located. -/
theorem Residual.closed {G ρ' ℓ' ℓₒ L} (h : Residual G (fun _ => none) ρ' ℓ' ℓₒ L) :
    ∃ E' L', Located G (fun _ => none) ρ' ℓ' ℓₒ none E' L' ∧ (∀ ℓ, L' ℓ → L ℓ) ∧
      ((G.Owns ℓ' E' ∧ L' ℓ') ∨ (ℓ' = ℓₒ ∧ ρ'.isSkip = true ∧ E' = [])) := by
  rcases h with h | ⟨z, _, hz⟩
  · exact h
  · simp at hz

/-- **Backward simulation, by the first edge.** A run-once step of the graph
    through an edge of a located term is a local step of the term with the same
    event and effect, whose residual is located at the target; or the term is
    terminated, its guard holds, and the step is one from its exit. -/
theorem Located.bwd {G : Ccfg} {envF : FnEnv} {N : ChanId → ℕ} {σ σ' : LocalStore}
    {γ γ' : ChanView} {ℓ' : ℕ} {l' : LocalLabel} :
    ∀ {env ρ ℓᵢ ℓₒ g E L}, Located G env ρ ℓᵢ ℓₒ g E L →
      (G.Owns ℓᵢ E ∨ branchWf ρ) →
      OpenWf (fun c => γ.lookup c = none) ρ →
      (∀ c q, γ.lookup c = some q → q.length ≤ N c) →
      ∀ e ∈ E, Ccfg.StepVia G envF N e σ γ l' ⟨ℓ', σ', γ'⟩ →
      guardHolds σ γ g ∧
        ((∃ ρ' l, LocalTr envF N ⟨ρ, σ, γ⟩ l ⟨ρ', σ', γ'⟩ ∧ l.base = l'.base ∧
            Residual G env ρ' ℓ' ℓₒ L) ∨
          (terminated N σ γ ρ ∧ Ccfg.Step G false envF N ⟨ℓₒ, σ, γ⟩ l' ⟨ℓ', σ', γ'⟩)) := by
  intro env ρ ℓᵢ ℓₒ g E L h
  induction h with
  | skip hne he hL =>
    intro _ _ _ e he hst
    simp only [List.mem_singleton] at he; subst he
    cases hst with
    | eps hev hg hnext => exact ⟨hg, Or.inr ⟨trivial, hnext⟩⟩
    | comp hev => simp at hev
    | send hev => simp at hev
    | loss hev => simp at hev
    | recv hev => simp at hev
  | skip_here _ => intro _ _ _ e he; simp at he
  | @div _ ℓᵢ ℓₒ g ℓ_h L hne hne' he hl hown hL =>
    intro _ _ _ e he hst
    simp only [List.mem_singleton] at he; subst he
    cases hst with
    | comp hev hg =>
      simp only [hangEvt, Option.some.injEq, Evt.comp.injEq] at hev
      obtain ⟨rfl, rfl⟩ := hev
      refine ⟨hg, Or.inl ⟨.div, _, .divStep, by rw [edgeLabel_base]; rfl, Or.inl
        ⟨_, fun ℓ => ℓ = ℓ_h, .div hne' hne' hl hl hown (fun _ => by simp), ?_, Or.inl ⟨hown, rfl⟩⟩⟩⟩
      rintro ℓ rfl; exact (hL _).mpr (Or.inr rfl)
    | send hev => simp [hangEvt] at hev
    | loss hev => simp [hangEvt] at hev
    | recv hev => simp [hangEvt] at hev
    | eps hev => simp at hev
  | rvar => intro _ hwf; exact (show False from hwf.recG).elim
  | @evtPfx_skip _ e₀ ℓᵢ ℓₒ g L hne he hL =>
    intro _ _ _ e he hst
    simp only [List.mem_singleton] at he; subst he
    cases hst with
    | comp hev hg =>
      simp only [Option.some.injEq] at hev; subst hev
      exact ⟨hg, Or.inl ⟨.skip, _, .evtComp, by rw [edgeLabel_base]; rfl, Or.inl
        ⟨[], fun _ => False, .skip_here (fun _ h => h), fun _ h => h.elim, Or.inr ⟨rfl, rfl, rfl⟩⟩⟩⟩
    | send hev hg hq hlt =>
      simp only [Option.some.injEq] at hev; subst hev
      exact ⟨hg, Or.inl ⟨.skip, _, .evtSend hq hlt, by rw [edgeLabel_base]; rfl, Or.inl
        ⟨[], fun _ => False, .skip_here (fun _ h => h), fun _ h => h.elim, Or.inr ⟨rfl, rfl, rfl⟩⟩⟩⟩
    | loss hev hg hq hfull =>
      simp only [Option.some.injEq] at hev; subst hev
      exact ⟨hg, Or.inl ⟨.skip, _, .evtLoss hq hfull, by rw [edgeLabel_base]; rfl, Or.inl
        ⟨[], fun _ => False, .skip_here (fun _ h => h), fun _ h => h.elim, Or.inr ⟨rfl, rfl, rfl⟩⟩⟩⟩
    | recv hev hg hq =>
      simp only [Option.some.injEq] at hev; subst hev
      exact ⟨hg, Or.inl ⟨.skip, _, .evtRecv hq, by rw [edgeLabel_base]; rfl, Or.inl
        ⟨[], fun _ => False, .skip_here (fun _ h => h), fun _ h => h.elim, Or.inr ⟨rfl, rfl, rfl⟩⟩⟩⟩
    | eps hev => simp at hev
  | @evtPfx_rvar _ e₀ y ℓᵢ ℓₒ g ℓ_h L hne hy he hL =>
    intro _ _ _ e he hst
    simp only [List.mem_singleton] at he; subst he
    cases hst with
    | comp hev hg =>
      simp only [Option.some.injEq] at hev; subst hev
      exact ⟨hg, Or.inl ⟨_, _, .evtComp, by rw [edgeLabel_base]; rfl, Or.inr ⟨y, rfl, hy⟩⟩⟩
    | send hev hg hq hlt =>
      simp only [Option.some.injEq] at hev; subst hev
      exact ⟨hg, Or.inl ⟨_, _, .evtSend hq hlt, by rw [edgeLabel_base]; rfl, Or.inr ⟨y, rfl, hy⟩⟩⟩
    | loss hev hg hq hfull =>
      simp only [Option.some.injEq] at hev; subst hev
      exact ⟨hg, Or.inl ⟨_, _, .evtLoss hq hfull, by rw [edgeLabel_base]; rfl, Or.inr ⟨y, rfl, hy⟩⟩⟩
    | recv hev hg hq =>
      simp only [Option.some.injEq] at hev; subst hev
      exact ⟨hg, Or.inl ⟨_, _, .evtRecv hq, by rw [edgeLabel_base]; rfl, Or.inr ⟨y, rfl, hy⟩⟩⟩
    | eps hev => simp at hev
  | @evtPfx env e₀ k ℓᵢ ℓₒ g ℓ'' E' L L' hne he hk hown hL =>
    intro _ hwf _ e he hst
    simp only [List.mem_singleton] at he; subst he
    have hwfk : choicesWf k := hwf.choices.elim id id
    have hres : Residual G env k ℓ'' ℓₒ L := by
      rcases hk.start_mem (Or.inl hwfk) with hst' | ⟨hsk, rfl, -, rfl⟩
      · exact Or.inl ⟨E', L', hk, fun ℓ hℓ => (hL _).mpr (Or.inr hℓ), Or.inl ⟨hown, hst'⟩⟩
      · exact Or.inl ⟨_, L', hk, fun ℓ hℓ => (hL _).mpr (Or.inr hℓ), Or.inr ⟨rfl, hsk, rfl⟩⟩
    cases hst with
    | comp hev hg =>
      simp only [Option.some.injEq] at hev; subst hev
      exact ⟨hg, Or.inl ⟨_, _, .evtComp, by rw [edgeLabel_base]; rfl, hres⟩⟩
    | send hev hg hq hlt =>
      simp only [Option.some.injEq] at hev; subst hev
      exact ⟨hg, Or.inl ⟨_, _, .evtSend hq hlt, by rw [edgeLabel_base]; rfl, hres⟩⟩
    | loss hev hg hq hfull =>
      simp only [Option.some.injEq] at hev; subst hev
      exact ⟨hg, Or.inl ⟨_, _, .evtLoss hq hfull, by rw [edgeLabel_base]; rfl, hres⟩⟩
    | recv hev hg hq =>
      simp only [Option.some.injEq] at hev; subst hev
      exact ⟨hg, Or.inl ⟨_, _, .evtRecv hq, by rw [edgeLabel_base]; rfl, hres⟩⟩
    | eps hev => simp at hev
  | @eps _ ρ ℓᵢ ℓₒ g ℓ'' E' L L' hne he hk hown hL ih =>
    intro _ hwf hcap e he hst
    simp only [List.mem_singleton] at he; subst he
    cases hst with
    | eps hev hg hnext =>
      obtain ⟨e', he', hsrc, hvia⟩ := hnext.via
      obtain ⟨-, hres⟩ := ih (Or.inl hown) hwf hcap e' (hown e' he' hsrc) hvia
      refine ⟨hg, ?_⟩
      rcases hres with ⟨ρ', l, hstep, hb, hr⟩ | ⟨ht, hstep⟩
      · exact Or.inl ⟨ρ', l, hstep, hb, hr.mono (fun ℓ hℓ => (hL _).mpr (Or.inr hℓ))⟩
      · exact Or.inr ⟨ht, hstep⟩
    | comp hev => simp at hev
    | send hev => simp at hev
    | loss hev => simp at hev
    | recv hev => simp at hev
  | @guard _ b ρ _ _ g _ _ _ ih =>
    intro hexact hwf hcap e he hst
    obtain ⟨hpg, hres⟩ := ih hexact hwf.guard_body hcap e he hst
    obtain ⟨hg, hb⟩ := (guardHolds_pendGuard g b).mp hpg
    refine ⟨hg, ?_⟩
    rcases hres with ⟨ρ', l, hstep, hbase, hr⟩ | ⟨ht, hstep⟩
    · exact Or.inl ⟨ρ', gmerge b l, .guardT hb hstep, by rw [gmerge_base]; exact hbase, hr⟩
    · refine Or.inr ⟨?_, hstep⟩
      rw [terminated]; exact ⟨hb, ht⟩
  | @extChoice _ ρ₁ ρ₂ _ _ _ _ _ _ _ _ _ _ hL ih₁ ih₂ =>
    intro _ hwf hcap e he hst
    have hb : branchWf ρ₁ ∧ branchWf ρ₂ := hwf.choices.elim (fun h => ⟨h.1, h.2.1⟩) id
    rcases List.mem_append.mp he with he | he
    · obtain ⟨hg, hres⟩ := ih₁ (Or.inr hb.1) hwf.choice_left hcap e he hst
      refine ⟨hg, ?_⟩
      rcases hres with ⟨ρ', l, hstep, hbase, hr⟩ | ⟨ht, -⟩
      · exact Or.inl ⟨ρ', l, .extL hstep, hbase, hr.mono (fun ℓ hℓ => (hL _).mpr (Or.inl hℓ))⟩
      · exact absurd ht (branchWf_not_terminated ρ₁ hb.1)
    · obtain ⟨hg, hres⟩ := ih₂ (Or.inr hb.2) hwf.choice_right hcap e he hst
      refine ⟨hg, ?_⟩
      rcases hres with ⟨ρ', l, hstep, hbase, hr⟩ | ⟨ht, -⟩
      · exact Or.inl ⟨ρ', l, .extR hstep, hbase, hr.mono (fun ℓ hℓ => (hL _).mpr (Or.inr hℓ))⟩
      · exact absurd ht (branchWf_not_terminated ρ₂ hb.2)
  | @default_skip _ ρ₁ ρ₂ _ _ g _ _ _ _ _ _ _ _ _ hL ih₁ ih₂ =>
    intro _ hwf hcap e he hst
    obtain ⟨hb₁, hb₂, -, -⟩ := hwf.default_choices
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨hg, hres⟩ := ih₁ (Or.inr hb₁) hwf.default_left hcap e he hst
        refine ⟨hg, ?_⟩
        rcases hres with ⟨ρ', l, hstep, hbase, hr⟩ | ⟨ht, -⟩
        · exact Or.inl ⟨ρ', l, .extDefaultL hstep, hbase,
            hr.mono (fun ℓ hℓ => (hL _).mpr (Or.inr (Or.inl hℓ)))⟩
        · exact absurd ht (branchWf_not_terminated ρ₁ hb₁)
      · obtain ⟨hg, hres⟩ := ih₂ (Or.inr hb₂) hwf.default_right hcap e he hst
        refine ⟨hg, ?_⟩
        rcases hres with ⟨ρ', l, hstep, hbase, hr⟩ | ⟨ht, -⟩
        · exact Or.inl ⟨ρ', l, .extDefaultR hstep, hbase,
            hr.mono (fun ℓ hℓ => (hL _).mpr (Or.inr (Or.inr hℓ)))⟩
        · exact absurd ht (branchWf_not_terminated ρ₂ hb₂)
    · simp only [List.mem_singleton] at he; subst he
      cases hst with
      | eps hev hg hnext =>
        obtain ⟨hg', hd⟩ := (guardHolds_pendGuard g _).mp hg
        obtain ⟨h₁, h₂⟩ := (default_fallthrough_iff hb₁ hb₂ hwf.drf.1 hwf.dsf.1 hcap).mp hd
        refine ⟨hg', Or.inr ⟨?_, hnext⟩⟩
        rw [terminated]; exact ⟨h₁, h₂, trivial⟩
      | comp hev => simp at hev
      | send hev => simp at hev
      | loss hev => simp at hev
      | recv hev => simp at hev
  | @default _ ρ₁ ρ₂ ρ_d _ _ g _ _ _ _ _ _ _ _ _ _ _ _ hd hown hL ih₁ ih₂ ih_d =>
    intro _ hwf hcap e he hst
    obtain ⟨hb₁, hb₂, -, hwd⟩ := hwf.default_choices
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨hg, hres⟩ := ih₁ (Or.inr hb₁) hwf.default_left hcap e he hst
        refine ⟨hg, ?_⟩
        rcases hres with ⟨ρ', l, hstep, hbase, hr⟩ | ⟨ht, -⟩
        · exact Or.inl ⟨ρ', l, .extDefaultL hstep, hbase,
            hr.mono (fun ℓ hℓ => (hL _).mpr (Or.inr (Or.inl hℓ)))⟩
        · exact absurd ht (branchWf_not_terminated ρ₁ hb₁)
      · obtain ⟨hg, hres⟩ := ih₂ (Or.inr hb₂) hwf.default_right hcap e he hst
        refine ⟨hg, ?_⟩
        rcases hres with ⟨ρ', l, hstep, hbase, hr⟩ | ⟨ht, -⟩
        · exact Or.inl ⟨ρ', l, .extDefaultR hstep, hbase,
            hr.mono (fun ℓ hℓ => (hL _).mpr (Or.inr (Or.inr (Or.inl hℓ))))⟩
        · exact absurd ht (branchWf_not_terminated ρ₂ hb₂)
    · simp only [List.mem_singleton] at he; subst he
      cases hst with
      | eps hev hg hnext =>
        obtain ⟨h₁, h₂⟩ := (default_fallthrough_iff hb₁ hb₂ hwf.drf.1 hwf.dsf.1 hcap).mp hg
        obtain ⟨e', he', hsrc, hvia⟩ := hnext.via
        obtain ⟨hg', hres⟩ := ih_d (Or.inl hown) hwf.default_arm hcap e' (hown e' he' hsrc) hvia
        refine ⟨hg', ?_⟩
        rcases hres with ⟨ρ', l, hstep, hbase, hr⟩ | ⟨ht, hstep⟩
        · exact Or.inl ⟨ρ', l, .extDefault h₁ h₂ hstep, hbase,
            hr.mono (fun ℓ hℓ => (hL _).mpr (Or.inr (Or.inr (Or.inr hℓ))))⟩
        · refine Or.inr ⟨?_, hstep⟩
          rw [terminated]; exact ⟨h₁, h₂, ht⟩
      | comp hev => simp at hev
      | send hev => simp at hev
      | loss hev => simp at hev
      | recv hev => simp at hev
  | @seq _ ρ₁ ρ₂ ℓᵢ ℓₒ g ℓₘ E₁ E₂ L₁ L₂ L hne hne' h₁ h₂ hown hexit hL ih₁ ih₂ =>
    intro hexact hwf hcap e he hst
    have hown₁ : G.Owns ℓᵢ E₁ := hexact.elim id (fun h => h.elim)
    obtain ⟨hg, hres⟩ := ih₁ (Or.inl hown₁) hwf.seq_left hcap e he hst
    refine ⟨hg, ?_⟩
    rcases hres with ⟨ρ₁', l, hstep, hbase, hr⟩ | ⟨ht₁, hstep_m⟩
    · refine Or.inl ⟨.seq ρ₁' ρ₂, l, .seqStep hstep, hbase, ?_⟩
      rcases hr with ⟨E', L', hloc', hsub, hres'⟩ | ⟨z, rfl, -⟩
      · rcases hres' with ⟨hown', hL'⟩ | ⟨rfl, hsk, rfl⟩
        · have hne₁ : ℓ' ≠ ℓₘ := fun h => h₁.exit_not_mem (h ▸ hsub ℓ' hL')
          refine Or.inl ⟨E', fun ℓ => L' ℓ ∨ L₂ ℓ,
            .seq hne₁ hne' hloc' h₂ hown (fun h => hexit (hsub _ h)) (fun _ => Iff.rfl), ?_,
            Or.inl ⟨hown', Or.inl hL'⟩⟩
          intro ℓ hℓ
          rcases hℓ with hℓ | hℓ
          · exact (hL _).mpr (Or.inl (hsub ℓ hℓ))
          · exact (hL _).mpr (Or.inr hℓ)
        · refine Or.inl ⟨E₂, L₂, .seq_skipL hsk h₂, fun ℓ hℓ => (hL _).mpr (Or.inr hℓ),
            Or.inl ⟨hown, ?_⟩⟩
          rcases h₂.start_mem (Or.inl hwf.seq_choices.2) with h | ⟨-, h, -⟩
          · exact h
          · exact absurd h hne'
      · -- a closed left operand has no variable residual
        have hcl : (Proc.rvar z).closed :=
          (localWf_preserved hstep hwf.tail.1 hwf.guarded.1 hwf.mus.1
            (Or.inl hwf.seq_choices.1)).1
        exact (show False from hcl).elim
    · obtain ⟨e', he', hsrc, hvia⟩ := hstep_m.via
      obtain ⟨-, hres₂⟩ := ih₂ (Or.inl hown) hwf.seq_right hcap e' (hown e' he' hsrc) hvia
      rcases hres₂ with ⟨ρ₂', l, hstep₂, hbase, hr⟩ | ⟨ht₂, hstep_o⟩
      · exact Or.inl ⟨ρ₂', l, .seqTerm ht₁ hstep₂, hbase,
          hr.mono (fun ℓ hℓ => (hL _).mpr (Or.inr hℓ))⟩
      · refine Or.inr ⟨?_, hstep_o⟩
        rw [terminated]; exact ⟨ht₁, ht₂⟩
  | @seq_skipL _ ρ₁ ρ₂ ℓᵢ ℓₒ g E₂ L₂ hsk h₂ ih₂ =>
    intro hexact hwf hcap e he hst
    have hown : G.Owns ℓᵢ E₂ := hexact.elim id (fun h => h.elim)
    obtain ⟨hg, hres₂⟩ := ih₂ (Or.inl hown) hwf.seq_right hcap e he hst
    refine ⟨hg, ?_⟩
    have ht₁ : terminated N σ γ ρ₁ := Proc.isSkip_terminated _ hsk
    rcases hres₂ with ⟨ρ₂', l, hstep₂, hbase, hr⟩ | ⟨ht₂, hstep_o⟩
    · exact Or.inl ⟨ρ₂', l, .seqTerm ht₁ hstep₂, hbase, hr⟩
    · refine Or.inr ⟨?_, hstep_o⟩
      rw [terminated]; exact ⟨ht₁, ht₂⟩
  | @seq_skipR _ ρ₁ ρ₂ ℓᵢ ℓₒ g E₁ L₁ hsk h₁ ih₁ =>
    intro hexact hwf hcap e he hst
    have hown₁ : G.Owns ℓᵢ E₁ := hexact.elim id (fun h => h.elim)
    obtain ⟨hg, hres⟩ := ih₁ (Or.inl hown₁) hwf.seq_left hcap e he hst
    refine ⟨hg, ?_⟩
    rcases hres with ⟨ρ₁', l, hstep, hbase, hr⟩ | ⟨ht₁, hstep_o⟩
    · refine Or.inl ⟨.seq ρ₁' ρ₂, l, .seqStep hstep, hbase, ?_⟩
      rcases hr with ⟨E', L', hloc', hsub, hres'⟩ | ⟨z, rfl, -⟩
      · rcases hres' with ⟨hown', hL'⟩ | ⟨rfl, hsk', rfl⟩
        · exact Or.inl ⟨E', L', .seq_skipR hsk hloc', hsub, Or.inl ⟨hown', hL'⟩⟩
        · exact Or.inl ⟨[], L', .seq_skipR hsk hloc', hsub,
            Or.inr ⟨rfl, by simp [Proc.isSkip, hsk, hsk'], rfl⟩⟩
      · have hcl : (Proc.rvar z).closed :=
          (localWf_preserved hstep hwf.tail.1 hwf.guarded.1 hwf.mus.1
            (Or.inl hwf.seq_choices.1)).1
        exact (show False from hcl).elim
    · refine Or.inr ⟨?_, hstep_o⟩
      rw [terminated]; exact ⟨ht₁, Proc.isSkip_terminated _ hsk⟩
  | seq_rvar => intro _ hwf; exact (show False from hwf.recG.2).elim
  | @mu env y ρ₀ ℓᵢ ℓₒ E L hne h ih =>
    intro hexact hwf hcap e he hst
    have hown : G.Owns ℓᵢ E := hexact.elim id (fun h => h.elim)
    have hwfb := hwf.mu_body
    obtain ⟨-, hres⟩ := ih (Or.inl hown) hwfb hcap e he hst
    refine ⟨trivial, ?_⟩
    rcases hres with ⟨ρ₀', l, hstep, hbase, hr⟩ | ⟨ht, hstep⟩
    · have hstep' : LocalTr envF N ⟨substProc y (.mu y ρ₀) ρ₀, σ, γ⟩ l
          ⟨substProc y (.mu y ρ₀) ρ₀', σ', γ'⟩ :=
        localTr_subst_exact hstep hwfb.recG hwfb.guarded hwfb.mus hwfb.choices
      refine Or.inl ⟨_, l, .muUnfold hstep', hbase, ?_⟩
      have hmu : ∀ env', Located G env' (.mu y ρ₀) ℓᵢ ℓₒ none E L :=
        fun env' => (Located.mu hne h).env_any hwf.mu_closed
      have htail' : ρ₀'.tailRec := tailRec_localTr hstep hwfb.tail hwfb.guarded hwfb.mus hwfb.choices
      rcases hr with ⟨E', L', hloc', hsub, hres'⟩ | ⟨z, rfl, hz⟩
      · obtain ⟨L'', hloc'', hup, hdown⟩ := Located.subst hmu hown hloc' htail'
        refine Or.inl ⟨E', L'', hloc'', ?_, ?_⟩
        · intro ℓ hℓ
          rcases hdown ℓ hℓ with hh | hh
          · exact hsub ℓ hh
          · exact hh
        · rcases hres' with ⟨hown', hL'⟩ | ⟨rfl, hsk, rfl⟩
          · exact Or.inl ⟨hown', hup _ hL'⟩
          · exact Or.inr ⟨rfl, by rw [substProc_closed_id (Proc.isSkip_closed _ hsk)]; exact hsk, rfl⟩
      · by_cases hzy : y = z
        · subst hzy
          simp only [LoopEnv.bind, if_true, Option.some.injEq] at hz
          subst hz
          simp only [substProc, beq_self_eq_true, if_true]
          refine Or.inl ⟨E, L, Located.mu hne h, fun _ h => h, Or.inl ⟨hown, ?_⟩⟩
          rcases (Located.mu hne h).start_mem hwf.choices with hst' | ⟨h', -⟩
          · exact hst'
          · simp [Proc.isSkip] at h'
        · have hz' : ¬ (y == z) := by simpa [beq_iff_eq] using hzy
          simp only [substProc, hz']
          simp only [LoopEnv.bind, if_neg (Ne.symm hzy)] at hz
          exact Or.inr ⟨z, rfl, hz⟩
    · refine Or.inr ⟨?_, hstep⟩
      rw [terminated]; exact ht

end CoreFi
