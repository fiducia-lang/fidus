module

public import CoreFi.Metatheory.SubjectReduction
public import CoreFi.SyncOffers
public import CoreFi.WaitsOn

/-!
# Offers leave residuals, and channel mentions along steps

What a local step or an offer keeps of a term, beside the bundle
(`SubjectReduction.lean`):

* **An offer leaves a residual.** `EvtOffer.residual`: what is proved of
  `Proc.Residual` holds across an offer, as across a step. In particular
  firing a send or a receive offer yields a `LocalWf` continuation
  (`Proc.Residual.localWf`).
* **Mentions only shrink.** `Proc.Residual.mentions_back`: an event the
  residual mentions, the term mentions (`mentions_substProc` for the μ-unfold
  case). So a residual sends and receives only on channels its body does.

Both are about one term, with no global configuration; the invariants of the
glts (`DeadlockFree.lean`) are built from them.
-/

@[expose] public section

namespace CoreFi

-- ───────────────────────────────────────────────────────────────────
-- Channel mentions: substitution and backwards preservation
-- ───────────────────────────────────────────────────────────────────

/-- Mentions of a substituted term come from the term or the substituend
    (generic in the event predicate `P` — substitution rewrites no events). -/
theorem mentions_substProc {P : Evt → Prop} {x : Var} {A : Proc} :
    ∀ ρ : Proc, mentions P (substProc x A ρ) → mentions P A ∨ mentions P ρ
  | .skip, h => by rw [substProc, mentions] at h; exact h.elim
  | .div, h => by rw [substProc, mentions] at h; exact h.elim
  | .rvar y, h => by
      rw [substProc] at h
      by_cases hxy : x == y
      · rw [ite_eq_left hxy] at h; exact Or.inl h
      · rw [ite_eq_right hxy, mentions] at h; exact h.elim
  | .seq ρ₁ ρ₂, h => by
      rw [substProc, mentions] at h
      rw [mentions]
      rcases h with h | h
      · exact (mentions_substProc ρ₁ h).imp_right Or.inl
      · exact (mentions_substProc ρ₂ h).imp_right Or.inr
  | .evtPfx e k, h => by
      rw [substProc, mentions] at h
      rw [mentions]
      rcases h with h | h
      · exact Or.inr (Or.inl h)
      · exact (mentions_substProc k h).imp_right Or.inr
  | .guard b ρ, h => by
      rw [substProc, mentions] at h
      rw [mentions]
      exact mentions_substProc ρ h
  | .extChoice ρ₁ ρ₂, h => by
      rw [substProc, mentions] at h
      rw [mentions]
      rcases h with h | h
      · exact (mentions_substProc ρ₁ h).imp_right Or.inl
      · exact (mentions_substProc ρ₂ h).imp_right Or.inr
  | .mu y ρ, h => by
      rw [substProc] at h
      by_cases hxy : x == y
      · rw [ite_eq_left hxy] at h; exact Or.inr h
      · rw [ite_eq_right hxy, mentions] at h
        rw [mentions]
        exact mentions_substProc ρ h

/-- What a step or an offer leaves mentions no more than the term did
    (μ-unfolding duplicates the loop, whose mentions the loop already has) —
    generic in the event predicate `P`. -/
theorem Proc.Residual.mentions_back {P : Evt → Prop} {ρ ρ' : Proc} (h : Proc.Residual ρ ρ') :
    mentions P ρ' → mentions P ρ := by
  induction h with
  | div => exact id
  | pfx => exact Or.inr
  | guard _ ih => exact ih
  | extL _ ih => exact fun hc => Or.inl (ih hc)
  | extR _ ih | seqTerm _ ih => exact fun hc => Or.inr (ih hc)
  | seqStep _ ih => exact Or.imp_left ih
  | @mu x ρ _ _ ih => exact fun hc => (mentions_substProc ρ (ih hc)).elim id id

/-- A local step whose label is a (possibly guarded) send on `c` starts from
    a process that syntactically mentions a send on `c`. -/
theorem localTr_send_mentions {env : FnEnv} {N : ChanId → ℕ} {s s' : LocalState} {l : LocalLabel} {c : ChanId}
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
  | seqStep _ ih => exact Or.inl (ih hbase)
  | seqTerm _ _ ih => exact Or.inr (ih hbase)
  | @muUnfold x ρ _ _ _ _ _ _ _ ih =>
      rcases mentions_substProc ρ (ih hbase) with h | h
      · exact h
      · exact h

/-- Likewise for receives. -/
theorem localTr_recv_mentions {env : FnEnv} {N : ChanId → ℕ} {s s' : LocalState} {l : LocalLabel} {c : ChanId}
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
  | seqStep _ ih => exact Or.inl (ih hbase)
  | seqTerm _ _ ih => exact Or.inr (ih hbase)
  | @muUnfold x ρ _ _ _ _ _ _ _ ih =>
      rcases mentions_substProc ρ (ih hbase) with h | h
      · exact h
      · exact h

-- ───────────────────────────────────────────────────────────────────
-- An offer of any event: structure, substitution, and waiting
-- ───────────────────────────────────────────────────────────────────

section EvtOffers

variable {N : ChanId → ℕ} {fire : Evt → LocalStore → ChanView → LocalStore → Prop}

/-- An offer leaves a residual. -/
theorem EvtOffer.residual {s s' : LocalState} (h : EvtOffer N fire s s') :
    Proc.Residual s.proc s'.proc := by
  induction h with
  | here _ => exact .pfx
  | div _ => exact .div
  | guardT _ _ ih => exact .guard ih
  | extL _ ih => exact .extL ih
  | extR _ ih => exact .extR ih
  | seqStep _ ih => exact .seqStep ih
  | seqTerm _ _ ih => exact .seqTerm ih
  | muUnfold _ ih => exact .mu ih

/-- Substitution commutes with an offer, residual included. -/
theorem EvtOffer.subst_exact {x : Var} {A : Proc} :
    ∀ {s s' : LocalState}, EvtOffer N fire s s' →
      s.proc.recGuarded → s.proc.allMuGuarded → s.proc.musClosed →
      EvtOffer N fire ⟨substProc x A s.proc, s.store, s.view⟩
        ⟨substProc x A s'.proc, s'.store, s'.view⟩ := by
  intro s s' h
  induction h with
  | here hf => intros; exact .here hf
  | div hf => intros; exact .div hf
  | guardT hb _ ih => intro hr hg hm; exact .guardT hb (ih hr hg hm)
  | extL _ ih => intro hr hg hm; exact .extL (ih hr.1 hg.1 hm.1)
  | extR _ ih => intro hr hg hm; exact .extR (ih hr.2 hg.2 hm.2)
  | seqStep _ ih => intro hr hg hm; exact .seqStep (ih hr.1 hg.1 hm.1)
  | seqTerm hterm _ ih =>
    intro hr hg hm
    refine .seqTerm ?_ (ih (hr.right hterm) hg.2 hm.2)
    rw [terminated_subst hr.1]; exact hterm
  | @muUnfold z ρ σ γ s'' hoff _ =>
    intro _ hg hm
    have hcl : (Proc.mu z ρ).closed := hm.1
    have hcl' : s''.proc.closed :=
      (hoff.residual.structure (Proc.closed_substProc hcl hcl)
        (allMuGuarded_subst hg ρ hm.2 hg.2) (musClosed_subst hm ρ hm.2)).1
    show EvtOffer N fire ⟨substProc x A (.mu z ρ), σ, γ⟩ ⟨substProc x A s''.proc, s''.store, s''.view⟩
    rw [substProc_closed_id hcl, substProc_closed_id hcl']
    exact .muUnfold hoff

/-- A term waiting on `c` offers a receive on `c`, of any value. -/
theorem EvtOffer.of_waitsOn {σ : LocalStore} {γ : ChanView} {c : ChanId} (v : Val) :
    ∀ ρ : Proc, ρ.recGuarded → ρ.allMuGuarded → ρ.musClosed → waitsOn N σ γ ρ c →
      ∃ s', EvtOffer N (recvFire c v) ⟨ρ, σ, γ⟩ s'
  | .evtPfx (.recv c' x) _, _, _, _, hw =>
      ⟨_, .here (σ' := storeUpdate σ x v) ⟨x, by rw [show c' = c from hw], rfl⟩⟩
  | .evtPfx (.comp _ _) _, _, _, _, hw | .evtPfx (.send _ _) _, _, _, _, hw => hw.elim
  | .skip, _, _, _, hw | .div, _, _, _, hw => hw.elim
  | .rvar _, hr, _, _, _ => hr.elim
  | .guard _ ρ, hr, hg, hm, hw =>
      let ⟨s', h⟩ := of_waitsOn v ρ hr hg hm hw.2
      ⟨s', .guardT hw.1 h⟩
  | .extChoice ρ₁ ρ₂, hr, hg, hm, hw =>
      hw.elim
        (fun h => let ⟨s', h'⟩ := of_waitsOn v ρ₁ hr.1 hg.1 hm.1 h; ⟨s', .extL h'⟩)
        (fun h => let ⟨s', h'⟩ := of_waitsOn v ρ₂ hr.2 hg.2 hm.2 h; ⟨s', .extR h'⟩)
  | .seq ρ₁ ρ₂, hr, hg, hm, hw =>
      hw.elim
        (fun h => let ⟨⟨_, _, _⟩, h'⟩ := of_waitsOn v ρ₁ hr.1 hg.1 hm.1 h; ⟨_, .seqStep h'⟩)
        (fun ⟨ht, h⟩ => let ⟨s', h'⟩ := of_waitsOn v ρ₂ (hr.right ht) hg.2 hm.2 h; ⟨s', .seqTerm ht h'⟩)
  | .mu y ρ, hr, hg, hm, hw =>
      let ⟨_, h⟩ := of_waitsOn v ρ hr hg.2 hm.2 hw
      ⟨_, .muUnfold (EvtOffer.subst_exact (x := y) (A := .mu y ρ) h hr hg.2 hm.2)⟩

/-- A term offering a receive on `c` waits on `c`. -/
theorem EvtOffer.waitsOn {c : ChanId} {v : Val} {s s' : LocalState}
    (h : EvtOffer N (recvFire c v) s s') : s.proc.recGuarded → waitsOn N s.store s.view s.proc c := by
  induction h with
  | here hf => intro _; obtain ⟨x, rfl, -⟩ := hf; exact rfl
  | div hf => exact (recvFire_not_comp _ _ _ _ _ hf).elim
  | guardT hb _ ih => intro hr; exact ⟨hb, ih hr⟩
  | extL _ ih => intro hr; exact Or.inl (ih hr.1)
  | extR _ ih => intro hr; exact Or.inr (ih hr.2)
  | seqStep _ ih => intro hr; exact Or.inl (ih hr.1)
  | seqTerm ht _ ih => intro hr; exact Or.inr ⟨ht, ih (hr.right ht)⟩
  | @muUnfold y ρ _ _ _ _ ih => intro hr; exact (waitsOn_subst ρ hr).mp (ih (recGuarded_subst ρ hr))

end EvtOffers

end CoreFi
