module

public import CoreFi.Metatheory.SubjectReduction
public import CoreFi.SyncOffers
public import CoreFi.WaitsOn

/-!
# Subject reduction for offers, and channel mentions along steps

What a local step or an offer keeps of a term, beside `localWf_preserved`
(`SubjectReduction.lean`):

* **Mentions only shrink.** `localTr_mentions_back`, `sendOffer_mentions_back`,
  `recvOffer_mentions_back`: an event the target mentions, the source
  mentions (`mentions_substProc` for the μ-unfold case). So a residual sends
  and receives only on channels its body does.
* **The bundle survives an offer.** `localWf_sendOffer'`, `localWf_recvOffer'`:
  firing a send or a receive offer yields a `LocalWf` continuation.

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

/-- Local steps only shrink mentions (μ-unfolding duplicates the loop, whose
    mentions the loop already has) — generic in the event predicate `P`. -/
theorem localTr_mentions_back {env : FnEnv} {N : ChanId → ℕ} {P : Evt → Prop}
    {s s' : LocalState} {l : LocalLabel} (h : LocalTr env N s l s') :
    mentions P s'.proc → mentions P s.proc := by
  induction h with
  | divStep => exact id
  | evtComp => exact fun hc => by rw [mentions]; exact Or.inr hc
  | evtSend _ _ => exact fun hc => by rw [mentions]; exact Or.inr hc
  | evtLoss _ _ => exact fun hc => by rw [mentions]; exact Or.inr hc
  | evtRecv _ => exact fun hc => by rw [mentions]; exact Or.inr hc
  | guardT _ _ ih => exact fun hc => by rw [mentions]; exact ih hc
  | extL _ ih => exact fun hc => by rw [mentions]; exact Or.inl (ih hc)
  | extR _ ih => exact fun hc => by rw [mentions]; exact Or.inr (ih hc)
  | seqStep _ ih =>
      intro hc
      rw [mentions] at hc
      rw [mentions]
      exact hc.imp_left ih
  | seqTerm _ _ ih => exact fun hc => by rw [mentions]; exact Or.inr (ih hc)
  | @muUnfold x ρ _ _ _ _ _ _ _ ih =>
      intro hc
      rcases mentions_substProc ρ (ih hc) with h | h
      · exact h
      · rw [mentions]; exact h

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
-- Sync offers: the `LocalWf` bundle survives an offer
-- ───────────────────────────────────────────────────────────────────

/-- The `LocalWf` bundle survives firing a send offer (offer analogue of
    `localWf_preserved`; the offer constructors have the same structural
    shape as the llts rules, so the induction is identical). -/
theorem localWf_sendOffer {env : FnEnv} {N : ChanId → ℕ}
    {s : LocalState} {c : ChanId} {v : Val} {s' : LocalState}
    (h : SendOffer env N s c v s') :
    s.proc.closed → s.proc.allMuGuarded → s.proc.musClosed →
    (choicesWf s.proc ∨ branchWf s.proc) →
    LocalWf s'.proc := by
  induction h with
  | here =>
      intro hc hg hm hw
      exact ⟨hc, hg, hm, hw.elim id id⟩
  | guardT _ _ ih =>
      intro hc hg hm hw
      exact ih hc hg hm (Or.inr (hw.elim (fun h => h.1) id))
  | extL _ ih =>
      intro hc hg hm hw
      exact ih hc.1 hg.1 hm.1 (Or.inr (hw.elim (fun h => h.1) (fun h => h.1)))
  | extR _ ih =>
      intro hc hg hm hw
      exact ih hc.2 hg.2 hm.2 (Or.inr (hw.elim (fun h => h.2.1) (fun h => h.2)))
  | seqStep _ ih =>
      intro hc hg hm hw
      have hw' := hw.elim id id
      obtain ⟨hc', hg', hm', hcw'⟩ := ih hc.1 hg.1 hm.1 (Or.inl hw'.1)
      exact ⟨⟨hc', hc.2⟩, ⟨hg', hg.2⟩, ⟨hm', hm.2⟩, ⟨hcw', hw'.2⟩⟩
  | seqTerm _ _ ih =>
      intro hc hg hm hw
      have hw' := hw.elim id id
      exact ih hc.2 hg.2 hm.2 (Or.inl hw'.2)
  | @muUnfold y ρ _ _ _ _ _ _ ih =>
      intro hc hg hm hw
      have hw' : choicesWf (Proc.mu y ρ) := hw.elim id id
      exact ih
        (Proc.closed_substProc hc hc)
        (allMuGuarded_subst hg ρ hm.2 hg.2)
        (musClosed_subst hm ρ hm.2)
        (Or.inl (choicesWf_subst hw' hm ρ hm.2 hw'))

/-- `RecvOffer` analogue of `localWf_sendOffer`. -/
theorem localWf_recvOffer {env : FnEnv} {N : ChanId → ℕ}
    {s : LocalState} {c : ChanId} {v : Val} {s' : LocalState}
    (h : RecvOffer env N s c v s') :
    s.proc.closed → s.proc.allMuGuarded → s.proc.musClosed →
    (choicesWf s.proc ∨ branchWf s.proc) →
    LocalWf s'.proc := by
  induction h with
  | here =>
      intro hc hg hm hw
      exact ⟨hc, hg, hm, hw.elim id id⟩
  | guardT _ _ ih =>
      intro hc hg hm hw
      exact ih hc hg hm (Or.inr (hw.elim (fun h => h.1) id))
  | extL _ ih =>
      intro hc hg hm hw
      exact ih hc.1 hg.1 hm.1 (Or.inr (hw.elim (fun h => h.1) (fun h => h.1)))
  | extR _ ih =>
      intro hc hg hm hw
      exact ih hc.2 hg.2 hm.2 (Or.inr (hw.elim (fun h => h.2.1) (fun h => h.2)))
  | seqStep _ ih =>
      intro hc hg hm hw
      have hw' := hw.elim id id
      obtain ⟨hc', hg', hm', hcw'⟩ := ih hc.1 hg.1 hm.1 (Or.inl hw'.1)
      exact ⟨⟨hc', hc.2⟩, ⟨hg', hg.2⟩, ⟨hm', hm.2⟩, ⟨hcw', hw'.2⟩⟩
  | seqTerm _ _ ih =>
      intro hc hg hm hw
      have hw' := hw.elim id id
      exact ih hc.2 hg.2 hm.2 (Or.inl hw'.2)
  | @muUnfold y ρ _ _ _ _ _ _ ih =>
      intro hc hg hm hw
      have hw' : choicesWf (Proc.mu y ρ) := hw.elim id id
      exact ih
        (Proc.closed_substProc hc hc)
        (allMuGuarded_subst hg ρ hm.2 hg.2)
        (musClosed_subst hm ρ hm.2)
        (Or.inl (choicesWf_subst hw' hm ρ hm.2 hw'))

/-- Bundle form, for chaining. -/
theorem localWf_sendOffer' {env : FnEnv} {N : ChanId → ℕ}
    {s : LocalState} {c : ChanId} {v : Val} {s' : LocalState}
    (h : SendOffer env N s c v s') (hΓwf : LocalWf s.proc) : LocalWf s'.proc :=
  localWf_sendOffer h hΓwf.1 hΓwf.2.1 hΓwf.2.2.1 (Or.inl hΓwf.2.2.2)

theorem localWf_recvOffer' {env : FnEnv} {N : ChanId → ℕ}
    {s : LocalState} {c : ChanId} {v : Val} {s' : LocalState}
    (h : RecvOffer env N s c v s') (hΓwf : LocalWf s.proc) : LocalWf s'.proc :=
  localWf_recvOffer h hΓwf.1 hΓwf.2.1 hΓwf.2.2.1 (Or.inl hΓwf.2.2.2)

/-- Firing an offer only shrinks mentions (offer analogue of
    `localTr_mentions_back`). -/
theorem sendOffer_mentions_back {env : FnEnv} {N : ChanId → ℕ} {P : Evt → Prop}
    {s : LocalState} {c : ChanId} {v : Val} {s' : LocalState}
    (h : SendOffer env N s c v s') :
    mentions P s'.proc → mentions P s.proc := by
  induction h with
  | here => exact fun hc => Or.inr hc
  | guardT _ _ ih => exact fun hc => ih hc
  | extL _ ih => exact fun hc => Or.inl (ih hc)
  | extR _ ih => exact fun hc => Or.inr (ih hc)
  | seqStep _ ih =>
      intro hc
      rw [mentions] at hc
      rw [mentions]
      exact hc.imp_left ih
  | seqTerm _ _ ih => exact fun hc => Or.inr (ih hc)
  | @muUnfold x ρ _ _ _ _ _ _ ih =>
      intro hc
      rcases mentions_substProc ρ (ih hc) with h | h
      · exact h
      · exact h

theorem recvOffer_mentions_back {env : FnEnv} {N : ChanId → ℕ} {P : Evt → Prop}
    {s : LocalState} {c : ChanId} {v : Val} {s' : LocalState}
    (h : RecvOffer env N s c v s') :
    mentions P s'.proc → mentions P s.proc := by
  induction h with
  | here => exact fun hc => Or.inr hc
  | guardT _ _ ih => exact fun hc => ih hc
  | extL _ ih => exact fun hc => Or.inl (ih hc)
  | extR _ ih => exact fun hc => Or.inr (ih hc)
  | seqStep _ ih =>
      intro hc
      rw [mentions] at hc
      rw [mentions]
      exact hc.imp_left ih
  | seqTerm _ _ ih => exact fun hc => Or.inr (ih hc)
  | @muUnfold x ρ _ _ _ _ _ _ ih =>
      intro hc
      rcases mentions_substProc ρ (ih hc) with h | h
      · exact h
      · exact h

-- ───────────────────────────────────────────────────────────────────
-- An offer of any event: structure, substitution, and waiting
-- ───────────────────────────────────────────────────────────────────

section EvtOffers

variable {N : ChanId → ℕ} {fire : Evt → LocalStore → ChanView → LocalStore → Prop}

/-- Closed, μ-guarded and μ-closed, across an offer. -/
theorem EvtOffer.structure {s s' : LocalState} (h : EvtOffer N fire s s') :
    s.proc.closed → s.proc.allMuGuarded → s.proc.musClosed →
    s'.proc.closed ∧ s'.proc.allMuGuarded ∧ s'.proc.musClosed := by
  induction h with
  | here => intro hc hg hm; exact ⟨hc, hg, hm⟩
  | guardT _ _ ih => intro hc hg hm; exact ih hc hg hm
  | extL _ ih => intro hc hg hm; exact ih hc.1 hg.1 hm.1
  | extR _ ih => intro hc hg hm; exact ih hc.2 hg.2 hm.2
  | seqStep _ ih =>
      intro hc hg hm
      obtain ⟨hc', hg', hm'⟩ := ih hc.1 hg.1 hm.1
      exact ⟨⟨hc', hc.2⟩, ⟨hg', hg.2⟩, ⟨hm', hm.2⟩⟩
  | seqTerm _ _ ih => intro hc hg hm; exact ih hc.2 hg.2 hm.2
  | @muUnfold y ρ _ _ _ _ ih =>
      intro hc hg hm
      exact ih (Proc.closed_substProc hc hc) (allMuGuarded_subst hg ρ hm.2 hg.2)
        (musClosed_subst hm ρ hm.2)

/-- Substitution commutes with an offer, residual included. -/
theorem EvtOffer.subst_exact {x : Var} {A : Proc} :
    ∀ {s s' : LocalState}, EvtOffer N fire s s' →
      s.proc.recGuarded → s.proc.allMuGuarded → s.proc.musClosed →
      EvtOffer N fire ⟨substProc x A s.proc, s.store, s.view⟩
        ⟨substProc x A s'.proc, s'.store, s'.view⟩ := by
  intro s s' h
  induction h with
  | here hf => intros; exact .here hf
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
      (EvtOffer.structure hoff (Proc.closed_substProc hcl hcl)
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
  | guardT hb _ ih => intro hr; exact ⟨hb, ih hr⟩
  | extL _ ih => intro hr; exact Or.inl (ih hr.1)
  | extR _ ih => intro hr; exact Or.inr (ih hr.2)
  | seqStep _ ih => intro hr; exact Or.inl (ih hr.1)
  | seqTerm ht _ ih => intro hr; exact Or.inr ⟨ht, ih (hr.right ht)⟩
  | @muUnfold y ρ _ _ _ _ ih => intro hr; exact (waitsOn_subst ρ hr).mp (ih (recGuarded_subst ρ hr))

end EvtOffers

end CoreFi
