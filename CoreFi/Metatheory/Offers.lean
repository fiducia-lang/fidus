module

public import CoreFi.Metatheory.SubjectReduction
public import CoreFi.SyncOffers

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
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, h => by
      rw [substProc, mentions] at h
      rw [mentions]
      rcases h with h | h | h
      · exact (mentions_substProc ρ₁ h).imp_right Or.inl
      · exact (mentions_substProc ρ₂ h).imp_right (Or.inr ∘ Or.inl)
      · exact (mentions_substProc ρ_d h).imp_right (Or.inr ∘ Or.inr)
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
  | extDefaultL _ ih => exact fun hc => by rw [mentions]; exact Or.inl (ih hc)
  | extDefaultR _ ih =>
      exact fun hc => by rw [mentions]; exact Or.inr (Or.inl (ih hc))
  | extDefault _ _ _ ih =>
      exact fun hc => by rw [mentions]; exact Or.inr (Or.inr (ih hc))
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

-- ───────────────────────────────────────────────────────────────────
-- Sync offers: the DF runtime invariant survives a rendezvous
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
      exact ih hc hg hm (Or.inr (hw.elim (fun h => h.elim) id))
  | extL _ ih =>
      intro hc hg hm hw
      exact ih hc.1 hg.1 hm.1 (Or.inr (hw.elim (fun h => h.1) (fun h => h.1)))
  | extR _ ih =>
      intro hc hg hm hw
      exact ih hc.2 hg.2 hm.2 (Or.inr (hw.elim (fun h => h.2.1) (fun h => h.2)))
  | extDefaultL _ ih =>
      intro hc hg hm hw
      exact ih hc.1 hg.1 hm.1 (Or.inr (hw.elim (fun h => h.1) (fun h => h.elim)))
  | extDefaultR _ ih =>
      intro hc hg hm hw
      exact ih hc.2.1 hg.2.1 hm.2.1 (Or.inr (hw.elim (fun h => h.2.1) (fun h => h.elim)))
  | extDefault _ _ _ ih =>
      intro hc hg hm hw
      exact ih hc.2.2 hg.2.2 hm.2.2 (Or.inl (hw.elim (fun h => h.2.2.2) (fun h => h.elim)))
  | seqStep _ ih =>
      intro hc hg hm hw
      have hw' := hw.elim id (fun h => h.elim)
      obtain ⟨hc', hg', hm', hcw'⟩ := ih hc.1 hg.1 hm.1 (Or.inl hw'.1)
      exact ⟨⟨hc', hc.2⟩, ⟨hg', hg.2⟩, ⟨hm', hm.2⟩, ⟨hcw', hw'.2⟩⟩
  | seqTerm _ _ ih =>
      intro hc hg hm hw
      have hw' := hw.elim id (fun h => h.elim)
      exact ih hc.2 hg.2 hm.2 (Or.inl hw'.2)
  | @muUnfold y ρ _ _ _ _ _ _ ih =>
      intro hc hg hm hw
      have hw' : choicesWf (Proc.mu y ρ) := hw.elim id (fun h => h.elim)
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
      exact ih hc hg hm (Or.inr (hw.elim (fun h => h.elim) id))
  | extL _ ih =>
      intro hc hg hm hw
      exact ih hc.1 hg.1 hm.1 (Or.inr (hw.elim (fun h => h.1) (fun h => h.1)))
  | extR _ ih =>
      intro hc hg hm hw
      exact ih hc.2 hg.2 hm.2 (Or.inr (hw.elim (fun h => h.2.1) (fun h => h.2)))
  | extDefaultL _ ih =>
      intro hc hg hm hw
      exact ih hc.1 hg.1 hm.1 (Or.inr (hw.elim (fun h => h.1) (fun h => h.elim)))
  | extDefaultR _ ih =>
      intro hc hg hm hw
      exact ih hc.2.1 hg.2.1 hm.2.1 (Or.inr (hw.elim (fun h => h.2.1) (fun h => h.elim)))
  | extDefault _ _ _ ih =>
      intro hc hg hm hw
      exact ih hc.2.2 hg.2.2 hm.2.2 (Or.inl (hw.elim (fun h => h.2.2.2) (fun h => h.elim)))
  | seqStep _ ih =>
      intro hc hg hm hw
      have hw' := hw.elim id (fun h => h.elim)
      obtain ⟨hc', hg', hm', hcw'⟩ := ih hc.1 hg.1 hm.1 (Or.inl hw'.1)
      exact ⟨⟨hc', hc.2⟩, ⟨hg', hg.2⟩, ⟨hm', hm.2⟩, ⟨hcw', hw'.2⟩⟩
  | seqTerm _ _ ih =>
      intro hc hg hm hw
      have hw' := hw.elim id (fun h => h.elim)
      exact ih hc.2 hg.2 hm.2 (Or.inl hw'.2)
  | @muUnfold y ρ _ _ _ _ _ _ ih =>
      intro hc hg hm hw
      have hw' : choicesWf (Proc.mu y ρ) := hw.elim id (fun h => h.elim)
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
  | extDefaultL _ ih => exact fun hc => Or.inl (ih hc)
  | extDefaultR _ ih => exact fun hc => Or.inr (Or.inl (ih hc))
  | extDefault _ _ _ ih => exact fun hc => Or.inr (Or.inr (ih hc))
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
  | extDefaultL _ ih => exact fun hc => Or.inl (ih hc)
  | extDefaultR _ ih => exact fun hc => Or.inr (Or.inl (ih hc))
  | extDefault _ _ _ ih => exact fun hc => Or.inr (Or.inr (ih hc))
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

end CoreFi
