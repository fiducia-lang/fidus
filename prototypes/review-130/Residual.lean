import CoreFi
open CoreFi

namespace T5

/-- What a step or an offer leaves of a term: the rules' shape, on terms alone. -/
inductive Residual : Proc → Proc → Prop
  | div : Residual .div .div
  | pfx {e k} : Residual (.evtPfx e k) k
  | guard {b ρ ρ'} : Residual ρ ρ' → Residual (.guard b ρ) ρ'
  | extL {ρ₁ ρ₂ ρ'} : Residual ρ₁ ρ' → Residual (.extChoice ρ₁ ρ₂) ρ'
  | extR {ρ₁ ρ₂ ρ'} : Residual ρ₂ ρ' → Residual (.extChoice ρ₁ ρ₂) ρ'
  | seqStep {ρ₁ ρ₁' ρ₂} : Residual ρ₁ ρ₁' → Residual (.seq ρ₁ ρ₂) (.seq ρ₁' ρ₂)
  | seqTerm {ρ₁ ρ₂ ρ'} : Residual ρ₂ ρ' → Residual (.seq ρ₁ ρ₂) ρ'
  | mu {x ρ ρ'} : Residual (substProc x (.mu x ρ) ρ) ρ' → Residual (.mu x ρ) ρ'

-- The three embeddings (LocalTr, and every offer through EvtOffer).
theorem _root_.CoreFi.LocalTr.residual {env : FnEnv} {N : ChanId → ℕ} {s s' : LocalState}
    {l : LocalLabel} (h : LocalTr env N s l s') : Residual s.proc s'.proc := by
  induction h with
  | divStep => exact .div
  | evtComp | evtSend _ _ | evtLoss _ _ | evtRecv _ => exact .pfx
  | guardT _ _ ih => exact .guard ih
  | extL _ ih => exact .extL ih
  | extR _ ih => exact .extR ih
  | seqStep _ ih => exact .seqStep ih
  | seqTerm _ _ ih => exact .seqTerm ih
  | muUnfold _ ih => exact .mu ih

theorem _root_.CoreFi.EvtOffer.residual {N : ChanId → ℕ} {fire} {s s' : LocalState}
    (h : EvtOffer N fire s s') : Residual s.proc s'.proc := by
  induction h with
  | here _ => exact .pfx
  | guardT _ _ ih => exact .guard ih
  | extL _ ih => exact .extL ih
  | extR _ ih => exact .extR ih
  | seqStep _ ih => exact .seqStep ih
  | seqTerm _ _ ih => exact .seqTerm ih
  | muUnfold _ ih => exact .mu ih

namespace Residual

variable {ρ ρ' : Proc}

/-- closed, μ-guarded, μ-closed (replaces `localTr_structure` and `EvtOffer.structure`). -/
theorem «structure» (h : Residual ρ ρ') :
    ρ.closed → ρ.allMuGuarded → ρ.musClosed → ρ'.closed ∧ ρ'.allMuGuarded ∧ ρ'.musClosed := by
  induction h with
  | div => intro _ _ _; exact ⟨trivial, trivial, trivial⟩
  | pfx => intro hc hg hm; exact ⟨hc, hg, hm⟩
  | guard _ ih => exact ih
  | extL _ ih => intro hc hg hm; exact ih hc.1 hg.1 hm.1
  | extR _ ih => intro hc hg hm; exact ih hc.2 hg.2 hm.2
  | seqStep _ ih =>
      intro hc hg hm
      obtain ⟨hc', hg', hm'⟩ := ih hc.1 hg.1 hm.1
      exact ⟨⟨hc', hc.2⟩, ⟨hg', hg.2⟩, ⟨hm', hm.2⟩⟩
  | seqTerm _ ih => intro hc hg hm; exact ih hc.2 hg.2 hm.2
  | @mu y ρ _ _ ih =>
      intro hc hg hm
      exact ih (Proc.closed_substProc hc hc) (allMuGuarded_subst hg ρ hm.2 hg.2)
        (musClosed_subst hm ρ hm.2)

/-- Wf3: needs `musClosed` only. -/
theorem choicesWf (h : Residual ρ ρ') :
    ρ.musClosed → (CoreFi.choicesWf ρ ∨ branchWf ρ) → CoreFi.choicesWf ρ' := by
  induction h with
  | div => intro _ _; trivial
  | pfx => intro _ hw; exact hw.elim id id
  | guard _ ih => intro hm hw; exact ih hm (.inr (hw.elim (·.1) id))
  | extL _ ih => intro hm hw; exact ih hm.1 (.inr (hw.elim (·.1) (·.1)))
  | extR _ ih => intro hm hw; exact ih hm.2 (.inr (hw.elim (·.2.1) (·.2)))
  | seqStep _ ih => intro hm hw; exact ⟨ih hm.1 (.inl (hw.elim id id).1), (hw.elim id id).2⟩
  | seqTerm _ ih => intro hm hw; exact ih hm.2 (.inl (hw.elim id id).2)
  | @mu y ρ _ _ ih =>
      intro hm hw
      have hw' : CoreFi.choicesWf (Proc.mu y ρ) := hw.elim id id
      exact ih (musClosed_subst hm ρ hm.2) (.inl (choicesWf_subst hw' hm ρ hm.2 hw'))

/-- The bundle (replaces `localWf_preserved`, `localWf_sendOffer`, `localWf_recvOffer`). -/
theorem localWf (h : Residual ρ ρ') (hw : LocalWf ρ) : LocalWf ρ' :=
  have hs := h.structure hw.1 hw.2.1 hw.2.2.1
  ⟨hs.1, hs.2.1, hs.2.2, h.choicesWf hw.2.2.1 (.inl hw.2.2.2)⟩

/-- Wf3's syntactic half: needs `musClosed` only (replaces `choicesLead_localTr`,
    `EvtOffer.choicesLead`). -/
theorem choicesLead (h : Residual ρ ρ') : ρ.musClosed → ρ.choicesLead → ρ'.choicesLead := by
  induction h with
  | div => intro _ _; trivial
  | pfx => intro _ hw; exact hw
  | guard _ ih => exact ih
  | extL _ ih => intro hm hw; exact ih hm.1 hw.2.2.1
  | extR _ ih => intro hm hw; exact ih hm.2 hw.2.2.2
  | seqStep _ ih => intro hm hw; exact ⟨ih hm.1 hw.1, hw.2⟩
  | seqTerm _ ih => intro hm hw; exact ih hm.2 hw.2
  | @mu y ρ _ _ ih =>
      intro hm hw; exact ih (musClosed_subst hm ρ hm.2) (choicesLead_subst hw ρ hm.2 hw)

/-- Mentions only shrink (replaces the three `*_mentions_back`). -/
theorem mentions_back {P : Evt → Prop} (h : Residual ρ ρ') : mentions P ρ' → mentions P ρ := by
  induction h with
  | div => exact id
  | pfx => exact Or.inr
  | guard _ ih => exact ih
  | extL _ ih => exact fun hc => Or.inl (ih hc)
  | extR _ ih => exact fun hc => Or.inr (ih hc)
  | seqStep _ ih => exact fun hc => hc.imp_left ih
  | seqTerm _ ih => exact fun hc => Or.inr (ih hc)
  | @mu x ρ _ _ ih => exact fun hc => (mentions_substProc ρ (ih hc)).elim id id

/-- Tail recursion (replaces `tailRec_localTr`, `EvtOffer.tailRec` of the Ccfg area). -/
theorem tailRec (h : Residual ρ ρ') :
    ρ.tailRec → ρ.allMuGuarded → ρ.musClosed → ρ'.tailRec := by
  induction h with
  | div => intro _ _ _; trivial
  | pfx => intro ht _ _; exact ht
  | guard _ ih => exact ih
  | extL _ ih => intro ht hg hm; exact ih ht.1 hg.1 hm.1
  | extR _ ih => intro ht hg hm; exact ih ht.2 hg.2 hm.2
  | seqStep hr ih =>
      intro ht hg hm
      exact ⟨(hr.structure ht.1 hg.1 hm.1).1, ih ht.2.1 hg.1 hm.1, ht.2.2⟩
  | seqTerm _ ih => intro ht hg hm; exact ih ht.2.2 hg.2 hm.2
  | @mu z ρ _ _ ih =>
      intro ht hg hm
      exact ih (Proc.tailRec_subst ht ρ ht) (allMuGuarded_subst hg ρ hm.2 hg.2)
        (musClosed_subst hm ρ hm.2)

end Residual

-- ── What exists today, each a one-liner ──────────────────────────────
variable {env : FnEnv} {N : ChanId → ℕ} {s s' : LocalState} {l : LocalLabel} {c : ChanId} {v : Val}

example (h : LocalTr env N s l s') :
    s.proc.closed → s.proc.allMuGuarded → s.proc.musClosed →
    s'.proc.closed ∧ s'.proc.allMuGuarded ∧ s'.proc.musClosed := h.residual.structure   -- localTr_structure
example (h : LocalTr env N s l s') (hwf : LocalWf s.proc) : LocalWf s'.proc :=
  h.residual.localWf hwf                                                                -- localWf_step
example (h : SendOffer env N s c v s') (hwf : LocalWf s.proc) : LocalWf s'.proc :=
  h.toEvtOffer.residual.localWf hwf                                                     -- localWf_sendOffer'
example (h : RecvOffer env N s c v s') (hwf : LocalWf s.proc) : LocalWf s'.proc :=
  h.toEvtOffer.residual.localWf hwf                                                     -- localWf_recvOffer'
example (h : LocalTr env N s l s') :
    s.proc.closed → s.proc.allMuGuarded → s.proc.musClosed →
    s.proc.choicesLead → s'.proc.choicesLead :=
  fun _ _ hm => h.residual.choicesLead hm                                               -- choicesLead_localTr
example {P : Evt → Prop} (h : LocalTr env N s l s') : mentions P s'.proc → mentions P s.proc :=
  h.residual.mentions_back                                                              -- localTr_mentions_back
example {P : Evt → Prop} (h : SendOffer env N s c v s') :
    mentions P s'.proc → mentions P s.proc := h.toEvtOffer.residual.mentions_back       -- sendOffer_mentions_back
example {P : Evt → Prop} (h : RecvOffer env N s c v s') :
    mentions P s'.proc → mentions P s.proc := h.toEvtOffer.residual.mentions_back       -- recvOffer_mentions_back
-- Ccfg area twins
example {fire} (h : EvtOffer N fire s s') :
    s.proc.closed → s.proc.allMuGuarded → s.proc.musClosed →
    s'.proc.closed ∧ s'.proc.allMuGuarded ∧ s'.proc.musClosed := h.residual.structure   -- EvtOffer.structure
example {fire} (h : EvtOffer N fire s s') :
    s.proc.tailRec → s.proc.allMuGuarded → s.proc.musClosed → s'.proc.tailRec :=
  h.residual.tailRec                                                                    -- EvtOffer.tailRec
example (h : LocalTr env N s l s') :
    s.proc.tailRec → s.proc.allMuGuarded → s.proc.musClosed → s'.proc.tailRec :=
  h.residual.tailRec                                                                    -- tailRec_localTr
example {fire} (h : EvtOffer N fire s s') :
    s.proc.closed → s.proc.allMuGuarded → s.proc.musClosed →
    s.proc.choicesLead → s'.proc.choicesLead :=
  fun _ _ hm => h.residual.choicesLead hm                                               -- EvtOffer.choicesLead

end T5
