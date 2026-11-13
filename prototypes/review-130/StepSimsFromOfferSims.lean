import CoreFi
open CoreFi
namespace CoreFi

/-! Prototype: a step is an offer of its event plus the event's effect, so the
    step simulations (`Located.fwd`, `Located.bwd`) follow from the offer
    simulations. `HOffer` is `EvtOffer` with one more rule, for Ω. -/

variable {N : ChanId → ℕ} {fire : Evt → LocalStore → ChanView → LocalStore → Prop}

-- [CHANGE 1: one rule added to `EvtOffer` (SyncOffers.lean)]
inductive HOffer (N : ChanId → ℕ) (fire : Evt → LocalStore → ChanView → LocalStore → Prop) :
    LocalState → LocalState → Prop where
  | here {evt : Evt} {k : Proc} {σ σ' : LocalStore} {γ : ChanView} (hf : fire evt σ γ σ') :
      HOffer N fire ⟨.evtPfx evt k, σ, γ⟩ ⟨k, σ', γ⟩
  /-- Ω offers its `hang` event and stays. -/
  | div {σ σ' : LocalStore} {γ : ChanView} (hf : fire hangEvt σ γ σ') :
      HOffer N fire ⟨.div, σ, γ⟩ ⟨.div, σ', γ⟩
  | guardT {b : BExpr} {ρ : Proc} {σ : LocalStore} {γ : ChanView} {s'}
      (hb : b.eval σ γ = true) (h : HOffer N fire ⟨ρ, σ, γ⟩ s') :
      HOffer N fire ⟨.guard b ρ, σ, γ⟩ s'
  | extL {ρ₁ ρ₂ : Proc} {σ : LocalStore} {γ : ChanView} {s'}
      (h : HOffer N fire ⟨ρ₁, σ, γ⟩ s') : HOffer N fire ⟨.extChoice ρ₁ ρ₂, σ, γ⟩ s'
  | extR {ρ₁ ρ₂ : Proc} {σ : LocalStore} {γ : ChanView} {s'}
      (h : HOffer N fire ⟨ρ₂, σ, γ⟩ s') : HOffer N fire ⟨.extChoice ρ₁ ρ₂, σ, γ⟩ s'
  | seqStep {ρ₁ ρ₁' ρ₂ : Proc} {σ σ' : LocalStore} {γ γ' : ChanView}
      (h : HOffer N fire ⟨ρ₁, σ, γ⟩ ⟨ρ₁', σ', γ'⟩) :
      HOffer N fire ⟨.seq ρ₁ ρ₂, σ, γ⟩ ⟨.seq ρ₁' ρ₂, σ', γ'⟩
  | seqTerm {ρ₁ ρ₂ : Proc} {σ : LocalStore} {γ : ChanView} {s'}
      (hterm : terminated N σ γ ρ₁) (h : HOffer N fire ⟨ρ₂, σ, γ⟩ s') :
      HOffer N fire ⟨.seq ρ₁ ρ₂, σ, γ⟩ s'
  | muUnfold {x : Var} {ρ : Proc} {σ : LocalStore} {γ : ChanView} {s'}
      (h : HOffer N fire ⟨substProc x (.mu x ρ) ρ, σ, γ⟩ s') :
      HOffer N fire ⟨.mu x ρ, σ, γ⟩ s'

-- ═══ Existing proofs of Offers.lean, with one case each for the new rule ═══

/-- Closed, μ-guarded and μ-closed, across an offer. -/
theorem HOffer.structure {s s' : LocalState} (h : HOffer N fire s s') :
    s.proc.closed → s.proc.allMuGuarded → s.proc.musClosed →
    s'.proc.closed ∧ s'.proc.allMuGuarded ∧ s'.proc.musClosed := by
  induction h with
  | here => intro hc hg hm; exact ⟨hc, hg, hm⟩
  | div => intro hc hg hm; exact ⟨hc, hg, hm⟩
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

/-- Tail recursion, across an offer. -/
theorem HOffer.tailRec {s s' : LocalState} (h : HOffer N fire s s') :
    s.proc.tailRec → s.proc.allMuGuarded → s.proc.musClosed → s'.proc.tailRec := by
  induction h with
  | here => intro ht _ _; exact ht
  | div => intro ht _ _; exact ht
  | guardT _ _ ih => intro ht hg hm; exact ih ht hg hm
  | extL _ ih => intro ht hg hm; exact ih ht.1 hg.1 hm.1
  | extR _ ih => intro ht hg hm; exact ih ht.2 hg.2 hm.2
  | seqStep hoff ih =>
      intro ht hg hm
      obtain ⟨hcl, ht₁, ht₂⟩ := ht
      exact ⟨(HOffer.structure hoff hcl hg.1 hm.1).1, ih ht₁ hg.1 hm.1, ht₂⟩
  | seqTerm _ _ ih => intro ht hg hm; exact ih ht.2.2 hg.2 hm.2
  | @muUnfold z ρ _ _ _ _ ih =>
      intro ht hg hm
      exact ih (Proc.tailRec_subst ht ρ ht) (allMuGuarded_subst hg ρ hm.2 hg.2)
        (musClosed_subst hm ρ hm.2)

/-- Every side of every choice leads, across an offer. -/
theorem HOffer.choicesLead {s s' : LocalState} (h : HOffer N fire s s') :
    s.proc.closed → s.proc.allMuGuarded → s.proc.musClosed →
    s.proc.choicesLead → s'.proc.choicesLead := by
  induction h with
  | here => intro _ _ _ hw; exact hw
  | div => intro _ _ _ hw; exact hw
  | guardT _ _ ih => intro hc hg hm hw; exact ih hc hg hm hw
  | extL _ ih => intro hc hg hm hw; exact ih hc.1 hg.1 hm.1 hw.2.2.1
  | extR _ ih => intro hc hg hm hw; exact ih hc.2 hg.2 hm.2 hw.2.2.2
  | seqStep _ ih => intro hc hg hm hw; exact ⟨ih hc.1 hg.1 hm.1 hw.1, hw.2⟩
  | seqTerm _ _ ih => intro hc hg hm hw; exact ih hc.2 hg.2 hm.2 hw.2
  | @muUnfold y ρ _ _ _ _ ih =>
      intro hc hg hm hw
      exact ih (Proc.closed_substProc hc hc) (allMuGuarded_subst hg ρ hm.2 hg.2)
        (musClosed_subst hm ρ hm.2) (choicesLead_subst hw ρ hm.2 hw)

/-- The simulation's bundle, across an offer. -/
theorem FlattenWf.hoffer {s s' : LocalState} (h : HOffer N fire s s') (hw : FlattenWf s.proc) :
    FlattenWf s'.proc :=
  have hl := HOffer.structure h hw.closed hw.guarded hw.mus
  { grammatical := ⟨hl.1, hl.2.1, hl.2.2, HOffer.tailRec h hw.tail hw.guarded hw.mus⟩
    choices := HOffer.choicesLead h hw.closed hw.guarded hw.mus hw.choices }

/-- Substitution commutes with an offer, residual included. -/
theorem HOffer.subst_exact {x : Var} {A : Proc} :
    ∀ {s s' : LocalState}, HOffer N fire s s' →
      s.proc.recGuarded → s.proc.allMuGuarded → s.proc.musClosed →
      HOffer N fire ⟨substProc x A s.proc, s.store, s.view⟩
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
      (HOffer.structure hoff (Proc.closed_substProc hcl hcl)
        (allMuGuarded_subst hg ρ hm.2 hg.2) (musClosed_subst hm ρ hm.2)).1
    show HOffer N fire ⟨substProc x A (.mu z ρ), σ, γ⟩ ⟨substProc x A s''.proc, s''.store, s''.view⟩
    rw [substProc_closed_id hcl, substProc_closed_id hcl']
    exact .muUnfold hoff

/-- A skip-like term offers nothing. -/
theorem Proc.isSkip_no_hoffer :
    ∀ {ρ : Proc}, ρ.isSkip = true → ∀ {σ : LocalStore} {γ : ChanView} {s' : LocalState},
      ¬ HOffer N fire ⟨ρ, σ, γ⟩ s'
  | .skip, _, _, _, _, h => by cases h
  | .seq ρ₁ ρ₂, hs, _, _, _, h => by
      simp only [Proc.isSkip, Bool.and_eq_true] at hs
      cases h with
      | seqStep h₁ => exact isSkip_no_hoffer hs.1 h₁
      | seqTerm _ h₂ => exact isSkip_no_hoffer hs.2 h₂
  | .div, h, _, _, _, _ | .rvar _, h, _, _, _, _ | .evtPfx _ _, h, _, _, _, _
  | .guard _ _, h, _, _, _, _ | .extChoice _ _, h, _, _, _, _
  | .mu _ _, h, _, _, _, _ => by simp [Proc.isSkip] at h

namespace Ccfg
variable {G : Ccfg}

/-- An offer through an event edge is the offer of the prefix: the edge's
    guard holds and its target is reached. -/
theorem EvtOfferVia.hevt {e : Edge} {σ σ' γ γ' ℓ'} {evt : Evt} {k : Proc}
    (hevt : e.evt = some evt) (h : EvtOfferVia G fire e σ γ ⟨ℓ', σ', γ'⟩) :
    guardHolds σ γ e.guard ∧ ℓ' = e.target ∧
      CoreFi.HOffer N fire ⟨.evtPfx evt k, σ, γ⟩ ⟨k, σ', γ'⟩ := by
  cases h with
  | here hevt' hg hf => rw [hevt] at hevt'; cases hevt'; exact ⟨hg, rfl, .here hf⟩
  | eps hevt' => rw [hevt] at hevt'; cases hevt'

end Ccfg

-- ═══ `Located.fwd_offer`, existing proof + the Ω case (taken from `Located.fwd`'s `divStep`) ═══

/-- **Offers, forward.** An offer of a located term is an offer of the graph
    from its location, to the same store and view, and the residual is
    located at the target: exactly and within the term's footprint, or
    skip-like at the exit. -/
theorem Located.fwd_hoffer {G : Ccfg} {s s' : LocalState} (hoff : HOffer N fire s s') :
    ∀ {env : LoopEnv} {ℓᵢ ℓₒ : ℕ} {g : Option BExpr} {E : List Edge} {L : ℕ → Prop},
      Located G env s.proc ℓᵢ ℓₒ g E L →
      (G.Owns ℓᵢ E ∨ s.proc.leads ∨ g ≠ none) →
      FlattenWf s.proc →
      guardHolds s.store s.view g →
      ∃ ℓ' E' L', Ccfg.EvtOffer G fire ⟨ℓᵢ, s.store, s.view⟩ ⟨ℓ', s'.store, s'.view⟩ ∧
        Located G env s'.proc ℓ' ℓₒ none E' L' ∧ (∀ ℓ, L' ℓ → L ℓ) ∧
        ((G.Owns ℓ' E' ∧ L' ℓ') ∨ (ℓ' = ℓₒ ∧ s'.proc.isSkip = true ∧ E' = [])) := by
  induction hoff with
  | div hf =>
    intro env ℓᵢ ℓₒ g E L hloc hexact hwf hg
    obtain ⟨ℓs, g', Es, Ls, hsil, hg', hH, hLs, hex⟩ := hloc.to_head hg
    cases hH with
    | div hne hne' he hl hown hL =>
      refine ⟨_, _, fun ℓ => ℓ = _, (Ccfg.EvtOffer.here he rfl hg' hf).of_silent hsil,
        .div hne' hne' hl hl hown (fun _ => by simp), ?_, Or.inl ⟨hown, rfl⟩⟩
      intro ℓ hℓ; simp only at hℓ; subst hℓ; exact hLs _ ((hL _).mpr (Or.inr rfl))
  | here hf =>
    intro env ℓᵢ ℓₒ g E L hloc _ hwf hg
    obtain ⟨ℓs, g', Es, Ls, hsil, hg', hH, hLs, -⟩ := hloc.to_head hg
    cases hH with
    | evtPfx_skip hs hne he hL =>
      exact ⟨_, [], fun _ => False, (Ccfg.EvtOffer.here he rfl hg' hf).of_silent hsil,
        Located.of_isSkip hs, fun _ h => h.elim, Or.inr ⟨rfl, hs, rfl⟩⟩
    | evtPfx_rvar hne hy he hL => exact (show False from hwf.closed).elim
    | evtPfx hne he hk hown hL =>
      rcases hk.start_mem hwf.choices with hst' | ⟨hsk, rfl, -, rfl⟩
      · exact ⟨_, _, _, (Ccfg.EvtOffer.here he rfl hg' hf).of_silent hsil, hk,
          fun ℓ hℓ => hLs _ ((hL _).mpr (Or.inr hℓ)), Or.inl ⟨hown, hst'⟩⟩
      · exact ⟨_, _, _, (Ccfg.EvtOffer.here he rfl hg' hf).of_silent hsil, hk,
          fun ℓ hℓ => hLs _ ((hL _).mpr (Or.inr hℓ)), Or.inr ⟨rfl, hsk, rfl⟩⟩
  | @guardT b ρ' σ γ s'' hb _ ih =>
    intro env ℓᵢ ℓₒ g E L hloc hexact hwf hg
    obtain ⟨ℓs, g', Es, Ls, hsil, hg', hH, hLs, hex⟩ := hloc.to_head hg
    cases hH with
    | guard h' =>
      have hexact' : G.Owns ℓs Es ∨ ρ'.leads ∨ pendGuard g' b ≠ none :=
        Or.inr (Or.inr (by cases g' <;> simp [pendGuard]))
      obtain ⟨ℓ', E', L', hof, hloc', hsub, hres⟩ :=
        ih h' hexact' hwf.guard ((guardHolds_pendGuard g' b).mpr ⟨hg', hb⟩)
      exact ⟨ℓ', E', L', hof.of_silent hsil, hloc', fun ℓ hℓ => hLs _ (hsub ℓ hℓ), hres⟩
  | extL _ ih =>
    intro env ℓᵢ ℓₒ g E L hloc hexact hwf hg
    obtain ⟨ℓs, g', Es, Ls, hsil, hg', hH, hLs, hex⟩ := hloc.to_head hg
    cases hH with
    | extChoice h₁ h₂ hL =>
      obtain ⟨ℓ', E', L', hof, hloc', hsub, hres⟩ :=
        ih h₁ (Or.inr (Or.inl hwf.choices.1)) hwf.choice_left hg'
      exact ⟨ℓ', E', L', hof.of_silent hsil, hloc',
        fun ℓ hℓ => hLs _ ((hL _).mpr (Or.inl (hsub ℓ hℓ))), hres⟩
  | extR _ ih =>
    intro env ℓᵢ ℓₒ g E L hloc hexact hwf hg
    obtain ⟨ℓs, g', Es, Ls, hsil, hg', hH, hLs, hex⟩ := hloc.to_head hg
    cases hH with
    | extChoice h₁ h₂ hL =>
      obtain ⟨ℓ', E', L', hof, hloc', hsub, hres⟩ :=
        ih h₂ (Or.inr (Or.inl hwf.choices.2.1)) hwf.choice_right hg'
      exact ⟨ℓ', E', L', hof.of_silent hsil, hloc',
        fun ℓ hℓ => hLs _ ((hL _).mpr (Or.inr (hsub ℓ hℓ))), hres⟩
  | @seqStep ρ₁ ρ₁' ρ₂ σ σ' γ γ' hoff' ih =>
    intro env ℓᵢ ℓₒ g E L hloc hexact hwf hg
    obtain ⟨ℓs, g', Es, Ls, hsil, hg', hH, hLs, hex⟩ := hloc.to_head hg
    cases hH with
    | seq hne hne' h₁ h₂ hown hexit hL =>
      rename_i ℓₘ E₂ L₁ L₂
      have hexact₁ : G.Owns ℓs Es ∨ ρ₁.leads ∨ g' ≠ none := exact_of_head hex hexact id
      obtain ⟨ℓ', E', L', hof, hloc', hsub, hres⟩ := ih h₁ hexact₁ hwf.seq_left hg'
      rcases hres with ⟨hown', hL'⟩ | ⟨rfl, hsk, rfl⟩
      · have hne₁ : ℓ' ≠ ℓₘ := fun h => h₁.exit_not_mem (h ▸ hsub ℓ' hL')
        refine ⟨ℓ', E', fun ℓ => L' ℓ ∨ L₂ ℓ, hof.of_silent hsil,
          .seq hne₁ hne' hloc' h₂ hown (fun h => hexit (hsub _ h)) (fun _ => Iff.rfl), ?_,
          Or.inl ⟨hown', Or.inl hL'⟩⟩
        intro ℓ hℓ
        rcases hℓ with hℓ | hℓ
        · exact hLs _ ((hL _).mpr (Or.inl (hsub ℓ hℓ)))
        · exact hLs _ ((hL _).mpr (Or.inr hℓ))
      · refine ⟨_, E₂, L₂, hof.of_silent hsil, .seq_skipL hsk h₂,
          fun ℓ hℓ => hLs _ ((hL _).mpr (Or.inr hℓ)), Or.inl ⟨hown, ?_⟩⟩
        rcases h₂.start_mem hwf.choices.2 with h | ⟨-, h, -⟩
        · exact h
        · exact absurd h hne'
    | seq_skipL hs h₂ => exact absurd hoff' (Proc.isSkip_no_hoffer hs)
    | seq_skipR hs h₁ =>
      have hexact₁ : G.Owns ℓs Es ∨ ρ₁.leads ∨ g' ≠ none := exact_of_head hex hexact id
      obtain ⟨ℓ', E', L', hof, hloc', hsub, hres⟩ := ih h₁ hexact₁ hwf.seq_left hg'
      refine ⟨ℓ', E', L', hof.of_silent hsil, .seq_skipR hs hloc',
        fun ℓ hℓ => hLs _ (hsub ℓ hℓ), ?_⟩
      rcases hres with h | ⟨rfl, hsk, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl, by simp [Proc.isSkip, hsk, hs], rfl⟩
    | seq_rvar hne hy h₁ hexit => exact (show False from hwf.closed.2).elim
  | @seqTerm ρ₁ ρ₂ σ γ s'' hterm hoff' ih =>
    intro env ℓᵢ ℓₒ g E L hloc hexact hwf hg
    obtain ⟨ℓs, g', Es, Ls, hsil, hg', hH, hLs, hex⟩ := hloc.to_head hg
    cases hH with
    | seq hne hne' h₁ h₂ hown hexit hL =>
      have hsil₁ := h₁.terminated_silent hg' hterm
      obtain ⟨ℓ', E', L', hof, hloc', hsub, hres⟩ := ih h₂ (Or.inl hown) hwf.seq_right trivial
      exact ⟨ℓ', E', L', hof.of_silent (hsil.trans hsil₁), hloc',
        fun ℓ hℓ => hLs _ ((hL _).mpr (Or.inr (hsub ℓ hℓ))), hres⟩
    | seq_skipL hs h₂ =>
      have hexact₂ : G.Owns ℓs Es ∨ ρ₂.leads ∨ g' ≠ none :=
        exact_of_head hex hexact (fun h => (Proc.isSkip_not_leads _ hs h).elim)
      obtain ⟨ℓ', E', L', hof, hloc', hsub, hres⟩ := ih h₂ hexact₂ hwf.seq_right hg'
      exact ⟨ℓ', E', L', hof.of_silent hsil, hloc', fun ℓ hℓ => hLs _ (hsub ℓ hℓ), hres⟩
    | seq_skipR hs h₁ => exact absurd hoff' (Proc.isSkip_no_hoffer hs)
    | seq_rvar hne hy h₁ hexit => exact (show False from hwf.closed.2).elim
  | @muUnfold y ρ₀ σ γ s'' hoff' ih =>
    intro env ℓᵢ ℓₒ g E L hloc hexact hwf hg
    obtain ⟨ℓs, g', Es, Ls, hsil, hg', hH, hLs, hex⟩ := hloc.to_head hg
    cases hH with
    | mu hne h =>
      have hown : G.Owns ℓs Es := by
        rcases hex with hh | ⟨rfl, rfl, rfl⟩
        · exact hh
        · exact hexact.elim id (fun h => h.elim (fun h => h.elim) (fun h => absurd rfl h))
      have hmu : ∀ env', Located G env' (.mu y ρ₀) ℓs ℓₒ none Es Ls :=
        fun env' => (Located.mu hne h).env_any hwf.closed
      obtain ⟨L', hloc', hup, hdown⟩ := Located.subst hmu hown h hwf.tail
      obtain ⟨ℓ', E', L'', hof, hloc'', hsub, hres⟩ := ih hloc' (Or.inl hown) hwf.unfold trivial
      refine ⟨ℓ', E', L'', hof.of_silent hsil, hloc'', ?_, hres⟩
      intro ℓ hℓ
      rcases hdown ℓ (hsub ℓ hℓ) with hh | hh
      · exact hLs _ hh
      · exact hLs _ hh

-- ═══ `Located.bwd_offer`, existing proof; the Ω case now offers (from `Located.bwd`'s `div`), no `hfire` ═══

/-- **Offers, backward, by the first edge.** An offer of the graph through an
    edge of a located term is the term's own offer, to the same store and
    view, with its residual located at the target; or the term has
    terminated, its guard holds, and the offer is one from its exit. `fire`
    offers no computation event, so `Ω`'s edge offers nothing. -/
theorem Located.bwd_hoffer {G : Ccfg} {σ σ' : LocalStore} {γ γ' : ChanView} {ℓ' : ℕ}
    :
    ∀ {env ρ ℓᵢ ℓₒ g E L}, Located G env ρ ℓᵢ ℓₒ g E L →
      (G.Owns ℓᵢ E ∨ ρ.leads ∨ g ≠ none) →
      OpenWf ρ →
      ∀ e ∈ E, Ccfg.EvtOfferVia G fire e σ γ ⟨ℓ', σ', γ'⟩ →
      guardHolds σ γ g ∧
        ((∃ ρ', HOffer N fire ⟨ρ, σ, γ⟩ ⟨ρ', σ', γ'⟩ ∧ Residual G env ρ' ℓ' ℓₒ L) ∨
          (terminated N σ γ ρ ∧ Ccfg.EvtOffer G fire ⟨ℓₒ, σ, γ⟩ ⟨ℓ', σ', γ'⟩)) := by
  intro env ρ ℓᵢ ℓₒ g E L h
  induction h with
  | skip hne he hL =>
    intro _ _ e he hst
    simp only [List.mem_singleton] at he; subst he
    cases hst with
    | eps hevt hg hnext => exact ⟨hg, Or.inr ⟨trivial, hnext⟩⟩
    | here hevt => simp at hevt
  | skip_here _ => intro _ _ e he; simp at he
  | @div _ ℓᵢ ℓₒ g ℓ_h L hne hne' he hl hown hL =>
    intro _ _ e he hst
    simp only [List.mem_singleton] at he; subst he
    cases hst with
    | here hevt hg hf =>
      obtain rfl : hangEvt = _ := Option.some.inj hevt
      refine ⟨hg, Or.inl ⟨.div, .div hf, Or.inl
        ⟨_, fun ℓ => ℓ = ℓ_h, .div hne' hne' hl hl hown (fun _ => by simp), ?_, Or.inl ⟨hown, rfl⟩⟩⟩⟩
      rintro ℓ rfl; exact (hL _).mpr (Or.inr rfl)
    | eps hevt => simp at hevt
  | rvar => intro _ hwf; exact (show False from hwf.recG).elim
  | @evtPfx_skip _ _ k _ _ _ _ hs hne he hL =>
    intro _ _ e he hst
    simp only [List.mem_singleton] at he; subst he
    obtain ⟨hg, rfl, hoff⟩ := hst.hevt (N := N) (k := k) rfl
    exact ⟨hg, Or.inl ⟨k, hoff, Or.inl
      ⟨[], fun _ => False, Located.of_isSkip hs, fun _ h => h.elim, Or.inr ⟨rfl, hs, rfl⟩⟩⟩⟩
  | @evtPfx_rvar _ _ y _ _ _ _ _ hne hy he hL =>
    intro _ _ e he hst
    simp only [List.mem_singleton] at he; subst he
    obtain ⟨hg, rfl, hoff⟩ := hst.hevt (N := N) (k := .rvar y) rfl
    exact ⟨hg, Or.inl ⟨_, hoff, Or.inr ⟨y, rfl, hy⟩⟩⟩
  | @evtPfx env e₀ k ℓᵢ ℓₒ g ℓ'' E' L L' hne he hk hown hL =>
    intro _ hwf e he hst
    simp only [List.mem_singleton] at he; subst he
    have hres : Residual G env k ℓ'' ℓₒ L := by
      rcases hk.start_mem hwf.choices with hst' | ⟨hsk, rfl, -, rfl⟩
      · exact Or.inl ⟨E', L', hk, fun ℓ hℓ => (hL _).mpr (Or.inr hℓ), Or.inl ⟨hown, hst'⟩⟩
      · exact Or.inl ⟨_, L', hk, fun ℓ hℓ => (hL _).mpr (Or.inr hℓ), Or.inr ⟨rfl, hsk, rfl⟩⟩
    obtain ⟨hg, rfl, hoff⟩ := hst.hevt (N := N) (k := k) rfl
    exact ⟨hg, Or.inl ⟨k, hoff, hres⟩⟩
  | @eps _ ρ ℓᵢ ℓₒ g ℓ'' E' L L' hne he hk hown hL ih =>
    intro _ hwf e he hst
    simp only [List.mem_singleton] at he; subst he
    cases hst with
    | eps hevt hg hnext =>
      obtain ⟨e', he', hsrc, hvia⟩ := hnext.via
      obtain ⟨-, hres⟩ := ih (Or.inl hown) hwf e' (hown e' he' hsrc) hvia
      refine ⟨hg, ?_⟩
      rcases hres with ⟨ρ', hoff, hr⟩ | ⟨ht, hoff⟩
      · exact Or.inl ⟨ρ', hoff, hr.mono (fun ℓ hℓ => (hL _).mpr (Or.inr hℓ))⟩
      · exact Or.inr ⟨ht, hoff⟩
    | here hevt => simp at hevt
  | @guard _ b ρ _ _ g _ _ _ ih =>
    intro _ hwf e he hst
    obtain ⟨hpg, hres⟩ := ih (Or.inr (Or.inr (by cases g <;> simp [pendGuard]))) hwf.guard_body
      e he hst
    obtain ⟨hg, hb⟩ := (guardHolds_pendGuard g b).mp hpg
    refine ⟨hg, ?_⟩
    rcases hres with ⟨ρ', hoff, hr⟩ | ⟨ht, hoff⟩
    · exact Or.inl ⟨ρ', .guardT hb hoff, hr⟩
    · refine Or.inr ⟨?_, hoff⟩
      rw [terminated]; exact ⟨hb, ht⟩
  | @extChoice _ ρ₁ ρ₂ _ _ _ _ _ _ _ _ _ _ hL ih₁ ih₂ =>
    intro _ hwf e he hst
    rcases List.mem_append.mp he with he | he
    · obtain ⟨hg, hres⟩ := ih₁ (Or.inr (Or.inl hwf.choices.1)) hwf.choice_left e he hst
      refine ⟨hg, ?_⟩
      rcases hres with ⟨ρ', hoff, hr⟩ | ⟨ht, hoff⟩
      · exact Or.inl ⟨ρ', .extL hoff, hr.mono (fun ℓ hℓ => (hL _).mpr (Or.inl hℓ))⟩
      · exact Or.inr ⟨Or.inl ht, hoff⟩
    · obtain ⟨hg, hres⟩ := ih₂ (Or.inr (Or.inl hwf.choices.2.1)) hwf.choice_right e he hst
      refine ⟨hg, ?_⟩
      rcases hres with ⟨ρ', hoff, hr⟩ | ⟨ht, hoff⟩
      · exact Or.inl ⟨ρ', .extR hoff, hr.mono (fun ℓ hℓ => (hL _).mpr (Or.inr hℓ))⟩
      · exact Or.inr ⟨Or.inr ht, hoff⟩
  | @seq _ ρ₁ ρ₂ ℓᵢ ℓₒ g ℓₘ E₁ E₂ L₁ L₂ L hne hne' h₁ h₂ hown hexit hL ih₁ ih₂ =>
    intro hexact hwf e he hst
    obtain ⟨hg, hres⟩ := ih₁ hexact hwf.seq_left e he hst
    refine ⟨hg, ?_⟩
    rcases hres with ⟨ρ₁', hoff, hr⟩ | ⟨ht₁, hoff_m⟩
    · refine Or.inl ⟨.seq ρ₁' ρ₂, .seqStep hoff, ?_⟩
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
          rcases h₂.start_mem hwf.choices.2 with h | ⟨-, h, -⟩
          · exact h
          · exact absurd h hne'
      · -- a closed left operand has no variable residual
        have hcl : (Proc.rvar z).closed :=
          (HOffer.structure hoff hwf.tail.1 hwf.guarded.1 hwf.mus.1).1
        exact (show False from hcl).elim
    · obtain ⟨e', he', hsrc, hvia⟩ := hoff_m.via
      obtain ⟨-, hres₂⟩ := ih₂ (Or.inl hown) (hwf.seq_right ht₁) e' (hown e' he' hsrc) hvia
      rcases hres₂ with ⟨ρ₂', hoff₂, hr⟩ | ⟨ht₂, hoff_o⟩
      · exact Or.inl ⟨ρ₂', .seqTerm ht₁ hoff₂, hr.mono (fun ℓ hℓ => (hL _).mpr (Or.inr hℓ))⟩
      · refine Or.inr ⟨?_, hoff_o⟩
        rw [terminated]; exact ⟨ht₁, ht₂⟩
  | @seq_skipL _ ρ₁ ρ₂ ℓᵢ ℓₒ g E₂ L₂ hsk h₂ ih₂ =>
    intro hexact hwf e he hst
    have hexact₂ : G.Owns ℓᵢ E₂ ∨ ρ₂.leads ∨ g ≠ none :=
      hexact.imp id (Or.imp (fun h => (Proc.isSkip_not_leads _ hsk h).elim) id)
    obtain ⟨hg, hres₂⟩ := ih₂ hexact₂ (hwf.seq_right_skip hsk) e he hst
    refine ⟨hg, ?_⟩
    have ht₁ : terminated N σ γ ρ₁ := Proc.isSkip_terminated _ hsk
    rcases hres₂ with ⟨ρ₂', hoff₂, hr⟩ | ⟨ht₂, hoff_o⟩
    · exact Or.inl ⟨ρ₂', .seqTerm ht₁ hoff₂, hr⟩
    · refine Or.inr ⟨?_, hoff_o⟩
      rw [terminated]; exact ⟨ht₁, ht₂⟩
  | @seq_skipR _ ρ₁ ρ₂ ℓᵢ ℓₒ g E₁ L₁ hsk h₁ ih₁ =>
    intro hexact hwf e he hst
    obtain ⟨hg, hres⟩ := ih₁ hexact hwf.seq_left e he hst
    refine ⟨hg, ?_⟩
    rcases hres with ⟨ρ₁', hoff, hr⟩ | ⟨ht₁, hoff_o⟩
    · refine Or.inl ⟨.seq ρ₁' ρ₂, .seqStep hoff, ?_⟩
      rcases hr with ⟨E', L', hloc', hsub, hres'⟩ | ⟨z, rfl, -⟩
      · rcases hres' with ⟨hown', hL'⟩ | ⟨rfl, hsk', rfl⟩
        · exact Or.inl ⟨E', L', .seq_skipR hsk hloc', hsub, Or.inl ⟨hown', hL'⟩⟩
        · exact Or.inl ⟨[], L', .seq_skipR hsk hloc', hsub,
            Or.inr ⟨rfl, by simp [Proc.isSkip, hsk, hsk'], rfl⟩⟩
      · have hcl : (Proc.rvar z).closed :=
          (HOffer.structure hoff hwf.tail.1 hwf.guarded.1 hwf.mus.1).1
        exact (show False from hcl).elim
    · refine Or.inr ⟨?_, hoff_o⟩
      rw [terminated]; exact ⟨ht₁, Proc.isSkip_terminated _ hsk⟩
  | seq_rvar => intro _ hwf; exact hwf.recG.2.elim (fun h => h.elim) (fun h => absurd rfl (h.2 _))
  | @mu env y ρ₀ ℓᵢ ℓₒ E L hne h ih =>
    intro hexact hwf e he hst
    have hown : G.Owns ℓᵢ E :=
      hexact.elim id (fun h => h.elim (fun h => h.elim) (fun h => absurd rfl h))
    have hwfb := hwf.mu_body
    obtain ⟨-, hres⟩ := ih (Or.inl hown) hwfb e he hst
    refine ⟨trivial, ?_⟩
    rcases hres with ⟨ρ₀', hoff, hr⟩ | ⟨ht, hoff⟩
    · have hoff' : HOffer N fire ⟨substProc y (.mu y ρ₀) ρ₀, σ, γ⟩
          ⟨substProc y (.mu y ρ₀) ρ₀', σ', γ'⟩ :=
        HOffer.subst_exact hoff hwfb.recG hwfb.guarded hwfb.mus
      refine Or.inl ⟨_, .muUnfold hoff', ?_⟩
      have hmu : ∀ env', Located G env' (.mu y ρ₀) ℓᵢ ℓₒ none E L :=
        fun env' => (Located.mu hne h).env_any hwf.mu_closed
      have htail' : ρ₀'.tailRec := HOffer.tailRec hoff hwfb.tail hwfb.guarded hwfb.mus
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
          simp only [LoopEnv.bind, ite_true, Option.some.injEq] at hz
          subst hz
          simp only [substProc, beq_self_eq_true, ite_true]
          refine Or.inl ⟨E, L, Located.mu hne h, fun _ h => h, Or.inl ⟨hown, ?_⟩⟩
          rcases (Located.mu hne h).start_mem hwf.choices with hst' | ⟨h', -⟩
          · exact hst'
          · simp [Proc.isSkip] at h'
        · have hz' : ¬ (y == z) := by simpa [beq_iff_eq] using hzy
          simp only [substProc, hz']
          simp only [LoopEnv.bind, ite_eq_right (Ne.symm hzy)] at hz
          exact Or.inr ⟨z, rfl, hz⟩
    · refine Or.inr ⟨?_, hoff⟩
      rw [terminated]; exact ht

-- ═══════════════════════════════════════════════════════════════════
-- NEW: a step is an offer of its event, plus the event's effect
-- ═══════════════════════════════════════════════════════════════════

/-- What an event does when it fires (Tables 1–2: Evt, Send, Loss, Recv): the
    event it is observed as, the store and the view it leaves. -/
inductive Evt.Fires (env : FnEnv) (N : ChanId → ℕ) :
    Evt → LocalStore → ChanView → PrimEvent → LocalStore → ChanView → Prop
  | comp {a blk σ γ} : Fires env N (.comp a blk) σ γ (.comp a) (Block.effect env blk σ γ) γ
  | send {c ex σ γ q} (hq : γ.lookup c = some q) (hlt : q.length < N c) :
      Fires env N (.send c ex) σ γ (.send c (ex.eval σ γ)) σ (γ.insert c (q ++ [ex.eval σ γ]))
  | loss {c ex σ γ q} (hq : γ.lookup c = some q) (hfull : q.length = N c) :
      Fires env N (.send c ex) σ γ (.send c (ex.eval σ γ)) σ γ
  | recv {c x σ γ v q'} (hq : γ.lookup c = some (v :: q')) :
      Fires env N (.recv c x) σ γ (.recv c v) (storeUpdate σ x v) (γ.insert c q')

/-- Offering exactly the event `e`, the store untouched. -/
def pinFire (e : Evt) : Evt → LocalStore → ChanView → LocalStore → Prop :=
  fun evt σ _ σ' => evt = e ∧ σ' = σ

variable {env : FnEnv}

/-- A local step offers its event, and has the event's effect. -/
theorem LocalTr.toOffer {s s' : LocalState} {l : LocalLabel} (h : LocalTr env N s l s') :
    ∃ e, HOffer N (pinFire e) s ⟨s'.proc, s.store, s.view⟩ ∧
      Evt.Fires env N e s.store s.view l.base s'.store s'.view := by
  induction h with
  | divStep => exact ⟨hangEvt, .div ⟨rfl, rfl⟩, .comp⟩
  | evtComp => exact ⟨_, .here ⟨rfl, rfl⟩, .comp⟩
  | evtSend hq hlt => exact ⟨_, .here ⟨rfl, rfl⟩, .send hq hlt⟩
  | evtLoss hq hfull => exact ⟨_, .here ⟨rfl, rfl⟩, .loss hq hfull⟩
  | evtRecv hq => exact ⟨_, .here ⟨rfl, rfl⟩, .recv hq⟩
  | guardT hb _ ih => obtain ⟨e, ho, hf⟩ := ih; exact ⟨e, .guardT hb ho, by rw [gmerge_base]; exact hf⟩
  | extL _ ih => obtain ⟨e, ho, hf⟩ := ih; exact ⟨e, .extL ho, hf⟩
  | extR _ ih => obtain ⟨e, ho, hf⟩ := ih; exact ⟨e, .extR ho, hf⟩
  | seqStep _ ih => obtain ⟨e, ho, hf⟩ := ih; exact ⟨e, .seqStep ho, hf⟩
  | seqTerm ht _ ih => obtain ⟨e, ho, hf⟩ := ih; exact ⟨e, .seqTerm ht ho, hf⟩
  | muUnfold _ ih => obtain ⟨e, ho, hf⟩ := ih; exact ⟨e, .muUnfold ho, hf⟩

/-- An offer of an event that fires is a local step. -/
theorem HOffer.toLocalTr {e : Evt} {s s' : LocalState} (h : HOffer N (pinFire e) s s') :
    ∀ {b σ' γ'}, Evt.Fires env N e s.store s.view b σ' γ' →
      ∃ l, LocalTr env N s l ⟨s'.proc, σ', γ'⟩ ∧ l.base = b := by
  induction h with
  | here hp =>
    obtain ⟨rfl, -⟩ := hp
    intro b σ' γ' hf
    cases hf with
    | comp => exact ⟨_, .evtComp, rfl⟩
    | send hq hlt => exact ⟨_, .evtSend hq hlt, rfl⟩
    | loss hq hfull => exact ⟨_, .evtLoss hq hfull, rfl⟩
    | recv hq => exact ⟨_, .evtRecv hq, rfl⟩
  | div hp =>
    obtain ⟨rfl, -⟩ := hp
    intro b σ' γ' hf
    cases hf; exact ⟨_, .divStep, rfl⟩
  | guardT hb _ ih => intro b σ' γ' hf; obtain ⟨l, h', hl⟩ := ih hf; exact ⟨_, .guardT hb h', by rw [gmerge_base, hl]⟩
  | extL _ ih => intro b σ' γ' hf; obtain ⟨l, h', hl⟩ := ih hf; exact ⟨_, .extL h', hl⟩
  | extR _ ih => intro b σ' γ' hf; obtain ⟨l, h', hl⟩ := ih hf; exact ⟨_, .extR h', hl⟩
  | seqStep _ ih => intro b σ' γ' hf; obtain ⟨l, h', hl⟩ := ih hf; exact ⟨_, .seqStep h', hl⟩
  | seqTerm ht _ ih => intro b σ' γ' hf; obtain ⟨l, h', hl⟩ := ih hf; exact ⟨_, .seqTerm ht h', hl⟩
  | muUnfold _ ih => intro b σ' γ' hf; obtain ⟨l, h', hl⟩ := ih hf; exact ⟨_, .muUnfold h', hl⟩

namespace Ccfg

variable {G : Ccfg}

/-- A step of the graph offers its event, and has the event's effect. -/
theorem Step.toOffer {s s' : CcfgState} {l : LocalLabel} (h : Step G env N s l s') :
    ∃ e, EvtOffer G (pinFire e) s ⟨s'.loc, s.store, s.view⟩ ∧
      Evt.Fires env N e s.store s.view l.base s'.store s'.view := by
  induction h with
  | comp he hevt hg => exact ⟨_, .here he hevt hg ⟨rfl, rfl⟩, by rw [edgeLabel_base]; exact .comp⟩
  | send he hevt hg hq hlt =>
    exact ⟨_, .here he hevt hg ⟨rfl, rfl⟩, by rw [edgeLabel_base]; exact .send hq hlt⟩
  | loss he hevt hg hq hfull =>
    exact ⟨_, .here he hevt hg ⟨rfl, rfl⟩, by rw [edgeLabel_base]; exact .loss hq hfull⟩
  | recv he hevt hg hq => exact ⟨_, .here he hevt hg ⟨rfl, rfl⟩, by rw [edgeLabel_base]; exact .recv hq⟩
  | eps he hevt hg _ ih => obtain ⟨e, ho, hf⟩ := ih; exact ⟨e, .eps he hevt hg ho, hf⟩

/-- An offer of the graph, of an event that fires, is a step. -/
theorem EvtOffer.toStep {e : Evt} {s s' : CcfgState} (h : EvtOffer G (pinFire e) s s') :
    ∀ {b σ' γ'}, Evt.Fires env N e s.store s.view b σ' γ' →
      ∃ l, Step G env N s l ⟨s'.loc, σ', γ'⟩ ∧ l.base = b := by
  induction h with
  | here he hevt hg hp =>
    obtain ⟨rfl, -⟩ := hp
    intro b σ' γ' hf
    cases hf with
    | comp => exact ⟨_, .comp he hevt hg, edgeLabel_base _ _⟩
    | send hq hlt => exact ⟨_, .send he hevt hg hq hlt, edgeLabel_base _ _⟩
    | loss hq hfull => exact ⟨_, .loss he hevt hg hq hfull, edgeLabel_base _ _⟩
    | recv hq => exact ⟨_, .recv he hevt hg hq, edgeLabel_base _ _⟩
  | eps he hevt hg _ ih =>
    intro b σ' γ' hf; obtain ⟨l, h', hl⟩ := ih hf; exact ⟨l, .eps he hevt hg h', hl⟩

/-- A step by its first edge is an offer by its first edge. -/
theorem StepVia.toOfferVia {e : Edge} {σ γ l} {s' : CcfgState} (h : StepVia G env N e σ γ l s') :
    ∃ evt, EvtOfferVia G (pinFire evt) e σ γ ⟨s'.loc, σ, γ⟩ ∧
      Evt.Fires env N evt σ γ l.base s'.store s'.view := by
  cases h with
  | comp hevt hg => exact ⟨_, .here hevt hg ⟨rfl, rfl⟩, by rw [edgeLabel_base]; exact .comp⟩
  | send hevt hg hq hlt => exact ⟨_, .here hevt hg ⟨rfl, rfl⟩, by rw [edgeLabel_base]; exact .send hq hlt⟩
  | loss hevt hg hq hfull =>
    exact ⟨_, .here hevt hg ⟨rfl, rfl⟩, by rw [edgeLabel_base]; exact .loss hq hfull⟩
  | recv hevt hg hq => exact ⟨_, .here hevt hg ⟨rfl, rfl⟩, by rw [edgeLabel_base]; exact .recv hq⟩
  | eps hevt hg hnext => obtain ⟨evt, ho, hf⟩ := hnext.toOffer; exact ⟨evt, .eps hevt hg ho, hf⟩

end Ccfg

-- ═══════════════════════════════════════════════════════════════════
-- The step simulations, as corollaries
-- ═══════════════════════════════════════════════════════════════════

/-- `Located.fwd`, statement unchanged but for the unused capacity bound. -/
theorem Located.fwd' {G : Ccfg} {envF : FnEnv} {N : ChanId → ℕ}
    {s s' : LocalState} {l : LocalLabel} (hstep : LocalTr envF N s l s') :
    ∀ {env : LoopEnv} {ℓᵢ ℓₒ : ℕ} {g : Option BExpr} {E : List Edge} {L : ℕ → Prop},
      Located G env s.proc ℓᵢ ℓₒ g E L →
      (G.Owns ℓᵢ E ∨ s.proc.leads ∨ g ≠ none) →
      FlattenWf s.proc →
      guardHolds s.store s.view g →
      ∃ ℓ' l' E' L', Ccfg.Step G envF N ⟨ℓᵢ, s.store, s.view⟩ l' ⟨ℓ', s'.store, s'.view⟩ ∧
        l'.base = l.base ∧ Located G env s'.proc ℓ' ℓₒ none E' L' ∧ (∀ ℓ, L' ℓ → L ℓ) ∧
        ((G.Owns ℓ' E' ∧ L' ℓ') ∨ (ℓ' = ℓₒ ∧ s'.proc.isSkip = true ∧ E' = [])) := by
  intro env ℓᵢ ℓₒ g E L hloc hexact hwf hg
  obtain ⟨e, ho, hf⟩ := hstep.toOffer
  obtain ⟨ℓ', E', L', hof, hloc', hsub, hres⟩ := Located.fwd_hoffer ho hloc hexact hwf hg
  obtain ⟨l', hst, hb⟩ := hof.toStep hf
  exact ⟨ℓ', l', E', L', hst, hb, hloc', hsub, hres⟩

/-- `Located.bwd`; the step from the exit keeps the event, not the guard
    annotation of the label. -/
theorem Located.bwd' {G : Ccfg} {envF : FnEnv} {N : ChanId → ℕ} {σ σ' : LocalStore}
    {γ γ' : ChanView} {ℓ' : ℕ} {l' : LocalLabel} {env ρ ℓᵢ ℓₒ g E L}
    (hloc : Located G env ρ ℓᵢ ℓₒ g E L) (hexact : G.Owns ℓᵢ E ∨ ρ.leads ∨ g ≠ none)
    (hwf : OpenWf ρ) (e : Edge) (he : e ∈ E)
    (hst : Ccfg.StepVia G envF N e σ γ l' ⟨ℓ', σ', γ'⟩) :
    guardHolds σ γ g ∧
      ((∃ ρ' l, LocalTr envF N ⟨ρ, σ, γ⟩ l ⟨ρ', σ', γ'⟩ ∧ l.base = l'.base ∧
          Residual G env ρ' ℓ' ℓₒ L) ∨
        (terminated N σ γ ρ ∧
          ∃ l'', Ccfg.Step G envF N ⟨ℓₒ, σ, γ⟩ l'' ⟨ℓ', σ', γ'⟩ ∧ l''.base = l'.base)) := by
  obtain ⟨evt, hvia, hf⟩ := hst.toOfferVia
  obtain ⟨hg, hres⟩ := hloc.bwd_hoffer (N := N) hexact hwf e he hvia
  refine ⟨hg, hres.imp ?_ ?_⟩
  · rintro ⟨ρ', ho, hr⟩
    obtain ⟨l, hstep, hb⟩ := ho.toLocalTr hf
    exact ⟨ρ', l, hstep, hb, hr⟩
  · rintro ⟨ht, ho⟩
    exact ⟨ht, ho.toStep hf⟩

/-- `tailRec_localTr` and `FlattenWf.step`, from their offer versions. -/
theorem tailRec_localTr' {s s' : LocalState} {l : LocalLabel} (h : LocalTr env N s l s')
    (ht : s.proc.tailRec) (hg : s.proc.allMuGuarded) (hm : s.proc.musClosed) : s'.proc.tailRec :=
  let ⟨_, ho, _⟩ := h.toOffer
  ho.tailRec ht hg hm

theorem FlattenWf.step' {s s' : LocalState} {l : LocalLabel}
    (h : LocalTr env N s l s') (hw : FlattenWf s.proc) : FlattenWf s'.proc :=
  let ⟨_, ho, _⟩ := h.toOffer
  have := FlattenWf.hoffer ho hw
  this

/-- `EvtOffer.recv_localTr` (Ring/MachineEnabled.lean), an instance. -/
example {c : ChanId} {v : Val} {e : Evt} {s s' : LocalState} (h : HOffer N (pinFire e) s s')
    {x : ℕ} (he : e = .recv c x) {q : List Val} (hq : s.view.lookup c = some (v :: q)) :
    ∃ l s'', LocalTr env N s l s'' ∧ l.base = .recv c v := by
  subst he
  obtain ⟨l, h', hl⟩ := h.toLocalTr (env := env) (.recv hq)
  exact ⟨l, _, h', hl⟩

/-- `IRel.bwd` goes through with the weaker second disjunct. -/
example {body : Proc} {envF : FnEnv} {N : ChanId → ℕ} {ρ : Proc} {σ σ' γ γ'} {ℓ ℓ' : ℕ}
    {l' : LocalLabel} {E L}
    (hst : Ccfg.Step body.toCcfg envF N ⟨ℓ, σ, γ⟩ l' ⟨ℓ', σ', γ'⟩)
    (hwf : FlattenWf ρ)
    (hloc : Located body.toCcfg (fun _ => none) ρ ℓ 1 none E L) (hown : body.toCcfg.Owns ℓ E) :
    ∃ ρ' l, LocalTr envF N ⟨ρ, σ, γ⟩ l ⟨ρ', σ', γ'⟩ ∧ l.base = l'.base ∧
      ∃ E' L', Located body.toCcfg (fun _ => none) ρ' ℓ' 1 none E' L' ∧ body.toCcfg.Owns ℓ' E' := by
  obtain ⟨e, he, hsrc, hvia⟩ := hst.via
  obtain ⟨-, hres⟩ := hloc.bwd' (Or.inl hown) hwf.toOpen e (hown e he hsrc) hvia
  rcases hres with ⟨ρ', l, hstep, hb, hr⟩ | ⟨-, _, hexit, -⟩
  · obtain ⟨E', L', hloc', -, hres'⟩ := hr.closed
    refine ⟨ρ', l, hstep, hb, E', L', hloc', ?_⟩
    rcases hres' with ⟨hown', -⟩ | ⟨rfl, -, rfl⟩
    · exact hown'
    · exact Proc.toCcfg_exit_owns_nil body
  · obtain ⟨e', he', hsrc', -⟩ := hexit.via
    exact absurd (Proc.toCcfg_exit_owns_nil body e' he' hsrc') (by simp)

end CoreFi

#print axioms CoreFi.Located.fwd'
#print axioms CoreFi.Located.bwd'
