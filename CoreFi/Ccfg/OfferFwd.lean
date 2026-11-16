module

public import CoreFi.Ccfg.Offers

/-!
# Offers, forward: a located term's offer is the graph's

An offer of a located term is an offer of the graph from its location, to the
same store and view, and the residual is located at the target
(`Located.fwd_offer`): the offer analogue of `Located.fwd`, by the same
induction, the offer's leaf being an edge whose event is offered.
-/

@[expose] public section

namespace CoreFi

variable {N : ChanId → ℕ} {fire : Evt → LocalStore → ChanView → LocalStore → Prop}

/-- **Offers, forward.** An offer of a located term is an offer of the graph
    from its location, to the same store and view, and the residual is
    located at the target: exactly and within the term's footprint, or
    skip-like at the exit. -/
theorem Located.fwd_offer {G : Ccfg} {s s' : LocalState} (hoff : EvtOffer N fire s s') :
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
    | seq_skipL hs h₂ => exact absurd hoff' (Proc.isSkip_no_offer hs)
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
    | seq_skipR hs h₁ => exact absurd hoff' (Proc.isSkip_no_offer hs)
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

end CoreFi
