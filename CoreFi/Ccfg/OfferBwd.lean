module

public import CoreFi.Ccfg.OfferFwd

/-!
# Offers, backward: the graph's offer is a located term's

An offer of the graph through an edge of a located term is the term's own,
with its residual located at the target, or the term has terminated and the
offer is from its exit (`Located.bwd_offer`): the offer analogue of
`Located.bwd`, by induction on the located derivation.
-/

@[expose] public section

namespace CoreFi

variable {N : ChanId → ℕ} {fire : Evt → LocalStore → ChanView → LocalStore → Prop}

/-- **Offers, backward, by the first edge.** An offer of the graph through an
    edge of a located term is the term's own offer, to the same store and
    view, with its residual located at the target; or the term has
    terminated, its guard holds, and the offer is one from its exit. -/
theorem Located.bwd_offer {G : Ccfg} {σ σ' : LocalStore} {γ γ' : ChanView} {ℓ' : ℕ} :
    ∀ {env ρ ℓᵢ ℓₒ g E L}, Located G env ρ ℓᵢ ℓₒ g E L →
      (G.Owns ℓᵢ E ∨ ρ.leads ∨ g ≠ none) →
      OpenWf ρ →
      ∀ e ∈ E, Ccfg.EvtOfferVia G fire e σ γ ⟨ℓ', σ', γ'⟩ →
      guardHolds σ γ g ∧
        ((∃ ρ', EvtOffer N fire ⟨ρ, σ, γ⟩ ⟨ρ', σ', γ'⟩ ∧ Residual G env ρ' ℓ' ℓₒ L) ∨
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
    obtain ⟨hg, rfl, hoff⟩ := hst.evt (N := N) (k := k) rfl
    exact ⟨hg, Or.inl ⟨k, hoff, Or.inl
      ⟨[], fun _ => False, Located.of_isSkip hs, fun _ h => h.elim, Or.inr ⟨rfl, hs, rfl⟩⟩⟩⟩
  | @evtPfx_rvar _ _ y _ _ _ _ _ hne hy he hL =>
    intro _ _ e he hst
    simp only [List.mem_singleton] at he; subst he
    obtain ⟨hg, rfl, hoff⟩ := hst.evt (N := N) (k := .rvar y) rfl
    exact ⟨hg, Or.inl ⟨_, hoff, Or.inr ⟨y, rfl, hy⟩⟩⟩
  | @evtPfx env e₀ k ℓᵢ ℓₒ g ℓ'' E' L L' hne he hk hown hL =>
    intro _ hwf e he hst
    simp only [List.mem_singleton] at he; subst he
    have hres : Residual G env k ℓ'' ℓₒ L := by
      rcases hk.start_mem hwf.choices with hst' | ⟨hsk, rfl, -, rfl⟩
      · exact Or.inl ⟨E', L', hk, fun ℓ hℓ => (hL _).mpr (Or.inr hℓ), Or.inl ⟨hown, hst'⟩⟩
      · exact Or.inl ⟨_, L', hk, fun ℓ hℓ => (hL _).mpr (Or.inr hℓ), Or.inr ⟨rfl, hsk, rfl⟩⟩
    obtain ⟨hg, rfl, hoff⟩ := hst.evt (N := N) (k := k) rfl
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
          (hoff.residual.structure hwf.tail.1 hwf.guarded.1 hwf.mus.1).1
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
          (hoff.residual.structure hwf.tail.1 hwf.guarded.1 hwf.mus.1).1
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
    · have hoff' : EvtOffer N fire ⟨substProc y (.mu y ρ₀) ρ₀, σ, γ⟩
          ⟨substProc y (.mu y ρ₀) ρ₀', σ', γ'⟩ :=
        EvtOffer.subst_exact hoff hwfb.recG hwfb.guarded hwfb.mus
      refine Or.inl ⟨_, .muUnfold hoff', ?_⟩
      have hmu : ∀ env', Located G env' (.mu y ρ₀) ℓᵢ ℓₒ none E L :=
        fun env' => (Located.mu hne h).env_any hwf.mu_closed
      have htail' : ρ₀'.tailRec := hoff.residual.tailRec hwfb.tail hwfb.guarded hwfb.mus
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

end CoreFi
