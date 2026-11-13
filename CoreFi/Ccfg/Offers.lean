module

public import CoreFi.Ccfg.FlattenBwd

/-!
# Offers on the graph: what a rendezvous takes

G-Sync moves the two ends of a rendezvous by offers (`SendOffer`,
`RecvOffer`), not by local steps: the llts has no rule for a synchronous
event, nor has the graph's interpretation. A graph offers what a located
term offers: from its location, through event-less edges whose guards hold,
an edge whose event is offered (`Ccfg.EvtOffer`), and the term's residual is
located at that edge's target (`Located.fwd_offer`); and conversely, an offer
through an edge of a located term is the term's own, or the term has
terminated and the offer is from its exit (`Located.bwd_offer`). Both are
stated once, for the generic offers `EvtOffer` and `Ccfg.EvtOffer`, of which
sends and receives are instances (`sendFire`, `recvFire`).

The term-side facts the proofs carry across an offer are those carried across
a step: the structural bundle (`EvtOffer.structure`), tail recursion
(`EvtOffer.tailRec`), Wf3's syntactic half (`EvtOffer.choicesLead`), and
substitution (`EvtOffer.subst_exact`).
-/

@[expose] public section

namespace CoreFi

variable {N : ChanId → ℕ} {fire : Evt → LocalStore → ChanView → LocalStore → Prop}

-- ───────────────────────────────────────────────────────────────────
-- Across an offer, the bundle
-- ───────────────────────────────────────────────────────────────────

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

/-- Tail recursion, across an offer. -/
theorem EvtOffer.tailRec {s s' : LocalState} (h : EvtOffer N fire s s') :
    s.proc.tailRec → s.proc.allMuGuarded → s.proc.musClosed → s'.proc.tailRec := by
  induction h with
  | here => intro ht _ _; exact ht
  | guardT _ _ ih => intro ht hg hm; exact ih ht hg hm
  | extL _ ih => intro ht hg hm; exact ih ht.1 hg.1 hm.1
  | extR _ ih => intro ht hg hm; exact ih ht.2 hg.2 hm.2
  | seqStep hoff ih =>
      intro ht hg hm
      obtain ⟨hcl, ht₁, ht₂⟩ := ht
      exact ⟨(EvtOffer.structure hoff hcl hg.1 hm.1).1, ih ht₁ hg.1 hm.1, ht₂⟩
  | seqTerm _ _ ih => intro ht hg hm; exact ih ht.2.2 hg.2 hm.2
  | @muUnfold z ρ _ _ _ _ ih =>
      intro ht hg hm
      exact ih (Proc.tailRec_subst ht ρ ht) (allMuGuarded_subst hg ρ hm.2 hg.2)
        (musClosed_subst hm ρ hm.2)

/-- Every side of every choice leads, across an offer. -/
theorem EvtOffer.choicesLead {s s' : LocalState} (h : EvtOffer N fire s s') :
    s.proc.closed → s.proc.allMuGuarded → s.proc.musClosed →
    s.proc.choicesLead → s'.proc.choicesLead := by
  induction h with
  | here => intro _ _ _ hw; exact hw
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
theorem FlattenWf.offer {s s' : LocalState} (h : EvtOffer N fire s s') (hw : FlattenWf s.proc) :
    FlattenWf s'.proc :=
  have hl := EvtOffer.structure h hw.closed hw.guarded hw.mus
  { grammatical := ⟨hl.1, hl.2.1, hl.2.2, EvtOffer.tailRec h hw.tail hw.guarded hw.mus⟩
    choices := EvtOffer.choicesLead h hw.closed hw.guarded hw.mus hw.choices }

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
    refine .seqTerm ?_ (ih hr.2 hg.2 hm.2)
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

/-- A skip-like term offers nothing. -/
theorem Proc.isSkip_no_offer :
    ∀ {ρ : Proc}, ρ.isSkip = true → ∀ {σ : LocalStore} {γ : ChanView} {s' : LocalState},
      ¬ EvtOffer N fire ⟨ρ, σ, γ⟩ s'
  | .skip, _, _, _, _, h => by cases h
  | .seq ρ₁ ρ₂, hs, _, _, _, h => by
      simp only [Proc.isSkip, Bool.and_eq_true] at hs
      cases h with
      | seqStep h₁ => exact isSkip_no_offer hs.1 h₁
      | seqTerm _ h₂ => exact isSkip_no_offer hs.2 h₂
  | .div, h, _, _, _, _ | .rvar _, h, _, _, _, _ | .evtPfx _ _, h, _, _, _, _
  | .guard _ _, h, _, _, _, _ | .extChoice _ _, h, _, _, _, _
  | .mu _ _, h, _, _, _, _ => by simp [Proc.isSkip] at h

-- ───────────────────────────────────────────────────────────────────
-- Waiting on a receive is offering one
-- ───────────────────────────────────────────────────────────────────

/-- `waitsOn` reads the shallow structure only, as `canStep` does: under
    guarded recursion, substitution does not change it. -/
theorem waitsOn_subst {x : Var} {A : Proc} {σ : LocalStore} {γ : ChanView} {c : ChanId} :
    ∀ ρ : Proc, ρ.recGuarded → (waitsOn N σ γ (substProc x A ρ) c ↔ waitsOn N σ γ ρ c)
  | .skip, _ | .div, _ => Iff.rfl
  | .rvar _, hg => hg.elim
  | .evtPfx e k, _ => by cases e <;> exact Iff.rfl
  | .guard _ ρ, hg => and_congr Iff.rfl (waitsOn_subst ρ hg)
  | .extChoice ρ₁ ρ₂, hg => or_congr (waitsOn_subst ρ₁ hg.1) (waitsOn_subst ρ₂ hg.2)
  | .seq ρ₁ ρ₂, hg =>
      or_congr (waitsOn_subst ρ₁ hg.1)
        (and_congr (by rw [terminated_subst hg.1]) (waitsOn_subst ρ₂ hg.2))
  | .mu y ρ, hg => by
      by_cases h : x == y
      · simp only [substProc, h, ite_true]
      · simp only [substProc, h]
        exact waitsOn_subst ρ hg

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
        (fun ⟨ht, h⟩ => let ⟨s', h'⟩ := of_waitsOn v ρ₂ hr.2 hg.2 hm.2 h; ⟨s', .seqTerm ht h'⟩)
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
  | seqTerm ht _ ih => intro hr; exact Or.inr ⟨ht, ih hr.2⟩
  | @muUnfold y ρ _ _ _ _ ih => intro hr; exact (waitsOn_subst ρ hr).mp (ih (recGuarded_subst ρ hr))

/-- A receive is no computation event. -/
theorem recvFire_not_comp {c : ChanId} {v : Val} :
    ∀ a blk σ γ σ', ¬ recvFire c v (.comp a blk) σ γ σ' := by
  rintro _ _ _ _ _ ⟨_, h, -⟩; cases h

/-- A send is no computation event. -/
theorem sendFire_not_comp {c : ChanId} {v : Val} :
    ∀ a blk σ γ σ', ¬ sendFire c v (.comp a blk) σ γ σ' := by
  rintro _ _ _ _ _ ⟨_, h, -⟩; cases h

-- ───────────────────────────────────────────────────────────────────
-- A graph's offer by its first edge
-- ───────────────────────────────────────────────────────────────────

/-- A graph offer whose first edge is `e`. -/
inductive Ccfg.EvtOfferVia (G : Ccfg) (fire : Evt → LocalStore → ChanView → LocalStore → Prop)
    (e : Edge) : LocalStore → ChanView → CcfgState → Prop
  | here {evt : Evt} {σ σ' : LocalStore} {γ : ChanView} (hevt : e.evt = some evt)
      (hg : guardHolds σ γ e.guard) (hf : fire evt σ γ σ') :
      Ccfg.EvtOfferVia G fire e σ γ ⟨e.target, σ', γ⟩
  | eps {σ γ s'} (hevt : e.evt = none) (hg : guardHolds σ γ e.guard)
      (hnext : Ccfg.EvtOffer G fire ⟨e.target, σ, γ⟩ s') :
      Ccfg.EvtOfferVia G fire e σ γ s'

/-- A graph waits on a receive on `c` at a location: it offers one. -/
def Ccfg.WaitsOn (G : Ccfg) (ℓ : ℕ) (σ : LocalStore) (γ : ChanView) (c : ChanId) : Prop :=
  ∃ v c', Ccfg.EvtOffer G (recvFire c v) ⟨ℓ, σ, γ⟩ c'

namespace Ccfg

variable {G : Ccfg}

/-- An offer from `ℓ` through a silent prefix is an offer of the prefix's
    target. -/
theorem EvtOffer.of_silent {ℓ ℓ' σ γ s'} (hs : Silent G ℓ ℓ' σ γ)
    (h : EvtOffer G fire ⟨ℓ', σ, γ⟩ s') : EvtOffer G fire ⟨ℓ, σ, γ⟩ s' := by
  induction hs with
  | refl => exact h
  | eps he hevt hg _ ih => exact .eps he hevt hg (ih h)

theorem EvtOffer.via {ℓ σ γ s'} (h : EvtOffer G fire ⟨ℓ, σ, γ⟩ s') :
    ∃ e ∈ G.edges, e.src = ℓ ∧ EvtOfferVia G fire e σ γ s' := by
  generalize hs : (⟨ℓ, σ, γ⟩ : CcfgState) = s at h
  cases h with
  | here he hevt hg hf => cases hs; exact ⟨_, he, rfl, .here hevt hg hf⟩
  | eps he hevt hg hnext => cases hs; exact ⟨_, he, rfl, .eps hevt hg hnext⟩

/-- An offer through an event edge is the offer of the prefix: the edge's
    guard holds and its target is reached. -/
theorem EvtOfferVia.evt {e : Edge} {σ σ' γ γ' ℓ'} {evt : Evt} {k : Proc}
    (hevt : e.evt = some evt) (h : EvtOfferVia G fire e σ γ ⟨ℓ', σ', γ'⟩) :
    guardHolds σ γ e.guard ∧ ℓ' = e.target ∧
      CoreFi.EvtOffer N fire ⟨.evtPfx evt k, σ, γ⟩ ⟨k, σ', γ'⟩ := by
  cases h with
  | here hevt' hg hf => rw [hevt] at hevt'; cases hevt'; exact ⟨hg, rfl, .here hf⟩
  | eps hevt' => rw [hevt] at hevt'; cases hevt'

end Ccfg

-- ───────────────────────────────────────────────────────────────────
-- Forward: a located term's offer is the graph's
-- ───────────────────────────────────────────────────────────────────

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

-- ───────────────────────────────────────────────────────────────────
-- Backward: the graph's offer is a located term's
-- ───────────────────────────────────────────────────────────────────

/-- **Offers, backward, by the first edge.** An offer of the graph through an
    edge of a located term is the term's own offer, to the same store and
    view, with its residual located at the target; or the term has
    terminated, its guard holds, and the offer is one from its exit. `fire`
    offers no computation event, so `Ω`'s edge offers nothing. -/
theorem Located.bwd_offer {G : Ccfg} {σ σ' : LocalStore} {γ γ' : ChanView} {ℓ' : ℕ}
    (hfire : ∀ a blk σ γ σ', ¬ fire (.comp a blk) σ γ σ') :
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
  | div _ _ _ _ _ _ =>
    intro _ _ e he hst
    simp only [List.mem_singleton] at he; subst he
    cases hst with
    | here hevt _ hf =>
      simp only [hangEvt, Option.some.injEq] at hevt
      subst hevt
      exact (hfire _ _ _ _ _ hf).elim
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
          (EvtOffer.structure hoff hwf.tail.1 hwf.guarded.1 hwf.mus.1).1
        exact (show False from hcl).elim
    · obtain ⟨e', he', hsrc, hvia⟩ := hoff_m.via
      obtain ⟨-, hres₂⟩ := ih₂ (Or.inl hown) hwf.seq_right e' (hown e' he' hsrc) hvia
      rcases hres₂ with ⟨ρ₂', hoff₂, hr⟩ | ⟨ht₂, hoff_o⟩
      · exact Or.inl ⟨ρ₂', .seqTerm ht₁ hoff₂, hr.mono (fun ℓ hℓ => (hL _).mpr (Or.inr hℓ))⟩
      · refine Or.inr ⟨?_, hoff_o⟩
        rw [terminated]; exact ⟨ht₁, ht₂⟩
  | @seq_skipL _ ρ₁ ρ₂ ℓᵢ ℓₒ g E₂ L₂ hsk h₂ ih₂ =>
    intro hexact hwf e he hst
    have hexact₂ : G.Owns ℓᵢ E₂ ∨ ρ₂.leads ∨ g ≠ none :=
      hexact.imp id (Or.imp (fun h => (Proc.isSkip_not_leads _ hsk h).elim) id)
    obtain ⟨hg, hres₂⟩ := ih₂ hexact₂ hwf.seq_right e he hst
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
          (EvtOffer.structure hoff hwf.tail.1 hwf.guarded.1 hwf.mus.1).1
        exact (show False from hcl).elim
    · refine Or.inr ⟨?_, hoff_o⟩
      rw [terminated]; exact ⟨ht₁, Proc.isSkip_terminated _ hsk⟩
  | seq_rvar => intro _ hwf; exact (show False from hwf.recG.2).elim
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
      have htail' : ρ₀'.tailRec := EvtOffer.tailRec hoff hwfb.tail hwfb.guarded hwfb.mus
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
