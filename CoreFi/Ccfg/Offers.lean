module

public import CoreFi.Ccfg.FlattenBwd

/-!
# Offers on the graph: what a rendezvous takes

G-Sync moves the two ends of a rendezvous by offers (`SendOffer`,
`RecvOffer`), not by local steps: the llts has no rule for a synchronous
event, nor has the graph's interpretation. A graph offers from a location,
through event-less edges whose guards hold, an edge whose event is offered
(`Ccfg.EvtOffer`). The offers are generic in what the event does, sends and
receives being instances (`sendFire`, `recvFire`), so that what follows is
proved once.

This module has the facts carried across an offer — the structural bundle
(`EvtOffer.structure`), tail recursion (`EvtOffer.tailRec`), Wf3's syntactic
half (`EvtOffer.choicesLead`), substitution (`EvtOffer.subst_exact`) — that
waiting on a receive is offering one (`EvtOffer.of_waitsOn`,
`EvtOffer.waitsOn`, and on the graph `Ccfg.WaitsOn`), and a graph's offer by
its first edge. That a located term offers what its location does is
`OfferFwd.lean` and `OfferBwd.lean`.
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
      or_congr (waitsOn_subst ρ₁ hg.1) (by
        rcases hg.2 with hg₂ | ⟨hact, -⟩
        · exact and_congr (by rw [terminated_subst hg.1]) (waitsOn_subst ρ₂ hg₂)
        · rw [terminated_subst hg.1]
          exact ⟨fun h => absurd h.1 hact.not_terminated,
            fun h => absurd h.1 hact.not_terminated⟩)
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

end CoreFi
