module

public import CoreFi.Ccfg.FlattenBwd
public import CoreFi.Metatheory.Offers

/-!
# Offers on the graph: what a rendezvous takes

G-Sync moves the two ends of a rendezvous by offers (`SendOffer`,
`RecvOffer`), not by local steps: the llts has no rule for a synchronous
event, nor has the graph's interpretation. A graph offers from a location,
through event-less edges whose guards hold, an edge whose event is offered
(`Ccfg.EvtOffer`). The offers are generic in what the event does, sends and
receives being instances (`sendFire`, `recvFire`), so that what follows is
proved once.

This module has the facts carried across an offer — the simulation's bundle
(`FlattenWf.offer`, from `EvtOffer.residual`), substitution
(`EvtOffer.subst_exact`) — that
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

/-- The simulation's bundle, across an offer. -/
theorem FlattenWf.offer {s s' : LocalState} (h : EvtOffer N fire s s') (hw : FlattenWf s.proc) :
    FlattenWf s'.proc :=
  hw.residual h.residual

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
