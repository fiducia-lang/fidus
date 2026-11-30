module

public import CoreFi.Ccfg.Located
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

This module has the graph's offer by its first edge (`Ccfg.EvtOfferVia`),
waiting on a receive on the graph (`Ccfg.WaitsOn`), and the graph's half of
"a step is an offer of its event, plus the event's effect"
(`Ccfg.Step.toOffer`, `Ccfg.EvtOffer.toStep`; the term's half is
`LocalTr.toOffer`, `EvtOffer.toLocalTr`, `SyncOffers.lean`). That a located
term offers what its location does is `FlattenFwd.lean` and
`FlattenBwd.lean`, where the simulations of steps follow from it.
-/

@[expose] public section

namespace CoreFi

variable {N : ChanId → ℕ} {fire : Evt → LocalStore → ChanView → LocalStore → Prop}

-- ───────────────────────────────────────────────────────────────────
-- Across an offer, the bundle
-- ───────────────────────────────────────────────────────────────────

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

variable {env : FnEnv}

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

end Ccfg

end CoreFi
