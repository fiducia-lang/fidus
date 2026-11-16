module

public import CoreFi.Ccfg.FlattenFwd

/-!
# Backward simulation: the graph's offers and steps are a located term's

The converse of `FlattenFwd`: every offer of the graph from a located term
is an offer of the term, or the term is terminated and the offer belongs to
whatever follows its exit (`Located.bwd_offer`). This is the one induction;
the same of steps (`Located.bwd`) follows from it, as a step is an offer of
its event plus the event's effect (`Ccfg.StepVia.toOfferVia`,
`EvtOffer.toLocalTr`). A silent path out of a term's footprint means the
term is terminated (`Located.silent_terminated`).

## Steps by their first edge

A step starts with one edge of the current location (`StepVia`, `Step.via`),
as an offer does (`Ccfg.EvtOfferVia`, `Offers.lean`); the backward proof is
by induction on the located derivation, routing that edge to the rule that
owns it.

## Open terms

Under a loop head the derivation is about the body with its variable free, so
the backward lemma is stated for open terms (`OpenWf`: guarded, not closed),
and a residual may be a bare variable, located at its loop head. Unfolding
then gives the closed offer (`EvtOffer.subst_exact`) and the located closed
residual (`Located.subst`).

## Preservation

What the simulations carry is invariant along a local step: the bundle
(`FlattenWf.step`).
-/

@[expose] public section

namespace CoreFi

-- ───────────────────────────────────────────────────────────────────
-- Steps by their first edge
-- ───────────────────────────────────────────────────────────────────

/-- A step whose first edge is `e`. -/
inductive Ccfg.StepVia (G : Ccfg) (env : FnEnv) (N : ChanId → ℕ) (e : Edge) :
    LocalStore → ChanView → LocalLabel → CcfgState → Prop
  | comp {a blk σ γ} (hevt : e.evt = some (.comp a blk)) (hg : guardHolds σ γ e.guard) :
      Ccfg.StepVia G env N e σ γ (edgeLabel e.guard (.comp a))
        ⟨e.target, Block.effect env blk σ γ, γ⟩
  | send {c ex σ γ q} (hevt : e.evt = some (.send c ex)) (hg : guardHolds σ γ e.guard)
      (hq : γ.lookup c = some q) (hlt : q.length < N c) :
      Ccfg.StepVia G env N e σ γ (edgeLabel e.guard (.send c (ex.eval σ γ)))
        ⟨e.target, σ, γ.insert c (q ++ [ex.eval σ γ])⟩
  | loss {c ex σ γ q} (hevt : e.evt = some (.send c ex)) (hg : guardHolds σ γ e.guard)
      (hq : γ.lookup c = some q) (hfull : q.length = N c) :
      Ccfg.StepVia G env N e σ γ (edgeLabel e.guard (.send c (ex.eval σ γ))) ⟨e.target, σ, γ⟩
  | recv {c x σ γ v q'} (hevt : e.evt = some (.recv c x)) (hg : guardHolds σ γ e.guard)
      (hq : γ.lookup c = some (v :: q')) :
      Ccfg.StepVia G env N e σ γ (edgeLabel e.guard (.recv c v))
        ⟨e.target, storeUpdate σ x v, γ.insert c q'⟩
  | eps {σ γ l s'} (hevt : e.evt = none) (hg : guardHolds σ γ e.guard)
      (hnext : Ccfg.Step G env N ⟨e.target, σ, γ⟩ l s') :
      Ccfg.StepVia G env N e σ γ l s'

namespace Ccfg

variable {G : Ccfg} {env : FnEnv} {N : ChanId → ℕ}

theorem Step.via {ℓ σ γ l s'} (h : Step G env N ⟨ℓ, σ, γ⟩ l s') :
    ∃ e ∈ G.edges, e.src = ℓ ∧ StepVia G env N e σ γ l s' := by
  generalize hs : (⟨ℓ, σ, γ⟩ : CcfgState) = s at h
  cases h with
  | comp he hevt hg => cases hs; exact ⟨_, he, rfl, .comp hevt hg⟩
  | send he hevt hg hq hlt => cases hs; exact ⟨_, he, rfl, .send hevt hg hq hlt⟩
  | loss he hevt hg hq hfull => cases hs; exact ⟨_, he, rfl, .loss hevt hg hq hfull⟩
  | recv he hevt hg hq => cases hs; exact ⟨_, he, rfl, .recv hevt hg hq⟩
  | eps he hevt hg hnext => cases hs; exact ⟨_, he, rfl, .eps hevt hg hnext⟩

/-- A step through an event edge is the local step of the prefix: the edge's
    guard holds, its target is reached, and the labels agree through `base`. -/
theorem StepVia.evt {e σ γ l' ℓ' σ' γ'} {evt : Evt} {k : Proc} (hevt : e.evt = some evt)
    (h : StepVia G env N e σ γ l' ⟨ℓ', σ', γ'⟩) :
    guardHolds σ γ e.guard ∧ ℓ' = e.target ∧
      ∃ l, LocalTr env N ⟨.evtPfx evt k, σ, γ⟩ l ⟨k, σ', γ'⟩ ∧ l.base = l'.base := by
  cases h with
  | comp hevt' hg =>
    rw [hevt] at hevt'; cases hevt'; exact ⟨hg, rfl, _, .evtComp, by rw [edgeLabel_base]; rfl⟩
  | send hevt' hg hq hlt =>
    rw [hevt] at hevt'; cases hevt'; exact ⟨hg, rfl, _, .evtSend hq hlt, by rw [edgeLabel_base]; rfl⟩
  | loss hevt' hg hq hfull =>
    rw [hevt] at hevt'; cases hevt'; exact ⟨hg, rfl, _, .evtLoss hq hfull, by rw [edgeLabel_base]; rfl⟩
  | recv hevt' hg hq =>
    rw [hevt] at hevt'; cases hevt'; exact ⟨hg, rfl, _, .evtRecv hq, by rw [edgeLabel_base]; rfl⟩
  | eps hevt' => rw [hevt] at hevt'; cases hevt'

theorem Silent.via {ℓ ℓ' σ γ} (h : Silent G ℓ ℓ' σ γ) :
    ℓ = ℓ' ∨ ∃ e ∈ G.edges, e.src = ℓ ∧ e.evt = none ∧ guardHolds σ γ e.guard ∧
      Silent G e.target ℓ' σ γ := by
  cases h with
  | refl => exact Or.inl rfl
  | eps he hevt hg hnext => exact Or.inr ⟨_, he, rfl, hevt, hg, hnext⟩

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

-- ───────────────────────────────────────────────────────────────────
-- Well-formedness of open terms and its preservation
-- ───────────────────────────────────────────────────────────────────

/-- The bundle for a possibly open term (a loop body under its binder):
    `FlattenWf` with `recGuarded` in place of `closed`. -/
structure OpenWf (ρ : Proc) : Prop where
  recG     : ρ.recGuarded
  guarded  : ρ.allMuGuarded
  mus      : ρ.musClosed
  tail     : ρ.tailRec
  choices  : ρ.choicesLead

theorem FlattenWf.toOpen {ρ : Proc} (h : FlattenWf ρ) :
    OpenWf ρ :=
  ⟨recGuarded_of_closed_allMuGuarded ρ h.closed h.guarded, h.guarded, h.mus, h.tail, h.choices⟩

/-- The bundle is preserved by a local step of a closed term. -/
theorem FlattenWf.step {env : FnEnv} {N : ChanId → ℕ} {s s' : LocalState} {l : LocalLabel}
    (h : LocalTr env N s l s') (hw : FlattenWf s.proc) :
    FlattenWf s'.proc :=
  hw.residual h.residual

-- ───────────────────────────────────────────────────────────────────
-- A silent path out of a term is through its exit
-- ───────────────────────────────────────────────────────────────────

/-- `OpenWf` of the sub-terms. -/
theorem OpenWf.guard_body {b ρ} (h : OpenWf (.guard b ρ)) : OpenWf ρ :=
  ⟨h.recG, h.guarded, h.mus, h.tail, h.choices⟩

theorem OpenWf.choice_left {ρ₁ ρ₂} (h : OpenWf (.extChoice ρ₁ ρ₂)) : OpenWf ρ₁ :=
  ⟨h.recG.1, h.guarded.1, h.mus.1, h.tail.1, h.choices.2.2.1⟩

theorem OpenWf.choice_right {ρ₁ ρ₂} (h : OpenWf (.extChoice ρ₁ ρ₂)) : OpenWf ρ₂ :=
  ⟨h.recG.2, h.guarded.2, h.mus.2, h.tail.2, h.choices.2.2.2⟩

theorem OpenWf.seq_left {ρ₁ ρ₂} (h : OpenWf (.seq ρ₁ ρ₂)) : OpenWf ρ₁ :=
  ⟨h.recG.1, h.guarded.1, h.mus.1, h.tail.2.1, h.choices.1⟩

/-- The right side of a `;`, once the left side has finished. -/
theorem OpenWf.seq_right {ρ₁ ρ₂} {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView}
    (h : OpenWf (.seq ρ₁ ρ₂)) (ht : terminated N σ γ ρ₁) : OpenWf ρ₂ :=
  ⟨h.recG.right ht, h.guarded.2, h.mus.2, h.tail.2.2, h.choices.2⟩

/-- The right side of a `;` whose left side is skip-like. -/
theorem OpenWf.seq_right_skip {ρ₁ ρ₂} (h : OpenWf (.seq ρ₁ ρ₂)) (hsk : ρ₁.isSkip = true) :
    OpenWf ρ₂ :=
  ⟨h.recG.2.resolve_right fun h' => Proc.not_acts_of_isSkip hsk h'.1, h.guarded.2, h.mus.2,
    h.tail.2.2, h.choices.2⟩

theorem OpenWf.mu_body {y ρ} (h : OpenWf (.mu y ρ)) : OpenWf ρ :=
  ⟨h.guarded.1, h.guarded.2, h.mus.2, h.tail, h.choices⟩

theorem OpenWf.mu_closed {y ρ} (h : OpenWf (.mu y ρ)) : (Proc.mu y ρ).closed :=
  h.mus.1

/-- From an exactly owned location, a silent path out of the footprint goes
    through the exit and the term is terminated, given the same for the paths
    from the term's own silent edges. -/
theorem Located.silent_terminated_of {G : Ccfg} {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView}
    {X : ℕ} {env ρ ℓ ℓₒ g E L} (h : Located G env ρ ℓ ℓₒ g E L) (hown : G.Owns ℓ E)
    (hwf : ρ.choicesLead)
    (hvia : ∀ e ∈ E, e.evt = none → guardHolds σ γ e.guard → Ccfg.Silent G e.target X σ γ →
      ¬ L X → guardHolds σ γ g ∧ terminated N σ γ ρ ∧ Ccfg.Silent G ℓₒ X σ γ)
    (hs : Ccfg.Silent G ℓ X σ γ) (hX : ¬ L X) :
    guardHolds σ γ g ∧ terminated N σ γ ρ ∧ Ccfg.Silent G ℓₒ X σ γ := by
  rcases hs.via with rfl | ⟨e, he, hsrc, hevt, hg, hs'⟩
  · rcases h.start_mem hwf with hst | ⟨hsk, rfl, rfl, -⟩
    · exact absurd hst hX
    · exact ⟨trivial, Proc.isSkip_terminated _ hsk, .refl⟩
  · exact hvia e (hown e he hsrc) hevt hg hs' hX

/-- The silent-path lemma, by the first edge: from a term's own edge `e`, an
    event-less one, a silent path to a location outside the footprint goes
    through the exit, and the term is terminated with its guard holding. -/
theorem Located.silent_terminated_via {G : Ccfg} {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView}
    {X : ℕ} :
    ∀ {env ρ ℓᵢ ℓₒ g E L}, Located G env ρ ℓᵢ ℓₒ g E L →
      OpenWf ρ →
      ∀ e ∈ E, e.evt = none → guardHolds σ γ e.guard → Ccfg.Silent G e.target X σ γ → ¬ L X →
      guardHolds σ γ g ∧ terminated N σ γ ρ ∧ Ccfg.Silent G ℓₒ X σ γ := by
  intro env ρ ℓᵢ ℓₒ g E L h
  induction h with
  | skip hne he hL =>
    intro _ e he hevt hg hs hX
    simp only [List.mem_singleton] at he; subst he
    exact ⟨hg, trivial, hs⟩
  | skip_here _ => intro _ e he; simp at he
  | div _ _ _ _ _ _ => intro _ e he hevt; simp only [List.mem_singleton] at he; subst he; simp at hevt
  | rvar => intro hwf; exact (show False from hwf.recG).elim
  | evtPfx_skip _ _ _ _ => intro _ e he hevt; simp only [List.mem_singleton] at he; subst he; simp at hevt
  | evtPfx_rvar _ _ _ _ => intro _ e he hevt; simp only [List.mem_singleton] at he; subst he; simp at hevt
  | evtPfx _ _ _ _ _ => intro _ e he hevt; simp only [List.mem_singleton] at he; subst he; simp at hevt
  | eps hne he hk hown hL ih =>
    intro hwf e he' hevt hg hs hX
    simp only [List.mem_singleton] at he'; subst he'
    obtain ⟨-, ht, hs'⟩ := hk.silent_terminated_of hown hwf.choices (ih hwf) hs
      (fun h => hX ((hL _).mpr (Or.inr h)))
    exact ⟨hg, ht, hs'⟩
  | @guard _ b ρ _ _ g _ _ _ ih =>
    intro hwf e he hevt hg hs hX
    obtain ⟨hpg, ht, hs'⟩ := ih hwf.guard_body e he hevt hg hs hX
    obtain ⟨hg', hb⟩ := (guardHolds_pendGuard g b).mp hpg
    exact ⟨hg', ⟨hb, ht⟩, hs'⟩
  | @extChoice _ ρ₁ ρ₂ _ _ _ _ _ _ _ _ _ _ hL ih₁ ih₂ =>
    intro hwf e he hevt hg hs hX
    -- The choice has terminated through the branch the silent path leaves by.
    rcases List.mem_append.mp he with he | he
    · obtain ⟨hg', ht, hs'⟩ :=
        ih₁ hwf.choice_left e he hevt hg hs (fun h => hX ((hL _).mpr (Or.inl h)))
      exact ⟨hg', Or.inl ht, hs'⟩
    · obtain ⟨hg', ht, hs'⟩ :=
        ih₂ hwf.choice_right e he hevt hg hs (fun h => hX ((hL _).mpr (Or.inr h)))
      exact ⟨hg', Or.inr ht, hs'⟩
  | @seq _ ρ₁ ρ₂ _ _ _ _ _ _ _ _ _ _ _ _ h₂ hown _ hL ih₁ ih₂ =>
    intro hwf e he hevt hg hs hX
    obtain ⟨hg', ht₁, hs₁⟩ := ih₁ hwf.seq_left e he hevt hg hs (fun h => hX ((hL _).mpr (Or.inl h)))
    obtain ⟨-, ht₂, hs₂⟩ := h₂.silent_terminated_of hown hwf.choices.2
      (ih₂ (hwf.seq_right ht₁)) hs₁ (fun h => hX ((hL _).mpr (Or.inr h)))
    exact ⟨hg', ⟨ht₁, ht₂⟩, hs₂⟩
  | @seq_skipL _ ρ₁ ρ₂ _ _ _ _ _ hsk _ ih₂ =>
    intro hwf e he hevt hg hs hX
    obtain ⟨hg', ht₂, hs₂⟩ := ih₂ (hwf.seq_right_skip hsk) e he hevt hg hs hX
    exact ⟨hg', ⟨Proc.isSkip_terminated _ hsk, ht₂⟩, hs₂⟩
  | @seq_skipR _ ρ₁ ρ₂ _ _ _ _ _ hsk _ ih₁ =>
    intro hwf e he hevt hg hs hX
    obtain ⟨hg', ht₁, hs₁⟩ := ih₁ hwf.seq_left e he hevt hg hs hX
    exact ⟨hg', ⟨ht₁, Proc.isSkip_terminated _ hsk⟩, hs₁⟩
  | seq_rvar => intro hwf; exact hwf.recG.2.elim (fun h => h.elim) (fun h => absurd rfl (h.2 _))
  | @mu _ y ρ _ _ _ _ _ _ ih =>
    intro hwf e he hevt hg hs hX
    obtain ⟨-, ht, hs'⟩ := ih hwf.mu_body e he hevt hg hs hX
    exact ⟨trivial, ht, hs'⟩

/-- **A silent path out of a located term goes through its exit.** -/
theorem Located.silent_terminated {G : Ccfg} {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView}
    {X : ℕ} {env ρ ℓᵢ ℓₒ g E L} (h : Located G env ρ ℓᵢ ℓₒ g E L) (hown : G.Owns ℓᵢ E)
    (hwf : OpenWf ρ)
    (hs : Ccfg.Silent G ℓᵢ X σ γ) (hX : ¬ L X) :
    guardHolds σ γ g ∧ terminated N σ γ ρ ∧ Ccfg.Silent G ℓₒ X σ γ :=
  h.silent_terminated_of hown hwf.choices (h.silent_terminated_via hwf) hs hX

-- ───────────────────────────────────────────────────────────────────
-- Backward simulation
-- ───────────────────────────────────────────────────────────────────

/-- Where a residual sits after a step: located at `ℓ'` (exactly and within the
    footprint, or skip-like at the exit), or a bare loop variable whose head
    is `ℓ'`. -/
def Residual (G : Ccfg) (env : LoopEnv) (ρ' : Proc) (ℓ' ℓₒ : ℕ) (L : ℕ → Prop) : Prop :=
  (∃ E' L', Located G env ρ' ℓ' ℓₒ none E' L' ∧ (∀ ℓ, L' ℓ → L ℓ) ∧
    ((G.Owns ℓ' E' ∧ L' ℓ') ∨ (ℓ' = ℓₒ ∧ ρ'.isSkip = true ∧ E' = []))) ∨
  (∃ z, ρ' = .rvar z ∧ env z = some ℓ')

theorem Residual.mono {G env ρ' ℓ' ℓₒ} {L L₂ : ℕ → Prop} (hsub : ∀ ℓ, L ℓ → L₂ ℓ)
    (h : Residual G env ρ' ℓ' ℓₒ L) : Residual G env ρ' ℓ' ℓₒ L₂ := by
  rcases h with ⟨E', L', hloc, hL, hres⟩ | h
  · exact Or.inl ⟨E', L', hloc, fun ℓ hℓ => hsub ℓ (hL ℓ hℓ), hres⟩
  · exact Or.inr h

/-- A residual of a closed term is located. -/
theorem Residual.closed {G ρ' ℓ' ℓₒ L} (h : Residual G (fun _ => none) ρ' ℓ' ℓₒ L) :
    ∃ E' L', Located G (fun _ => none) ρ' ℓ' ℓₒ none E' L' ∧ (∀ ℓ, L' ℓ → L ℓ) ∧
      ((G.Owns ℓ' E' ∧ L' ℓ') ∨ (ℓ' = ℓₒ ∧ ρ'.isSkip = true ∧ E' = [])) := by
  rcases h with h | ⟨z, _, hz⟩
  · exact h
  · simp at hz

section Backward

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

/-- **Backward simulation, by the first edge.** A step of the graph through
    an edge of a located term is the term's own step, with the same base
    label, with its residual located at the target; or the term has
    terminated and the step is one from its exit, with the same base label.
    From the offer simulation (`Located.bwd_offer`), as `Located.fwd` is. -/
theorem Located.bwd {G : Ccfg} {envF : FnEnv} {N : ChanId → ℕ} {σ σ' : LocalStore}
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
  obtain ⟨hg, hres⟩ := hloc.bwd_offer (N := N) hexact hwf e he hvia
  refine ⟨hg, hres.imp ?_ ?_⟩
  · rintro ⟨ρ', ho, hr⟩
    obtain ⟨l, hstep, hb⟩ := ho.toLocalTr hf
    exact ⟨ρ', l, hstep, hb, hr⟩
  · rintro ⟨ht, ho⟩
    exact ⟨ht, ho.toStep hf⟩

end Backward

end CoreFi
