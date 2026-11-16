module

public import CoreFi.Ccfg.Located
public import CoreFi.Ccfg.Offers
public import CoreFi.Metatheory.SubjectReduction

/-!
# Forward simulation: a located term's offers and steps are the graph's

For a term located in a graph (`Located`), every offer of the term is an
offer of the graph from the location, to the same store and view, and the
residual is located at the target (`Located.fwd_offer`). This is the one
induction. A step of the llts is an offer of its event, plus the event's
effect on `(σ, γ)` (`LocalTr.toOffer`), and so is a step of the graph
(`Ccfg.EvtOffer.toStep`). So every step of the llts from the term is a step
of the graph's interpretation from the location, with the same event and the
same effect (`Located.fwd`), with no induction of its own. Termination of
the term is a silent path to the exit (`Located.terminated_silent`).

Labels are compared through `LocalLabel.base`: event-less edges consume a
pending guard that the llts carries into the next label through Seq-Term, so
the guard annotations differ while the events agree — the labels the glts
observes (`liftLabel`).

## Hypotheses

`FlattenWf ρ`: the grammar fact of `WellFormed` (`Proc.grammatical`) and the
guard rule's syntactic half (`Proc.choicesLead`): every side of a choice
begins with an event or a guard, so where the branches of a choice share
their start location, each of their first edges carries an event or a
pending guard. Where a term starts at a location of its own, the graph's
out-edges there are exactly the term's (`Ccfg.Owns`); at a shared one, the
term leads (`Proc.leads`) or a guard is pending — what the simulation needs
before it unfolds a loop. No fact about the buffers is used.

## Head forms

`LocatedH` is `Located` without `eps`; `Located.to_head` peels the silent
prefix off a derivation, yielding a head form at a location reached by
`Silent` with its exactness.
-/

@[expose] public section

namespace CoreFi

-- ───────────────────────────────────────────────────────────────────
-- Head forms
-- ───────────────────────────────────────────────────────────────────

/-- `Located` without the `eps` rule. -/
inductive LocatedH (G : Ccfg) :
    LoopEnv → Proc → ℕ → ℕ → Option BExpr → List Edge → (ℕ → Prop) → Prop
  | skip {env ℓᵢ ℓₒ g L} (hne : ℓᵢ ≠ ℓₒ) (he : ⟨ℓᵢ, g, none, ℓₒ⟩ ∈ G.edges)
      (hL : ∀ ℓ, L ℓ ↔ ℓ = ℓᵢ) :
      LocatedH G env .skip ℓᵢ ℓₒ g [⟨ℓᵢ, g, none, ℓₒ⟩] L
  | skip_here {env ℓₒ L} (hL : ∀ ℓ, ¬ L ℓ) : LocatedH G env .skip ℓₒ ℓₒ none [] L
  | div {env ℓᵢ ℓₒ g ℓ_h L} (hne : ℓᵢ ≠ ℓₒ) (hne' : ℓ_h ≠ ℓₒ)
      (he : ⟨ℓᵢ, g, some hangEvt, ℓ_h⟩ ∈ G.edges)
      (hl : ⟨ℓ_h, none, some hangEvt, ℓ_h⟩ ∈ G.edges)
      (hown : G.Owns ℓ_h [⟨ℓ_h, none, some hangEvt, ℓ_h⟩])
      (hL : ∀ ℓ, L ℓ ↔ ℓ = ℓᵢ ∨ ℓ = ℓ_h) :
      LocatedH G env .div ℓᵢ ℓₒ g [⟨ℓᵢ, g, some hangEvt, ℓ_h⟩] L
  | rvar {env y ℓᵢ ℓₒ g ℓ_h L} (hne : ℓᵢ ≠ ℓₒ) (hy : env y = some ℓ_h)
      (he : ⟨ℓᵢ, g, none, ℓ_h⟩ ∈ G.edges) (hL : ∀ ℓ, L ℓ ↔ ℓ = ℓᵢ) :
      LocatedH G env (.rvar y) ℓᵢ ℓₒ g [⟨ℓᵢ, g, none, ℓ_h⟩] L
  | evtPfx_skip {env e k ℓᵢ ℓₒ g L} (hs : k.isSkip = true) (hne : ℓᵢ ≠ ℓₒ)
      (he : ⟨ℓᵢ, g, some e, ℓₒ⟩ ∈ G.edges) (hL : ∀ ℓ, L ℓ ↔ ℓ = ℓᵢ) :
      LocatedH G env (.evtPfx e k) ℓᵢ ℓₒ g [⟨ℓᵢ, g, some e, ℓₒ⟩] L
  | evtPfx_rvar {env e y ℓᵢ ℓₒ g ℓ_h L} (hne : ℓᵢ ≠ ℓₒ) (hy : env y = some ℓ_h)
      (he : ⟨ℓᵢ, g, some e, ℓ_h⟩ ∈ G.edges) (hL : ∀ ℓ, L ℓ ↔ ℓ = ℓᵢ) :
      LocatedH G env (.evtPfx e (.rvar y)) ℓᵢ ℓₒ g [⟨ℓᵢ, g, some e, ℓ_h⟩] L
  | evtPfx {env e k ℓᵢ ℓₒ g ℓ' E' L L'} (hne : ℓᵢ ≠ ℓₒ) (he : ⟨ℓᵢ, g, some e, ℓ'⟩ ∈ G.edges)
      (hk : Located G env k ℓ' ℓₒ none E' L') (hown : G.Owns ℓ' E')
      (hL : ∀ ℓ, L ℓ ↔ ℓ = ℓᵢ ∨ L' ℓ) :
      LocatedH G env (.evtPfx e k) ℓᵢ ℓₒ g [⟨ℓᵢ, g, some e, ℓ'⟩] L
  | guard {env b ρ ℓᵢ ℓₒ g E L} (h : Located G env ρ ℓᵢ ℓₒ (pendGuard g b) E L) :
      LocatedH G env (.guard b ρ) ℓᵢ ℓₒ g E L
  | extChoice {env ρ₁ ρ₂ ℓᵢ ℓₒ g E₁ E₂ L₁ L₂ L}
      (h₁ : Located G env ρ₁ ℓᵢ ℓₒ g E₁ L₁) (h₂ : Located G env ρ₂ ℓᵢ ℓₒ g E₂ L₂)
      (hL : ∀ ℓ, L ℓ ↔ L₁ ℓ ∨ L₂ ℓ) :
      LocatedH G env (.extChoice ρ₁ ρ₂) ℓᵢ ℓₒ g (E₁ ++ E₂) L
  | seq {env ρ₁ ρ₂ ℓᵢ ℓₒ g ℓₘ E₁ E₂ L₁ L₂ L} (hne : ℓᵢ ≠ ℓₘ) (hne' : ℓₘ ≠ ℓₒ)
      (h₁ : Located G env ρ₁ ℓᵢ ℓₘ g E₁ L₁) (h₂ : Located G env ρ₂ ℓₘ ℓₒ none E₂ L₂)
      (hown : G.Owns ℓₘ E₂) (hexit : ¬ L₁ ℓₒ)
      (hL : ∀ ℓ, L ℓ ↔ L₁ ℓ ∨ L₂ ℓ) :
      LocatedH G env (.seq ρ₁ ρ₂) ℓᵢ ℓₒ g E₁ L
  | seq_skipL {env ρ₁ ρ₂ ℓᵢ ℓₒ g E₂ L₂} (hs : ρ₁.isSkip = true)
      (h₂ : Located G env ρ₂ ℓᵢ ℓₒ g E₂ L₂) :
      LocatedH G env (.seq ρ₁ ρ₂) ℓᵢ ℓₒ g E₂ L₂
  | seq_skipR {env ρ₁ ρ₂ ℓᵢ ℓₒ g E₁ L₁} (hs : ρ₂.isSkip = true)
      (h₁ : Located G env ρ₁ ℓᵢ ℓₒ g E₁ L₁) :
      LocatedH G env (.seq ρ₁ ρ₂) ℓᵢ ℓₒ g E₁ L₁
  | seq_rvar {env ρ₁ y ℓᵢ ℓₒ g ℓ_h E₁ L₁} (hne : ℓᵢ ≠ ℓ_h) (hy : env y = some ℓ_h)
      (h₁ : Located G env ρ₁ ℓᵢ ℓ_h g E₁ L₁) (hexit : ¬ L₁ ℓₒ) :
      LocatedH G env (.seq ρ₁ (.rvar y)) ℓᵢ ℓₒ g E₁ L₁
  | mu {env y ρ ℓᵢ ℓₒ E L} (hne : ℓᵢ ≠ ℓₒ)
      (h : Located G (env.bind y ℓᵢ) ρ ℓᵢ ℓₒ none E L) :
      LocatedH G env (.mu y ρ) ℓᵢ ℓₒ none E L

/-- Peel the silent prefix off a derivation: a head form at a location reached
    silently, with the guard consumed along the way, exact unless nothing was
    peeled; the head's footprint is within the term's and holds its location. -/
theorem Located.to_head {G : Ccfg} {env ρ ℓᵢ ℓₒ g E L} {σ : LocalStore} {γ : ChanView}
    (h : Located G env ρ ℓᵢ ℓₒ g E L) (hg : guardHolds σ γ g) :
    ∃ ℓs g' Es Ls, Ccfg.Silent G ℓᵢ ℓs σ γ ∧ guardHolds σ γ g' ∧
      LocatedH G env ρ ℓs ℓₒ g' Es Ls ∧ (∀ ℓ, Ls ℓ → L ℓ) ∧
      (G.Owns ℓs Es ∨ (ℓs = ℓᵢ ∧ Es = E ∧ g' = g)) := by
  induction h with
  | eps hne he hk hown hL ih =>
    obtain ⟨ℓs, g', Es, Ls, hs, hg', hH, hsub, hex⟩ := ih trivial
    refine ⟨ℓs, g', Es, Ls, .eps he rfl hg hs, hg', hH, fun ℓ hℓ => (hL ℓ).mpr (Or.inr (hsub ℓ hℓ)),
      Or.inl ?_⟩
    rcases hex with hex | ⟨rfl, rfl, _⟩
    · exact hex
    · exact hown
  | _ =>
    exact ⟨_, _, _, _, .refl, hg, by first
        | exact .seq_skipL ‹_› ‹_›
        | exact .seq_skipR ‹_› ‹_›
        | exact .seq_rvar ‹_› ‹_› ‹_› ‹_›
        | (apply LocatedH.evtPfx_skip <;> assumption)
        | (apply LocatedH.evtPfx_rvar <;> assumption)
        | (apply LocatedH.evtPfx <;> assumption)
        | (apply LocatedH.seq <;> assumption)
        | (constructor <;> assumption),
      fun _ h => h, Or.inr ⟨rfl, rfl, rfl⟩⟩

-- ───────────────────────────────────────────────────────────────────
-- The well-formedness bundle carried by the simulation
-- ───────────────────────────────────────────────────────────────────

/-- What the simulation assumes of a term: the grammar fact, and every side
    of a choice leading. -/
structure FlattenWf (ρ : Proc) : Prop where
  grammatical : ρ.grammatical
  choices     : ρ.choicesLead

namespace FlattenWf

variable {ρ : Proc}

theorem closed (h : FlattenWf ρ) : ρ.closed := h.grammatical.1
theorem guarded (h : FlattenWf ρ) : ρ.allMuGuarded := h.grammatical.2.1
theorem mus (h : FlattenWf ρ) : ρ.musClosed := h.grammatical.2.2.1
theorem tail (h : FlattenWf ρ) : ρ.tailRec := h.grammatical.2.2.2

end FlattenWf

theorem Proc.tailRec_subst {y : Var} {ρ₀ : Proc} (hA : (Proc.mu y ρ₀).tailRec) :
    ∀ ρ : Proc, ρ.tailRec → (substProc y (.mu y ρ₀) ρ).tailRec
  | .skip, _ => trivial
  | .div, _ => trivial
  | .rvar z, _ => by
      simp only [substProc]; split
      · exact hA
      · trivial
  | .evtPfx e k, h => Proc.tailRec_subst hA k h
  | .guard b ρ, h => Proc.tailRec_subst hA ρ h
  | .extChoice ρ₁ ρ₂, h => ⟨Proc.tailRec_subst hA ρ₁ h.1, Proc.tailRec_subst hA ρ₂ h.2⟩
  | .seq ρ₁ ρ₂, h => by
      obtain ⟨hcl, h₁, h₂⟩ := h
      show (Proc.seq (substProc y (.mu y ρ₀) ρ₁) (substProc y (.mu y ρ₀) ρ₂)).tailRec
      rw [substProc_closed_id hcl]
      exact ⟨hcl, h₁, Proc.tailRec_subst hA ρ₂ h₂⟩
  | .mu z ρ, h => by
      simp only [substProc]; split
      · exact h
      · exact Proc.tailRec_subst hA ρ h

/-- The bundle survives unfolding a loop. -/
theorem FlattenWf.unfold {y : Var} {ρ : Proc}
    (h : FlattenWf (.mu y ρ)) : FlattenWf (substProc y (.mu y ρ) ρ) := by
  have hc : (Proc.mu y ρ).choicesLead := h.choices
  have hcl : (Proc.mu y ρ).closed := h.closed
  have hg : (Proc.mu y ρ).allMuGuarded := h.guarded
  have hm : (Proc.mu y ρ).musClosed := h.mus
  exact {
    grammatical := ⟨Proc.closed_substProc hcl hcl, allMuGuarded_subst hg ρ hm.2 hg.2,
      musClosed_subst hm ρ hm.2, Proc.tailRec_subst h.tail ρ h.tail⟩
    choices := choicesLead_subst hc ρ hm.2 hc }

/-- Tail recursion, in what a step or an offer leaves. -/
theorem Proc.Residual.tailRec {ρ ρ' : Proc} (h : Proc.Residual ρ ρ') :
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

/-- The simulation's bundle, in what a step or an offer leaves. -/
theorem FlattenWf.residual {ρ ρ' : Proc} (h : Proc.Residual ρ ρ') (hw : FlattenWf ρ) :
    FlattenWf ρ' :=
  have hl := h.structure hw.closed hw.guarded hw.mus
  { grammatical := ⟨hl.1, hl.2.1, hl.2.2, h.tailRec hw.tail hw.guarded hw.mus⟩
    choices := h.choicesLead hw.mus hw.choices }

/-- The simulation's bundle, across an offer. -/
theorem FlattenWf.offer {N : ChanId → ℕ}
    {fire : Evt → LocalStore → ChanView → LocalStore → Prop} {s s' : LocalState} (h : EvtOffer N fire s s') (hw : FlattenWf s.proc) :
    FlattenWf s'.proc :=
  hw.residual h.residual

-- The bundle of a sub-term, per constructor.
namespace FlattenWf

theorem guard {b : BExpr} {ρ : Proc} (h : FlattenWf (.guard b ρ)) : FlattenWf ρ :=
  ⟨⟨h.closed, h.guarded, h.mus, h.tail⟩, h.choices⟩

theorem choice_left {ρ₁ ρ₂ : Proc} (h : FlattenWf (.extChoice ρ₁ ρ₂)) : FlattenWf ρ₁ :=
  ⟨⟨h.closed.1, h.guarded.1, h.mus.1, h.tail.1⟩, h.choices.2.2.1⟩

theorem choice_right {ρ₁ ρ₂ : Proc} (h : FlattenWf (.extChoice ρ₁ ρ₂)) : FlattenWf ρ₂ :=
  ⟨⟨h.closed.2, h.guarded.2, h.mus.2, h.tail.2⟩, h.choices.2.2.2⟩

theorem seq_left {ρ₁ ρ₂ : Proc} (h : FlattenWf (.seq ρ₁ ρ₂)) : FlattenWf ρ₁ :=
  ⟨⟨h.closed.1, h.guarded.1, h.mus.1, h.tail.2.1⟩, h.choices.1⟩

theorem seq_right {ρ₁ ρ₂ : Proc} (h : FlattenWf (.seq ρ₁ ρ₂)) : FlattenWf ρ₂ :=
  ⟨⟨h.closed.2, h.guarded.2, h.mus.2, h.tail.2.2⟩, h.choices.2⟩

end FlattenWf

-- ───────────────────────────────────────────────────────────────────
-- Termination is a silent path to the exit
-- ───────────────────────────────────────────────────────────────────

/-- A terminated term reaches its exit silently: a choice through the branch
    that has terminated. -/
theorem Located.terminated_silent {G : Ccfg} {env : LoopEnv} {N : ChanId → ℕ} {ρ : Proc}
    {ℓᵢ ℓₒ : ℕ} {g : Option BExpr} {E : List Edge} {L : ℕ → Prop}
    {σ : LocalStore} {γ : ChanView}
    (h : Located G env ρ ℓᵢ ℓₒ g E L)
    (hg : guardHolds σ γ g) (ht : terminated N σ γ ρ) : Ccfg.Silent G ℓᵢ ℓₒ σ γ := by
  induction h with
  | skip _ he _ => exact .eps he rfl hg .refl
  | skip_here _ => exact .refl
  | div | rvar | evtPfx_skip | evtPfx_rvar | evtPfx => exact ht.elim
  | eps _ he _ _ _ ih => exact .eps he rfl hg (ih trivial ht)
  | @guard _ b ρ _ _ g _ _ _ ih => exact ih ((guardHolds_pendGuard g b).mpr ⟨hg, ht.1⟩) ht.2
  | extChoice _ _ _ ih₁ ih₂ => exact ht.elim (ih₁ hg) (ih₂ hg)
  | seq _ _ _ _ _ _ _ ih₁ ih₂ => exact (ih₁ hg ht.1).trans (ih₂ trivial ht.2)
  | seq_skipL _ _ ih₂ => exact ih₂ hg ht.2
  | seq_skipR _ _ ih₁ => exact ih₁ hg ht.1
  | seq_rvar => exact ht.2.elim
  | mu _ _ ih => exact ih hg ht

-- ───────────────────────────────────────────────────────────────────
-- Forward simulation
-- ───────────────────────────────────────────────────────────────────

/-- Exactness for the head form: its own, or the term's when nothing was
    peeled, for a sub-term `ρ'` that leads when `ρ` does. -/
theorem exact_of_head {G : Ccfg} {ℓᵢ ℓs : ℕ} {E Es : List Edge} {g g' : Option BExpr}
    {ρ ρ' : Proc} (hex : G.Owns ℓs Es ∨ (ℓs = ℓᵢ ∧ Es = E ∧ g' = g))
    (hexact : G.Owns ℓᵢ E ∨ ρ.leads ∨ g ≠ none) (hl : ρ.leads → ρ'.leads) :
    G.Owns ℓs Es ∨ ρ'.leads ∨ g' ≠ none := by
  rcases hex with h | ⟨rfl, rfl, rfl⟩
  · exact Or.inl h
  · exact hexact.imp id (Or.imp hl id)

-- ───────────────────────────────────────────────────────────────────
-- Forward simulation: of offers, and so of steps
-- ───────────────────────────────────────────────────────────────────

section Forward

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

/-- **Forward simulation.** A local step of a located term is a step of the
    graph from its location, with the same base label, to the same store and
    view, and the residual is located at the target. A step is an offer of
    its event, with the event's effect (`LocalTr.toOffer`); the offer is the
    graph's (`Located.fwd_offer`); and the graph's offer, with the same
    effect, is a step of the graph (`Ccfg.EvtOffer.toStep`). -/
theorem Located.fwd {G : Ccfg} {envF : FnEnv} {N : ChanId → ℕ}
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
  obtain ⟨ℓ', E', L', hof, hloc', hsub, hres⟩ := Located.fwd_offer ho hloc hexact hwf hg
  obtain ⟨l', hst, hb⟩ := hof.toStep hf
  exact ⟨ℓ', l', E', L', hst, hb, hloc', hsub, hres⟩

end Forward

end CoreFi
