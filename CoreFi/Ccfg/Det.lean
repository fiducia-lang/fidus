module

public import CoreFi.Ccfg.FlattenBwd

/-!
# Determinism of the graph

Wf3 at the graph level: at every location, two distinct edges that are
enabled in the same data state are event edges with different heads
(`Ccfg.Det`). Under it the interpretation is deterministic per event: two
steps from one state with the same event are the same step (`Ccfg.det`).

The flattening of a body whose choices are well-formed (Wf3, `choicesWf`)
satisfies `Ccfg.Det` (`toCcfg_det`): the head edges of a choice correspond one
to one to its collected branches (`flatten_heads`), so `branchesDisjoint`
transfers, and every start edge of the `default` arm carries the negated
branch guards, so it is exclusive with every branch. This is what the paper
calls Wf3 on the Ccfg, one traversal per location, and it is what the checker
tests.
-/

@[expose] public section

namespace CoreFi

-- ───────────────────────────────────────────────────────────────────
-- The graph-level condition
-- ───────────────────────────────────────────────────────────────────

/-- The head of an edge's event, `none` for a silent edge. -/
def Edge.head (e : Edge) : Option EvtHead := e.evt.map Evt.head

/-- An event edge's head is its event's. -/
theorem Edge.head_of_evt {e : Edge} {evt : Evt} (h : e.evt = some evt) : e.head = some evt.head := by
  simp [Edge.head, h]

/-- Two edges never fire together unless as different events: whenever both
    guards hold, both are event edges with different heads. -/
def edgeExcl (e₁ e₂ : Edge) : Prop :=
  ∀ σ γ, guardHolds σ γ e₁.guard → guardHolds σ γ e₂.guard →
    ∃ h₁ h₂, e₁.head = some h₁ ∧ e₂.head = some h₂ ∧ h₁ ≠ h₂

instance : Std.Symm edgeExcl where
  symm e₁ e₂ h σ γ hg₂ hg₁ := by
    obtain ⟨h₁, h₂, hh₁, hh₂, hne⟩ := h σ γ hg₁ hg₂
    exact ⟨h₂, h₁, hh₂, hh₁, hne.symm⟩

/-- Wf3 on the graph. -/
structure Ccfg.Det (G : Ccfg) : Prop where
  excl : ∀ ℓ, (G.edges.filter (fun e => e.src = ℓ)).Pairwise edgeExcl

theorem Ccfg.Det.of_edges {G : Ccfg} (h : G.Det) {e₁ e₂ : Edge} (h₁ : e₁ ∈ G.edges) (h₂ : e₂ ∈ G.edges)
    (hsrc : e₁.src = e₂.src) (hne : e₁ ≠ e₂) : edgeExcl e₁ e₂ :=
  (h.excl e₁.src).forall (List.mem_filter.mpr ⟨h₁, by simp⟩)
    (List.mem_filter.mpr ⟨h₂, by simp [hsrc]⟩) hne

-- ───────────────────────────────────────────────────────────────────
-- Determinism of the interpretation
-- ───────────────────────────────────────────────────────────────────

namespace Ccfg

variable {G : Ccfg} {env : FnEnv} {N : ChanId → ℕ}

/-- The guard of a step's first edge holds. -/
theorem StepVia.guard {e σ γ l s'} (h : StepVia G env N e σ γ l s') : guardHolds σ γ e.guard := by
  cases h <;> assumption

/-- A step's first edge is silent or has the head of the step's event. -/
theorem StepVia.head {e σ γ l s'} (h : StepVia G env N e σ γ l s') :
    e.head = none ∨ e.head = some l.base.head := by
  cases h with
  | eps hevt _ _ => exact Or.inl (by simp [Edge.head, hevt])
  | comp hevt _ | send hevt _ _ _ | loss hevt _ _ _ | recv hevt _ _ =>
    exact Or.inr (by simp [Edge.head, hevt, Evt.head, PrimEvent.head])

/-- Two steps through one event edge are the same step; Send against Loss is
    settled by the buffer length. -/
theorem StepVia.det_evt {e σ γ l₁ l₂ s₁ s₂} (hevt : e.evt ≠ none)
    (h₁ : StepVia G env N e σ γ l₁ s₁) (h₂ : StepVia G env N e σ γ l₂ s₂) :
    l₁ = l₂ ∧ s₁ = s₂ := by
  cases h₁ with
  | eps hevt₁ _ _ => exact absurd hevt₁ hevt
  | comp hevt₁ _ =>
    cases h₂ with
    | comp hevt₂ _ => rw [hevt₁] at hevt₂; cases hevt₂; exact ⟨rfl, rfl⟩
    | send hevt₂ _ _ _ | loss hevt₂ _ _ _ | recv hevt₂ _ _ | eps hevt₂ _ _ =>
      rw [hevt₁] at hevt₂; cases hevt₂
  | send hevt₁ _ hq₁ hlt =>
    cases h₂ with
    | send hevt₂ _ hq₂ _ => rw [hevt₁] at hevt₂; cases hevt₂; rw [hq₁] at hq₂; cases hq₂; exact ⟨rfl, rfl⟩
    | loss hevt₂ _ hq₂ hfull => rw [hevt₁] at hevt₂; cases hevt₂; rw [hq₁] at hq₂; cases hq₂; omega
    | comp hevt₂ _ | recv hevt₂ _ _ | eps hevt₂ _ _ => rw [hevt₁] at hevt₂; cases hevt₂
  | loss hevt₁ _ hq₁ hfull =>
    cases h₂ with
    | loss hevt₂ _ hq₂ _ => rw [hevt₁] at hevt₂; cases hevt₂; rw [hq₁] at hq₂; cases hq₂; exact ⟨rfl, rfl⟩
    | send hevt₂ _ hq₂ hlt => rw [hevt₁] at hevt₂; cases hevt₂; rw [hq₁] at hq₂; cases hq₂; omega
    | comp hevt₂ _ | recv hevt₂ _ _ | eps hevt₂ _ _ => rw [hevt₁] at hevt₂; cases hevt₂
  | recv hevt₁ _ hq₁ =>
    cases h₂ with
    | recv hevt₂ _ hq₂ => rw [hevt₁] at hevt₂; cases hevt₂; rw [hq₁] at hq₂; cases hq₂; exact ⟨rfl, rfl⟩
    | comp hevt₂ _ | send hevt₂ _ _ _ | loss hevt₂ _ _ _ | eps hevt₂ _ _ => rw [hevt₁] at hevt₂; cases hevt₂

/-- A step through a silent edge continues from the edge's target. -/
theorem StepVia.eps_inv {e σ γ l s'} (hevt : e.evt = none) (h : StepVia G env N e σ γ l s') :
    Step G env N ⟨e.target, σ, γ⟩ l s' := by
  cases h <;> simp_all

/-- Under `Det`, two steps from one location with the same event start with
    the same edge. -/
theorem Det.via_eq (hdet : G.Det) {e e' σ γ l l' s s'} (he : e ∈ G.edges) (he' : e' ∈ G.edges)
    (hsrc : e'.src = e.src) (h : StepVia G env N e σ γ l s) (h' : StepVia G env N e' σ γ l' s')
    (hb : l.base = l'.base) : e = e' := by
  by_contra hne
  obtain ⟨h₁, h₂, hh₁, hh₂, hne'⟩ := hdet.of_edges he he' hsrc.symm hne σ γ h.guard h'.guard
  rcases h.head with hn | hs <;> rcases h'.head with hn' | hs' <;> simp_all

/-- A step through an event edge and a step from its source with the same
    event are the same step. -/
theorem Det.det_via (hdet : G.Det) {e σ γ l₁ l₂ s₁ s₂} {evt : Evt} (he : e ∈ G.edges)
    (hevt : e.evt = some evt) (h₁ : StepVia G env N e σ γ l₁ s₁)
    (h₂ : Step G env N ⟨e.src, σ, γ⟩ l₂ s₂) (hb : l₁.base = l₂.base) : l₁ = l₂ ∧ s₁ = s₂ := by
  obtain ⟨e', he', hsrc, h₂'⟩ := h₂.via
  obtain rfl := hdet.via_eq he he' hsrc h₁ h₂' hb
  exact h₁.det_evt (by simp [hevt]) h₂'

/-- **The interpretation is deterministic per event** under `Ccfg.Det`: two
    steps from one state with the same event have the same label and target. -/
theorem det (hdet : G.Det) {s s₁ s₂ : CcfgState} {l₁ l₂ : LocalLabel}
    (h₁ : Step G env N s l₁ s₁) (h₂ : Step G env N s l₂ s₂) (hb : l₁.base = l₂.base) :
    l₁ = l₂ ∧ s₁ = s₂ := by
  induction h₁ generalizing l₂ s₂ with
  | comp he hevt hg => exact hdet.det_via he hevt (.comp hevt hg) h₂ hb
  | send he hevt hg hq hlt => exact hdet.det_via he hevt (.send hevt hg hq hlt) h₂ hb
  | loss he hevt hg hq hfull => exact hdet.det_via he hevt (.loss hevt hg hq hfull) h₂ hb
  | recv he hevt hg hq => exact hdet.det_via he hevt (.recv hevt hg hq) h₂ hb
  | eps he hevt hg hnext ih =>
    obtain ⟨e', he', hsrc, h₂'⟩ := h₂.via
    obtain rfl := hdet.via_eq he he' hsrc (.eps hevt hg hnext) h₂' hb
    exact ih (h₂'.eps_inv hevt) hb

end Ccfg

-- ───────────────────────────────────────────────────────────────────
-- List helpers
-- ───────────────────────────────────────────────────────────────────

theorem forall₂_mem_left {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ a ∈ l₁, ∃ b ∈ l₂, R a b
  | _, _, .nil, a, ha => by simp at ha
  | _, _, .cons hab h, a, ha => by
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact ⟨_, List.mem_cons_self, hab⟩
      · obtain ⟨b, hb, hr⟩ := forall₂_mem_left h a ha
        exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem pairwise_of_forall₂ {α β : Type*} {R : α → β → Prop} {S : β → β → Prop}
    {T : α → α → Prop} (hT : ∀ a b a' b', R a b → R a' b' → S b b' → T a a') :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → l₂.Pairwise S → l₁.Pairwise T
  | _, _, .nil, _ => List.Pairwise.nil
  | _, _, .cons hab h, hp => by
      rw [List.pairwise_cons] at hp ⊢
      refine ⟨fun a' ha' => ?_, pairwise_of_forall₂ hT h hp.2⟩
      obtain ⟨b', hb', hr'⟩ := forall₂_mem_left h a' ha'
      exact hT _ _ _ _ hab hr' (hp.1 b' hb')

-- ───────────────────────────────────────────────────────────────────
-- Head edges of a choice tree are its branches
-- ───────────────────────────────────────────────────────────────────

/-- Edge `e` stands for branch `p` under pending guard `g`: same head event,
    and the edge's guard is the pending guard and the branch's merged guard. -/
def HeadOf (g : Option BExpr) (e : Edge) (p : BExpr × Proc) : Prop :=
  (∃ evt, e.evt = some evt ∧ some evt.head = evtHead p.2) ∧
  (∀ σ γ, guardHolds σ γ e.guard ↔ guardHolds σ γ g ∧ p.1.eval σ γ = true)

/-- The head edges of a branch tree, in order, stand for its collected
    branches. -/
theorem Proc.flatten_heads (env : LoopEnv) :
    ∀ ρ : Proc, branchWf ρ → ∀ (ℓᵢ ℓₒ : ℕ) (g : Option BExpr) (n : ℕ), ℓᵢ < n →
      List.Forall₂ (HeadOf g) ((ρ.flatten env ℓᵢ ℓₒ g n).1.filter (fun e => e.src = ℓᵢ))
        (branchesOf ρ)
  | .evtPfx e k, _, ℓᵢ, ℓₒ, g, n, hi => by
      have hhead : HeadOf g ⟨ℓᵢ, g, some e, 0⟩ (.tt, .evtPfx e k) :=
        ⟨⟨e, rfl, (evtHead_evtPfx e k).symm⟩, fun σ γ => by simp [BExpr.eval]⟩
      have hhead' : ∀ t, HeadOf g ⟨ℓᵢ, g, some e, t⟩ (.tt, .evtPfx e k) :=
        fun t => ⟨⟨e, rfl, (evtHead_evtPfx e k).symm⟩, fun σ γ => by simp [BExpr.eval]⟩
      rcases Proc.evtPfx_cases env k with hs | ⟨-, y, ℓ_h, rfl, hy⟩ | ⟨-, y, rfl, hy⟩ | ⟨hs, hr⟩
      · rw [Proc.flatten_evtPfx_skip env hs]
        simp only [branchesOf, List.filter_cons, List.filter_nil, decide_eq_true_eq, ite_true]
        exact .cons (hhead' _) .nil
      · rw [Proc.flatten_evtPfx_rvar env hy]
        simp only [branchesOf, List.filter_cons, List.filter_nil, decide_eq_true_eq, ite_true]
        exact .cons (hhead' _) .nil
      · rw [Proc.flatten_evtPfx_rvar_none env hy]
        simp only [branchesOf, List.filter_cons, List.filter_nil, decide_eq_true_eq, ite_true]
        exact .cons (hhead' _) .nil
      rw [Proc.flatten_evtPfx_gen env hs hr]
      simp only [List.filter_cons, decide_eq_true_eq, ite_true, branchesOf]
      rw [Proc.flatten_filter_src_eq_nil env k (by omega) (by omega)]
      exact .cons (hhead' _) .nil
  | .div, _, ℓᵢ, ℓₒ, g, n, hi => by
      simp only [Proc.flatten, branchesOf]
      have hneg : ¬ (n = ℓᵢ) := by omega
      simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, hneg, ite_true, ite_false]
      exact .cons ⟨⟨hangEvt, rfl, rfl⟩, fun σ γ => by simp [BExpr.eval]⟩ .nil
  | .guard b ρ, h, ℓᵢ, ℓₒ, g, n, hi => by
      have ih := Proc.flatten_heads env ρ h ℓᵢ ℓₒ (pendGuard g b) n hi
      simp only [Proc.flatten, branchesOf]
      rw [List.forall₂_map_right_iff]
      refine ih.imp (fun e p ⟨h₁, h₂⟩ => ⟨h₁, fun σ γ => ?_⟩)
      rw [h₂ σ γ, guardHolds_pendGuard]
      simp [BExpr.eval, and_assoc]
  | .extChoice ρ₁ ρ₂, h, ℓᵢ, ℓₒ, g, n, hi => by
      simp only [Proc.flatten, branchesOf, List.filter_append]
      exact List.rel_append (Proc.flatten_heads env ρ₁ h.1 ℓᵢ ℓₒ g n hi)
        (Proc.flatten_heads env ρ₂ h.2 ℓᵢ ℓₒ g _ (lt_of_lt_of_le hi (Proc.flatten_le env ρ₁ _ _ _ _)))
  | .skip, h, _, _, _, _, _ | .rvar _, h, _, _, _, _, _ | .seq _ _, h, _, _, _, _, _
  | .mu _ _, h, _, _, _, _, _ | .extChoiceDefault _ _ _, h, _, _, _, _, _ => h.elim

/-- Wf3's disjointness makes the head edges of a choice pairwise exclusive. -/
theorem heads_excl {g : Option BExpr} {heads : List Edge} {bs : List (BExpr × Proc)}
    (hf : List.Forall₂ (HeadOf g) heads bs) (hd : branchesDisjoint bs) : heads.Pairwise edgeExcl := by
  refine pairwise_of_forall₂ (fun e p e' p' ⟨⟨evt, hevt, hh⟩, hg⟩ ⟨⟨evt', hevt', hh'⟩, hg'⟩ hs => ?_) hf hd
  intro σ γ hge hge'
  refine ⟨evt.head, evt'.head, Edge.head_of_evt hevt, Edge.head_of_evt hevt', fun heq => ?_⟩
  have hsame : evtHead p.2 = evtHead p'.2 := by rw [← hh, ← hh', heq]
  exact hs hsame σ γ ⟨((hg σ γ).mp hge).2, ((hg' σ γ).mp hge').2⟩

/-- An edge whose guard implies the negated branch guards, as every start
    edge of the `default` arm does, is exclusive with every branch edge. -/
theorem head_excl_default {g : Option BExpr} {e : Edge} {p : BExpr × Proc} {bs : List (BExpr × Proc)}
    (h : HeadOf g e p) (hp : p ∈ bs) {g' : Option BExpr}
    (hg' : ∀ σ γ, guardHolds σ γ g' → (defaultGuard bs).eval σ γ = true) {evt : Option Evt} {t : ℕ}
    {src : ℕ} : edgeExcl e ⟨src, g', evt, t⟩ := by
  intro σ γ hge hgd
  exfalso
  have hall := (defaultGuard_eval_iff bs).mp (hg' σ γ hgd)
  have := ((h.2 σ γ).mp hge).2
  rw [hall p hp] at this
  cases this

/-- A filtered list with all sources elsewhere is empty. -/
theorem filter_src_eq_nil_of_range {es : List Edge} {ℓᵢ a b ℓ : ℕ}
    (h : ∀ e ∈ es, e.src = ℓᵢ ∨ (a ≤ e.src ∧ (e.src : ℕ) < b)) (hne : ℓ ≠ ℓᵢ) (hr : ℓ < a ∨ b ≤ ℓ) :
    es.filter (fun e => e.src = ℓ) = [] := by
  rw [List.filter_eq_nil_iff]
  intro e he
  rcases h e he with h' | ⟨h₁, h₂⟩
  · simp [h']; exact Ne.symm hne
  · simp; omega

-- ───────────────────────────────────────────────────────────────────
-- The flattening of a Wf3 body is deterministic
-- ───────────────────────────────────────────────────────────────────

/-- At every location, the edges of a flattening are pairwise exclusive,
    given Wf3 of the term (needed at the start location of a choice node only). -/
theorem Proc.flatten_det (ρ : Proc) :
    ∀ (env : LoopEnv) (ℓᵢ ℓₒ : ℕ) (g : Option BExpr) (n : ℕ), ℓᵢ < n → ℓₒ < n →
      (∀ y ℓ, env y = some ℓ → ℓ < n) →
      (choicesWf ρ ∨ branchWf ρ) →
      ∀ ℓ, (ℓ = ℓᵢ → choicesWf ρ) →
        ((ρ.flatten env ℓᵢ ℓₒ g n).1.filter (fun e => e.src = ℓ)).Pairwise edgeExcl := by
  induction ρ with
  | skip => intros; exact (List.pairwise_singleton _ _).filter _
  | div =>
    intro env ℓᵢ ℓₒ g n hi ho _ _ ℓ _
    simp only [Proc.flatten, List.filter_cons, List.filter_nil]
    by_cases h1 : ℓᵢ = ℓ <;> by_cases h2 : n = ℓ
    · exfalso; omega
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  | rvar y =>
    intro env ℓᵢ ℓₒ g n _ _ _ _ ℓ _
    simp only [Proc.flatten]
    split
    · exact (List.pairwise_singleton _ _).filter _
    · exact List.Pairwise.nil
  | evtPfx e k ih =>
    intro env ℓᵢ ℓₒ g n hi ho henv hwf ℓ hℓ
    rcases Proc.evtPfx_cases env k with hs | ⟨-, y, ℓ_h, rfl, hy⟩ | ⟨-, y, rfl, hy⟩ | ⟨hs, hr⟩
    · rw [Proc.flatten_evtPfx_skip env hs]; exact (List.pairwise_singleton _ _).filter _
    · rw [Proc.flatten_evtPfx_rvar env hy]; exact (List.pairwise_singleton _ _).filter _
    · rw [Proc.flatten_evtPfx_rvar_none env hy]; exact (List.pairwise_singleton _ _).filter _
    rw [Proc.flatten_evtPfx_gen env hs hr]
    simp only [List.filter_cons]
    have hwfk : choicesWf k := hwf.elim id id
    by_cases hℓi : ℓ = ℓᵢ
    · subst hℓi
      simp only [decide_eq_true_eq, ite_true]
      rw [Proc.flatten_filter_src_eq_nil env k (by omega) (by omega)]
      exact List.pairwise_singleton _ _
    · have : ¬ ((⟨ℓᵢ, g, some e, n⟩ : Edge).src = ℓ) := by simp; exact Ne.symm hℓi
      simp only [this, decide_false]
      exact ih env n ℓₒ none (n + 1) (by omega) (by omega) (fun y ℓ hy => by have := henv y ℓ hy; omega) (Or.inl hwfk) ℓ (fun _ => hwfk)
  | guard b ρ ih =>
    intro env ℓᵢ ℓₒ g n hi ho henv hwf ℓ hℓ
    have hb : branchWf ρ := hwf.elim (fun h => h.elim) id
    exact ih env ℓᵢ ℓₒ (pendGuard g b) n hi ho henv (Or.inr hb) ℓ (fun h => (hℓ h).elim)
  | extChoice ρ₁ ρ₂ ih₁ ih₂ =>
    intro env ℓᵢ ℓₒ g n hi ho henv hwf ℓ hℓ
    have hb : branchWf ρ₁ ∧ branchWf ρ₂ := hwf.elim (fun h => ⟨h.1, h.2.1⟩) id
    have h12 := Proc.flatten_le env ρ₁ ℓᵢ ℓₒ g n
    have h23 := Proc.flatten_le env ρ₂ ℓᵢ ℓₒ g (ρ₁.flatten env ℓᵢ ℓₒ g n).2
    simp only [Proc.flatten, List.filter_append]
    by_cases hℓi : ℓ = ℓᵢ
    · subst hℓi
      obtain ⟨_, _, hdisj, _⟩ := hℓ rfl
      exact heads_excl (List.rel_append (Proc.flatten_heads env ρ₁ hb.1 ℓ ℓₒ g n hi)
        (Proc.flatten_heads env ρ₂ hb.2 ℓ ℓₒ g _ (by omega))) hdisj
    · by_cases hlt : ℓ < (ρ₁.flatten env ℓᵢ ℓₒ g n).2
      · rw [filter_src_eq_nil_of_range (Proc.flatten_src env ρ₂ _ _ _ _) hℓi (Or.inl hlt),
          List.append_nil]
        exact ih₁ env ℓᵢ ℓₒ g n hi ho henv (Or.inr hb.1) ℓ (fun h => (hℓi h).elim)
      · rw [filter_src_eq_nil_of_range (Proc.flatten_src env ρ₁ _ _ _ _) hℓi (Or.inr (by omega)),
          List.nil_append]
        exact ih₂ env ℓᵢ ℓₒ g _ (by omega) (by omega) (fun y ℓ hy => by have := henv y ℓ hy; omega) (Or.inr hb.2) ℓ (fun h => (hℓi h).elim)
  | extChoiceDefault ρ₁ ρ₂ ρ_d ih₁ ih₂ ih_d =>
    intro env ℓᵢ ℓₒ g n hi ho henv hwf ℓ hℓ
    have hwf' : choicesWf (.extChoiceDefault ρ₁ ρ₂ ρ_d) := hwf.elim id (fun h => h.elim)
    obtain ⟨hb₁, hb₂, hdisj, hwd⟩ := hwf'
    have h12 := Proc.flatten_le env ρ₁ ℓᵢ ℓₒ g n
    have h23 := Proc.flatten_le env ρ₂ ℓᵢ ℓₒ g (ρ₁.flatten env ℓᵢ ℓₒ g n).2
    have h3d := Proc.flatten_le env ρ_d ℓᵢ ℓₒ (pendGuard g (defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂))) (ρ₂.flatten env ℓᵢ ℓₒ g (ρ₁.flatten env ℓᵢ ℓₒ g n).2).2
    have hheads := List.rel_append (Proc.flatten_heads env ρ₁ hb₁ ℓᵢ ℓₒ g n hi)
      (Proc.flatten_heads env ρ₂ hb₂ ℓᵢ ℓₒ g (ρ₁.flatten env ℓᵢ ℓₒ g n).2 (by omega))
    -- the branches, at the start location
    have hbr : ((ρ₁.flatten env ℓᵢ ℓₒ g n).1.filter (fun e => e.src = ℓᵢ) ++
        (ρ₂.flatten env ℓᵢ ℓₒ g (ρ₁.flatten env ℓᵢ ℓₒ g n).2).1.filter (fun e => e.src = ℓᵢ)).Pairwise
          edgeExcl := heads_excl hheads hdisj
    -- the arm's start edges carry the negated guards: exclusive with every branch
    have hfall : ∀ e ∈ (ρ₁.flatten env ℓᵢ ℓₒ g n).1.filter (fun e => e.src = ℓᵢ) ++
          (ρ₂.flatten env ℓᵢ ℓₒ g (ρ₁.flatten env ℓᵢ ℓₒ g n).2).1.filter (fun e => e.src = ℓᵢ),
        ∀ e' ∈ (ρ_d.flatten env ℓᵢ ℓₒ (pendGuard g (defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂))) (ρ₂.flatten env ℓᵢ ℓₒ g (ρ₁.flatten env ℓᵢ ℓₒ g n).2).2).1.filter (fun e => e.src = ℓᵢ),
          edgeExcl e e' := by
      intro e he e' he'
      obtain ⟨p, hp, hr⟩ := forall₂_mem_left hheads e he
      obtain ⟨he'', hsrc⟩ := List.mem_filter.mp he'
      have hg' := Proc.flatten_head_guard env ρ_d ℓᵢ ℓₒ (pendGuard g (defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂))) (ρ₂.flatten env ℓᵢ ℓₒ g (ρ₁.flatten env ℓᵢ ℓₒ g n).2).2 (by omega) e' he''
        (by simpa using hsrc)
      obtain ⟨src, g', evt, t⟩ := e'
      exact head_excl_default hr hp (fun σ γ h => ((guardHolds_pendGuard g _).mp (hg' σ γ h)).2)
    simp only [Proc.flatten, List.filter_append]
    by_cases hℓi : ℓ = ℓᵢ
    · subst hℓi
      rw [List.pairwise_append]
      exact ⟨hbr, ih_d env ℓ ℓₒ (pendGuard g (defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂)))
        (ρ₂.flatten env ℓ ℓₒ g (ρ₁.flatten env ℓ ℓₒ g n).2).2 (by omega) (by omega)
        (fun y ℓ hy => by have := henv y ℓ hy; omega) (Or.inl hwd) ℓ (fun _ => hwd), hfall⟩
    · by_cases hlt : ℓ < (ρ₁.flatten env ℓᵢ ℓₒ g n).2
      · rw [filter_src_eq_nil_of_range (Proc.flatten_src env ρ₂ _ _ _ _) hℓi (Or.inl hlt),
          filter_src_eq_nil_of_range (Proc.flatten_src env ρ_d _ _ _ _) hℓi (Or.inl (by omega)),
          List.append_nil, List.append_nil]
        exact ih₁ env ℓᵢ ℓₒ g n hi ho henv (Or.inr hb₁) ℓ (fun h => (hℓi h).elim)
      · by_cases hlt₂ : ℓ < (ρ₂.flatten env ℓᵢ ℓₒ g (ρ₁.flatten env ℓᵢ ℓₒ g n).2).2
        · rw [filter_src_eq_nil_of_range (Proc.flatten_src env ρ₁ _ _ _ _) hℓi (Or.inr (by omega)),
            filter_src_eq_nil_of_range (Proc.flatten_src env ρ_d _ _ _ _) hℓi (Or.inl hlt₂),
            List.nil_append, List.append_nil]
          exact ih₂ env ℓᵢ ℓₒ g _ (by omega) (by omega)
            (fun y ℓ hy => by have := henv y ℓ hy; omega) (Or.inr hb₂) ℓ (fun h => (hℓi h).elim)
        · rw [filter_src_eq_nil_of_range (Proc.flatten_src env ρ₁ _ _ _ _) hℓi (Or.inr (by omega)),
            filter_src_eq_nil_of_range (Proc.flatten_src env ρ₂ _ _ _ _) hℓi (Or.inr (by omega)),
            List.nil_append, List.nil_append]
          exact ih_d env ℓᵢ ℓₒ _ _ (by omega) (by omega)
            (fun y ℓ hy => by have := henv y ℓ hy; omega) (Or.inl hwd) ℓ (fun h => (hℓi h).elim)
  | seq ρ₁ ρ₂ ih₁ ih₂ =>
    intro env ℓᵢ ℓₒ g n hi ho henv hwf ℓ hℓ
    have hwf' : choicesWf (.seq ρ₁ ρ₂) := hwf.elim id (fun h => h.elim)
    rcases Proc.seq_cases env ρ₁ ρ₂ with hs₁ | ⟨hs₁, hs₂⟩ | ⟨hs₁, hs₂, y, ℓ_h, rfl, hy⟩
      | ⟨hs₁, hs₂, y, rfl, hy⟩ | ⟨hs₁, hs₂, hr⟩
    · rw [Proc.flatten_seq_skipL env hs₁]
      exact ih₂ env ℓᵢ ℓₒ g n hi ho henv (Or.inl hwf'.2) ℓ (fun _ => hwf'.2)
    · rw [Proc.flatten_seq_skipR env hs₁ hs₂]
      exact ih₁ env ℓᵢ ℓₒ g n hi ho henv (Or.inl hwf'.1) ℓ (fun _ => hwf'.1)
    · rw [Proc.flatten_seq_rvar env hs₁ hy]
      exact ih₁ env ℓᵢ ℓ_h g n hi (henv y ℓ_h hy) henv (Or.inl hwf'.1) ℓ (fun _ => hwf'.1)
    · rw [Proc.flatten_seq_rvar_none env hs₁ hy]
      exact ih₁ env ℓᵢ n g (n + 1) (by omega) (by omega) (fun y ℓ hy => by have := henv y ℓ hy; omega)
        (Or.inl hwf'.1) ℓ (fun _ => hwf'.1)
    have h1 := Proc.flatten_le env ρ₁ ℓᵢ n g (n + 1)
    have h2 := Proc.flatten_le env ρ₂ n ℓₒ none (ρ₁.flatten env ℓᵢ n g (n + 1)).2
    rw [Proc.flatten_seq_gen env hs₁ hs₂ hr]
    simp only [List.filter_append]
    by_cases hℓn : ℓ = n
    · subst hℓn
      rw [filter_src_eq_nil_of_range (Proc.flatten_src env ρ₁ _ _ _ _) (by omega) (Or.inl (by omega)),
        List.nil_append]
      exact ih₂ env ℓ ℓₒ none _ (by omega) (by omega) (fun y ℓ hy => by have := henv y ℓ hy; omega)
        (Or.inl hwf'.2) ℓ (fun _ => hwf'.2)
    · by_cases hlt : ℓ < (ρ₁.flatten env ℓᵢ n g (n + 1)).2
      · rw [filter_src_eq_nil_of_range (Proc.flatten_src env ρ₂ _ _ _ _) hℓn (Or.inl hlt),
          List.append_nil]
        exact ih₁ env ℓᵢ n g (n + 1) (by omega) (by omega)
          (fun y ℓ hy => by have := henv y ℓ hy; omega) (Or.inl hwf'.1) ℓ (fun _ => hwf'.1)
      · by_cases hℓi : ℓ = ℓᵢ
        · subst hℓi; omega
        · rw [filter_src_eq_nil_of_range (Proc.flatten_src env ρ₁ _ _ _ _) hℓi (Or.inr (by omega)),
            List.nil_append]
          exact ih₂ env n ℓₒ none _ (by omega) (by omega)
            (fun y ℓ hy => by have := henv y ℓ hy; omega) (Or.inl hwf'.2) ℓ (fun h => (hℓn h).elim)
  | mu y ρ ih =>
    intro env ℓᵢ ℓₒ g n hi ho henv hwf ℓ hℓ
    have hwf' : choicesWf ρ := hwf.elim id (fun h => h.elim)
    cases g with
    | none =>
      refine ih (env.bind y ℓᵢ) ℓᵢ ℓₒ none n hi ho ?_ (Or.inl hwf') ℓ (fun _ => hwf')
      intro z ℓ hz
      simp only [LoopEnv.bind] at hz
      split at hz
      · cases hz; exact hi
      · exact henv z ℓ hz
    | some g =>
      simp only [Proc.flatten, List.filter_cons]
      by_cases hℓi : ℓ = ℓᵢ
      · subst hℓi
        simp only [decide_eq_true_eq, ite_true]
        rw [Proc.flatten_filter_src_eq_nil _ ρ (by omega) (by omega)]
        exact List.pairwise_singleton _ _
      · have : ¬ ((⟨ℓᵢ, some g, none, n⟩ : Edge).src = ℓ) := by simp; exact Ne.symm hℓi
        simp only [this, decide_false]
        refine ih (env.bind y n) n ℓₒ none (n + 1) (by omega) (by omega) ?_ (Or.inl hwf') ℓ
          (fun _ => hwf')
        intro z ℓ hz
        simp only [LoopEnv.bind] at hz
        split at hz
        · cases hz; omega
        · have := henv z ℓ hz; omega

/-- **The graph of a Wf3 body is deterministic.** -/
theorem Proc.toCcfg_det (body : Proc) (hwf : choicesWf body) : body.toCcfg.Det where
  excl := fun ℓ => Proc.flatten_det body (fun _ => none) 0 1 none 2 (by decide) (by decide)
    (fun _ _ h => absurd h (by simp)) (Or.inl hwf) ℓ (fun _ => hwf)

/-- **Determinism of the notified graph** (paper thm:determinism on the Ccfg):
    under Wf3, two steps from one state with the same event are the same
    step. -/
theorem Orchestration.notifiedCcfg_det (d : Orchestration) (hwf : choicesWf d.notifiedBody)
    {envF : FnEnv} {N : ChanId → ℕ} {c c₁ c₂ : CcfgState} {l₁ l₂ : LocalLabel}
    (h₁ : Ccfg.Step d.notifiedCcfg envF N c l₁ c₁)
    (h₂ : Ccfg.Step d.notifiedCcfg envF N c l₂ c₂) (hb : l₁.base = l₂.base) :
    l₁ = l₂ ∧ c₁ = c₂ :=
  Ccfg.det (Proc.toCcfg_det _ hwf) h₁ h₂ hb

/-- The same from a well-formed program. -/
theorem notifiedCcfg_det_of_wf3 {prog : Program} (hwf3 : Wf3 prog) {p : PDId} {d : Orchestration}
    (hd : prog.orchestrations.lookup p = some d)
    {envF : FnEnv} {N : ChanId → ℕ} {c c₁ c₂ : CcfgState} {l₁ l₂ : LocalLabel}
    (h₁ : Ccfg.Step d.notifiedCcfg envF N c l₁ c₁)
    (h₂ : Ccfg.Step d.notifiedCcfg envF N c l₂ c₂) (hb : l₁.base = l₂.base) :
    l₁ = l₂ ∧ c₁ = c₂ :=
  d.notifiedCcfg_det (hwf3 p d hd) h₁ h₂ hb

end CoreFi
