import CoreFi.LoweringCorrect

/-!
# Determinism of the graph

Wf3 at the graph level: at every location, two distinct edges that are
enabled in the same data state are event edges with different heads, and no
exit has an edge (`Ccfg.Det`). Under it the interpretation is deterministic
per event: two steps from one state with the same event are the same step
(`Ccfg.det`).

The lowering of a body whose choices are well-formed (Wf3, `choicesWf`)
satisfies `Ccfg.Det` (`toCcfg_det`): the head edges of a choice correspond one
to one to its collected branches (`lower_heads`), so `branchesDisjoint`
transfers, and the fallthrough edge is exclusive with every branch by its
guard. This is what the paper calls Wf3 on the Ccfg, one traversal per
location, and it is what the checker tests.
-/

namespace CoreFi

-- ───────────────────────────────────────────────────────────────────
-- The graph-level condition
-- ───────────────────────────────────────────────────────────────────

/-- The head of an event, for the "same event" comparison of Wf3. -/
def Evt.head : Evt → EvtHead
  | .comp a _ => .comp a
  | .send c _ => .send c
  | .recv c _ => .recv c

theorem evtHead_evtPfx (e : Evt) (k : Proc) : evtHead (.evtPfx e k) = some e.head := by
  cases e <;> rfl

/-- The head of an edge's event, `none` for an event-less edge. -/
def Edge.head (e : Edge) : Option EvtHead := e.evt.map Evt.head

/-- Two edges never fire together unless as different events: whenever both
    guards hold, both are event edges with different heads. -/
def edgeExcl (e₁ e₂ : Edge) : Prop :=
  ∀ σ γ, guardHolds σ γ e₁.guard → guardHolds σ γ e₂.guard →
    ∃ h₁ h₂, e₁.head = some h₁ ∧ e₂.head = some h₂ ∧ h₁ ≠ h₂

theorem edgeExcl_symm : Symmetric edgeExcl := by
  intro e₁ e₂ h σ γ hg₂ hg₁
  obtain ⟨h₁, h₂, hh₁, hh₂, hne⟩ := h σ γ hg₁ hg₂
  exact ⟨h₂, h₁, hh₂, hh₁, hne.symm⟩

/-- Wf3 on the graph. -/
structure Ccfg.Det (G : Ccfg) : Prop where
  exits_closed : ∀ e ∈ G.edges, e.src ∉ G.exits
  excl : ∀ ℓ, (G.edges.filter (fun e => e.src = ℓ)).Pairwise edgeExcl

theorem Ccfg.Det.of_edges {G : Ccfg} (h : G.Det) {e₁ e₂ : Edge} (h₁ : e₁ ∈ G.edges) (h₂ : e₂ ∈ G.edges)
    (hsrc : e₁.src = e₂.src) (hne : e₁ ≠ e₂) : edgeExcl e₁ e₂ :=
  (h.excl e₁.src).forall edgeExcl_symm (List.mem_filter.mpr ⟨h₁, by simp⟩)
    (List.mem_filter.mpr ⟨h₂, by simp [hsrc]⟩) hne

-- ───────────────────────────────────────────────────────────────────
-- Determinism of the interpretation
-- ───────────────────────────────────────────────────────────────────

theorem base_head_eq {g₁ g₂ : Option BExpr} {ℓ₁ ℓ₂ : PrimEvent}
    (h : (edgeLabel g₁ ℓ₁).base = (edgeLabel g₂ ℓ₂).base) : ℓ₁.head = ℓ₂.head := by
  rw [edgeLabel_base, edgeLabel_base] at h; rw [h]

/-- An event edge's head is its label's head. -/
theorem Edge.head_of_evt {e : Edge} {ev : Evt} (h : e.evt = some ev) : e.head = some ev.head := by
  simp [Edge.head, h]

/-- A step whose first edge is `e`, continuing (after a silent edge) with a
    step of the given mode. -/
inductive Ccfg.StepViaL (G : Ccfg) (loop : Bool) (env : FnEnv) (N : ChanId → ℕ) (e : Edge) :
    LocalStore → ChanView → LocalLabel → CcfgState → Prop
  | comp {a blk σ γ} (hev : e.evt = some (.comp a blk)) (hg : guardHolds σ γ e.guard) :
      Ccfg.StepViaL G loop env N e σ γ (edgeLabel e.guard (.comp a))
        ⟨e.target, Block.effect env blk σ γ, γ⟩
  | send {c ex σ γ q} (hev : e.evt = some (.send c ex)) (hg : guardHolds σ γ e.guard)
      (hq : γ.lookup c = some q) (hlt : q.length < N c) :
      Ccfg.StepViaL G loop env N e σ γ (edgeLabel e.guard (.send c (ex.eval σ γ)))
        ⟨e.target, σ, γ.insert c (q ++ [ex.eval σ γ])⟩
  | loss {c ex σ γ q} (hev : e.evt = some (.send c ex)) (hg : guardHolds σ γ e.guard)
      (hq : γ.lookup c = some q) (hfull : q.length = N c) :
      Ccfg.StepViaL G loop env N e σ γ (edgeLabel e.guard (.send c (ex.eval σ γ))) ⟨e.target, σ, γ⟩
  | recv {c x σ γ v q'} (hev : e.evt = some (.recv c x)) (hg : guardHolds σ γ e.guard)
      (hq : γ.lookup c = some (v :: q')) :
      Ccfg.StepViaL G loop env N e σ γ (edgeLabel e.guard (.recv c v))
        ⟨e.target, storeUpdate σ x v, γ.insert c q'⟩
  | eps {σ γ l s'} (hev : e.evt = none) (hg : guardHolds σ γ e.guard)
      (hnext : Ccfg.Step G loop env N ⟨e.target, σ, γ⟩ l s') :
      Ccfg.StepViaL G loop env N e σ γ l s'

/-- A step starts with an edge of its location, or is a re-entry. -/
theorem Ccfg.Step.first {G : Ccfg} {loop : Bool} {env : FnEnv} {N : ChanId → ℕ} {ℓ σ γ l s'}
    (h : Ccfg.Step G loop env N ⟨ℓ, σ, γ⟩ l s') :
    (∃ e ∈ G.edges, e.src = ℓ ∧ Ccfg.StepViaL G loop env N e σ γ l s') ∨
      (ℓ ∈ G.exits ∧ Ccfg.Step G loop env N ⟨G.init, σ, γ⟩ l s') := by
  generalize hs : (⟨ℓ, σ, γ⟩ : CcfgState) = c at h
  cases h with
  | comp he hev hg => cases hs; exact Or.inl ⟨_, he, rfl, .comp hev hg⟩
  | send he hev hg hq hlt => cases hs; exact Or.inl ⟨_, he, rfl, .send hev hg hq hlt⟩
  | loss he hev hg hq hfull => cases hs; exact Or.inl ⟨_, he, rfl, .loss hev hg hq hfull⟩
  | recv he hev hg hq => cases hs; exact Or.inl ⟨_, he, rfl, .recv hev hg hq⟩
  | eps he hev hg hnext => cases hs; exact Or.inl ⟨_, he, rfl, .eps hev hg hnext⟩
  | reenter _ hex hnext => cases hs; exact Or.inr ⟨hex, hnext⟩

/-- Two distinct edges enabled together at one location contradict `Det`
    when one is silent or both have the same event. -/
theorem Ccfg.Det.same_edge {G : Ccfg} (hdet : G.Det) {e e' : Edge} {σ γ}
    (he : e ∈ G.edges) (he' : e' ∈ G.edges) (hsrc : e'.src = e.src)
    (hg : guardHolds σ γ e.guard) (hg' : guardHolds σ γ e'.guard)
    (hhead : ∀ h h', e.head = some h → e'.head = some h' → h = h') : e = e' := by
  by_contra hne
  obtain ⟨h, h', hh, hh', hne'⟩ := hdet.of_edges he he' hsrc.symm hne σ γ hg hg'
  exact hne' (hhead h h' hh hh')

/-- **The interpretation is deterministic per event** under `Ccfg.Det`: two
    steps from one state with the same event have the same label and target. -/
theorem Ccfg.det {G : Ccfg} (hdet : G.Det) {loop : Bool} {env : FnEnv} {N : ChanId → ℕ}
    {c c₁ c₂ : CcfgState} {l₁ l₂ : LocalLabel}
    (h₁ : Ccfg.Step G loop env N c l₁ c₁) (h₂ : Ccfg.Step G loop env N c l₂ c₂)
    (hb : l₁.base = l₂.base) : l₁ = l₂ ∧ c₁ = c₂ := by
  induction h₁ generalizing l₂ c₂ with
  | @comp e a blk σ γ he hev hg =>
    rcases h₂.first with ⟨e', he', hsrc, hvia⟩ | ⟨hex, _⟩
    · cases hvia with
      | @comp a' blk' _ _ hev' hg' =>
        have heq : e = e' := hdet.same_edge he he' hsrc hg hg' (fun h h' hh hh' => by
          rw [Edge.head_of_evt hev] at hh; rw [Edge.head_of_evt hev'] at hh'
          have := base_head_eq hb
          simp [PrimEvent.head, Evt.head] at this hh hh'
          rw [← hh, ← hh', this])
        subst heq
        rw [hev] at hev'
        simp only [Option.some.injEq, Evt.comp.injEq] at hev'
        obtain ⟨rfl, rfl⟩ := hev'
        exact ⟨rfl, rfl⟩
      | send hev' hg' hq hlt => exact absurd (base_head_eq hb) (by simp [PrimEvent.head])
      | loss hev' hg' hq hfull => exact absurd (base_head_eq hb) (by simp [PrimEvent.head])
      | recv hev' hg' hq => exact absurd (base_head_eq hb) (by simp [PrimEvent.head])
      | eps hev' hg' _ =>
        have heq : e = e' := hdet.same_edge he he' hsrc hg hg' (fun h h' hh hh' => by
          simp [Edge.head, hev'] at hh')
        subst heq; rw [hev] at hev'; cases hev'
    · exact absurd hex (hdet.exits_closed _ he)
  | @send e c ex σ γ q he hev hg hq hlt =>
    rcases h₂.first with ⟨e', he', hsrc, hvia⟩ | ⟨hex, _⟩
    · cases hvia with
      | comp hev' hg' => exact absurd (base_head_eq hb) (by simp [PrimEvent.head])
      | @send c' ex' _ _ q' hev' hg' hq' hlt' =>
        have heq : e = e' := hdet.same_edge he he' hsrc hg hg' (fun h h' hh hh' => by
          rw [Edge.head_of_evt hev] at hh; rw [Edge.head_of_evt hev'] at hh'
          have := base_head_eq hb
          simp [PrimEvent.head, Evt.head] at this hh hh'
          rw [← hh, ← hh', this])
        subst heq
        rw [hev] at hev'
        simp only [Option.some.injEq, Evt.send.injEq] at hev'
        obtain ⟨rfl, rfl⟩ := hev'
        rw [hq] at hq'; cases hq'
        exact ⟨rfl, rfl⟩
      | @loss c' ex' _ _ q' hev' hg' hq' hfull' =>
        exfalso
        have heq : e = e' := hdet.same_edge he he' hsrc hg hg' (fun h h' hh hh' => by
          rw [Edge.head_of_evt hev] at hh; rw [Edge.head_of_evt hev'] at hh'
          have := base_head_eq hb
          simp [PrimEvent.head, Evt.head] at this hh hh'
          rw [← hh, ← hh', this])
        subst heq
        rw [hev] at hev'
        simp only [Option.some.injEq, Evt.send.injEq] at hev'
        obtain ⟨rfl, rfl⟩ := hev'
        rw [hq] at hq'; cases hq'
        omega
      | recv hev' hg' hq' => exact absurd (base_head_eq hb) (by simp [PrimEvent.head])
      | eps hev' hg' _ =>
        have heq : e = e' := hdet.same_edge he he' hsrc hg hg' (fun h h' hh hh' => by
          simp [Edge.head, hev'] at hh')
        subst heq; rw [hev] at hev'; cases hev'
    · exact absurd hex (hdet.exits_closed _ he)
  | @loss e c ex σ γ q he hev hg hq hfull =>
    rcases h₂.first with ⟨e', he', hsrc, hvia⟩ | ⟨hex, _⟩
    · cases hvia with
      | comp hev' hg' => exact absurd (base_head_eq hb) (by simp [PrimEvent.head])
      | @send c' ex' _ _ q' hev' hg' hq' hlt' =>
        exfalso
        have heq : e = e' := hdet.same_edge he he' hsrc hg hg' (fun h h' hh hh' => by
          rw [Edge.head_of_evt hev] at hh; rw [Edge.head_of_evt hev'] at hh'
          have := base_head_eq hb
          simp [PrimEvent.head, Evt.head] at this hh hh'
          rw [← hh, ← hh', this])
        subst heq
        rw [hev] at hev'
        simp only [Option.some.injEq, Evt.send.injEq] at hev'
        obtain ⟨rfl, rfl⟩ := hev'
        rw [hq] at hq'; cases hq'
        omega
      | @loss c' ex' _ _ q' hev' hg' hq' hfull' =>
        have heq : e = e' := hdet.same_edge he he' hsrc hg hg' (fun h h' hh hh' => by
          rw [Edge.head_of_evt hev] at hh; rw [Edge.head_of_evt hev'] at hh'
          have := base_head_eq hb
          simp [PrimEvent.head, Evt.head] at this hh hh'
          rw [← hh, ← hh', this])
        subst heq
        rw [hev] at hev'
        simp only [Option.some.injEq, Evt.send.injEq] at hev'
        obtain ⟨rfl, rfl⟩ := hev'
        exact ⟨rfl, rfl⟩
      | recv hev' hg' hq' => exact absurd (base_head_eq hb) (by simp [PrimEvent.head])
      | eps hev' hg' _ =>
        have heq : e = e' := hdet.same_edge he he' hsrc hg hg' (fun h h' hh hh' => by
          simp [Edge.head, hev'] at hh')
        subst heq; rw [hev] at hev'; cases hev'
    · exact absurd hex (hdet.exits_closed _ he)
  | @recv e c x σ γ v q' he hev hg hq =>
    rcases h₂.first with ⟨e', he', hsrc, hvia⟩ | ⟨hex, _⟩
    · cases hvia with
      | comp hev' hg' => exact absurd (base_head_eq hb) (by simp [PrimEvent.head])
      | send hev' hg' hq' hlt' => exact absurd (base_head_eq hb) (by simp [PrimEvent.head])
      | loss hev' hg' hq' hfull' => exact absurd (base_head_eq hb) (by simp [PrimEvent.head])
      | @recv c' x' _ _ v' q'' hev' hg' hq' =>
        have heq : e = e' := hdet.same_edge he he' hsrc hg hg' (fun h h' hh hh' => by
          rw [Edge.head_of_evt hev] at hh; rw [Edge.head_of_evt hev'] at hh'
          have := base_head_eq hb
          simp [PrimEvent.head, Evt.head] at this hh hh'
          rw [← hh, ← hh', this])
        subst heq
        rw [hev] at hev'
        simp only [Option.some.injEq, Evt.recv.injEq] at hev'
        obtain ⟨rfl, rfl⟩ := hev'
        rw [hq] at hq'
        simp only [Option.some.injEq, List.cons.injEq] at hq'
        obtain ⟨rfl, rfl⟩ := hq'
        exact ⟨rfl, rfl⟩
      | eps hev' hg' _ =>
        have heq : e = e' := hdet.same_edge he he' hsrc hg hg' (fun h h' hh hh' => by
          simp [Edge.head, hev'] at hh')
        subst heq; rw [hev] at hev'; cases hev'
    · exact absurd hex (hdet.exits_closed _ he)
  | @eps e σ γ l s' he hev hg _ ih =>
    rcases h₂.first with ⟨e', he', hsrc, hvia⟩ | ⟨hex, _⟩
    · have heq : e = e' := hdet.same_edge he he' hsrc hg (by
          cases hvia with
          | comp _ hg' => exact hg'
          | send _ hg' _ _ => exact hg'
          | loss _ hg' _ _ => exact hg'
          | recv _ hg' _ => exact hg'
          | eps _ hg' _ => exact hg') (fun h h' hh hh' => by simp [Edge.head, hev] at hh)
      subst heq
      cases hvia with
      | comp hev' _ => rw [hev] at hev'; cases hev'
      | send hev' _ _ _ => rw [hev] at hev'; cases hev'
      | loss hev' _ _ _ => rw [hev] at hev'; cases hev'
      | recv hev' _ _ => rw [hev] at hev'; cases hev'
      | eps _ _ hnext' => exact ih hnext' hb
    · exact absurd hex (hdet.exits_closed _ he)
  | @reenter ℓ σ γ l s' hloop hex _ ih =>
    rcases h₂.first with ⟨e', he', hsrc, _⟩ | ⟨_, hnext'⟩
    · exact absurd (hsrc ▸ hex) (hdet.exits_closed _ he')
    · exact ih hnext' hb

-- ───────────────────────────────────────────────────────────────────
-- List helpers
-- ───────────────────────────────────────────────────────────────────

theorem forall₂_append' {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {m₁ m₂ : List β}, List.Forall₂ R l₁ m₁ → List.Forall₂ R l₂ m₂ →
      List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons ha h₁, h₂ => .cons ha (forall₂_append' h₁ h₂)

theorem forall₂_mem_left' {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ a ∈ l₁, ∃ b ∈ l₂, R a b
  | _, _, .nil, a, ha => by simp at ha
  | _, _, .cons hab h, a, ha => by
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact ⟨_, List.mem_cons_self, hab⟩
      · obtain ⟨b, hb, hr⟩ := forall₂_mem_left' h a ha
        exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem pairwise_of_forall₂ {α β : Type*} {R : α → β → Prop} {S : β → β → Prop}
    {T : α → α → Prop} (hT : ∀ a b a' b', R a b → R a' b' → S b b' → T a a') :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → l₂.Pairwise S → l₁.Pairwise T
  | _, _, .nil, _ => List.Pairwise.nil
  | _, _, .cons hab h, hp => by
      rw [List.pairwise_cons] at hp ⊢
      refine ⟨fun a' ha' => ?_, pairwise_of_forall₂ hT h hp.2⟩
      obtain ⟨b', hb', hr'⟩ := forall₂_mem_left' h a' ha'
      exact hT _ _ _ _ hab hr' (hp.1 b' hb')

-- ───────────────────────────────────────────────────────────────────
-- Head edges of a choice tree are its branches
-- ───────────────────────────────────────────────────────────────────

/-- Edge `e` stands for branch `p` under pending guard `g`: same head event,
    and the edge's guard is the pending guard and the branch's merged guard. -/
def HeadOf (g : Option BExpr) (e : Edge) (p : BExpr × Proc) : Prop :=
  (∃ ev, e.evt = some ev ∧ some ev.head = evtHead p.2) ∧
  (∀ σ γ, guardHolds σ γ e.guard ↔ guardHolds σ γ g ∧ p.1.eval σ γ = true)

/-- Edges from above the allocated range. -/
theorem Proc.lower_filter_src_eq_nil' (env : LoopEnv) (ρ : Proc) {ℓᵢ ℓₒ : ℕ} {g : Option BExpr}
    {n : ℕ} {ℓ : ℕ} (hℓ : (ρ.lower env ℓᵢ ℓₒ g n).2 ≤ ℓ) (hne : ℓᵢ ≠ ℓ) :
    (ρ.lower env ℓᵢ ℓₒ g n).1.filter (fun e => e.src = ℓ) = [] := by
  rw [List.filter_eq_nil_iff]
  intro e he
  rcases Proc.lower_src env ρ ℓᵢ ℓₒ g n e he with h | ⟨_, h₂⟩
  · simp [h]; exact hne
  · simp; omega

/-- The head edges of a branch tree, in order, stand for its collected
    branches. -/
theorem Proc.lower_heads (env : LoopEnv) :
    ∀ ρ : Proc, branchWf ρ → ∀ (ℓᵢ ℓₒ : ℕ) (g : Option BExpr) (n : ℕ), ℓᵢ < n →
      List.Forall₂ (HeadOf g) ((ρ.lower env ℓᵢ ℓₒ g n).1.filter (fun e => e.src = ℓᵢ))
        (branchesOf ρ)
  | .evtPfx e k, _, ℓᵢ, ℓₒ, g, n, hi => by
      have hhead : HeadOf g ⟨ℓᵢ, g, some e, 0⟩ (.tt, .evtPfx e k) :=
        ⟨⟨e, rfl, (evtHead_evtPfx e k).symm⟩, fun σ γ => by simp [BExpr.eval]⟩
      have hhead' : ∀ t, HeadOf g ⟨ℓᵢ, g, some e, t⟩ (.tt, .evtPfx e k) :=
        fun t => ⟨⟨e, rfl, (evtHead_evtPfx e k).symm⟩, fun σ γ => by simp [BExpr.eval]⟩
      by_cases hs : k = .skip
      · subst hs
        simp only [Proc.lower, branchesOf]
        simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, if_true]
        exact .cons (hhead' _) .nil
      by_cases hr : ∃ y, k = .rvar y
      · obtain ⟨y, rfl⟩ := hr
        simp only [Proc.lower, branchesOf]
        split <;> simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, if_true] <;>
          exact .cons (hhead' _) .nil
      rw [Proc.lower_evtPfx_gen env hs (fun y h => hr ⟨y, h⟩)]
      simp only [List.filter_cons, decide_eq_true_eq, if_true, branchesOf]
      rw [Proc.lower_filter_src_eq_nil env k (by omega) (by omega)]
      exact .cons (hhead' _) .nil
  | .div, _, ℓᵢ, ℓₒ, g, n, hi => by
      simp only [Proc.lower, branchesOf]
      have hneg : ¬ (n = ℓᵢ) := by omega
      simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, hneg, if_true, if_false]
      exact .cons ⟨⟨hangEvt, rfl, rfl⟩, fun σ γ => by simp [BExpr.eval]⟩ .nil
  | .guard b ρ, h, ℓᵢ, ℓₒ, g, n, hi => by
      have ih := Proc.lower_heads env ρ h ℓᵢ ℓₒ (pendGuard g b) n hi
      simp only [Proc.lower, branchesOf]
      rw [List.forall₂_map_right_iff]
      refine ih.imp (fun e p ⟨h₁, h₂⟩ => ⟨h₁, fun σ γ => ?_⟩)
      rw [h₂ σ γ, guardHolds_pendGuard]
      simp [BExpr.eval, and_assoc]
  | .extChoice ρ₁ ρ₂, h, ℓᵢ, ℓₒ, g, n, hi => by
      simp only [Proc.lower, branchesOf, List.filter_append]
      exact forall₂_append' (Proc.lower_heads env ρ₁ h.1 ℓᵢ ℓₒ g n hi)
        (Proc.lower_heads env ρ₂ h.2 ℓᵢ ℓₒ g _ (lt_of_lt_of_le hi (Proc.lower_le env ρ₁ _ _ _ _)))
  | .skip, h, _, _, _, _, _ | .rvar _, h, _, _, _, _, _ | .seq _ _, h, _, _, _, _, _
  | .mu _ _, h, _, _, _, _, _ | .extChoiceDefault _ _ _, h, _, _, _, _, _ => h.elim

/-- Wf3's disjointness makes the head edges of a choice pairwise exclusive. -/
theorem heads_excl {g : Option BExpr} {heads : List Edge} {bs : List (BExpr × Proc)}
    (hf : List.Forall₂ (HeadOf g) heads bs) (hd : branchesDisjoint bs) : heads.Pairwise edgeExcl := by
  refine pairwise_of_forall₂ (fun e p e' p' ⟨⟨ev, hev, hh⟩, hg⟩ ⟨⟨ev', hev', hh'⟩, hg'⟩ hs => ?_) hf hd
  intro σ γ hge hge'
  refine ⟨ev.head, ev'.head, Edge.head_of_evt hev, Edge.head_of_evt hev', fun heq => ?_⟩
  have hsame : evtHead p.2 = evtHead p'.2 := by rw [← hh, ← hh', heq]
  exact hs hsame σ γ ⟨((hg σ γ).mp hge).2, ((hg' σ γ).mp hge').2⟩

/-- The fallthrough edge is exclusive with every branch edge. -/
theorem head_excl_default {g : Option BExpr} {e : Edge} {p : BExpr × Proc} {bs : List (BExpr × Proc)}
    (h : HeadOf g e p) (hp : p ∈ bs) {g' : Option BExpr}
    (hg' : ∀ σ γ, guardHolds σ γ g' → (defaultGuard bs).eval σ γ = true) {ev : Option Evt} {t : ℕ}
    {src : ℕ} : edgeExcl e ⟨src, g', ev, t⟩ := by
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
-- The lowering of a Wf3 body is deterministic
-- ───────────────────────────────────────────────────────────────────

/-- At every location, the edges of a lowering are pairwise exclusive,
    given Wf3 of the term (needed at the start location of a choice node only). -/
theorem Proc.lower_det (ρ : Proc) :
    ∀ (env : LoopEnv) (ℓᵢ ℓₒ : ℕ) (g : Option BExpr) (n : ℕ), ℓᵢ < n → ℓₒ < n →
      (∀ y ℓ, env y = some ℓ → ℓ < n) →
      (choicesWf ρ ∨ branchWf ρ) →
      ∀ ℓ, (ℓ = ℓᵢ → choicesWf ρ) →
        ((ρ.lower env ℓᵢ ℓₒ g n).1.filter (fun e => e.src = ℓ)).Pairwise edgeExcl := by
  induction ρ with
  | skip => intros; exact (List.pairwise_singleton _ _).filter _
  | div =>
    intro env ℓᵢ ℓₒ g n hi ho _ _ ℓ _
    simp only [Proc.lower, List.filter_cons, List.filter_nil]
    by_cases h1 : ℓᵢ = ℓ <;> by_cases h2 : n = ℓ
    · exfalso; omega
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  | rvar y =>
    intro env ℓᵢ ℓₒ g n _ _ _ _ ℓ _
    simp only [Proc.lower]
    split
    · exact (List.pairwise_singleton _ _).filter _
    · exact List.Pairwise.nil
  | evtPfx e k ih =>
    intro env ℓᵢ ℓₒ g n hi ho henv hwf ℓ hℓ
    by_cases hs : k = .skip
    · subst hs; exact (List.pairwise_singleton _ _).filter _
    by_cases hr : ∃ y, k = .rvar y
    · obtain ⟨y, rfl⟩ := hr
      simp only [Proc.lower]
      split <;> exact (List.pairwise_singleton _ _).filter _
    rw [Proc.lower_evtPfx_gen env hs (fun y h => hr ⟨y, h⟩)]
    simp only [List.filter_cons]
    have hwfk : choicesWf k := hwf.elim id id
    by_cases hℓi : ℓ = ℓᵢ
    · subst hℓi
      simp only [decide_eq_true_eq, if_true]
      rw [Proc.lower_filter_src_eq_nil env k (by omega) (by omega)]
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
    have h12 := Proc.lower_le env ρ₁ ℓᵢ ℓₒ g n
    have h23 := Proc.lower_le env ρ₂ ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2
    simp only [Proc.lower, List.filter_append]
    by_cases hℓi : ℓ = ℓᵢ
    · subst hℓi
      obtain ⟨_, _, hdisj, _⟩ := hℓ rfl
      exact heads_excl (forall₂_append' (Proc.lower_heads env ρ₁ hb.1 ℓ ℓₒ g n hi)
        (Proc.lower_heads env ρ₂ hb.2 ℓ ℓₒ g _ (by omega))) hdisj
    · by_cases hlt : ℓ < (ρ₁.lower env ℓᵢ ℓₒ g n).2
      · rw [filter_src_eq_nil_of_range (Proc.lower_src env ρ₂ _ _ _ _) hℓi (Or.inl hlt),
          List.append_nil]
        exact ih₁ env ℓᵢ ℓₒ g n hi ho henv (Or.inr hb.1) ℓ (fun h => (hℓi h).elim)
      · rw [filter_src_eq_nil_of_range (Proc.lower_src env ρ₁ _ _ _ _) hℓi (Or.inr (by omega)),
          List.nil_append]
        exact ih₂ env ℓᵢ ℓₒ g _ (by omega) (by omega) (fun y ℓ hy => by have := henv y ℓ hy; omega) (Or.inr hb.2) ℓ (fun h => (hℓi h).elim)
  | extChoiceDefault ρ₁ ρ₂ ρ_d ih₁ ih₂ ih_d =>
    intro env ℓᵢ ℓₒ g n hi ho henv hwf ℓ hℓ
    have hwf' : choicesWf (.extChoiceDefault ρ₁ ρ₂ ρ_d) := hwf.elim id (fun h => h.elim)
    obtain ⟨hb₁, hb₂, hdisj, hwd⟩ := hwf'
    have h12 := Proc.lower_le env ρ₁ ℓᵢ ℓₒ g n
    have h23 := Proc.lower_le env ρ₂ ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2
    have hheads := forall₂_append' (Proc.lower_heads env ρ₁ hb₁ ℓᵢ ℓₒ g n hi)
      (Proc.lower_heads env ρ₂ hb₂ ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2 (by omega))
    -- the branches, at the start location
    have hbr : ((ρ₁.lower env ℓᵢ ℓₒ g n).1.filter (fun e => e.src = ℓᵢ) ++
        (ρ₂.lower env ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2).1.filter (fun e => e.src = ℓᵢ)).Pairwise
          edgeExcl := heads_excl hheads hdisj
    -- the fallthrough is exclusive with every branch
    have hfall : ∀ (g' : Option BExpr), (∀ σ γ, guardHolds σ γ g' →
        (defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂)).eval σ γ = true) → ∀ ev t,
        ∀ e ∈ (ρ₁.lower env ℓᵢ ℓₒ g n).1.filter (fun e => e.src = ℓᵢ) ++
          (ρ₂.lower env ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2).1.filter (fun e => e.src = ℓᵢ),
          edgeExcl e ⟨ℓᵢ, g', ev, t⟩ := by
      intro g' hg' ev t e he
      obtain ⟨p, hp, hr⟩ := forall₂_mem_left' hheads e he
      exact head_excl_default hr hp hg'
    by_cases hd : ρ_d = .skip
    · subst hd
      simp only [Proc.lower, List.filter_append]
      by_cases hℓi : ℓ = ℓᵢ
      · subst hℓi
        simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, if_true]
        rw [List.pairwise_append]
        refine ⟨hbr, List.pairwise_singleton _ _, fun e he e' he' => ?_⟩
        simp only [List.mem_singleton] at he'; subst he'
        exact hfall _ (fun σ γ h => ((guardHolds_pendGuard g _).mp h).2) _ _ e he
      · have : ¬ ((⟨ℓᵢ, pendGuard g (defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂)), none, ℓₒ⟩ : Edge).src
            = ℓ) := by simp; exact Ne.symm hℓi
        simp only [List.filter_cons, List.filter_nil, this, decide_false, Bool.false_eq_true,
          if_false, List.append_nil]
        by_cases hlt : ℓ < (ρ₁.lower env ℓᵢ ℓₒ g n).2
        · rw [filter_src_eq_nil_of_range (Proc.lower_src env ρ₂ _ _ _ _) hℓi (Or.inl hlt),
            List.append_nil]
          exact ih₁ env ℓᵢ ℓₒ g n hi ho henv (Or.inr hb₁) ℓ (fun h => (hℓi h).elim)
        · rw [filter_src_eq_nil_of_range (Proc.lower_src env ρ₁ _ _ _ _) hℓi (Or.inr (by omega)),
            List.nil_append]
          exact ih₂ env ℓᵢ ℓₒ g _ (by omega) (by omega) (fun y ℓ hy => by have := henv y ℓ hy; omega) (Or.inr hb₂) ℓ (fun h => (hℓi h).elim)
    rw [Proc.lower_default_gen env hd]
    simp only [List.filter_append]
    set n₂ := (ρ₂.lower env ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2).2 with hn₂
    have h3d := Proc.lower_le env ρ_d n₂ ℓₒ g (n₂ + 1)
    by_cases hℓi : ℓ = ℓᵢ
    · subst hℓi
      simp only [List.filter_cons, decide_eq_true_eq, if_true]
      rw [Proc.lower_filter_src_eq_nil env ρ_d (by omega) (by omega)]
      rw [List.pairwise_append]
      refine ⟨hbr, List.pairwise_singleton _ _, fun e he e' he' => ?_⟩
      simp only [List.mem_singleton] at he'; subst he'
      exact hfall (some (defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂))) (fun σ γ h => h) _ _ e he
    · have : ¬ ((⟨ℓᵢ, some (defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂)), none, n₂⟩ : Edge).src
          = ℓ) := by simp; exact Ne.symm hℓi
      simp only [List.filter_cons, this, decide_false, Bool.false_eq_true, if_false]
      by_cases hlt : ℓ < (ρ₁.lower env ℓᵢ ℓₒ g n).2
      · rw [filter_src_eq_nil_of_range (Proc.lower_src env ρ₂ _ _ _ _) hℓi (Or.inl hlt),
          Proc.lower_filter_src_eq_nil env ρ_d (by omega) (by omega), List.append_nil,
          List.append_nil]
        exact ih₁ env ℓᵢ ℓₒ g n hi ho henv (Or.inr hb₁) ℓ (fun h => (hℓi h).elim)
      · by_cases hlt₂ : ℓ < n₂
        · rw [filter_src_eq_nil_of_range (Proc.lower_src env ρ₁ _ _ _ _) hℓi (Or.inr (by omega)),
            Proc.lower_filter_src_eq_nil env ρ_d (by omega) (by omega), List.nil_append,
            List.append_nil]
          exact ih₂ env ℓᵢ ℓₒ g _ (by omega) (by omega) (fun y ℓ hy => by have := henv y ℓ hy; omega) (Or.inr hb₂) ℓ (fun h => (hℓi h).elim)
        · rw [filter_src_eq_nil_of_range (Proc.lower_src env ρ₁ _ _ _ _) hℓi (Or.inr (by omega)),
            filter_src_eq_nil_of_range (Proc.lower_src env ρ₂ _ _ _ _) hℓi (Or.inr (by omega)),
            List.nil_append, List.nil_append]
          exact ih_d env n₂ ℓₒ g (n₂ + 1) (by omega) (by omega) (fun y ℓ hy => by have := henv y ℓ hy; omega) (Or.inl hwd) ℓ (fun _ => hwd)
  | seq ρ₁ ρ₂ ih₁ ih₂ =>
    intro env ℓᵢ ℓₒ g n hi ho henv hwf ℓ hℓ
    have hwf' : choicesWf (.seq ρ₁ ρ₂) := hwf.elim id (fun h => h.elim)
    rcases Proc.seq_cases env ρ₁ ρ₂ with hs₁ | ⟨hs₁, hs₂⟩ | ⟨hs₁, hs₂, y, ℓ_h, rfl, hy⟩
      | ⟨hs₁, hs₂, y, rfl, hy⟩ | ⟨hs₁, hs₂, hr⟩
    · rw [Proc.lower_seq_skipL env hs₁]
      exact ih₂ env ℓᵢ ℓₒ g n hi ho henv (Or.inl hwf'.2) ℓ (fun _ => hwf'.2)
    · rw [Proc.lower_seq_skipR env hs₁ hs₂]
      exact ih₁ env ℓᵢ ℓₒ g n hi ho henv (Or.inl hwf'.1) ℓ (fun _ => hwf'.1)
    · rw [Proc.lower_seq_rvar env hs₁ hy]
      exact ih₁ env ℓᵢ ℓ_h g n hi (henv y ℓ_h hy) henv (Or.inl hwf'.1) ℓ (fun _ => hwf'.1)
    · rw [Proc.lower_seq_rvar_none env hs₁ hy]
      exact ih₁ env ℓᵢ n g (n + 1) (by omega) (by omega) (fun y ℓ hy => by have := henv y ℓ hy; omega)
        (Or.inl hwf'.1) ℓ (fun _ => hwf'.1)
    have h1 := Proc.lower_le env ρ₁ ℓᵢ n g (n + 1)
    have h2 := Proc.lower_le env ρ₂ n ℓₒ none (ρ₁.lower env ℓᵢ n g (n + 1)).2
    rw [Proc.lower_seq_gen env hs₁ hs₂ hr]
    simp only [List.filter_append]
    by_cases hℓn : ℓ = n
    · subst hℓn
      rw [filter_src_eq_nil_of_range (Proc.lower_src env ρ₁ _ _ _ _) (by omega) (Or.inl (by omega)),
        List.nil_append]
      exact ih₂ env ℓ ℓₒ none _ (by omega) (by omega) (fun y ℓ hy => by have := henv y ℓ hy; omega)
        (Or.inl hwf'.2) ℓ (fun _ => hwf'.2)
    · by_cases hlt : ℓ < (ρ₁.lower env ℓᵢ n g (n + 1)).2
      · rw [filter_src_eq_nil_of_range (Proc.lower_src env ρ₂ _ _ _ _) hℓn (Or.inl hlt),
          List.append_nil]
        exact ih₁ env ℓᵢ n g (n + 1) (by omega) (by omega)
          (fun y ℓ hy => by have := henv y ℓ hy; omega) (Or.inl hwf'.1) ℓ (fun _ => hwf'.1)
      · by_cases hℓi : ℓ = ℓᵢ
        · subst hℓi; omega
        · rw [filter_src_eq_nil_of_range (Proc.lower_src env ρ₁ _ _ _ _) hℓi (Or.inr (by omega)),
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
      simp only [Proc.lower, List.filter_cons]
      by_cases hℓi : ℓ = ℓᵢ
      · subst hℓi
        simp only [decide_eq_true_eq, if_true]
        rw [Proc.lower_filter_src_eq_nil _ ρ (by omega) (by omega)]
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
  exits_closed := fun e he hex => by
    rw [toCcfg_exits, Finset.mem_singleton] at hex
    exact absurd (Proc.toCcfg_exit_owns_nil body e he hex) (by simp)
  excl := fun ℓ => Proc.lower_det body (fun _ => none) 0 1 none 2 (by decide) (by decide)
    (fun _ _ h => absurd h (by simp)) (Or.inl hwf) ℓ (fun _ => hwf)

/-- **Determinism of the notified graph** (paper thm:determinism on the Ccfg):
    under Wf3, two looping steps from one state with the same event are the
    same step. -/
theorem PDDecl.notifiedCcfg_det (d : PDDecl) (hwf : choicesWf d.notifiedBody)
    {envF : FnEnv} {N : ChanId → ℕ} {c c₁ c₂ : CcfgState} {l₁ l₂ : LocalLabel}
    (h₁ : Ccfg.Step d.notifiedCcfg true envF N c l₁ c₁)
    (h₂ : Ccfg.Step d.notifiedCcfg true envF N c l₂ c₂) (hb : l₁.base = l₂.base) :
    l₁ = l₂ ∧ c₁ = c₂ :=
  Ccfg.det (Proc.toCcfg_det _ hwf) h₁ h₂ hb

/-- The same from a well-formed program. -/
theorem notifiedCcfg_det_of_wf3 {prog : Program} (hwf3 : Wf3 prog) {p : PDId} {d : PDDecl}
    (hd : prog.pdDecl.lookup p = some d)
    {envF : FnEnv} {N : ChanId → ℕ} {c c₁ c₂ : CcfgState} {l₁ l₂ : LocalLabel}
    (h₁ : Ccfg.Step d.notifiedCcfg true envF N c l₁ c₁)
    (h₂ : Ccfg.Step d.notifiedCcfg true envF N c l₂ c₂) (hb : l₁.base = l₂.base) :
    l₁ = l₂ ∧ c₁ = c₂ :=
  d.notifiedCcfg_det (hwf3 p d hd) h₁ h₂ hb

end CoreFi
