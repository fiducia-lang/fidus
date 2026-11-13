module

public import CoreFi.Microkit.Graphs

/-!
# Determinism of the graph

Wf3 at the graph level: at every location, two distinct edges that are
enabled in the same data state are event edges with different heads
(`Ccfg.Det`). Under it the interpretation is deterministic per event: two
steps from one state with the same event are the same step (`Ccfg.det`).

The flattening of a body that meets Wf3 (`choicesWf`) satisfies `Ccfg.Det`
(`toCcfg_det`): every start edge of a choice stands for one of its collected
branches (`flatten_start_branch`), its guard implying the branch's, and a
receiving branch starts with its receive. Two edges from different sides of
the choice are then enabled together only as receives on different
channels, Wf3's apartness (`TreeApart`); two from one side are compared
there. This is what the paper calls Wf3 on the Ccfg, one traversal per
location, and it is what the checker tests.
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
-- A start edge stands for a branch
-- ───────────────────────────────────────────────────────────────────

/-- The start edges of `evt → k` fire `evt`. -/
theorem Proc.flatten_evtPfx_start (env : LoopEnv) {evt : Evt} {k : Proc} {ℓᵢ ℓₒ : ℕ}
    {g : Option BExpr} {n : ℕ} (hi : ℓᵢ < n) :
    ∀ e ∈ ((Proc.evtPfx evt k).flatten env ℓᵢ ℓₒ g n).1, e.src = ℓᵢ → e.evt = some evt := by
  intro e he hsrc
  rcases Proc.evtPfx_cases env k with hs | ⟨-, y, ℓ_h, rfl, hy⟩ | ⟨-, y, rfl, hy⟩ | ⟨hs, hr⟩
  · rw [Proc.flatten_evtPfx_skip env hs] at he
    simp only [List.mem_singleton] at he; subst he; rfl
  · rw [Proc.flatten_evtPfx_rvar env hy] at he
    simp only [List.mem_singleton] at he; subst he; rfl
  · rw [Proc.flatten_evtPfx_rvar_none env hy] at he
    simp only [List.mem_singleton] at he; subst he; rfl
  · rw [Proc.flatten_evtPfx_gen env hs hr] at he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · rfl
    · rcases Proc.flatten_src env k n ℓₒ none (n + 1) e he with h | ⟨h, _⟩ <;> omega

/-- A start edge of a term's flattening: its guard implies the pending one,
    and a term that begins with a receive starts with that receive. -/
theorem Proc.flatten_start_leaf (env : LoopEnv) (ρ : Proc) {ℓᵢ ℓₒ : ℕ} {g : Option BExpr}
    {n : ℕ} (hi : ℓᵢ < n) {e : Edge} (he : e ∈ (ρ.flatten env ℓᵢ ℓₒ g n).1) (hsrc : e.src = ℓᵢ) :
    (∀ σ γ, guardHolds σ γ e.guard → guardHolds σ γ g) ∧
      (∀ c, evtHead ρ = some (.recv c) → e.head = some (.recv c)) := by
  refine ⟨flatten_head_guard env ρ ℓᵢ ℓₒ g n hi e he hsrc, fun c hc => ?_⟩
  cases ρ with
  | evtPfx evt k =>
    rw [evtHead_evtPfx] at hc
    rw [Edge.head_of_evt (Proc.flatten_evtPfx_start env hi e he hsrc)]
    exact hc
  | _ => simp [evtHead, hangName] at hc

/-- **A start edge stands for a collected branch**: its guard implies the
    pending guard and the branch's, and a branch that begins with a receive
    starts with that receive. -/
theorem Proc.flatten_start_branch (env : LoopEnv) :
    ∀ (ρ : Proc) (ℓᵢ ℓₒ : ℕ) (g : Option BExpr) (n : ℕ), ℓᵢ < n →
      ∀ e ∈ (ρ.flatten env ℓᵢ ℓₒ g n).1, e.src = ℓᵢ →
        ∃ p ∈ branchesOf ρ,
          (∀ σ γ, guardHolds σ γ e.guard → guardHolds σ γ g ∧ p.1.eval σ γ = true) ∧
          (∀ c, evtHead p.2 = some (.recv c) → e.head = some (.recv c))
  | .guard b ρ, ℓᵢ, ℓₒ, g, n, hi, e, he, hsrc => by
      obtain ⟨p, hp, hg, hr⟩ := flatten_start_branch env ρ ℓᵢ ℓₒ (pendGuard g b) n hi e he hsrc
      refine ⟨(.and b p.1, p.2), List.mem_map.mpr ⟨p, hp, rfl⟩, fun σ γ h => ?_, hr⟩
      obtain ⟨hpg, hp1⟩ := hg σ γ h
      obtain ⟨hg', hb⟩ := (guardHolds_pendGuard g b).mp hpg
      exact ⟨hg', by simp [BExpr.eval, hb, hp1]⟩
  | .extChoice ρ₁ ρ₂, ℓᵢ, ℓₒ, g, n, hi, e, he, hsrc => by
      simp only [Proc.flatten, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨p, hp, h⟩ := flatten_start_branch env ρ₁ ℓᵢ ℓₒ g n hi e he hsrc
        exact ⟨p, List.mem_append_left _ hp, h⟩
      · obtain ⟨p, hp, h⟩ := flatten_start_branch env ρ₂ ℓᵢ ℓₒ g _
          (lt_of_lt_of_le hi (Proc.flatten_le _ _ _ _ _ _)) e he hsrc
        exact ⟨p, List.mem_append_right _ hp, h⟩
  | .skip, _, _, _, _, hi, e, he, hsrc | .div, _, _, _, _, hi, e, he, hsrc
  | .rvar _, _, _, _, _, hi, e, he, hsrc | .evtPfx _ _, _, _, _, _, hi, e, he, hsrc
  | .seq _ _, _, _, _, _, hi, e, he, hsrc | .mu _ _, _, _, _, _, hi, e, he, hsrc =>
      have h := Proc.flatten_start_leaf env _ hi he hsrc
      ⟨_, List.mem_singleton_self _, fun σ γ hg => ⟨h.1 σ γ hg, rfl⟩, h.2⟩

-- ───────────────────────────────────────────────────────────────────
-- Branches apart wherever the pending guard holds
-- ───────────────────────────────────────────────────────────────────

/-- The collected branches of `ρ` are apart wherever the pending guard
    holds. -/
def TreeApart (g : Option BExpr) (ρ : Proc) : Prop :=
  ∀ σ γ, guardHolds σ γ g → (branchesOf ρ).Pairwise (BranchesApart σ γ)

/-- At the top of a tree, Wf3 gives it under any pending guard; off a
    choice, there is one branch. -/
theorem TreeApart.of_choicesWf {ρ : Proc} (h : choicesWf ρ) (g : Option BExpr) :
    TreeApart g ρ := by
  intro σ γ _
  cases ρ with
  | guard b ρ => exact h.2.1 σ γ
  | extChoice ρ₁ ρ₂ => exact h.2.2.1 σ γ
  | _ => exact List.pairwise_singleton _ _

/-- Under a guard, the guard pends: conjoined to every branch below, it drops
    out wherever it holds. -/
theorem TreeApart.guard {g : Option BExpr} {b : BExpr} {ρ : Proc}
    (h : TreeApart g (.guard b ρ)) : TreeApart (pendGuard g b) ρ := by
  intro σ γ hpg
  obtain ⟨hg, hb⟩ := (guardHolds_pendGuard g b).mp hpg
  have hap := h σ γ hg
  rw [branchesOf, List.pairwise_map] at hap
  refine List.Pairwise.imp (fun {p q} hpq => ?_) hap
  rcases hpq with hn | hr
  · exact Or.inl fun ⟨hp, hq⟩ =>
      hn ⟨by simp [BExpr.eval, hb, hp], by simp [BExpr.eval, hb, hq]⟩
  · exact Or.inr hr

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
-- The flattening of a body that meets Wf3 is deterministic
-- ───────────────────────────────────────────────────────────────────

/-- At every location, the edges of a flattening are pairwise exclusive. At
    the start location of a choice they stand for its branches
    (`flatten_start_branch`): two from different sides would be enabled
    together only as receives on different channels (Wf3). -/
theorem Proc.flatten_det (ρ : Proc) :
    ∀ (env : LoopEnv) (ℓᵢ ℓₒ : ℕ) (g : Option BExpr) (n : ℕ), ℓᵢ < n → ℓₒ < n →
      (∀ y ℓ, env y = some ℓ → ℓ < n) →
      (choicesWf ρ ∨ branchWf ρ) →
      ∀ ℓ, (ℓ = ℓᵢ → TreeApart g ρ) →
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
      exact ih env n ℓₒ none (n + 1) (by omega) (by omega)
        (fun y ℓ hy => by have := henv y ℓ hy; omega) (Or.inl hwfk) ℓ
        (fun _ => TreeApart.of_choicesWf hwfk none)
  | guard b ρ ih =>
    intro env ℓᵢ ℓₒ g n hi ho henv hwf ℓ hℓ
    have hb : branchWf ρ := hwf.elim (·.1) id
    exact ih env ℓᵢ ℓₒ (pendGuard g b) n hi ho henv (Or.inr hb) ℓ (fun h => (hℓ h).guard)
  | extChoice ρ₁ ρ₂ ih₁ ih₂ =>
    intro env ℓᵢ ℓₒ g n hi ho henv hwf ℓ hℓ
    have hb : branchWf ρ₁ ∧ branchWf ρ₂ := hwf.elim (fun h => ⟨h.1, h.2.1⟩) id
    have h12 := Proc.flatten_le env ρ₁ ℓᵢ ℓₒ g n
    have h23 := Proc.flatten_le env ρ₂ ℓᵢ ℓₒ g (ρ₁.flatten env ℓᵢ ℓₒ g n).2
    simp only [Proc.flatten, List.filter_append]
    by_cases hℓi : ℓ = ℓᵢ
    · subst hℓi
      have hta := hℓ rfl
      refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
      · exact ih₁ env ℓ ℓₒ g n hi ho henv (Or.inr hb.1) ℓ
          (fun _ σ γ hg => (List.pairwise_append.mp (hta σ γ hg)).1)
      · exact ih₂ env ℓ ℓₒ g _ (by omega) (by omega)
          (fun y ℓ hy => by have := henv y ℓ hy; omega) (Or.inr hb.2) ℓ
          (fun _ σ γ hg => (List.pairwise_append.mp (hta σ γ hg)).2.1)
      · -- From different sides: enabled together only as receives on different
        -- channels.
        intro e₁ he₁ e₂ he₂ σ γ hg₁ hg₂
        obtain ⟨he₁, hs₁⟩ := List.mem_filter.mp he₁
        obtain ⟨he₂, hs₂⟩ := List.mem_filter.mp he₂
        obtain ⟨p, hp, hpg, hpr⟩ :=
          Proc.flatten_start_branch env ρ₁ ℓ ℓₒ g n hi e₁ he₁ (by simpa using hs₁)
        obtain ⟨q, hq, hqg, hqr⟩ :=
          Proc.flatten_start_branch env ρ₂ ℓ ℓₒ g _ (by omega) e₂ he₂ (by simpa using hs₂)
        obtain ⟨hg, hp1⟩ := hpg σ γ hg₁
        obtain ⟨-, hq1⟩ := hqg σ γ hg₂
        obtain ⟨c, d, hcd, hc, hd⟩ :=
          ((List.pairwise_append.mp (hta σ γ hg)).2.2 p hp q hq).resolve_left
            fun hn => hn ⟨hp1, hq1⟩
        exact ⟨.recv c, .recv d, hpr c hc, hqr d hd, fun h => hcd (by cases h; rfl)⟩
    · by_cases hlt : ℓ < (ρ₁.flatten env ℓᵢ ℓₒ g n).2
      · rw [filter_src_eq_nil_of_range (Proc.flatten_src env ρ₂ _ _ _ _) hℓi (Or.inl hlt),
          List.append_nil]
        exact ih₁ env ℓᵢ ℓₒ g n hi ho henv (Or.inr hb.1) ℓ (fun h => (hℓi h).elim)
      · rw [filter_src_eq_nil_of_range (Proc.flatten_src env ρ₁ _ _ _ _) hℓi (Or.inr (by omega)),
          List.nil_append]
        exact ih₂ env ℓᵢ ℓₒ g _ (by omega) (by omega)
          (fun y ℓ hy => by have := henv y ℓ hy; omega) (Or.inr hb.2) ℓ (fun h => (hℓi h).elim)
  | seq ρ₁ ρ₂ ih₁ ih₂ =>
    intro env ℓᵢ ℓₒ g n hi ho henv hwf ℓ hℓ
    have hwf' : choicesWf (.seq ρ₁ ρ₂) := hwf.elim id id
    have ht₁ := fun (_ : ℓ = ℓᵢ) => TreeApart.of_choicesWf hwf'.1 g
    rcases Proc.seq_cases env ρ₁ ρ₂ with hs₁ | ⟨hs₁, hs₂⟩ | ⟨hs₁, hs₂, y, ℓ_h, rfl, hy⟩
      | ⟨hs₁, hs₂, y, rfl, hy⟩ | ⟨hs₁, hs₂, hr⟩
    · rw [Proc.flatten_seq_skipL env hs₁]
      exact ih₂ env ℓᵢ ℓₒ g n hi ho henv (Or.inl hwf'.2) ℓ
        (fun _ => TreeApart.of_choicesWf hwf'.2 g)
    · rw [Proc.flatten_seq_skipR env hs₁ hs₂]
      exact ih₁ env ℓᵢ ℓₒ g n hi ho henv (Or.inl hwf'.1) ℓ ht₁
    · rw [Proc.flatten_seq_rvar env hs₁ hy]
      exact ih₁ env ℓᵢ ℓ_h g n hi (henv y ℓ_h hy) henv (Or.inl hwf'.1) ℓ ht₁
    · rw [Proc.flatten_seq_rvar_none env hs₁ hy]
      exact ih₁ env ℓᵢ n g (n + 1) (by omega) (by omega)
        (fun y ℓ hy => by have := henv y ℓ hy; omega) (Or.inl hwf'.1) ℓ ht₁
    have h1 := Proc.flatten_le env ρ₁ ℓᵢ n g (n + 1)
    have h2 := Proc.flatten_le env ρ₂ n ℓₒ none (ρ₁.flatten env ℓᵢ n g (n + 1)).2
    rw [Proc.flatten_seq_gen env hs₁ hs₂ hr]
    simp only [List.filter_append]
    by_cases hℓn : ℓ = n
    · subst hℓn
      rw [filter_src_eq_nil_of_range (Proc.flatten_src env ρ₁ _ _ _ _) (by omega) (Or.inl (by omega)),
        List.nil_append]
      exact ih₂ env ℓ ℓₒ none _ (by omega) (by omega) (fun y ℓ hy => by have := henv y ℓ hy; omega)
        (Or.inl hwf'.2) ℓ (fun _ => TreeApart.of_choicesWf hwf'.2 none)
    · by_cases hlt : ℓ < (ρ₁.flatten env ℓᵢ n g (n + 1)).2
      · rw [filter_src_eq_nil_of_range (Proc.flatten_src env ρ₂ _ _ _ _) hℓn (Or.inl hlt),
          List.append_nil]
        exact ih₁ env ℓᵢ n g (n + 1) (by omega) (by omega)
          (fun y ℓ hy => by have := henv y ℓ hy; omega) (Or.inl hwf'.1) ℓ ht₁
      · by_cases hℓi : ℓ = ℓᵢ
        · subst hℓi; omega
        · rw [filter_src_eq_nil_of_range (Proc.flatten_src env ρ₁ _ _ _ _) hℓi (Or.inr (by omega)),
            List.nil_append]
          exact ih₂ env n ℓₒ none _ (by omega) (by omega)
            (fun y ℓ hy => by have := henv y ℓ hy; omega) (Or.inl hwf'.2) ℓ (fun h => (hℓn h).elim)
  | mu y ρ ih =>
    intro env ℓᵢ ℓₒ g n hi ho henv hwf ℓ hℓ
    have hwf' : choicesWf ρ := hwf.elim id id
    cases g with
    | none =>
      refine ih (env.bind y ℓᵢ) ℓᵢ ℓₒ none n hi ho ?_ (Or.inl hwf') ℓ
        (fun _ => TreeApart.of_choicesWf hwf' none)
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
          (fun _ => TreeApart.of_choicesWf hwf' none)
        intro z ℓ hz
        simp only [LoopEnv.bind] at hz
        split at hz
        · cases hz; omega
        · have := henv z ℓ hz; omega

/-- **The graph of a body that meets Wf3 is deterministic.** -/
theorem Proc.toCcfg_det (body : Proc) (hwf : choicesWf body) : body.toCcfg.Det where
  excl := fun ℓ => Proc.flatten_det body (fun _ => none) 0 1 none 2 (by decide) (by decide)
    (fun _ _ h => absurd h (by simp)) (Or.inl hwf) ℓ (fun _ => TreeApart.of_choicesWf hwf none)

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
  d.notifiedCcfg_det (hwf3 p d hd).1 h₁ h₂ hb

end CoreFi
