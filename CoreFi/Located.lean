import CoreFi.Lowering

/-!
# Located terms

The relation between a process term and the location it occupies in a graph,
`Located G env ρ ℓᵢ ℓₒ g E`: from `ℓᵢ`, under pending guard `g`, the edges of
`G` realise `ρ` towards `ℓₒ`, and `E` are the edges of `ℓᵢ` that belong to `ρ`.
One rule per equation of `Proc.lower`, plus `skip_here` and `seq_done` for
a term whose event has just fired (the residual `Skip` sits at the exit), and
`eps`, which the μ-unfolding produces from a back-edge. Where the lowering allocates a location, the rule records that the
location's out-edges are exactly the ones the sub-term owns (`Owns`); the
location `ℓᵢ` itself is shared with the context (the branches of a choice
start from one location), so exactness at `ℓᵢ` is the context's to supply.

`Silent G ℓ ℓ' σ γ` is the transitive closure of event-less edges whose
guards hold: the graph-side `terminated` relative to an exit.

`toCcfg_located` connects the lowering to the relation: the body of an entry
point is located at `0` towards `1` in its graph, exactly.
-/

namespace CoreFi

/-- The out-edges of `ℓ` in `G` are among `E`. -/
def Ccfg.Owns (G : Ccfg) (ℓ : ℕ) (E : List Edge) : Prop :=
  ∀ e ∈ G.edges, e.src = ℓ → e ∈ E

/-- `ρ` is located at `ℓᵢ` towards `ℓₒ` under pending guard `g`, owning the
    edges `E` of `ℓᵢ`. -/
inductive Located (G : Ccfg) : LoopEnv → Proc → ℕ → ℕ → Option BExpr → List Edge → Prop
  | skip {env ℓᵢ ℓₒ g} (hne : ℓᵢ ≠ ℓₒ) (he : ⟨ℓᵢ, g, none, ℓₒ⟩ ∈ G.edges) :
      Located G env .skip ℓᵢ ℓₒ g [⟨ℓᵢ, g, none, ℓₒ⟩]
  | skip_here {env ℓₒ} : Located G env .skip ℓₒ ℓₒ none []
  | div_none {env ℓᵢ ℓₒ} (hne : ℓᵢ ≠ ℓₒ)
      (he : ⟨ℓᵢ, none, some hangEvt, ℓᵢ⟩ ∈ G.edges) :
      Located G env .div ℓᵢ ℓₒ none [⟨ℓᵢ, none, some hangEvt, ℓᵢ⟩]
  | div_some {env ℓᵢ ℓₒ g ℓ_h} (hne : ℓᵢ ≠ ℓₒ) (hne' : ℓ_h ≠ ℓₒ)
      (he : ⟨ℓᵢ, some g, some hangEvt, ℓ_h⟩ ∈ G.edges)
      (hl : ⟨ℓ_h, none, some hangEvt, ℓ_h⟩ ∈ G.edges)
      (hown : G.Owns ℓ_h [⟨ℓ_h, none, some hangEvt, ℓ_h⟩]) :
      Located G env .div ℓᵢ ℓₒ (some g) [⟨ℓᵢ, some g, some hangEvt, ℓ_h⟩]
  | rvar {env y ℓᵢ ℓₒ g ℓ_h} (hne : ℓᵢ ≠ ℓₒ) (hy : env y = some ℓ_h)
      (he : ⟨ℓᵢ, g, none, ℓ_h⟩ ∈ G.edges) :
      Located G env (.rvar y) ℓᵢ ℓₒ g [⟨ℓᵢ, g, none, ℓ_h⟩]
  | evtPfx_skip {env e ℓᵢ ℓₒ g} (hne : ℓᵢ ≠ ℓₒ) (he : ⟨ℓᵢ, g, some e, ℓₒ⟩ ∈ G.edges) :
      Located G env (.evtPfx e .skip) ℓᵢ ℓₒ g [⟨ℓᵢ, g, some e, ℓₒ⟩]
  | evtPfx_rvar {env e y ℓᵢ ℓₒ g ℓ_h} (hne : ℓᵢ ≠ ℓₒ) (hy : env y = some ℓ_h)
      (he : ⟨ℓᵢ, g, some e, ℓ_h⟩ ∈ G.edges) :
      Located G env (.evtPfx e (.rvar y)) ℓᵢ ℓₒ g [⟨ℓᵢ, g, some e, ℓ_h⟩]
  | evtPfx {env e k ℓᵢ ℓₒ g ℓ' E'} (hne : ℓᵢ ≠ ℓₒ) (he : ⟨ℓᵢ, g, some e, ℓ'⟩ ∈ G.edges)
      (hk : Located G env k ℓ' ℓₒ none E') (hown : G.Owns ℓ' E') :
      Located G env (.evtPfx e k) ℓᵢ ℓₒ g [⟨ℓᵢ, g, some e, ℓ'⟩]
  /-- A silent edge consuming the pending guard, then `ρ` from its target. -/
  | eps {env ρ ℓᵢ ℓₒ g ℓ' E'} (hne : ℓᵢ ≠ ℓₒ) (he : ⟨ℓᵢ, g, none, ℓ'⟩ ∈ G.edges)
      (hk : Located G env ρ ℓ' ℓₒ none E') (hown : G.Owns ℓ' E') :
      Located G env ρ ℓᵢ ℓₒ g [⟨ℓᵢ, g, none, ℓ'⟩]
  | guard {env b ρ ℓᵢ ℓₒ g E} (h : Located G env ρ ℓᵢ ℓₒ (pendGuard g b) E) :
      Located G env (.guard b ρ) ℓᵢ ℓₒ g E
  | extChoice {env ρ₁ ρ₂ ℓᵢ ℓₒ g E₁ E₂}
      (h₁ : Located G env ρ₁ ℓᵢ ℓₒ g E₁) (h₂ : Located G env ρ₂ ℓᵢ ℓₒ g E₂) :
      Located G env (.extChoice ρ₁ ρ₂) ℓᵢ ℓₒ g (E₁ ++ E₂)
  | default_skip {env ρ₁ ρ₂ ℓᵢ ℓₒ g E₁ E₂} (hne : ℓᵢ ≠ ℓₒ)
      (h₁ : Located G env ρ₁ ℓᵢ ℓₒ g E₁) (h₂ : Located G env ρ₂ ℓᵢ ℓₒ g E₂)
      (he : ⟨ℓᵢ, pendGuard g (defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂)), none, ℓₒ⟩
              ∈ G.edges) :
      Located G env (.extChoiceDefault ρ₁ ρ₂ .skip) ℓᵢ ℓₒ g
        (E₁ ++ E₂ ++ [⟨ℓᵢ, pendGuard g (defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂)), none, ℓₒ⟩])
  | default {env ρ₁ ρ₂ ρ_d ℓᵢ ℓₒ g E₁ E₂ ℓ_d E_d} (hne : ℓᵢ ≠ ℓₒ)
      (h₁ : Located G env ρ₁ ℓᵢ ℓₒ g E₁) (h₂ : Located G env ρ₂ ℓᵢ ℓₒ g E₂)
      (he : ⟨ℓᵢ, some (defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂)), none, ℓ_d⟩ ∈ G.edges)
      (hd : Located G env ρ_d ℓ_d ℓₒ g E_d) (hown : G.Owns ℓ_d E_d) :
      Located G env (.extChoiceDefault ρ₁ ρ₂ ρ_d) ℓᵢ ℓₒ g
        (E₁ ++ E₂ ++ [⟨ℓᵢ, some (defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂)), none, ℓ_d⟩])
  /-- `ρ₁` towards a middle location `ℓₘ` owned by `ρ₂`. -/
  | seq {env ρ₁ ρ₂ ℓᵢ ℓₒ g ℓₘ E₁ E₂} (hne : ℓᵢ ≠ ℓₘ) (hne' : ℓₘ ≠ ℓₒ)
      (h₁ : Located G env ρ₁ ℓᵢ ℓₘ g E₁) (h₂ : Located G env ρ₂ ℓₘ ℓₒ none E₂)
      (hown : G.Owns ℓₘ E₂) :
      Located G env (.seq ρ₁ ρ₂) ℓᵢ ℓₒ g E₁
  /-- The left operand has finished: control is at `ρ₂`'s head. -/
  | seq_done {env ρ₂ ℓₘ ℓₒ E₂} (hne : ℓₘ ≠ ℓₒ)
      (h₂ : Located G env ρ₂ ℓₘ ℓₒ none E₂) (hown : G.Owns ℓₘ E₂) :
      Located G env (.seq .skip ρ₂) ℓₘ ℓₒ none E₂
  /-- A loop head: the body from the same location, `y` bound to it. -/
  | mu {env y ρ ℓᵢ ℓₒ E} (hne : ℓᵢ ≠ ℓₒ)
      (h : Located G (env.bind y ℓᵢ) ρ ℓᵢ ℓₒ none E) :
      Located G env (.mu y ρ) ℓᵢ ℓₒ none E

/-- `ℓ` reaches `ℓ'` through event-less edges whose guards hold. -/
inductive Ccfg.Silent (G : Ccfg) : ℕ → ℕ → LocalStore → ChanView → Prop
  | refl {ℓ σ γ} : Ccfg.Silent G ℓ ℓ σ γ
  | eps {e : Edge} {ℓ' σ γ} (he : e ∈ G.edges) (hev : e.evt = none)
      (hg : guardHolds σ γ e.guard) (hnext : Ccfg.Silent G e.target ℓ' σ γ) :
      Ccfg.Silent G e.src ℓ' σ γ

namespace Ccfg

theorem Silent.trans {G : Ccfg} {ℓ₁ ℓ₂ ℓ₃ σ γ} (h₁ : Silent G ℓ₁ ℓ₂ σ γ)
    (h₂ : Silent G ℓ₂ ℓ₃ σ γ) : Silent G ℓ₁ ℓ₃ σ γ := by
  induction h₁ with
  | refl => exact h₂
  | eps he hev hg _ ih => exact .eps he hev hg (ih h₂)

/-- `AtExit` is `Silent` into the exit set. -/
theorem atExit_iff_silent {G : Ccfg} {ℓ σ γ} :
    AtExit G ℓ σ γ ↔ ∃ ℓ' ∈ G.exits, Silent G ℓ ℓ' σ γ := by
  constructor
  · intro h
    induction h with
    | here hex => exact ⟨_, hex, .refl⟩
    | eps he hev hg _ ih =>
      obtain ⟨ℓ', hex, hs⟩ := ih
      exact ⟨ℓ', hex, .eps he hev hg hs⟩
  · rintro ⟨ℓ', hex, hs⟩
    induction hs with
    | refl => exact .here hex
    | eps he hev hg _ ih => exact .eps he hev hg (ih hex)

/-- A step from `ℓ` through a silent prefix is a step of the prefix's target. -/
theorem Step.of_silent {G : Ccfg} {loop env N ℓ ℓ' σ γ l s'} (hs : Silent G ℓ ℓ' σ γ)
    (h : Step G loop env N ⟨ℓ', σ, γ⟩ l s') : Step G loop env N ⟨ℓ, σ, γ⟩ l s' := by
  induction hs with
  | refl => exact h
  | eps he hev hg _ ih => exact .eps he hev hg (ih h)

end Ccfg

-- ───────────────────────────────────────────────────────────────────
-- Equations of the lowering for the generic cases
-- ───────────────────────────────────────────────────────────────────

namespace Proc

/-- `evt → k` for a continuation that is neither `Skip` nor a variable. -/
theorem lower_evtPfx_gen (env : LoopEnv) {e : Evt} {k : Proc} {ℓᵢ ℓₒ : ℕ} {g : Option BExpr}
    {n : ℕ} (hs : k ≠ .skip) (hr : ∀ y, k ≠ .rvar y) :
    (Proc.evtPfx e k).lower env ℓᵢ ℓₒ g n =
      (⟨ℓᵢ, g, some e, n⟩ :: (k.lower env n ℓₒ none (n + 1)).1,
        (k.lower env n ℓₒ none (n + 1)).2) := by
  cases k <;> first | exact absurd rfl hs | exact absurd rfl (hr _) | rfl

/-- A default choice whose arm is not `Skip`. -/
theorem lower_default_gen (env : LoopEnv) {ρ₁ ρ₂ ρ_d : Proc} {ℓᵢ ℓₒ : ℕ} {g : Option BExpr}
    {n : ℕ} (hd : ρ_d ≠ .skip) :
    (Proc.extChoiceDefault ρ₁ ρ₂ ρ_d).lower env ℓᵢ ℓₒ g n =
      ((ρ₁.lower env ℓᵢ ℓₒ g n).1 ++ (ρ₂.lower env ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2).1 ++
        ⟨ℓᵢ, some (defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂)), none,
          (ρ₂.lower env ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2).2⟩ ::
        (ρ_d.lower env (ρ₂.lower env ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2).2 ℓₒ g
          ((ρ₂.lower env ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2).2 + 1)).1,
       (ρ_d.lower env (ρ₂.lower env ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2).2 ℓₒ g
          ((ρ₂.lower env ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2).2 + 1)).2) := by
  cases ρ_d <;> first | exact absurd rfl hd | rfl

-- ───────────────────────────────────────────────────────────────────
-- Shape of the lowering: fresh locations
-- ───────────────────────────────────────────────────────────────────

/-- The counter never decreases. -/
theorem lower_le (env : LoopEnv) (ρ : Proc) :
    ∀ (ℓᵢ ℓₒ : ℕ) (g : Option BExpr) (n : ℕ), n ≤ (ρ.lower env ℓᵢ ℓₒ g n).2 := by
  induction ρ generalizing env with
  | skip => intros; exact le_rfl
  | div => intro ℓᵢ ℓₒ g n; cases g <;> simp [lower]
  | rvar y => intro ℓᵢ ℓₒ g n; simp only [lower]; split <;> simp
  | evtPfx e k ih =>
    intro ℓᵢ ℓₒ g n
    by_cases hs : k = .skip
    · subst hs; exact le_rfl
    by_cases hr : ∃ y, k = .rvar y
    · obtain ⟨y, rfl⟩ := hr; simp only [lower]; split <;> simp
    rw [lower_evtPfx_gen env hs (fun y h => hr ⟨y, h⟩)]
    exact le_trans (Nat.le_succ n) (ih env n ℓₒ none (n + 1))
  | guard b ρ ih => intro ℓᵢ ℓₒ g n; exact ih env ℓᵢ ℓₒ (pendGuard g b) n
  | extChoice ρ₁ ρ₂ ih₁ ih₂ =>
    intro ℓᵢ ℓₒ g n
    exact le_trans (ih₁ env ℓᵢ ℓₒ g n) (ih₂ env ℓᵢ ℓₒ g _)
  | extChoiceDefault ρ₁ ρ₂ ρ_d ih₁ ih₂ ih_d =>
    intro ℓᵢ ℓₒ g n
    by_cases hd : ρ_d = .skip
    · subst hd; exact le_trans (ih₁ env ℓᵢ ℓₒ g n) (ih₂ env ℓᵢ ℓₒ g _)
    rw [lower_default_gen env hd]
    exact le_trans (ih₁ env ℓᵢ ℓₒ g n) (le_trans (ih₂ env ℓᵢ ℓₒ g _)
      (le_trans (Nat.le_succ _) (ih_d env _ ℓₒ g _)))
  | seq ρ₁ ρ₂ ih₁ ih₂ =>
    intro ℓᵢ ℓₒ g n
    exact le_trans (Nat.le_succ n) (le_trans (ih₁ env ℓᵢ n g (n + 1)) (ih₂ env n ℓₒ none _))
  | mu y ρ ih =>
    intro ℓᵢ ℓₒ g n
    cases g with
    | none => exact ih _ ℓᵢ ℓₒ none n
    | some g => exact le_trans (Nat.le_succ n) (ih _ n ℓₒ none (n + 1))

/-- Every transition starts at `ℓᵢ` or at a location allocated by this call. -/
theorem lower_src (env : LoopEnv) (ρ : Proc) :
    ∀ (ℓᵢ ℓₒ : ℕ) (g : Option BExpr) (n : ℕ), ∀ e ∈ (ρ.lower env ℓᵢ ℓₒ g n).1,
      e.src = ℓᵢ ∨ (n ≤ e.src ∧ (e.src : ℕ) < (ρ.lower env ℓᵢ ℓₒ g n).2) := by
  induction ρ generalizing env with
  | skip => intro ℓᵢ ℓₒ g n e he; simp [lower] at he; subst he; exact Or.inl rfl
  | div =>
    intro ℓᵢ ℓₒ g n e he
    cases g with
    | none => simp [lower] at he; subst he; exact Or.inl rfl
    | some g =>
      simp only [lower, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨le_rfl, Nat.lt_succ_self n⟩
  | rvar y =>
    intro ℓᵢ ℓₒ g n e he
    simp only [lower] at he
    split at he
    · simp at he; subst he; exact Or.inl rfl
    · simp at he
  | evtPfx e' k ih =>
    intro ℓᵢ ℓₒ g n e he
    by_cases hs : k = .skip
    · subst hs; simp [lower] at he; subst he; exact Or.inl rfl
    by_cases hr : ∃ y, k = .rvar y
    · obtain ⟨y, rfl⟩ := hr
      simp only [lower] at he
      split at he <;> simp at he <;> subst he <;> exact Or.inl rfl
    rw [lower_evtPfx_gen env hs (fun y h => hr ⟨y, h⟩)] at he ⊢
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact Or.inl rfl
    · have hle := lower_le env k n ℓₒ none (n + 1)
      rcases ih env n ℓₒ none (n + 1) e he with h | ⟨h₁, h₂⟩
      · exact Or.inr ⟨by rw [h], by rw [h]; omega⟩
      · exact Or.inr ⟨by omega, h₂⟩
  | guard b ρ ih => intro ℓᵢ ℓₒ g n e he; exact ih env ℓᵢ ℓₒ (pendGuard g b) n e he
  | extChoice ρ₁ ρ₂ ih₁ ih₂ =>
    intro ℓᵢ ℓₒ g n e he
    simp only [lower, List.mem_append] at he
    rcases he with he | he
    · rcases ih₁ env ℓᵢ ℓₒ g n e he with h | ⟨h₁, h₂⟩
      · exact Or.inl h
      · exact Or.inr ⟨h₁, lt_of_lt_of_le h₂ (lower_le env ρ₂ _ _ _ _)⟩
    · rcases ih₂ env ℓᵢ ℓₒ g _ e he with h | ⟨h₁, h₂⟩
      · exact Or.inl h
      · exact Or.inr ⟨le_trans (lower_le env ρ₁ _ _ _ _) h₁, h₂⟩
  | extChoiceDefault ρ₁ ρ₂ ρ_d ih₁ ih₂ ih_d =>
    intro ℓᵢ ℓₒ g n e he
    by_cases hd : ρ_d = .skip
    · subst hd
      simp only [lower, List.mem_append, List.mem_singleton] at he
      rcases he with (he | he) | rfl
      · rcases ih₁ env ℓᵢ ℓₒ g n e he with h | ⟨h₁, h₂⟩
        · exact Or.inl h
        · exact Or.inr ⟨h₁, lt_of_lt_of_le h₂ (lower_le env ρ₂ _ _ _ _)⟩
      · rcases ih₂ env ℓᵢ ℓₒ g _ e he with h | ⟨h₁, h₂⟩
        · exact Or.inl h
        · exact Or.inr ⟨le_trans (lower_le env ρ₁ _ _ _ _) h₁, h₂⟩
      · exact Or.inl rfl
    rw [lower_default_gen env hd] at he ⊢
    simp only [List.mem_append, List.mem_cons] at he
    have h12 := lower_le env ρ₁ ℓᵢ ℓₒ g n
    have h23 := lower_le env ρ₂ ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2
    have h3d := lower_le env ρ_d (ρ₂.lower env ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2).2 ℓₒ g
      ((ρ₂.lower env ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2).2 + 1)
    rcases he with (he | he) | rfl | he
    · rcases ih₁ env ℓᵢ ℓₒ g n e he with h | ⟨h₁, h₂⟩
      · exact Or.inl h
      · exact Or.inr ⟨h₁, lt_of_lt_of_le h₂ (le_trans h23 (le_trans (Nat.le_succ _) h3d))⟩
    · rcases ih₂ env ℓᵢ ℓₒ g _ e he with h | ⟨h₁, h₂⟩
      · exact Or.inl h
      · exact Or.inr ⟨le_trans h12 h₁, lt_of_lt_of_le h₂ (le_trans (Nat.le_succ _) h3d)⟩
    · exact Or.inl rfl
    · rcases ih_d env _ ℓₒ g _ e he with h | ⟨h₁, h₂⟩
      · exact Or.inr ⟨by rw [h]; omega, by rw [h]; omega⟩
      · exact Or.inr ⟨by omega, h₂⟩
  | seq ρ₁ ρ₂ ih₁ ih₂ =>
    intro ℓᵢ ℓₒ g n e he
    simp only [lower, List.mem_append] at he ⊢
    have h1 := lower_le env ρ₁ ℓᵢ n g (n + 1)
    have h2 := lower_le env ρ₂ n ℓₒ none (ρ₁.lower env ℓᵢ n g (n + 1)).2
    rcases he with he | he
    · rcases ih₁ env ℓᵢ n g (n + 1) e he with h | ⟨h₁, h₂⟩
      · exact Or.inl h
      · exact Or.inr ⟨le_trans (Nat.le_succ n) h₁, lt_of_lt_of_le h₂ h2⟩
    · rcases ih₂ env n ℓₒ none _ e he with h | ⟨h₁, h₂⟩
      · exact Or.inr ⟨by rw [h], by rw [h]; omega⟩
      · exact Or.inr ⟨by omega, h₂⟩
  | mu y ρ ih =>
    intro ℓᵢ ℓₒ g n e he
    cases g with
    | none => exact ih _ ℓᵢ ℓₒ none n e he
    | some g =>
      simp only [lower, List.mem_cons] at he ⊢
      rcases he with rfl | he
      · exact Or.inl rfl
      · have hle := lower_le (env.bind y n) ρ n ℓₒ none (n + 1)
        rcases ih _ n ℓₒ none (n + 1) e he with h | ⟨h₁, h₂⟩
        · exact Or.inr ⟨by rw [h], by rw [h]; omega⟩
        · exact Or.inr ⟨by omega, h₂⟩

/-- No transition of a lowering from a location above `ℓ` starts at `ℓ`. -/
theorem lower_filter_src_eq_nil (env : LoopEnv) (ρ : Proc) {ℓᵢ ℓₒ : ℕ} {g : Option BExpr}
    {n : ℕ} {ℓ : ℕ} (hℓ : ℓ < n) (hne : ℓᵢ ≠ ℓ) :
    (ρ.lower env ℓᵢ ℓₒ g n).1.filter (fun e => e.src = ℓ) = [] := by
  rw [List.filter_eq_nil_iff]
  intro e he
  rcases lower_src env ρ ℓᵢ ℓₒ g n e he with h | ⟨h₁, _⟩
  · simp [h]; exact hne
  · simp; omega

/-- Membership in the fresh range of a lowering, given the stray-edge bound of
    an enclosing one. -/
theorem stray_sub {G : Ccfg} {es es' : List Edge} {n n' m m' : ℕ}
    (hstray : ∀ e ∈ G.edges, n ≤ e.src → e.src < n' → e ∈ es)
    (hsub : ∀ e ∈ es, m ≤ e.src → e.src < m' → e ∈ es')
    (hm : n ≤ m) (hm' : m' ≤ n') :
    ∀ e ∈ G.edges, m ≤ e.src → e.src < m' → e ∈ es' :=
  fun e he h₁ h₂ => hsub e (hstray e he (le_trans hm h₁) (lt_of_lt_of_le h₂ hm')) h₁ h₂

theorem closedIn_bind {env : LoopEnv} {y : Var} {ℓ : ℕ} {ρ : Proc}
    (h : ρ.closedIn (fun z => (env z).isSome ∨ z = y)) :
    ρ.closedIn (fun z => ((env.bind y ℓ) z).isSome) := by
  refine Proc.closedIn_mono (fun z hz => ?_) ρ h
  simp only [LoopEnv.bind]
  rcases hz with hz | rfl
  · split <;> simp_all
  · simp

/-- **The lowering is located.** The transitions `lower` produces, inside a
    graph that has no other transitions from the locations it allocates,
    locate `ρ` at `ℓᵢ` owning exactly its transitions from `ℓᵢ`. -/
theorem lower_located (G : Ccfg) (ρ : Proc) :
    ∀ (env : LoopEnv) (ℓᵢ ℓₒ : ℕ) (g : Option BExpr) (n : ℕ),
      ℓᵢ < n → ℓₒ < n → ℓᵢ ≠ ℓₒ →
      (∀ y ℓ, env y = some ℓ → ℓ < n ∧ ℓ ≠ ℓₒ) →
      ρ.closedIn (fun y => (env y).isSome) →
      (ρ.lower env ℓᵢ ℓₒ g n).1 ⊆ G.edges →
      (∀ e ∈ G.edges, n ≤ e.src → e.src < (ρ.lower env ℓᵢ ℓₒ g n).2 →
        e ∈ (ρ.lower env ℓᵢ ℓₒ g n).1) →
      Located G env ρ ℓᵢ ℓₒ g ((ρ.lower env ℓᵢ ℓₒ g n).1.filter (fun e => e.src = ℓᵢ)) := by
  induction ρ generalizing G with
  | skip =>
    intro env ℓᵢ ℓₒ g n _ _ hne _ _ hsub _
    simp only [lower]
    simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, if_true]
    exact .skip hne (hsub (List.mem_singleton_self _))
  | div =>
    intro env ℓᵢ ℓₒ g n hi ho hne _ _ hsub hstray
    cases g with
    | none =>
      simp only [lower]
      simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, if_true]
      exact .div_none hne (hsub (List.mem_singleton_self _))
    | some g =>
      simp only [lower] at hsub hstray ⊢
      have hneg : ¬ (n = ℓᵢ) := by omega
      simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, hneg, if_true, if_false]
      refine .div_some hne (by omega) (hsub (by simp)) (hsub (by simp)) ?_
      intro e he hsrc
      have := hstray e he (hsrc ▸ le_rfl) (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl
      · exact absurd hsrc (by simp; omega)
      · simp
  | rvar y =>
    intro env ℓᵢ ℓₒ g n _ _ hne _ hcl hsub _
    simp only [Proc.closedIn] at hcl
    obtain ⟨ℓ_h, hy⟩ := Option.isSome_iff_exists.mp hcl
    simp only [lower, hy] at hsub ⊢
    simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, if_true]
    exact .rvar hne hy (hsub (List.mem_singleton_self _))
  | evtPfx e k ih =>
    intro env ℓᵢ ℓₒ g n hi ho hne henv hcl hsub hstray
    by_cases hs : k = .skip
    · subst hs
      simp only [lower]
      simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, if_true]
      exact .evtPfx_skip hne (hsub (List.mem_singleton_self _))
    by_cases hr : ∃ y, k = .rvar y
    · obtain ⟨y, rfl⟩ := hr
      simp only [Proc.closedIn] at hcl
      obtain ⟨ℓ_h, hy⟩ := Option.isSome_iff_exists.mp hcl
      simp only [lower, hy] at hsub ⊢
      simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, if_true]
      exact .evtPfx_rvar hne hy (hsub (List.mem_singleton_self _))
    have hr' : ∀ y, k ≠ .rvar y := fun y h => hr ⟨y, h⟩
    rw [lower_evtPfx_gen env hs hr'] at hsub hstray ⊢
    simp only at hsub hstray
    have hle := lower_le env k n ℓₒ none (n + 1)
    simp only [List.filter_cons, decide_eq_true_eq, if_true]
    rw [lower_filter_src_eq_nil env k (by omega) (by omega)]
    have hsub' : (k.lower env n ℓₒ none (n + 1)).1 ⊆ G.edges :=
      fun e' he' => hsub (List.mem_cons_of_mem _ he')
    have hstray' : ∀ e' ∈ G.edges, n + 1 ≤ e'.src → e'.src < (k.lower env n ℓₒ none (n + 1)).2 →
        e' ∈ (k.lower env n ℓₒ none (n + 1)).1 := by
      intro e' he' h₁ h₂
      have := hstray e' he' (by omega) h₂
      simp only [List.mem_cons] at this
      rcases this with rfl | h
      · exact absurd h₁ (by simp; omega)
      · exact h
    refine .evtPfx hne (hsub (List.mem_cons_self)) (ih G env n ℓₒ none (n + 1) (by omega) (by omega)
      (by omega) (fun y ℓ hy => by have := henv y ℓ hy; omega) hcl hsub' hstray') ?_
    intro e' he' hsrc
    have := hstray e' he' (by omega) (by omega)
    simp only [List.mem_cons] at this
    rcases this with rfl | h
    · exact absurd hsrc (by simp; omega)
    · exact List.mem_filter.mpr ⟨h, by simp [hsrc]⟩
  | guard b ρ ih =>
    intro env ℓᵢ ℓₒ g n hi ho hne henv hcl hsub hstray
    exact .guard (ih G env ℓᵢ ℓₒ (pendGuard g b) n hi ho hne henv hcl hsub hstray)
  | extChoice ρ₁ ρ₂ ih₁ ih₂ =>
    intro env ℓᵢ ℓₒ g n hi ho hne henv hcl hsub hstray
    simp only [lower] at hsub hstray ⊢
    have h12 := lower_le env ρ₁ ℓᵢ ℓₒ g n
    have h23 := lower_le env ρ₂ ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2
    rw [List.filter_append]
    have hsub₁ : (ρ₁.lower env ℓᵢ ℓₒ g n).1 ⊆ G.edges :=
      fun e he => hsub (List.mem_append_left _ he)
    have hsub₂ : (ρ₂.lower env ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2).1 ⊆ G.edges :=
      fun e he => hsub (List.mem_append_right _ he)
    have hstray₁ : ∀ e ∈ G.edges, n ≤ e.src → e.src < (ρ₁.lower env ℓᵢ ℓₒ g n).2 →
        e ∈ (ρ₁.lower env ℓᵢ ℓₒ g n).1 := by
      intro e he h₁ h₂
      rcases List.mem_append.mp (hstray e he h₁ (by omega)) with h | h
      · exact h
      · rcases lower_src env ρ₂ _ _ _ _ e h with h' | ⟨h', _⟩
        · omega
        · omega
    have hstray₂ : ∀ e ∈ G.edges, (ρ₁.lower env ℓᵢ ℓₒ g n).2 ≤ e.src →
        e.src < (ρ₂.lower env ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2).2 →
        e ∈ (ρ₂.lower env ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2).1 := by
      intro e he h₁ h₂
      rcases List.mem_append.mp (hstray e he (by omega) h₂) with h | h
      · rcases lower_src env ρ₁ _ _ _ _ e h with h' | ⟨_, h'⟩
        · omega
        · omega
      · exact h
    exact .extChoice (ih₁ G env ℓᵢ ℓₒ g n hi ho hne henv hcl.1 hsub₁ hstray₁)
      (ih₂ G env ℓᵢ ℓₒ g _ (by omega) (by omega) hne
        (fun y ℓ hy => by have := henv y ℓ hy; omega) hcl.2 hsub₂ hstray₂)
  | extChoiceDefault ρ₁ ρ₂ ρ_d ih₁ ih₂ ih_d =>
    intro env ℓᵢ ℓₒ g n hi ho hne henv hcl hsub hstray
    have h12 := lower_le env ρ₁ ℓᵢ ℓₒ g n
    have h23 := lower_le env ρ₂ ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2
    -- the two branches, shared by both shapes
    have branches : ∀ (es_rest : List Edge) (n' : ℕ),
        (ρ₁.lower env ℓᵢ ℓₒ g n).1 ++ (ρ₂.lower env ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2).1 ++ es_rest
          ⊆ G.edges →
        (ρ₂.lower env ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2).2 ≤ n' →
        (∀ e ∈ G.edges, n ≤ e.src → e.src < n' →
          e ∈ (ρ₁.lower env ℓᵢ ℓₒ g n).1 ++ (ρ₂.lower env ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2).1
            ++ es_rest) →
        (∀ e ∈ es_rest, e.src = ℓᵢ ∨ (ρ₂.lower env ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2).2 ≤ e.src) →
        Located G env ρ₁ ℓᵢ ℓₒ g ((ρ₁.lower env ℓᵢ ℓₒ g n).1.filter (fun e => e.src = ℓᵢ)) ∧
        Located G env ρ₂ ℓᵢ ℓₒ g
          ((ρ₂.lower env ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2).1.filter (fun e => e.src = ℓᵢ)) := by
      intro es_rest n' hsub hn' hstray hrest
      have hsub₁ : (ρ₁.lower env ℓᵢ ℓₒ g n).1 ⊆ G.edges :=
        fun e he => hsub (List.mem_append_left _ (List.mem_append_left _ he))
      have hsub₂ : (ρ₂.lower env ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2).1 ⊆ G.edges :=
        fun e he => hsub (List.mem_append_left _ (List.mem_append_right _ he))
      have hstray₁ : ∀ e ∈ G.edges, n ≤ e.src → e.src < (ρ₁.lower env ℓᵢ ℓₒ g n).2 →
          e ∈ (ρ₁.lower env ℓᵢ ℓₒ g n).1 := by
        intro e he h₁ h₂
        rcases List.mem_append.mp (hstray e he h₁ (by omega)) with h | h
        · rcases List.mem_append.mp h with h | h
          · exact h
          · rcases lower_src env ρ₂ _ _ _ _ e h with h' | ⟨h', _⟩ <;> omega
        · rcases hrest e h with h' | h' <;> omega
      have hstray₂ : ∀ e ∈ G.edges, (ρ₁.lower env ℓᵢ ℓₒ g n).2 ≤ e.src →
          e.src < (ρ₂.lower env ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2).2 →
          e ∈ (ρ₂.lower env ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2).1 := by
        intro e he h₁ h₂
        rcases List.mem_append.mp (hstray e he (by omega) (by omega)) with h | h
        · rcases List.mem_append.mp h with h | h
          · rcases lower_src env ρ₁ _ _ _ _ e h with h' | ⟨_, h'⟩ <;> omega
          · exact h
        · rcases hrest e h with h' | h' <;> omega
      exact ⟨ih₁ G env ℓᵢ ℓₒ g n hi ho hne henv hcl.1 hsub₁ hstray₁,
        ih₂ G env ℓᵢ ℓₒ g _ (by omega) (by omega) hne
          (fun y ℓ hy => by have := henv y ℓ hy; omega) hcl.2.1 hsub₂ hstray₂⟩
    by_cases hd : ρ_d = .skip
    · subst hd
      simp only [lower] at hsub hstray ⊢
      obtain ⟨h₁, h₂⟩ := branches _ _ hsub le_rfl hstray (by simp)
      rw [List.filter_append, List.filter_append]
      simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, if_true]
      exact .default_skip hne h₁ h₂ (hsub (by simp))
    rw [lower_default_gen env hd] at hsub hstray ⊢
    simp only at hsub hstray
    set n₂ := (ρ₂.lower env ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2).2 with hn₂
    have h3d := lower_le env ρ_d n₂ ℓₒ g (n₂ + 1)
    obtain ⟨h₁, h₂⟩ := branches _ _ hsub (by omega) hstray (by
      intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact Or.inl rfl
      · rcases lower_src env ρ_d _ _ _ _ e he with h | ⟨h, _⟩ <;> omega)
    rw [List.filter_append, List.filter_append]
    simp only [List.filter_cons, decide_eq_true_eq, if_true]
    rw [lower_filter_src_eq_nil env ρ_d (by omega) (by omega)]
    have hsub_d : (ρ_d.lower env n₂ ℓₒ g (n₂ + 1)).1 ⊆ G.edges :=
      fun e he => hsub (List.mem_append_right _ (List.mem_cons_of_mem _ he))
    have hstray_d : ∀ e ∈ G.edges, n₂ + 1 ≤ e.src → e.src < (ρ_d.lower env n₂ ℓₒ g (n₂ + 1)).2 →
        e ∈ (ρ_d.lower env n₂ ℓₒ g (n₂ + 1)).1 := by
      intro e he hl hu
      rcases List.mem_append.mp (hstray e he (by omega) hu) with h | h
      · rcases List.mem_append.mp h with h | h
        · rcases lower_src env ρ₁ _ _ _ _ e h with h' | ⟨_, h'⟩ <;> omega
        · rcases lower_src env ρ₂ _ _ _ _ e h with h' | ⟨_, h'⟩ <;> omega
      · simp only [List.mem_cons] at h
        rcases h with rfl | h
        · exact absurd hl (by simp; omega)
        · exact h
    refine .default hne h₁ h₂ (hsub (List.mem_append_right _ List.mem_cons_self))
      (ih_d G env n₂ ℓₒ g (n₂ + 1) (by omega) (by omega) (by omega)
        (fun y ℓ hy => by have := henv y ℓ hy; omega) hcl.2.2 hsub_d hstray_d) ?_
    intro e he hsrc
    rcases List.mem_append.mp (hstray e he (by omega) (by omega)) with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases lower_src env ρ₁ _ _ _ _ e h with h' | ⟨_, h'⟩ <;> omega
      · rcases lower_src env ρ₂ _ _ _ _ e h with h' | ⟨_, h'⟩ <;> omega
    · simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact absurd hsrc (by simp; omega)
      · exact List.mem_filter.mpr ⟨h, by simp [hsrc]⟩
  | seq ρ₁ ρ₂ ih₁ ih₂ =>
    intro env ℓᵢ ℓₒ g n hi ho hne henv hcl hsub hstray
    simp only [lower] at hsub hstray ⊢
    have h1 := lower_le env ρ₁ ℓᵢ n g (n + 1)
    have h2 := lower_le env ρ₂ n ℓₒ none (ρ₁.lower env ℓᵢ n g (n + 1)).2
    rw [List.filter_append, lower_filter_src_eq_nil env ρ₂ (by omega) (by omega)]
    have hsub₁ : (ρ₁.lower env ℓᵢ n g (n + 1)).1 ⊆ G.edges :=
      fun e he => hsub (List.mem_append_left _ he)
    have hsub₂ : (ρ₂.lower env n ℓₒ none (ρ₁.lower env ℓᵢ n g (n + 1)).2).1 ⊆ G.edges :=
      fun e he => hsub (List.mem_append_right _ he)
    have hstray₁ : ∀ e ∈ G.edges, n + 1 ≤ e.src → e.src < (ρ₁.lower env ℓᵢ n g (n + 1)).2 →
        e ∈ (ρ₁.lower env ℓᵢ n g (n + 1)).1 := by
      intro e he hl hu
      rcases List.mem_append.mp (hstray e he (by omega) (by omega)) with h | h
      · exact h
      · rcases lower_src env ρ₂ _ _ _ _ e h with h' | ⟨h', _⟩ <;> omega
    have hstray₂ : ∀ e ∈ G.edges, (ρ₁.lower env ℓᵢ n g (n + 1)).2 ≤ e.src →
        e.src < (ρ₂.lower env n ℓₒ none (ρ₁.lower env ℓᵢ n g (n + 1)).2).2 →
        e ∈ (ρ₂.lower env n ℓₒ none (ρ₁.lower env ℓᵢ n g (n + 1)).2).1 := by
      intro e he hl hu
      rcases List.mem_append.mp (hstray e he (by omega) hu) with h | h
      · rcases lower_src env ρ₁ _ _ _ _ e h with h' | ⟨_, h'⟩ <;> omega
      · exact h
    have hown : G.Owns n ((ρ₂.lower env n ℓₒ none (ρ₁.lower env ℓᵢ n g (n + 1)).2).1.filter
        (fun e => e.src = n)) := by
      intro e he hsrc
      rcases List.mem_append.mp (hstray e he (by omega) (by omega)) with h | h
      · rcases lower_src env ρ₁ _ _ _ _ e h with h' | ⟨h', _⟩ <;> omega
      · exact List.mem_filter.mpr ⟨h, by simp [hsrc]⟩
    rw [List.append_nil]
    exact Located.seq (by omega : ℓᵢ ≠ n) (by omega : n ≠ ℓₒ)
      (ih₁ G env ℓᵢ n g (n + 1) (by omega) (by omega) (by omega)
        (fun y ℓ hy => by have := henv y ℓ hy; omega) hcl.1 hsub₁ hstray₁)
      (ih₂ G env n ℓₒ none _ (by omega) (by omega) (by omega)
        (fun y ℓ hy => by have := henv y ℓ hy; omega) hcl.2 hsub₂ hstray₂) hown
  | mu y ρ ih =>
    intro env ℓᵢ ℓₒ g n hi ho hne henv hcl hsub hstray
    simp only [Proc.closedIn] at hcl
    cases g with
    | none =>
      simp only [lower] at hsub hstray ⊢
      exact .mu hne (ih G (env.bind y ℓᵢ) ℓᵢ ℓₒ none n hi ho hne (by
          intro z ℓ hz
          simp only [LoopEnv.bind] at hz
          split at hz
          · cases hz; exact ⟨hi, hne⟩
          · exact henv z ℓ hz) (closedIn_bind hcl) hsub hstray)
    | some g =>
      simp only [lower] at hsub hstray ⊢
      have hle := lower_le (env.bind y n) ρ n ℓₒ none (n + 1)
      simp only [List.filter_cons, decide_eq_true_eq, if_true]
      rw [lower_filter_src_eq_nil _ ρ (by omega) (by omega)]
      have hsub' : (ρ.lower (env.bind y n) n ℓₒ none (n + 1)).1 ⊆ G.edges :=
        fun e he => hsub (List.mem_cons_of_mem _ he)
      have hstray' : ∀ e ∈ G.edges, n + 1 ≤ e.src →
          e.src < (ρ.lower (env.bind y n) n ℓₒ none (n + 1)).2 →
          e ∈ (ρ.lower (env.bind y n) n ℓₒ none (n + 1)).1 := by
        intro e he hl hu
        have := hstray e he (by omega) hu
        simp only [List.mem_cons] at this
        rcases this with rfl | h
        · exact absurd hl (by simp; omega)
        · exact h
      refine .eps hne (hsub List.mem_cons_self) (.mu (by omega)
        (ih G (env.bind y n) n ℓₒ none (n + 1) (by omega) (by omega) (by omega) (by
          intro z ℓ hz
          simp only [LoopEnv.bind] at hz
          split at hz
          · cases hz; omega
          · have := henv z ℓ hz; omega) (closedIn_bind hcl) hsub' hstray')) ?_
      intro e he hsrc
      have := hstray e he (by omega) (by omega)
      simp only [List.mem_cons] at this
      rcases this with rfl | h
      · exact absurd hsrc (by simp; omega)
      · exact List.mem_filter.mpr ⟨h, by simp [hsrc]⟩

/-- The exit of an entry-point graph has no transitions. -/
theorem toCcfg_exit_owns_nil (ρ : Proc) : ρ.toCcfg.Owns 1 [] := by
  intro e he hsrc
  rcases lower_src (fun _ => none) ρ 0 1 none 2 e he with h | ⟨h, _⟩
  · rw [hsrc] at h; exact absurd h (by decide)
  · omega

/-- **The body of an entry point is located at its head**, exactly, in its
    own graph. -/
theorem toCcfg_located (ρ : Proc) (hcl : ρ.closed) :
    Located ρ.toCcfg (fun _ => none) ρ 0 1 none
      (ρ.toCcfg.edges.filter (fun e => e.src = 0)) ∧
    ρ.toCcfg.Owns 0 (ρ.toCcfg.edges.filter (fun e => e.src = 0)) := by
  refine ⟨?_, fun e he hsrc => List.mem_filter.mpr ⟨he, by simp [hsrc]⟩⟩
  exact lower_located ρ.toCcfg ρ (fun _ => none) 0 1 none 2 (by decide) (by decide) (by decide)
    (fun _ _ h => absurd h (by simp))
    (Proc.closedIn_mono (fun _ h => h.elim) ρ ((Proc.closed_iff_closedIn ρ).mp hcl))
    (fun _ h => h) (fun e he _ _ => he)

end Proc

-- ───────────────────────────────────────────────────────────────────
-- Structural lemmas on the relation
-- ───────────────────────────────────────────────────────────────────

theorem LoopEnv.bind_bind_same (env : LoopEnv) (y : Var) (ℓ ℓ' : ℕ) :
    (env.bind y ℓ).bind y ℓ' = env.bind y ℓ' := by
  funext z; simp only [LoopEnv.bind]; split <;> rfl

theorem LoopEnv.bind_comm (env : LoopEnv) {y z : Var} (h : y ≠ z) (ℓ ℓ' : ℕ) :
    (env.bind y ℓ).bind z ℓ' = (env.bind z ℓ').bind y ℓ := by
  funext w; simp only [LoopEnv.bind]
  by_cases hw : w = z
  · subst hw; simp [Ne.symm h]
  · simp [hw]

/-- The relation depends on the loop environment only at the free variables. -/
theorem Located.env_congr {G : Ccfg} {env env' : LoopEnv} {ρ : Proc} {ℓᵢ ℓₒ : ℕ}
    {g : Option BExpr} {E : List Edge} (h : Located G env ρ ℓᵢ ℓₒ g E)
    (hagree : ρ.closedIn (fun z => env z = env' z)) : Located G env' ρ ℓᵢ ℓₒ g E := by
  induction h generalizing env' with
  | skip hne he => exact .skip hne he
  | skip_here => exact .skip_here
  | div_none hne he => exact .div_none hne he
  | div_some hne hne' he hl hown => exact .div_some hne hne' he hl hown
  | rvar hne hy he => exact .rvar hne (by rw [← hagree]; exact hy) he
  | evtPfx_skip hne he => exact .evtPfx_skip hne he
  | evtPfx_rvar hne hy he => exact .evtPfx_rvar hne (by rw [← hagree]; exact hy) he
  | evtPfx hne he _ hown ih => exact .evtPfx hne he (ih hagree) hown
  | eps hne he _ hown ih => exact .eps hne he (ih hagree) hown
  | guard _ ih => exact .guard (ih hagree)
  | extChoice _ _ ih₁ ih₂ => exact .extChoice (ih₁ hagree.1) (ih₂ hagree.2)
  | default_skip hne _ _ he ih₁ ih₂ => exact .default_skip hne (ih₁ hagree.1) (ih₂ hagree.2.1) he
  | default hne _ _ he _ hown ih₁ ih₂ ih_d =>
    exact .default hne (ih₁ hagree.1) (ih₂ hagree.2.1) he (ih_d hagree.2.2) hown
  | seq hne hne' _ _ hown ih₁ ih₂ => exact .seq hne hne' (ih₁ hagree.1) (ih₂ hagree.2) hown
  | seq_done hne _ hown ih₂ => exact .seq_done hne (ih₂ hagree.2) hown
  | @mu env y ρ ℓᵢ ℓₒ E hne _ ih =>
    refine .mu hne (ih ?_)
    refine Proc.closedIn_mono (fun z hz => ?_) ρ hagree
    simp only [LoopEnv.bind]
    rcases hz with hz | rfl
    · split <;> simp [hz]
    · simp

/-- A closed term is located independently of the environment. -/
theorem Located.env_any {G : Ccfg} {env env' : LoopEnv} {ρ : Proc} {ℓᵢ ℓₒ : ℕ}
    {g : Option BExpr} {E : List Edge} (h : Located G env ρ ℓᵢ ℓₒ g E) (hcl : ρ.closed) :
    Located G env' ρ ℓᵢ ℓₒ g E :=
  h.env_congr (Proc.closedIn_mono (fun _ h => h.elim) ρ ((Proc.closed_iff_closedIn ρ).mp hcl))

/-- Substituting a loop for a variable leaves the guards of a choice tree's
    branches unchanged. -/
theorem branchesOf_subst_fst (y : Var) (ρ₀ : Proc) :
    ∀ ρ : Proc, (branchesOf (substProc y (.mu y ρ₀) ρ)).map Prod.fst = (branchesOf ρ).map Prod.fst
  | .guard b ρ => by
      have ih := branchesOf_subst_fst y ρ₀ ρ
      simp only [substProc, branchesOf, List.map_map]
      have hc : (Prod.fst ∘ fun p : BExpr × Proc => (BExpr.and b p.1, p.2)) =
          BExpr.and b ∘ Prod.fst := by
        funext p; rfl
      rw [hc, ← List.map_map, ← List.map_map, ih]
  | .extChoice ρ₁ ρ₂ => by
      simp only [substProc, branchesOf, List.map_append,
        branchesOf_subst_fst y ρ₀ ρ₁, branchesOf_subst_fst y ρ₀ ρ₂]
  | .skip | .div | .evtPfx _ _ | .extChoiceDefault _ _ _ | .seq _ _ => by
      simp [substProc, branchesOf]
  | .mu z ρ => by
      simp only [substProc]; split <;> simp [branchesOf]
  | .rvar z => by
      simp only [substProc]; split <;> simp [branchesOf]

theorem defaultGuard_congr {bs bs' : List (BExpr × Proc)}
    (h : bs.map Prod.fst = bs'.map Prod.fst) : defaultGuard bs = defaultGuard bs' := by
  simp only [defaultGuard]
  congr 1
  have : ∀ l : List (BExpr × Proc),
      l.foldr (fun p acc => BExpr.or p.1 acc) .ff = (l.map Prod.fst).foldr BExpr.or .ff := by
    intro l; induction l with
    | nil => rfl
    | cons p l ih => simp [List.foldr, ih]
  rw [this, this, h]

theorem defaultGuard_subst (y : Var) (ρ₀ : Proc) (ρ₁ ρ₂ : Proc) :
    defaultGuard (branchesOf (substProc y (.mu y ρ₀) ρ₁) ++ branchesOf (substProc y (.mu y ρ₀) ρ₂)) =
      defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂) :=
  defaultGuard_congr (by simp only [List.map_append, branchesOf_subst_fst])

/-- **Unfolding a loop keeps the location.** If the tail-recursive body is
    located with `y` bound to the head `ℓ_h`, where the loop itself is located
    exactly, then the body with the loop substituted for `y` is located
    identically: the back-edges to `ℓ_h` become silent edges into the located
    loop. Tail recursion is what makes the loop's exit the body's. -/
theorem Located.subst {G : Ccfg} {y : Var} {ρ₀ : Proc} {ℓ_h ℓₒ : ℕ} {E_h : List Edge}
    (hmu : ∀ env, Located G env (.mu y ρ₀) ℓ_h ℓₒ none E_h) (hown_h : G.Owns ℓ_h E_h) :
    ∀ {env : LoopEnv} {ρ : Proc} {ℓᵢ : ℕ} {g : Option BExpr} {E : List Edge},
      Located G (env.bind y ℓ_h) ρ ℓᵢ ℓₒ g E → ρ.tailRec →
      Located G env (substProc y (.mu y ρ₀) ρ) ℓᵢ ℓₒ g E := by
  intro env ρ ℓᵢ g E h htail
  generalize henv : env.bind y ℓ_h = env₁ at h
  induction h generalizing env with
  | skip hne he => exact .skip hne he
  | skip_here => exact .skip_here
  | div_none hne he => exact .div_none hne he
  | div_some hne hne' he hl hown => exact .div_some hne hne' he hl hown
  | @rvar _ z ℓᵢ ℓₒ g ℓ' hne hy he =>
    subst henv
    by_cases hz : y = z
    · subst hz
      simp only [LoopEnv.bind, if_true, Option.some.injEq] at hy
      subst hy
      simp only [substProc, beq_self_eq_true, if_true]
      exact .eps hne he (hmu env) hown_h
    · have hz' : ¬ (y == z) := by simpa [beq_iff_eq] using hz
      simp only [substProc, hz']
      simp only [LoopEnv.bind, if_neg (Ne.symm hz)] at hy
      exact .rvar hne hy he
  | evtPfx_skip hne he => exact .evtPfx_skip hne he
  | @evtPfx_rvar _ e z ℓᵢ ℓₒ g ℓ' hne hy he =>
    subst henv
    by_cases hz : y = z
    · subst hz
      simp only [LoopEnv.bind, if_true, Option.some.injEq] at hy
      subst hy
      simp only [substProc, beq_self_eq_true, if_true]
      exact .evtPfx hne he (hmu env) hown_h
    · have hz' : ¬ (y == z) := by simpa [beq_iff_eq] using hz
      simp only [substProc, hz']
      simp only [LoopEnv.bind, if_neg (Ne.symm hz)] at hy
      exact .evtPfx_rvar hne hy he
  | evtPfx hne he _ hown ih => exact .evtPfx hne he (ih hmu htail henv) hown
  | eps hne he _ hown ih => exact .eps hne he (ih hmu htail henv) hown
  | guard _ ih => exact .guard (ih hmu htail henv)
  | extChoice _ _ ih₁ ih₂ => exact .extChoice (ih₁ hmu htail.1 henv) (ih₂ hmu htail.2 henv)
  | @default_skip _ ρ₁ ρ₂ _ _ _ _ _ hne _ _ he ih₁ ih₂ =>
    simp only [substProc]
    rw [← defaultGuard_subst y ρ₀ ρ₁ ρ₂]
    exact .default_skip hne (ih₁ hmu htail.1 henv) (ih₂ hmu htail.2.1 henv)
      (by rw [defaultGuard_subst]; exact he)
  | @default _ ρ₁ ρ₂ _ _ _ _ _ _ _ _ hne _ _ he _ hown ih₁ ih₂ ih_d =>
    simp only [substProc]
    rw [← defaultGuard_subst y ρ₀ ρ₁ ρ₂]
    exact .default hne (ih₁ hmu htail.1 henv) (ih₂ hmu htail.2.1 henv)
      (by rw [defaultGuard_subst]; exact he) (ih_d hmu htail.2.2 henv) hown
  | seq hne hne' h₁ _ hown _ ih₂ =>
    subst henv
    obtain ⟨hcl, _, htail₂⟩ := htail
    rw [substProc, substProc_closed_id hcl]
    exact .seq hne hne' (h₁.env_any hcl) (ih₂ hmu htail₂ rfl) hown
  | seq_done hne _ hown ih₂ =>
    rw [substProc, substProc_closed_id (by trivial)]
    exact .seq_done hne (ih₂ hmu htail.2.2 henv) hown
  | @mu env₁ z ρ ℓᵢ ℓₒ E hne hbody ih =>
    subst henv
    by_cases hz : y = z
    · subst hz
      simp only [substProc, beq_self_eq_true, if_true]
      rw [LoopEnv.bind_bind_same] at hbody
      exact .mu hne hbody
    · have hz' : ¬ (y == z) := by simpa [beq_iff_eq] using hz
      simp only [substProc, hz']
      exact .mu hne (ih hmu htail (env := env.bind z ℓᵢ) (LoopEnv.bind_comm env hz ℓ_h ℓᵢ).symm)

end CoreFi
