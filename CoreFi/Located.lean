import CoreFi.Lowering

/-!
# Located terms

The relation between a process term and the location it occupies in a graph,
`Located G env ρ ℓᵢ ℓₒ g E`: from `ℓᵢ`, under pending guard `g`, the edges of
`G` realise `ρ` towards `ℓₒ`, and `E` are the edges of `ℓᵢ` that belong to `ρ`.
One rule per equation of `Proc.lower`, plus `skip_here` for a term whose
event has just fired (the residual `Skip` sits at the exit; `seq_skipL` then
covers `Skip ; Q`), and `eps`, which the μ-unfolding produces from a
back-edge. Where the lowering allocates a location, the rule records that the
location's out-edges are exactly the ones the sub-term owns (`Owns`); the
location `ℓᵢ` itself is shared with the context (the branches of a choice
start from one location), so exactness at `ℓᵢ` is the context's to supply.

`Silent G ℓ ℓ' σ γ` is the transitive closure of event-less edges whose
guards hold: the graph-side `terminated` relative to an exit.

`toCcfg_located` connects the lowering to the relation: the body of an entry
point is located at `0` towards `1` in its graph, exactly. The footprint `L`
(the locations a term occupies) keeps a residual from being mistaken for one
at the enclosing exit: `at_exit_skip`.
-/

namespace CoreFi

/-- The out-edges of `ℓ` in `G` are among `E`. -/
def Ccfg.Owns (G : Ccfg) (ℓ : ℕ) (E : List Edge) : Prop :=
  ∀ e ∈ G.edges, e.src = ℓ → e ∈ E

/-- `ρ` is located at `ℓᵢ` towards `ℓₒ` under pending guard `g`, owning the
    edges `E` of `ℓᵢ` and occupying the locations `L` (its footprint: `ℓᵢ`
    and every location its lowering allocated; never `ℓₒ`). -/
inductive Located (G : Ccfg) :
    LoopEnv → Proc → ℕ → ℕ → Option BExpr → List Edge → (ℕ → Prop) → Prop
  | skip {env ℓᵢ ℓₒ g L} (hne : ℓᵢ ≠ ℓₒ) (he : ⟨ℓᵢ, g, none, ℓₒ⟩ ∈ G.edges)
      (hL : ∀ ℓ, L ℓ ↔ ℓ = ℓᵢ) :
      Located G env .skip ℓᵢ ℓₒ g [⟨ℓᵢ, g, none, ℓₒ⟩] L
  | skip_here {env ℓₒ L} (hL : ∀ ℓ, ¬ L ℓ) : Located G env .skip ℓₒ ℓₒ none [] L
  /-- Ω: its `hang` event leads to a location of its own that loops. -/
  | div {env ℓᵢ ℓₒ g ℓ_h L} (hne : ℓᵢ ≠ ℓₒ) (hne' : ℓ_h ≠ ℓₒ)
      (he : ⟨ℓᵢ, g, some hangEvt, ℓ_h⟩ ∈ G.edges)
      (hl : ⟨ℓ_h, none, some hangEvt, ℓ_h⟩ ∈ G.edges)
      (hown : G.Owns ℓ_h [⟨ℓ_h, none, some hangEvt, ℓ_h⟩])
      (hL : ∀ ℓ, L ℓ ↔ ℓ = ℓᵢ ∨ ℓ = ℓ_h) :
      Located G env .div ℓᵢ ℓₒ g [⟨ℓᵢ, g, some hangEvt, ℓ_h⟩] L
  | rvar {env y ℓᵢ ℓₒ g ℓ_h L} (hne : ℓᵢ ≠ ℓₒ) (hy : env y = some ℓ_h)
      (he : ⟨ℓᵢ, g, none, ℓ_h⟩ ∈ G.edges) (hL : ∀ ℓ, L ℓ ↔ ℓ = ℓᵢ) :
      Located G env (.rvar y) ℓᵢ ℓₒ g [⟨ℓᵢ, g, none, ℓ_h⟩] L
  | evtPfx_skip {env e ℓᵢ ℓₒ g L} (hne : ℓᵢ ≠ ℓₒ) (he : ⟨ℓᵢ, g, some e, ℓₒ⟩ ∈ G.edges)
      (hL : ∀ ℓ, L ℓ ↔ ℓ = ℓᵢ) :
      Located G env (.evtPfx e .skip) ℓᵢ ℓₒ g [⟨ℓᵢ, g, some e, ℓₒ⟩] L
  | evtPfx_rvar {env e y ℓᵢ ℓₒ g ℓ_h L} (hne : ℓᵢ ≠ ℓₒ) (hy : env y = some ℓ_h)
      (he : ⟨ℓᵢ, g, some e, ℓ_h⟩ ∈ G.edges) (hL : ∀ ℓ, L ℓ ↔ ℓ = ℓᵢ) :
      Located G env (.evtPfx e (.rvar y)) ℓᵢ ℓₒ g [⟨ℓᵢ, g, some e, ℓ_h⟩] L
  | evtPfx {env e k ℓᵢ ℓₒ g ℓ' E' L L'} (hne : ℓᵢ ≠ ℓₒ) (he : ⟨ℓᵢ, g, some e, ℓ'⟩ ∈ G.edges)
      (hk : Located G env k ℓ' ℓₒ none E' L') (hown : G.Owns ℓ' E')
      (hL : ∀ ℓ, L ℓ ↔ ℓ = ℓᵢ ∨ L' ℓ) :
      Located G env (.evtPfx e k) ℓᵢ ℓₒ g [⟨ℓᵢ, g, some e, ℓ'⟩] L
  /-- A silent edge consuming the pending guard, then `ρ` from its target. -/
  | eps {env ρ ℓᵢ ℓₒ g ℓ' E' L L'} (hne : ℓᵢ ≠ ℓₒ) (he : ⟨ℓᵢ, g, none, ℓ'⟩ ∈ G.edges)
      (hk : Located G env ρ ℓ' ℓₒ none E' L') (hown : G.Owns ℓ' E')
      (hL : ∀ ℓ, L ℓ ↔ ℓ = ℓᵢ ∨ L' ℓ) :
      Located G env ρ ℓᵢ ℓₒ g [⟨ℓᵢ, g, none, ℓ'⟩] L
  | guard {env b ρ ℓᵢ ℓₒ g E L} (h : Located G env ρ ℓᵢ ℓₒ (pendGuard g b) E L) :
      Located G env (.guard b ρ) ℓᵢ ℓₒ g E L
  | extChoice {env ρ₁ ρ₂ ℓᵢ ℓₒ g E₁ E₂ L₁ L₂ L}
      (h₁ : Located G env ρ₁ ℓᵢ ℓₒ g E₁ L₁) (h₂ : Located G env ρ₂ ℓᵢ ℓₒ g E₂ L₂)
      (hL : ∀ ℓ, L ℓ ↔ L₁ ℓ ∨ L₂ ℓ) :
      Located G env (.extChoice ρ₁ ρ₂) ℓᵢ ℓₒ g (E₁ ++ E₂) L
  | default_skip {env ρ₁ ρ₂ ℓᵢ ℓₒ g E₁ E₂ L₁ L₂ L} (hne : ℓᵢ ≠ ℓₒ)
      (h₁ : Located G env ρ₁ ℓᵢ ℓₒ g E₁ L₁) (h₂ : Located G env ρ₂ ℓᵢ ℓₒ g E₂ L₂)
      (he : ⟨ℓᵢ, pendGuard g (defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂)), none, ℓₒ⟩
              ∈ G.edges)
      (hL : ∀ ℓ, L ℓ ↔ ℓ = ℓᵢ ∨ L₁ ℓ ∨ L₂ ℓ) :
      Located G env (.extChoiceDefault ρ₁ ρ₂ .skip) ℓᵢ ℓₒ g
        (E₁ ++ E₂ ++ [⟨ℓᵢ, pendGuard g (defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂)), none, ℓₒ⟩])
        L
  | default {env ρ₁ ρ₂ ρ_d ℓᵢ ℓₒ g E₁ E₂ ℓ_d E_d L₁ L₂ L_d L} (hne : ℓᵢ ≠ ℓₒ)
      (h₁ : Located G env ρ₁ ℓᵢ ℓₒ g E₁ L₁) (h₂ : Located G env ρ₂ ℓᵢ ℓₒ g E₂ L₂)
      (he : ⟨ℓᵢ, some (defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂)), none, ℓ_d⟩ ∈ G.edges)
      (hd : Located G env ρ_d ℓ_d ℓₒ g E_d L_d) (hown : G.Owns ℓ_d E_d)
      (hL : ∀ ℓ, L ℓ ↔ ℓ = ℓᵢ ∨ L₁ ℓ ∨ L₂ ℓ ∨ L_d ℓ) :
      Located G env (.extChoiceDefault ρ₁ ρ₂ ρ_d) ℓᵢ ℓₒ g
        (E₁ ++ E₂ ++ [⟨ℓᵢ, some (defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂)), none, ℓ_d⟩])
        L
  /-- `ρ₁` towards a middle location `ℓₘ` owned by `ρ₂`; the exit is outside
      `ρ₁`'s footprint. -/
  | seq {env ρ₁ ρ₂ ℓᵢ ℓₒ g ℓₘ E₁ E₂ L₁ L₂ L} (hne : ℓᵢ ≠ ℓₘ) (hne' : ℓₘ ≠ ℓₒ)
      (h₁ : Located G env ρ₁ ℓᵢ ℓₘ g E₁ L₁) (h₂ : Located G env ρ₂ ℓₘ ℓₒ none E₂ L₂)
      (hown : G.Owns ℓₘ E₂) (hexit : ¬ L₁ ℓₒ)
      (hL : ∀ ℓ, L ℓ ↔ L₁ ℓ ∨ L₂ ℓ) :
      Located G env (.seq ρ₁ ρ₂) ℓᵢ ℓₒ g E₁ L
  /-- A skip-like left operand lowers to nothing: control is at `ρ₂`'s head.
      Also the residual of `seq` once the left operand has finished. -/
  | seq_skipL {env ρ₁ ρ₂ ℓᵢ ℓₒ g E₂ L₂} (hs : ρ₁.isSkip = true)
      (h₂ : Located G env ρ₂ ℓᵢ ℓₒ g E₂ L₂) :
      Located G env (.seq ρ₁ ρ₂) ℓᵢ ℓₒ g E₂ L₂
  /-- A skip-like right operand: `ρ₁` runs to the exit itself. -/
  | seq_skipR {env ρ₁ ρ₂ ℓᵢ ℓₒ g E₁ L₁} (hs : ρ₂.isSkip = true)
      (h₁ : Located G env ρ₁ ℓᵢ ℓₒ g E₁ L₁) :
      Located G env (.seq ρ₁ ρ₂) ℓᵢ ℓₒ g E₁ L₁
  /-- A tail loop variable: `ρ₁` runs to the loop head. -/
  | seq_rvar {env ρ₁ y ℓᵢ ℓₒ g ℓ_h E₁ L₁} (hne : ℓᵢ ≠ ℓ_h) (hy : env y = some ℓ_h)
      (h₁ : Located G env ρ₁ ℓᵢ ℓ_h g E₁ L₁) (hexit : ¬ L₁ ℓₒ) :
      Located G env (.seq ρ₁ (.rvar y)) ℓᵢ ℓₒ g E₁ L₁
  /-- A loop head: the body from the same location, `y` bound to it. -/
  | mu {env y ρ ℓᵢ ℓₒ E L} (hne : ℓᵢ ≠ ℓₒ)
      (h : Located G (env.bind y ℓᵢ) ρ ℓᵢ ℓₒ none E L) :
      Located G env (.mu y ρ) ℓᵢ ℓₒ none E L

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

namespace Proc

-- ───────────────────────────────────────────────────────────────────
-- Shape of the lowering: fresh locations
-- ───────────────────────────────────────────────────────────────────

/-- The counter never decreases. -/
theorem lower_le (env : LoopEnv) (ρ : Proc) :
    ∀ (ℓᵢ ℓₒ : ℕ) (g : Option BExpr) (n : ℕ), n ≤ (ρ.lower env ℓᵢ ℓₒ g n).2 := by
  induction ρ generalizing env with
  | skip => intros; exact le_rfl
  | div => intro ℓᵢ ℓₒ g n; simp [lower]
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
    rcases seq_cases env ρ₁ ρ₂ with hs₁ | ⟨hs₁, hs₂⟩ | ⟨hs₁, hs₂, y, ℓ_h, rfl, hy⟩
      | ⟨hs₁, hs₂, y, rfl, hy⟩ | ⟨hs₁, hs₂, hr⟩
    · rw [lower_seq_skipL env hs₁]; exact ih₂ env ℓᵢ ℓₒ g n
    · rw [lower_seq_skipR env hs₁ hs₂]; exact ih₁ env ℓᵢ ℓₒ g n
    · rw [lower_seq_rvar env hs₁ hy]; exact ih₁ env ℓᵢ ℓ_h g n
    · rw [lower_seq_rvar_none env hs₁ hy]
      exact le_trans (Nat.le_succ n) (ih₁ env ℓᵢ n g (n + 1))
    · rw [lower_seq_gen env hs₁ hs₂ hr]
      exact le_trans (Nat.le_succ n) (le_trans (ih₁ env ℓᵢ n g (n + 1)) (ih₂ env n ℓₒ none _))
  | mu y ρ ih =>
    intro ℓᵢ ℓₒ g n
    cases g with
    | none => exact ih _ ℓᵢ ℓₒ none n
    | some g => exact le_trans (Nat.le_succ n) (ih _ n ℓₒ none (n + 1))

/-- Every edge starts at `ℓᵢ` or at a location allocated by this call. -/
theorem lower_src (env : LoopEnv) (ρ : Proc) :
    ∀ (ℓᵢ ℓₒ : ℕ) (g : Option BExpr) (n : ℕ), ∀ e ∈ (ρ.lower env ℓᵢ ℓₒ g n).1,
      e.src = ℓᵢ ∨ (n ≤ e.src ∧ (e.src : ℕ) < (ρ.lower env ℓᵢ ℓₒ g n).2) := by
  induction ρ generalizing env with
  | skip => intro ℓᵢ ℓₒ g n e he; simp [lower] at he; subst he; exact Or.inl rfl
  | div =>
    intro ℓᵢ ℓₒ g n e he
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
    rcases seq_cases env ρ₁ ρ₂ with hs₁ | ⟨hs₁, hs₂⟩ | ⟨hs₁, hs₂, y, ℓ_h, rfl, hy⟩
      | ⟨hs₁, hs₂, y, rfl, hy⟩ | ⟨hs₁, hs₂, hr⟩
    · rw [lower_seq_skipL env hs₁] at he ⊢; exact ih₂ env ℓᵢ ℓₒ g n e he
    · rw [lower_seq_skipR env hs₁ hs₂] at he ⊢; exact ih₁ env ℓᵢ ℓₒ g n e he
    · rw [lower_seq_rvar env hs₁ hy] at he ⊢; exact ih₁ env ℓᵢ ℓ_h g n e he
    · rw [lower_seq_rvar_none env hs₁ hy] at he ⊢
      rcases ih₁ env ℓᵢ n g (n + 1) e he with h | ⟨h₁, h₂⟩
      · exact Or.inl h
      · exact Or.inr ⟨by omega, h₂⟩
    rw [lower_seq_gen env hs₁ hs₂ hr] at he ⊢
    simp only [List.mem_append] at he ⊢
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

/-- No edge of a lowering from a location above `ℓ` starts at `ℓ`. -/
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

/-- The footprint of a lowering: its start and the range it allocated. -/
def rangeL (ℓᵢ n n' : ℕ) : ℕ → Prop := fun ℓ => ℓ = ℓᵢ ∨ (n ≤ ℓ ∧ ℓ < n')

/-- **The lowering is located.** The edges `lower` produces, inside a
    graph that has no other edges from the locations it allocates,
    locate `ρ` at `ℓᵢ` owning exactly its edges from `ℓᵢ`, with footprint
    `ℓᵢ` plus the allocated range. The loop heads are below the counter, and
    `ℓᵢ` is not one of them unless the term is guarded (a loop body starts at
    its own head; a tail `P ; X` never does). -/
theorem lower_located (G : Ccfg) (ρ : Proc) :
    ∀ (env : LoopEnv) (ℓᵢ ℓₒ : ℕ) (g : Option BExpr) (n : ℕ),
      ℓᵢ < n → ℓₒ < n → ℓᵢ ≠ ℓₒ →
      (∀ y ℓ, env y = some ℓ → ℓ < n) →
      ρ.allMuGuarded ∧ (ρ.recGuarded ∨ ∀ y ℓ, env y = some ℓ → ℓ ≠ ℓᵢ) →
      ρ.closedIn (fun y => (env y).isSome) →
      (ρ.lower env ℓᵢ ℓₒ g n).1 ⊆ G.edges →
      (∀ e ∈ G.edges, n ≤ e.src → e.src < (ρ.lower env ℓᵢ ℓₒ g n).2 →
        e ∈ (ρ.lower env ℓᵢ ℓₒ g n).1) →
      Located G env ρ ℓᵢ ℓₒ g ((ρ.lower env ℓᵢ ℓₒ g n).1.filter (fun e => e.src = ℓᵢ))
        (rangeL ℓᵢ n (ρ.lower env ℓᵢ ℓₒ g n).2) := by
  induction ρ generalizing G with
  | skip =>
    intro env ℓᵢ ℓₒ g n _ _ hne _ _ _ hsub _
    simp only [lower]
    simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, if_true]
    exact .skip hne (hsub (List.mem_singleton_self _)) (by intro ℓ; simp only [rangeL]; omega)
  | div =>
    intro env ℓᵢ ℓₒ g n hi ho hne _ _ _ hsub hstray
    simp only [lower] at hsub hstray ⊢
    have hneg : ¬ (n = ℓᵢ) := by omega
    simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, hneg, if_true, if_false]
    refine .div hne (by omega) (hsub (by simp)) (hsub (by simp)) ?_
      (by intro ℓ; simp only [rangeL]; omega)
    intro e he hsrc
    have := hstray e he (hsrc ▸ le_rfl) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl
    · exact absurd hsrc (by simp; omega)
    · simp
  | rvar y =>
    intro env ℓᵢ ℓₒ g n _ _ hne _ _ hcl hsub _
    simp only [Proc.closedIn] at hcl
    obtain ⟨ℓ_h, hy⟩ := Option.isSome_iff_exists.mp hcl
    simp only [lower, hy] at hsub ⊢
    simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, if_true]
    exact .rvar hne hy (hsub (List.mem_singleton_self _)) (by intro ℓ; simp only [rangeL]; omega)
  | evtPfx e k ih =>
    intro env ℓᵢ ℓₒ g n hi ho hne henv hfr hcl hsub hstray
    by_cases hs : k = .skip
    · subst hs
      simp only [lower]
      simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, if_true]
      exact .evtPfx_skip hne (hsub (List.mem_singleton_self _))
        (by intro ℓ; simp only [rangeL]; omega)
    by_cases hr : ∃ y, k = .rvar y
    · obtain ⟨y, rfl⟩ := hr
      simp only [Proc.closedIn] at hcl
      obtain ⟨ℓ_h, hy⟩ := Option.isSome_iff_exists.mp hcl
      simp only [lower, hy] at hsub ⊢
      simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, if_true]
      exact .evtPfx_rvar hne hy (hsub (List.mem_singleton_self _))
        (by intro ℓ; simp only [rangeL]; omega)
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
      (by omega) (fun y ℓ hy => by have := henv y ℓ hy; omega)
      ⟨hfr.1, Or.inr (fun y ℓ hy => by have := henv y ℓ hy; omega)⟩ hcl hsub' hstray') ?_
      (by intro ℓ; simp only [rangeL]; omega)
    intro e' he' hsrc
    have := hstray e' he' (by omega) (by omega)
    simp only [List.mem_cons] at this
    rcases this with rfl | h
    · exact absurd hsrc (by simp; omega)
    · exact List.mem_filter.mpr ⟨h, by simp [hsrc]⟩
  | guard b ρ ih =>
    intro env ℓᵢ ℓₒ g n hi ho hne henv hfr hcl hsub hstray
    exact .guard (ih G env ℓᵢ ℓₒ (pendGuard g b) n hi ho hne henv ⟨hfr.1, hfr.2⟩ hcl hsub hstray)
  | extChoice ρ₁ ρ₂ ih₁ ih₂ =>
    intro env ℓᵢ ℓₒ g n hi ho hne henv hfr hcl hsub hstray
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
    exact .extChoice (ih₁ G env ℓᵢ ℓₒ g n hi ho hne henv ⟨hfr.1.1, hfr.2.imp (·.1) id⟩
        hcl.1 hsub₁ hstray₁)
      (ih₂ G env ℓᵢ ℓₒ g _ (by omega) (by omega) hne
        (fun y ℓ hy => by have := henv y ℓ hy; omega) ⟨hfr.1.2, hfr.2.imp (·.2) id⟩
        hcl.2 hsub₂ hstray₂)
      (by intro ℓ; simp only [rangeL]; omega)
  | extChoiceDefault ρ₁ ρ₂ ρ_d ih₁ ih₂ ih_d =>
    intro env ℓᵢ ℓₒ g n hi ho hne henv hfr hcl hsub hstray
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
        Located G env ρ₁ ℓᵢ ℓₒ g ((ρ₁.lower env ℓᵢ ℓₒ g n).1.filter (fun e => e.src = ℓᵢ))
          (rangeL ℓᵢ n (ρ₁.lower env ℓᵢ ℓₒ g n).2) ∧
        Located G env ρ₂ ℓᵢ ℓₒ g
          ((ρ₂.lower env ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2).1.filter (fun e => e.src = ℓᵢ))
          (rangeL ℓᵢ (ρ₁.lower env ℓᵢ ℓₒ g n).2 (ρ₂.lower env ℓᵢ ℓₒ g (ρ₁.lower env ℓᵢ ℓₒ g n).2).2) := by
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
      exact ⟨ih₁ G env ℓᵢ ℓₒ g n hi ho hne henv ⟨hfr.1.1, hfr.2.imp (·.1) id⟩
          hcl.1 hsub₁ hstray₁,
        ih₂ G env ℓᵢ ℓₒ g _ (by omega) (by omega) hne
          (fun y ℓ hy => by have := henv y ℓ hy; omega) ⟨hfr.1.2.1, hfr.2.imp (·.2.1) id⟩
          hcl.2.1 hsub₂ hstray₂⟩
    by_cases hd : ρ_d = .skip
    · subst hd
      simp only [lower] at hsub hstray ⊢
      obtain ⟨h₁, h₂⟩ := branches _ _ hsub le_rfl hstray (by simp)
      rw [List.filter_append, List.filter_append]
      simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, if_true]
      exact .default_skip hne h₁ h₂ (hsub (by simp)) (by intro ℓ; simp only [rangeL]; omega)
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
        (fun y ℓ hy => by have := henv y ℓ hy; omega)
        ⟨hfr.1.2.2, Or.inr (fun y ℓ hy => by have := henv y ℓ hy; omega)⟩ hcl.2.2 hsub_d hstray_d) ?_
      (by intro ℓ; simp only [rangeL]; omega)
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
    intro env ℓᵢ ℓₒ g n hi ho hne henv hfr hcl hsub hstray
    rcases seq_cases env ρ₁ ρ₂ with hs₁ | ⟨hs₁, hs₂⟩ | ⟨hs₁, hs₂, y, ℓ_h, rfl, hy⟩
      | ⟨hs₁, hs₂, y, rfl, hy⟩ | ⟨hs₁, hs₂, hr⟩
    · rw [lower_seq_skipL env hs₁] at hsub hstray ⊢
      exact .seq_skipL hs₁ (ih₂ G env ℓᵢ ℓₒ g n hi ho hne henv ⟨hfr.1.2, hfr.2.imp (·.2) id⟩
        hcl.2 hsub hstray)
    · rw [lower_seq_skipR env hs₁ hs₂] at hsub hstray ⊢
      exact .seq_skipR hs₂ (ih₁ G env ℓᵢ ℓₒ g n hi ho hne henv ⟨hfr.1.1, hfr.2.imp (·.1) id⟩
        hcl.1 hsub hstray)
    · rw [lower_seq_rvar env hs₁ hy] at hsub hstray ⊢
      have hh := henv y ℓ_h hy
      have hne_h : ℓᵢ ≠ ℓ_h := by
        rcases hfr.2 with h | h
        · exact h.2.elim
        · exact fun heq => h y ℓ_h hy heq.symm
      exact .seq_rvar hne_h hy (ih₁ G env ℓᵢ ℓ_h g n hi hh hne_h henv
        ⟨hfr.1.1, hfr.2.imp (·.1) id⟩ hcl.1 hsub hstray) (by simp only [rangeL]; omega)
    · exact absurd hcl.2 (by simp [Proc.closedIn, hy])
    rw [lower_seq_gen env hs₁ hs₂ hr] at hsub hstray ⊢
    simp only at hsub hstray ⊢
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
        (fun y ℓ hy => by have := henv y ℓ hy; omega) ⟨hfr.1.1, hfr.2.imp (·.1) id⟩
        hcl.1 hsub₁ hstray₁)
      (ih₂ G env n ℓₒ none _ (by omega) (by omega) (by omega)
        (fun y ℓ hy => by have := henv y ℓ hy; omega)
        ⟨hfr.1.2, Or.inr (fun y ℓ hy => by have := henv y ℓ hy; omega)⟩ hcl.2 hsub₂ hstray₂) hown
      (by simp only [rangeL]; omega) (by intro ℓ; simp only [rangeL]; omega)
  | mu y ρ ih =>
    intro env ℓᵢ ℓₒ g n hi ho hne henv hfr hcl hsub hstray
    simp only [Proc.closedIn] at hcl
    cases g with
    | none =>
      simp only [lower] at hsub hstray ⊢
      exact .mu hne (ih G (env.bind y ℓᵢ) ℓᵢ ℓₒ none n hi ho hne (by
          intro z ℓ hz
          simp only [LoopEnv.bind] at hz
          split at hz
          · cases hz; exact hi
          · exact henv z ℓ hz) ⟨hfr.1.2, Or.inl hfr.1.1⟩ (closedIn_bind hcl) hsub hstray)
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
          · have := henv z ℓ hz; omega) ⟨hfr.1.2, Or.inl hfr.1.1⟩ (closedIn_bind hcl)
          hsub' hstray')) ?_
        (by intro ℓ; simp only [rangeL]; omega)
      intro e he hsrc
      have := hstray e he (by omega) (by omega)
      simp only [List.mem_cons] at this
      rcases this with rfl | h
      · exact absurd hsrc (by simp; omega)
      · exact List.mem_filter.mpr ⟨h, by simp [hsrc]⟩

/-- The exit of an entry-point graph has no edges. -/
theorem toCcfg_exit_owns_nil (ρ : Proc) : ρ.toCcfg.Owns 1 [] := by
  intro e he hsrc
  rcases lower_src (fun _ => none) ρ 0 1 none 2 e he with h | ⟨h, _⟩
  · rw [hsrc] at h; exact absurd h (by decide)
  · omega

/-- **The body of an entry point is located at its head**, exactly, in its
    own graph. -/
theorem toCcfg_located (ρ : Proc) (hcl : ρ.closed) (hg : ρ.allMuGuarded) :
    Located ρ.toCcfg (fun _ => none) ρ 0 1 none
      (ρ.toCcfg.edges.filter (fun e => e.src = 0))
      (rangeL 0 2 (ρ.lower (fun _ => none) 0 1 none 2).2) ∧
    ρ.toCcfg.Owns 0 (ρ.toCcfg.edges.filter (fun e => e.src = 0)) := by
  refine ⟨?_, fun e he hsrc => List.mem_filter.mpr ⟨he, by simp [hsrc]⟩⟩
  exact lower_located ρ.toCcfg ρ (fun _ => none) 0 1 none 2 (by decide) (by decide) (by decide)
    (fun _ _ h => absurd h (by simp)) ⟨hg, Or.inr (fun _ _ h => absurd h (by simp))⟩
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
    {g : Option BExpr} {E : List Edge} {L : ℕ → Prop} (h : Located G env ρ ℓᵢ ℓₒ g E L)
    (hagree : ρ.closedIn (fun z => env z = env' z)) : Located G env' ρ ℓᵢ ℓₒ g E L := by
  induction h generalizing env' with
  | skip hne he hL => exact .skip hne he hL
  | skip_here hL => exact .skip_here hL
  | div hne hne' he hl hown hL => exact .div hne hne' he hl hown hL
  | rvar hne hy he hL => exact .rvar hne (by rw [← hagree]; exact hy) he hL
  | evtPfx_skip hne he hL => exact .evtPfx_skip hne he hL
  | evtPfx_rvar hne hy he hL => exact .evtPfx_rvar hne (by rw [← hagree]; exact hy) he hL
  | evtPfx hne he _ hown hL ih => exact .evtPfx hne he (ih hagree) hown hL
  | eps hne he _ hown hL ih => exact .eps hne he (ih hagree) hown hL
  | guard _ ih => exact .guard (ih hagree)
  | extChoice _ _ hL ih₁ ih₂ => exact .extChoice (ih₁ hagree.1) (ih₂ hagree.2) hL
  | default_skip hne _ _ he hL ih₁ ih₂ =>
    exact .default_skip hne (ih₁ hagree.1) (ih₂ hagree.2.1) he hL
  | default hne _ _ he _ hown hL ih₁ ih₂ ih_d =>
    exact .default hne (ih₁ hagree.1) (ih₂ hagree.2.1) he (ih_d hagree.2.2) hown hL
  | seq hne hne' _ _ hown hexit hL ih₁ ih₂ =>
    exact .seq hne hne' (ih₁ hagree.1) (ih₂ hagree.2) hown hexit hL
  | seq_skipL hs _ ih₂ => exact .seq_skipL hs (ih₂ hagree.2)
  | seq_skipR hs _ ih₁ => exact .seq_skipR hs (ih₁ hagree.1)
  | seq_rvar hne hy _ hexit ih₁ =>
    exact .seq_rvar hne (by rw [← hagree.2]; exact hy) (ih₁ hagree.1) hexit
  | @mu env y ρ ℓᵢ ℓₒ E L hne _ ih =>
    refine .mu hne (ih ?_)
    refine Proc.closedIn_mono (fun z hz => ?_) ρ hagree
    simp only [LoopEnv.bind]
    rcases hz with hz | rfl
    · split <;> simp [hz]
    · simp

/-- A closed term is located independently of the environment. -/
theorem Located.env_any {G : Ccfg} {env env' : LoopEnv} {ρ : Proc} {ℓᵢ ℓₒ : ℕ}
    {g : Option BExpr} {E : List Edge} {L : ℕ → Prop} (h : Located G env ρ ℓᵢ ℓₒ g E L)
    (hcl : ρ.closed) : Located G env' ρ ℓᵢ ℓₒ g E L :=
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
    {L_h : ℕ → Prop}
    (hmu : ∀ env, Located G env (.mu y ρ₀) ℓ_h ℓₒ none E_h L_h) (hown_h : G.Owns ℓ_h E_h) :
    ∀ {env : LoopEnv} {ρ : Proc} {ℓᵢ : ℕ} {g : Option BExpr} {E : List Edge} {L : ℕ → Prop},
      Located G (env.bind y ℓ_h) ρ ℓᵢ ℓₒ g E L → ρ.tailRec →
      ∃ L', Located G env (substProc y (.mu y ρ₀) ρ) ℓᵢ ℓₒ g E L' ∧
        (∀ ℓ, L ℓ → L' ℓ) ∧ (∀ ℓ, L' ℓ → L ℓ ∨ L_h ℓ) := by
  intro env ρ ℓᵢ g E L h htail
  generalize henv : env.bind y ℓ_h = env₁ at h
  induction h generalizing env with
  | skip hne he hL => exact ⟨_, .skip hne he hL, fun _ h => h, fun _ h => Or.inl h⟩
  | skip_here hL => exact ⟨_, .skip_here hL, fun _ h => h, fun _ h => Or.inl h⟩
  | div hne hne' he hl hown hL => exact ⟨_, .div hne hne' he hl hown hL, fun _ h => h, fun _ h => Or.inl h⟩
  | @rvar _ z ℓᵢ ℓₒ g ℓ' L hne hy he hL =>
    subst henv
    by_cases hz : y = z
    · subst hz
      simp only [LoopEnv.bind, if_true, Option.some.injEq] at hy
      subst hy
      simp only [substProc, beq_self_eq_true, if_true]
      refine ⟨fun ℓ => ℓ = ℓᵢ ∨ L_h ℓ, .eps hne he (hmu env) hown_h (fun _ => Iff.rfl), ?_, ?_⟩
      · intro ℓ h; exact Or.inl ((hL ℓ).mp h)
      · intro ℓ h; rcases h with h | h
        · exact Or.inl ((hL ℓ).mpr h)
        · exact Or.inr h
    · have hz' : ¬ (y == z) := by simpa [beq_iff_eq] using hz
      simp only [substProc, hz']
      simp only [LoopEnv.bind, if_neg (Ne.symm hz)] at hy
      exact ⟨_, .rvar hne hy he hL, fun _ h => h, fun _ h => Or.inl h⟩
  | evtPfx_skip hne he hL => exact ⟨_, .evtPfx_skip hne he hL, fun _ h => h, fun _ h => Or.inl h⟩
  | @evtPfx_rvar _ e z ℓᵢ ℓₒ g ℓ' L hne hy he hL =>
    subst henv
    by_cases hz : y = z
    · subst hz
      simp only [LoopEnv.bind, if_true, Option.some.injEq] at hy
      subst hy
      simp only [substProc, beq_self_eq_true, if_true]
      refine ⟨fun ℓ => ℓ = ℓᵢ ∨ L_h ℓ, .evtPfx hne he (hmu env) hown_h (fun _ => Iff.rfl), ?_, ?_⟩
      · intro ℓ h; exact Or.inl ((hL ℓ).mp h)
      · intro ℓ h; rcases h with h | h
        · exact Or.inl ((hL ℓ).mpr h)
        · exact Or.inr h
    · have hz' : ¬ (y == z) := by simpa [beq_iff_eq] using hz
      simp only [substProc, hz']
      simp only [LoopEnv.bind, if_neg (Ne.symm hz)] at hy
      exact ⟨_, .evtPfx_rvar hne hy he hL, fun _ h => h, fun _ h => Or.inl h⟩
  | @evtPfx _ e k ℓᵢ ℓₒ g ℓ' E' L L' hne he _ hown hL ih =>
    obtain ⟨Lk, hk, hup, hdown⟩ := ih hmu htail henv
    refine ⟨fun ℓ => ℓ = ℓᵢ ∨ Lk ℓ, .evtPfx hne he hk hown (fun _ => Iff.rfl), ?_, ?_⟩
    · intro ℓ h; rcases (hL ℓ).mp h with h | h
      · exact Or.inl h
      · exact Or.inr (hup ℓ h)
    · intro ℓ h; rcases h with h | h
      · exact Or.inl ((hL ℓ).mpr (Or.inl h))
      · rcases hdown ℓ h with h | h
        · exact Or.inl ((hL ℓ).mpr (Or.inr h))
        · exact Or.inr h
  | @eps _ ρ ℓᵢ ℓₒ g ℓ' E' L L' hne he _ hown hL ih =>
    obtain ⟨Lk, hk, hup, hdown⟩ := ih hmu htail henv
    refine ⟨fun ℓ => ℓ = ℓᵢ ∨ Lk ℓ, .eps hne he hk hown (fun _ => Iff.rfl), ?_, ?_⟩
    · intro ℓ h; rcases (hL ℓ).mp h with h | h
      · exact Or.inl h
      · exact Or.inr (hup ℓ h)
    · intro ℓ h; rcases h with h | h
      · exact Or.inl ((hL ℓ).mpr (Or.inl h))
      · rcases hdown ℓ h with h | h
        · exact Or.inl ((hL ℓ).mpr (Or.inr h))
        · exact Or.inr h
  | guard _ ih =>
    obtain ⟨L', h', hup, hdown⟩ := ih hmu htail henv
    exact ⟨L', .guard h', hup, hdown⟩
  | @extChoice _ ρ₁ ρ₂ _ _ _ _ _ L₁ L₂ L _ _ hL ih₁ ih₂ =>
    obtain ⟨L₁', h₁', hup₁, hdown₁⟩ := ih₁ hmu htail.1 henv
    obtain ⟨L₂', h₂', hup₂, hdown₂⟩ := ih₂ hmu htail.2 henv
    refine ⟨fun ℓ => L₁' ℓ ∨ L₂' ℓ, .extChoice h₁' h₂' (fun _ => Iff.rfl), ?_, ?_⟩
    · intro ℓ h; rcases (hL ℓ).mp h with h | h
      · exact Or.inl (hup₁ ℓ h)
      · exact Or.inr (hup₂ ℓ h)
    · intro ℓ h; rcases h with h | h
      · rcases hdown₁ ℓ h with h | h
        · exact Or.inl ((hL ℓ).mpr (Or.inl h))
        · exact Or.inr h
      · rcases hdown₂ ℓ h with h | h
        · exact Or.inl ((hL ℓ).mpr (Or.inr h))
        · exact Or.inr h
  | @default_skip _ ρ₁ ρ₂ ℓᵢ _ _ _ _ L₁ L₂ L hne _ _ he hL ih₁ ih₂ =>
    obtain ⟨L₁', h₁', hup₁, hdown₁⟩ := ih₁ hmu htail.1 henv
    obtain ⟨L₂', h₂', hup₂, hdown₂⟩ := ih₂ hmu htail.2.1 henv
    simp only [substProc]
    rw [← defaultGuard_subst y ρ₀ ρ₁ ρ₂]
    refine ⟨fun ℓ => ℓ = ℓᵢ ∨ L₁' ℓ ∨ L₂' ℓ, .default_skip hne h₁' h₂'
      (by rw [defaultGuard_subst]; exact he) (fun _ => Iff.rfl), ?_, ?_⟩
    · intro ℓ h; rcases (hL ℓ).mp h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (hup₁ ℓ h))
      · exact Or.inr (Or.inr (hup₂ ℓ h))
    · intro ℓ h; rcases h with h | h | h
      · exact Or.inl ((hL ℓ).mpr (Or.inl h))
      · rcases hdown₁ ℓ h with h | h
        · exact Or.inl ((hL ℓ).mpr (Or.inr (Or.inl h)))
        · exact Or.inr h
      · rcases hdown₂ ℓ h with h | h
        · exact Or.inl ((hL ℓ).mpr (Or.inr (Or.inr h)))
        · exact Or.inr h
  | @default _ ρ₁ ρ₂ ρ_d ℓᵢ _ _ _ _ _ _ L₁ L₂ L_d L hne _ _ he _ hown hL ih₁ ih₂ ih_d =>
    obtain ⟨L₁', h₁', hup₁, hdown₁⟩ := ih₁ hmu htail.1 henv
    obtain ⟨L₂', h₂', hup₂, hdown₂⟩ := ih₂ hmu htail.2.1 henv
    obtain ⟨L_d', hd', hup_d, hdown_d⟩ := ih_d hmu htail.2.2 henv
    simp only [substProc]
    rw [← defaultGuard_subst y ρ₀ ρ₁ ρ₂]
    refine ⟨fun ℓ => ℓ = ℓᵢ ∨ L₁' ℓ ∨ L₂' ℓ ∨ L_d' ℓ, .default hne h₁' h₂'
      (by rw [defaultGuard_subst]; exact he) hd' hown (fun _ => Iff.rfl), ?_, ?_⟩
    · intro ℓ h; rcases (hL ℓ).mp h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (hup₁ ℓ h))
      · exact Or.inr (Or.inr (Or.inl (hup₂ ℓ h)))
      · exact Or.inr (Or.inr (Or.inr (hup_d ℓ h)))
    · intro ℓ h; rcases h with h | h | h | h
      · exact Or.inl ((hL ℓ).mpr (Or.inl h))
      · rcases hdown₁ ℓ h with h | h
        · exact Or.inl ((hL ℓ).mpr (Or.inr (Or.inl h)))
        · exact Or.inr h
      · rcases hdown₂ ℓ h with h | h
        · exact Or.inl ((hL ℓ).mpr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr h
      · rcases hdown_d ℓ h with h | h
        · exact Or.inl ((hL ℓ).mpr (Or.inr (Or.inr (Or.inr h))))
        · exact Or.inr h
  | @seq _ ρ₁ ρ₂ _ _ _ _ _ _ L₁ L₂ L hne hne' h₁ _ hown hexit hL _ ih₂ =>
    subst henv
    obtain ⟨hcl, _, htail₂⟩ := htail
    obtain ⟨L₂', h₂', hup₂, hdown₂⟩ := ih₂ hmu htail₂ rfl
    rw [substProc, substProc_closed_id hcl]
    refine ⟨fun ℓ => L₁ ℓ ∨ L₂' ℓ, .seq hne hne' (h₁.env_any hcl) h₂' hown hexit (fun _ => Iff.rfl),
      ?_, ?_⟩
    · intro ℓ h; rcases (hL ℓ).mp h with h | h
      · exact Or.inl h
      · exact Or.inr (hup₂ ℓ h)
    · intro ℓ h; rcases h with h | h
      · exact Or.inl ((hL ℓ).mpr (Or.inl h))
      · rcases hdown₂ ℓ h with h | h
        · exact Or.inl ((hL ℓ).mpr (Or.inr h))
        · exact Or.inr h
  | @seq_skipL _ ρ₁ ρ₂ _ _ _ _ _ hs _ ih₂ =>
    obtain ⟨L₂', h₂', hup₂, hdown₂⟩ := ih₂ hmu htail.2.2 henv
    rw [substProc, substProc_closed_id (Proc.isSkip_closed ρ₁ hs)]
    exact ⟨L₂', .seq_skipL hs h₂', hup₂, hdown₂⟩
  | @seq_skipR _ ρ₁ ρ₂ _ _ _ _ _ hs h₁ _ =>
    subst henv
    rw [substProc, substProc_closed_id htail.1, substProc_closed_id (Proc.isSkip_closed ρ₂ hs)]
    exact ⟨_, .seq_skipR hs (h₁.env_any htail.1), fun _ h => h, fun _ h => Or.inl h⟩
  | @seq_rvar _ ρ₁ z ℓᵢ ℓₒ g ℓ' E₁ L₁ hne hy h₁ hexit _ =>
    subst henv
    obtain ⟨hcl, -, -⟩ := htail
    rw [substProc, substProc_closed_id hcl]
    by_cases hz : y = z
    · subst hz
      simp only [LoopEnv.bind, if_true, Option.some.injEq] at hy
      subst hy
      simp only [substProc, beq_self_eq_true, if_true]
      have hne' : ℓ_h ≠ ℓₒ := by
        cases hmu env with
        | mu hne _ => exact hne
        | eps hne _ _ _ _ => exact hne
      refine ⟨fun ℓ => L₁ ℓ ∨ L_h ℓ, .seq hne hne' (h₁.env_any hcl) (hmu env) hown_h hexit
        (fun _ => Iff.rfl), fun _ h => Or.inl h, fun _ h => h⟩
    · have hz' : ¬ (y == z) := by simpa [beq_iff_eq] using hz
      simp only [substProc, hz']
      simp only [LoopEnv.bind, if_neg (Ne.symm hz)] at hy
      exact ⟨_, .seq_rvar hne hy (h₁.env_any hcl) hexit, fun _ h => h, fun _ h => Or.inl h⟩
  | @mu env₁ z ρ ℓᵢ ℓₒ E L hne hbody ih =>
    subst henv
    by_cases hz : y = z
    · subst hz
      simp only [substProc, beq_self_eq_true, if_true]
      rw [LoopEnv.bind_bind_same] at hbody
      exact ⟨_, .mu hne hbody, fun _ h => h, fun _ h => Or.inl h⟩
    · have hz' : ¬ (y == z) := by simpa [beq_iff_eq] using hz
      simp only [substProc, hz']
      obtain ⟨L', h', hup, hdown⟩ :=
        ih hmu htail (env := env.bind z ℓᵢ) (LoopEnv.bind_comm env hz ℓ_h ℓᵢ).symm
      exact ⟨L', .mu hne h', hup, hdown⟩

-- ───────────────────────────────────────────────────────────────────
-- Footprint facts
-- ───────────────────────────────────────────────────────────────────

/-- The exit is never in the footprint. -/
theorem Located.exit_not_mem {G : Ccfg} {env ρ ℓᵢ ℓₒ g E L}
    (h : Located G env ρ ℓᵢ ℓₒ g E L) : ¬ L ℓₒ := by
  induction h with
  | skip hne _ hL => rw [hL]; exact Ne.symm hne
  | skip_here hL => exact hL _
  | div hne hne' _ _ _ hL => rw [hL]; rintro (h | h) <;> [exact hne h.symm; exact hne' h.symm]
  | rvar hne _ _ hL => rw [hL]; exact Ne.symm hne
  | evtPfx_skip hne _ hL => rw [hL]; exact Ne.symm hne
  | evtPfx_rvar hne _ _ hL => rw [hL]; exact Ne.symm hne
  | evtPfx hne _ _ _ hL ih => rw [hL]; rintro (h | h) <;> [exact hne h.symm; exact ih h]
  | eps hne _ _ _ hL ih => rw [hL]; rintro (h | h) <;> [exact hne h.symm; exact ih h]
  | guard _ ih => exact ih
  | extChoice _ _ hL ih₁ ih₂ => rw [hL]; rintro (h | h) <;> [exact ih₁ h; exact ih₂ h]
  | default_skip hne _ _ _ hL ih₁ ih₂ =>
    rw [hL]; rintro (h | h | h) <;> [exact hne h.symm; exact ih₁ h; exact ih₂ h]
  | default hne _ _ _ _ _ hL ih₁ ih₂ ih_d =>
    rw [hL]; rintro (h | h | h | h) <;> [exact hne h.symm; exact ih₁ h; exact ih₂ h; exact ih_d h]
  | seq _ _ _ _ _ hexit hL _ ih₂ => rw [hL]; rintro (h | h) <;> [exact hexit h; exact ih₂ h]
  | seq_skipL _ _ ih₂ => exact ih₂
  | seq_skipR _ _ ih₁ => exact ih₁
  | seq_rvar _ _ _ hexit => exact hexit
  | mu _ _ ih => exact ih

/-- The start is in the footprint, unless the term is skip-like at its exit. -/
theorem Located.start_mem {G : Ccfg} {env ρ ℓᵢ ℓₒ g E L}
    (h : Located G env ρ ℓᵢ ℓₒ g E L) (hwf : choicesWf ρ ∨ branchWf ρ) :
    L ℓᵢ ∨ (ρ.isSkip = true ∧ ℓᵢ = ℓₒ ∧ g = none ∧ E = []) := by
  induction h with
  | skip _ _ hL => exact Or.inl ((hL _).mpr rfl)
  | skip_here _ => exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
  | div _ _ _ _ _ hL => exact Or.inl ((hL _).mpr (Or.inl rfl))
  | rvar _ _ _ hL => exact Or.inl ((hL _).mpr rfl)
  | evtPfx_skip _ _ hL => exact Or.inl ((hL _).mpr rfl)
  | evtPfx_rvar _ _ _ hL => exact Or.inl ((hL _).mpr rfl)
  | evtPfx _ _ _ _ hL _ => exact Or.inl ((hL _).mpr (Or.inl rfl))
  | eps _ _ _ _ hL _ => exact Or.inl ((hL _).mpr (Or.inl rfl))
  | @guard _ b ρ _ _ g _ _ _ ih =>
    have hwf' : choicesWf ρ ∨ branchWf ρ := hwf.elim (fun h => h.elim) Or.inr
    rcases ih hwf' with h | ⟨_, _, hg, _⟩
    · exact Or.inl h
    · cases g <;> simp [pendGuard] at hg
  | @extChoice _ ρ₁ ρ₂ _ _ _ _ _ _ _ _ _ _ hL ih₁ _ =>
    have hb : branchWf ρ₁ ∧ branchWf ρ₂ := hwf.elim (fun h => ⟨h.1, h.2.1⟩) id
    rcases ih₁ (Or.inr hb.1) with h | ⟨hs, -⟩
    · exact Or.inl ((hL _).mpr (Or.inl h))
    · exact absurd hb.1 (Proc.isSkip_not_branchWf _ hs)
  | default_skip _ _ _ _ hL _ _ => exact Or.inl ((hL _).mpr (Or.inl rfl))
  | default _ _ _ _ _ _ hL _ _ _ => exact Or.inl ((hL _).mpr (Or.inl rfl))
  | @seq _ ρ₁ ρ₂ _ _ _ _ _ _ _ _ _ hne _ _ _ _ _ hL ih₁ _ =>
    have hwf' : choicesWf (.seq ρ₁ ρ₂) := hwf.elim id (fun h => h.elim)
    rcases ih₁ (Or.inl hwf'.1) with h | ⟨-, h, -⟩
    · exact Or.inl ((hL _).mpr (Or.inl h))
    · exact absurd h hne
  | @seq_skipL _ ρ₁ ρ₂ _ _ _ _ _ hs _ ih₂ =>
    have hwf' : choicesWf (.seq ρ₁ ρ₂) := hwf.elim id (fun h => h.elim)
    rcases ih₂ (Or.inl hwf'.2) with h | ⟨hs₂, h, hg, hE⟩
    · exact Or.inl h
    · exact Or.inr ⟨by simp [Proc.isSkip, hs, hs₂], h, hg, hE⟩
  | @seq_skipR _ ρ₁ ρ₂ _ _ _ _ _ hs _ ih₁ =>
    have hwf' : choicesWf (.seq ρ₁ ρ₂) := hwf.elim id (fun h => h.elim)
    rcases ih₁ (Or.inl hwf'.1) with h | ⟨hs₁, h, hg, hE⟩
    · exact Or.inl h
    · exact Or.inr ⟨by simp [Proc.isSkip, hs, hs₁], h, hg, hE⟩
  | @seq_rvar _ ρ₁ _ _ _ _ _ _ _ hne _ _ _ ih₁ =>
    have hwf' : choicesWf (.seq ρ₁ (.rvar _)) := hwf.elim id (fun h => h.elim)
    rcases ih₁ (Or.inl hwf'.1) with h | ⟨-, h, -⟩
    · exact Or.inl h
    · exact absurd h hne
  | @mu _ y ρ _ _ _ _ hne _ ih =>
    have hwf' : choicesWf ρ := hwf.elim id (fun h => h.elim)
    rcases ih (Or.inl hwf') with h | ⟨-, h, -⟩
    · exact Or.inl h
    · exact absurd h hne

/-- A term located at its own exit is skip-like: a `Skip` that has just fired,
    possibly under a `;` whose other operand is skip-like too. -/
theorem Located.at_exit_skip {G : Ccfg} {env ρ ℓ g E L}
    (h : Located G env ρ ℓ ℓ g E L) (hwf : choicesWf ρ ∨ branchWf ρ) :
    ρ.isSkip = true ∧ g = none ∧ E = [] := by
  rcases h.start_mem hwf with hs | ⟨h₁, -, h₃, h₄⟩
  · exact absurd hs h.exit_not_mem
  · exact ⟨h₁, h₃, h₄⟩

end CoreFi
