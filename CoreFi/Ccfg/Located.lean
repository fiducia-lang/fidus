module

public import CoreFi.Ccfg.Flatten

/-!
# Located terms

The relation between a process term and the location it occupies in a graph,
`Located G env ρ ℓᵢ ℓₒ g E`: from `ℓᵢ`, under pending guard `g`, the edges of
`G` realise `ρ` towards `ℓₒ`, and `E` are the edges of `ℓᵢ` that belong to `ρ`.
One rule per equation of `Proc.flatten`, plus `skip_here` for a term whose
event has just fired (the residual `Skip` sits at the exit; `seq_skipL` then
covers `Skip ; Q`), and `eps`, which the μ-unfolding produces from a
back-edge. Where the flattening allocates a location, the rule records that the
location's out-edges are exactly the ones the sub-term owns (`Owns`); the
location `ℓᵢ` itself is shared with the context (the branches of a choice
start from one location), so exactness at `ℓᵢ` is the context's to supply.

`Silent G ℓ ℓ' σ γ` is the transitive closure of event-less edges whose
guards hold: the graph-side `terminated` relative to an exit.

`toCcfg_located` connects the flattening to the relation: the body of an entry
point is located at `0` towards `1` in its graph, exactly. The footprint `L`
(the locations a term occupies) keeps a residual from being mistaken for one
at the enclosing exit: `exit_not_mem`, `start_mem`.
-/

@[expose] public section

namespace CoreFi

/-- The out-edges of `ℓ` in `G` are among `E`. -/
def Ccfg.Owns (G : Ccfg) (ℓ : ℕ) (E : List Edge) : Prop :=
  ∀ e ∈ G.edges, e.src = ℓ → e ∈ E

/-- `ρ` is located at `ℓᵢ` towards `ℓₒ` under pending guard `g`, owning the
    edges `E` of `ℓᵢ` and occupying the locations `L` (its footprint: `ℓᵢ`
    and every location its flattening allocated; never `ℓₒ`). -/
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
  /-- A skip-like continuation is joined: the event edge goes to the exit. -/
  | evtPfx_skip {env e k ℓᵢ ℓₒ g L} (hs : k.isSkip = true) (hne : ℓᵢ ≠ ℓₒ)
      (he : ⟨ℓᵢ, g, some e, ℓₒ⟩ ∈ G.edges) (hL : ∀ ℓ, L ℓ ↔ ℓ = ℓᵢ) :
      Located G env (.evtPfx e k) ℓᵢ ℓₒ g [⟨ℓᵢ, g, some e, ℓₒ⟩] L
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
  /-- `ρ₁` towards a middle location `ℓₘ` owned by `ρ₂`; the exit is outside
      `ρ₁`'s footprint. -/
  | seq {env ρ₁ ρ₂ ℓᵢ ℓₒ g ℓₘ E₁ E₂ L₁ L₂ L} (hne : ℓᵢ ≠ ℓₘ) (hne' : ℓₘ ≠ ℓₒ)
      (h₁ : Located G env ρ₁ ℓᵢ ℓₘ g E₁ L₁) (h₂ : Located G env ρ₂ ℓₘ ℓₒ none E₂ L₂)
      (hown : G.Owns ℓₘ E₂) (hexit : ¬ L₁ ℓₒ)
      (hL : ∀ ℓ, L ℓ ↔ L₁ ℓ ∨ L₂ ℓ) :
      Located G env (.seq ρ₁ ρ₂) ℓᵢ ℓₒ g E₁ L
  /-- A skip-like left operand flattens to nothing: control is at `ρ₂`'s head.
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
  | eps {e : Edge} {ℓ' σ γ} (he : e ∈ G.edges) (hevt : e.evt = none)
      (hg : guardHolds σ γ e.guard) (hnext : Ccfg.Silent G e.target ℓ' σ γ) :
      Ccfg.Silent G e.src ℓ' σ γ

namespace Ccfg

theorem Silent.trans {G : Ccfg} {ℓ₁ ℓ₂ ℓ₃ σ γ} (h₁ : Silent G ℓ₁ ℓ₂ σ γ)
    (h₂ : Silent G ℓ₂ ℓ₃ σ γ) : Silent G ℓ₁ ℓ₃ σ γ := by
  induction h₁ with
  | refl => exact h₂
  | eps he hevt hg _ ih => exact .eps he hevt hg (ih h₂)

/-- A step from `ℓ` through a silent prefix is a step of the prefix's target. -/
theorem Step.of_silent {G : Ccfg} {env N ℓ ℓ' σ γ l s'} (hs : Silent G ℓ ℓ' σ γ)
    (h : Step G env N ⟨ℓ', σ, γ⟩ l s') : Step G env N ⟨ℓ, σ, γ⟩ l s' := by
  induction hs with
  | refl => exact h
  | eps he hevt hg _ ih => exact .eps he hevt hg (ih h)

end Ccfg

namespace Proc

-- ───────────────────────────────────────────────────────────────────
-- Shape of the flattening: fresh locations
-- ───────────────────────────────────────────────────────────────────

/-- The counter never decreases, and every edge starts at `ℓᵢ` or at a
    location allocated by this call: one functional induction on the
    flattening. -/
theorem flatten_bounds (env : LoopEnv) (ρ : Proc) (ℓᵢ ℓₒ : ℕ) (g : Option BExpr) (n : ℕ) :
    n ≤ (ρ.flatten env ℓᵢ ℓₒ g n).2 ∧ ∀ e ∈ (ρ.flatten env ℓᵢ ℓₒ g n).1,
      e.src = ℓᵢ ∨ (n ≤ e.src ∧ (e.src : ℕ) < (ρ.flatten env ℓᵢ ℓₒ g n).2) := by
  fun_induction Proc.flatten env ρ ℓᵢ ℓₒ g n
  all_goals
    try simp +zetaDelta only at *
    refine ⟨by omega, fun e he => ?_⟩
    try simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
  case case2 => rcases he with rfl | rfl <;> simp
  case case8 | case17 =>
    rename_i ih
    rcases he with rfl | he
    · exact Or.inl rfl
    · have := ih.2 e he; omega
  case case10 | case15 =>
    rename_i ih₁ ih₂
    rcases he with he | he
    · have := ih₁.2 e he; omega
    · have := ih₂.2 e he; omega
  all_goals first | (subst he; exact Or.inl rfl) | (rename_i ih; have := ih.2 e he; omega)

/-- The counter never decreases. -/
theorem flatten_le (env : LoopEnv) (ρ : Proc) (ℓᵢ ℓₒ : ℕ) (g : Option BExpr) (n : ℕ) :
    n ≤ (ρ.flatten env ℓᵢ ℓₒ g n).2 := (flatten_bounds env ρ ℓᵢ ℓₒ g n).1

/-- Every edge starts at `ℓᵢ` or at a location allocated by this call. -/
theorem flatten_src (env : LoopEnv) (ρ : Proc) (ℓᵢ ℓₒ : ℕ) (g : Option BExpr) (n : ℕ) :
    ∀ e ∈ (ρ.flatten env ℓᵢ ℓₒ g n).1,
      e.src = ℓᵢ ∨ (n ≤ e.src ∧ (e.src : ℕ) < (ρ.flatten env ℓᵢ ℓₒ g n).2) :=
  (flatten_bounds env ρ ℓᵢ ℓₒ g n).2

/-- No edge of a flattening from a location above `ℓ` starts at `ℓ`. -/
theorem flatten_filter_src_eq_nil (env : LoopEnv) (ρ : Proc) {ℓᵢ ℓₒ : ℕ} {g : Option BExpr}
    {n : ℕ} {ℓ : ℕ} (hℓ : ℓ < n) (hne : ℓᵢ ≠ ℓ) :
    (ρ.flatten env ℓᵢ ℓₒ g n).1.filter (fun e => e.src = ℓ) = [] := by
  rw [List.filter_eq_nil_iff]
  intro e he
  rcases flatten_src env ρ ℓᵢ ℓₒ g n e he with h | ⟨h₁, _⟩
  · simp [h]; exact hne
  · simp; omega

/-- Every edge from the start location carries the pending guard. -/
theorem flatten_head_guard (env : LoopEnv) (ρ : Proc) (ℓᵢ ℓₒ : ℕ) (g : Option BExpr) (n : ℕ) :
    ℓᵢ < n → ∀ e ∈ (ρ.flatten env ℓᵢ ℓₒ g n).1, e.src = ℓᵢ →
      ∀ σ γ, guardHolds σ γ e.guard → guardHolds σ γ g := by
  fun_induction Proc.flatten env ρ ℓᵢ ℓₒ g n
  all_goals
    try simp +zetaDelta only at *
    intro hi e he hsrc σ γ h
    try simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
  case case2 => rcases he with rfl | rfl <;> [exact h; (simp at hsrc; omega)]
  case case8 | case17 =>
    rcases he with rfl | he
    · exact h
    · rcases flatten_src _ _ _ _ _ _ e he with h' | ⟨h', _⟩ <;> omega
  case case9 => rename_i b _ _ _ g _ ih; exact ((guardHolds_pendGuard g b).mp (ih hi e he hsrc σ γ h)).1
  case case10 =>
    rename_i ih₁ ih₂
    rcases he with he | he
    · exact ih₁ hi e he hsrc σ γ h
    · exact ih₂ (lt_of_lt_of_le hi (flatten_le _ _ _ _ _ _)) e he hsrc σ γ h
  case case15 =>
    rename_i env ρ₁ _ ℓᵢ _ g n _ _ _ _ ih₁ ih₂
    rcases he with he | he
    · exact ih₁ (by omega) e he hsrc σ γ h
    · have := flatten_le env ρ₁ ℓᵢ n g (n + 1)
      rcases flatten_src _ _ _ _ _ _ e he with h' | ⟨h', _⟩ <;> omega
  case case16 => trivial
  all_goals first | (subst he; exact h) | (rename_i ih; exact ih (by omega) e he hsrc σ γ h)

/-- An edge of a flattening starts at `ℓᵢ` or at or above the counter. -/
theorem flatten_src_ge (env : LoopEnv) (ρ : Proc) {ℓᵢ ℓₒ : ℕ} {g : Option BExpr} {n : ℕ}
    {e : Edge} (he : e ∈ (ρ.flatten env ℓᵢ ℓₒ g n).1) : e.src = ℓᵢ ∨ n ≤ e.src :=
  (flatten_src env ρ ℓᵢ ℓₒ g n e he).imp id (·.1)

/-- An edge of a flattening starts at `ℓᵢ` or below the counter it returns. -/
theorem flatten_src_lt (env : LoopEnv) (ρ : Proc) {ℓᵢ ℓₒ : ℕ} {g : Option BExpr} {n : ℕ}
    {e : Edge} (he : e ∈ (ρ.flatten env ℓᵢ ℓₒ g n).1) :
    e.src = ℓᵢ ∨ e.src < (ρ.flatten env ℓᵢ ℓₒ g n).2 :=
  (flatten_src env ρ ℓᵢ ℓₒ g n e he).imp id (·.2)

/-- The stray-edge bound of a flattening restricts to the range of a
    sub-flattening, once the other edges are known to start outside it. -/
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

/-- The footprint of a flattening: its start and the range it allocated. -/
def rangeL (ℓᵢ n n' : ℕ) : ℕ → Prop := fun ℓ => ℓ = ℓᵢ ∨ (n ≤ ℓ ∧ ℓ < n')

/-- The loop heads stay below the counter when a head below it is bound. -/
theorem bind_lt {env : LoopEnv} {n : ℕ} (henv : ∀ y ℓ, env y = some ℓ → ℓ < n) {x : Var} {ℓ₀ : ℕ}
    (h₀ : ℓ₀ < n) : ∀ y ℓ, (env.bind x ℓ₀) y = some ℓ → ℓ < n := by
  intro y ℓ hy
  simp only [LoopEnv.bind] at hy
  split at hy
  · cases hy; exact h₀
  · exact henv y ℓ hy

/-- The stray-edge bound of `e₀ :: es`, when `e₀` starts below the range, is that of `es`. -/
theorem stray_tail {G : Ccfg} {e₀ : Edge} {es : List Edge} {n n' : ℕ}
    (hstray : ∀ e ∈ G.edges, n ≤ e.src → e.src < n' → e ∈ e₀ :: es) (h₀ : e₀.src < n) :
    ∀ e ∈ G.edges, n ≤ e.src → e.src < n' → e ∈ es := by
  intro e he h₁ h₂
  rcases List.mem_cons.mp (hstray e he h₁ h₂) with rfl | h
  · omega
  · exact h

/-- **The flattening is located.** The edges `flatten` produces, inside a
    graph that has no other edges from the locations it allocates,
    locate `ρ` at `ℓᵢ` owning exactly its edges from `ℓᵢ`, with footprint
    `ℓᵢ` plus the allocated range. The loop heads are below the counter, and
    `ℓᵢ` is not one of them unless the term is guarded (a loop body starts at
    its own head; a tail `P ; X` never does). -/
theorem flatten_located (G : Ccfg) (ρ : Proc) (env : LoopEnv) (ℓᵢ ℓₒ : ℕ) (g : Option BExpr) (n : ℕ) :
      ℓᵢ < n → ℓₒ < n → ℓᵢ ≠ ℓₒ →
      (∀ y ℓ, env y = some ℓ → ℓ < n) →
      ρ.allMuGuarded ∧ (ρ.recGuarded ∨ ∀ y ℓ, env y = some ℓ → ℓ ≠ ℓᵢ) →
      ρ.closedIn (fun y => (env y).isSome) →
      (ρ.flatten env ℓᵢ ℓₒ g n).1 ⊆ G.edges →
      (∀ e ∈ G.edges, n ≤ e.src → e.src < (ρ.flatten env ℓᵢ ℓₒ g n).2 →
        e ∈ (ρ.flatten env ℓᵢ ℓₒ g n).1) →
      Located G env ρ ℓᵢ ℓₒ g ((ρ.flatten env ℓᵢ ℓₒ g n).1.filter (fun e => e.src = ℓᵢ))
        (rangeL ℓᵢ n (ρ.flatten env ℓᵢ ℓₒ g n).2) := by
  fun_induction Proc.flatten env ρ ℓᵢ ℓₒ g n
  all_goals
    try simp +zetaDelta only at *
    intro hi ho hne henv hfr hcl hsub hstray
  case case1 =>
    simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, ite_true]
    exact .skip hne (hsub (List.mem_singleton_self _)) (by intro ℓ; simp only [rangeL]; omega)
  case case2 =>
    rename_i env ℓᵢ ℓₒ g n
    have hneg : ¬ (n = ℓᵢ) := by omega
    simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, hneg, ite_true, ite_false]
    refine .div hne (by omega) (hsub (by simp)) (hsub (by simp)) ?_
      (by intro ℓ; simp only [rangeL]; omega)
    intro e he hsrc
    have := hstray e he (hsrc ▸ le_rfl) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl
    · exact absurd hsrc (by simp; omega)
    · simp
  case case3 =>
    rename_i hy
    simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, ite_true]
    exact .rvar hne hy (hsub (List.mem_singleton_self _)) (by intro ℓ; simp only [rangeL]; omega)
  case case4 => rename_i hy; simp [Proc.closedIn, hy] at hcl
  case case5 =>
    rename_i hs
    simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, ite_true]
    exact .evtPfx_skip hs hne (hsub (List.mem_singleton_self _))
      (by intro ℓ; simp only [rangeL]; omega)
  case case6 =>
    rename_i hy _
    simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, ite_true]
    exact .evtPfx_rvar hne hy (hsub (List.mem_singleton_self _))
      (by intro ℓ; simp only [rangeL]; omega)
  case case7 => rename_i hy _; simp [Proc.closedIn, hy] at hcl
  case case8 =>
    rename_i env e k ℓᵢ ℓₒ g n hs hr ih
    have hle := flatten_le env k n ℓₒ none (n + 1)
    simp only [List.filter_cons, decide_eq_true_eq, ite_true]
    rw [flatten_filter_src_eq_nil env k (by omega) (by omega)]
    have hst := stray_tail hstray (show (Edge.mk ℓᵢ g (some e) n).src < n from hi)
    refine .evtPfx hne (hsub List.mem_cons_self) (ih (by omega) (by omega) (by omega)
      (fun y ℓ hy => by have := henv y ℓ hy; omega)
      ⟨hfr.1, Or.inr (fun y ℓ hy => by have := henv y ℓ hy; omega)⟩ hcl
      (fun e' he' => hsub (List.mem_cons_of_mem _ he'))
      (fun e' he' h₁ h₂ => hst e' he' (by omega) h₂)) ?_ (by intro ℓ; simp only [rangeL]; omega)
    exact fun e' he' hsrc => List.mem_filter.mpr ⟨hst e' he' (by omega) (by omega), by simp [hsrc]⟩
  case case9 => rename_i ih; exact .guard (ih hi ho hne henv ⟨hfr.1, hfr.2⟩ hcl hsub hstray)
  case case10 =>
    rename_i env ρ₁ ρ₂ ℓᵢ ℓₒ g n _ _ ih₁ ih₂
    have h12 := flatten_le env ρ₁ ℓᵢ ℓₒ g n
    have h23 := flatten_le env ρ₂ ℓᵢ ℓₒ g (ρ₁.flatten env ℓᵢ ℓₒ g n).2
    rw [List.filter_append]
    have hstray₁ : ∀ e ∈ G.edges, n ≤ e.src → e.src < (ρ₁.flatten env ℓᵢ ℓₒ g n).2 →
        e ∈ (ρ₁.flatten env ℓᵢ ℓₒ g n).1 :=
      stray_sub hstray (fun e he h₁ h₂ => (List.mem_append.mp he).resolve_right
        (fun h => by rcases flatten_src_ge env ρ₂ h with h' | h' <;> omega)) le_rfl h23
    have hstray₂ : ∀ e ∈ G.edges, (ρ₁.flatten env ℓᵢ ℓₒ g n).2 ≤ e.src →
        e.src < (ρ₂.flatten env ℓᵢ ℓₒ g (ρ₁.flatten env ℓᵢ ℓₒ g n).2).2 →
        e ∈ (ρ₂.flatten env ℓᵢ ℓₒ g (ρ₁.flatten env ℓᵢ ℓₒ g n).2).1 :=
      stray_sub hstray (fun e he h₁ h₂ => (List.mem_append.mp he).resolve_left
        (fun h => by rcases flatten_src_lt env ρ₁ h with h' | h' <;> omega)) h12 le_rfl
    exact .extChoice (ih₁ hi ho hne henv ⟨hfr.1.1, hfr.2.imp (·.1) id⟩ hcl.1
        (fun e he => hsub (List.mem_append_left _ he)) hstray₁)
      (ih₂ (by omega) (by omega) hne (fun y ℓ hy => by have := henv y ℓ hy; omega)
        ⟨hfr.1.2, hfr.2.imp (·.2) id⟩ hcl.2 (fun e he => hsub (List.mem_append_right _ he)) hstray₂)
      (by intro ℓ; simp only [rangeL]; omega)
  case case11 =>
    rename_i hs₁ ih
    exact .seq_skipL hs₁ (ih hi ho hne henv
      ⟨hfr.1.2, hfr.2.imp (fun h => h.2.resolve_right fun h' => Proc.not_acts_of_isSkip hs₁ h'.1) id⟩
      hcl.2 hsub hstray)
  case case12 =>
    rename_i _ hs₂ ih
    exact .seq_skipR hs₂ (ih hi ho hne henv ⟨hfr.1.1, hfr.2.imp (·.1) id⟩ hcl.1 hsub hstray)
  case case13 =>
    rename_i env ρ₁ ℓᵢ ℓₒ g n hs₁ y ℓ_h hy _ ih
    have hh := henv y ℓ_h hy
    have hne_h : ℓᵢ ≠ ℓ_h := by
      rcases hfr.2 with h | h
      · exact h.2.elim (fun h' => h'.elim) (fun h' => absurd rfl (h'.2 y))
      · exact fun heq => h y ℓ_h hy heq.symm
    exact .seq_rvar hne_h hy (ih hi hh hne_h henv ⟨hfr.1.1, hfr.2.imp (·.1) id⟩ hcl.1 hsub hstray)
      (by simp only [rangeL]; omega)
  case case14 => rename_i hy _ _; exact absurd hcl.2 (by simp [Proc.closedIn, hy])
  case case15 =>
    rename_i env ρ₁ ρ₂ ℓᵢ ℓₒ g n hs₁ hs₂ _ hr ih₁ ih₂
    have h1 := flatten_le env ρ₁ ℓᵢ n g (n + 1)
    have h2 := flatten_le env ρ₂ n ℓₒ none (ρ₁.flatten env ℓᵢ n g (n + 1)).2
    rw [List.filter_append, flatten_filter_src_eq_nil env ρ₂ (by omega) (by omega), List.append_nil]
    have hstray₁ : ∀ e ∈ G.edges, n + 1 ≤ e.src → e.src < (ρ₁.flatten env ℓᵢ n g (n + 1)).2 →
        e ∈ (ρ₁.flatten env ℓᵢ n g (n + 1)).1 :=
      stray_sub hstray (fun e he h₁ h₂ => (List.mem_append.mp he).resolve_right
        (fun h => by rcases flatten_src_ge env ρ₂ h with h' | h' <;> omega)) (Nat.le_succ n) h2
    have hstray₂ : ∀ e ∈ G.edges, (ρ₁.flatten env ℓᵢ n g (n + 1)).2 ≤ e.src →
        e.src < (ρ₂.flatten env n ℓₒ none (ρ₁.flatten env ℓᵢ n g (n + 1)).2).2 →
        e ∈ (ρ₂.flatten env n ℓₒ none (ρ₁.flatten env ℓᵢ n g (n + 1)).2).1 :=
      stray_sub hstray (fun e he h₁ h₂ => (List.mem_append.mp he).resolve_left
        (fun h => by rcases flatten_src_lt env ρ₁ h with h' | h' <;> omega)) (by omega) le_rfl
    have hown : G.Owns n ((ρ₂.flatten env n ℓₒ none (ρ₁.flatten env ℓᵢ n g (n + 1)).2).1.filter
        (fun e => e.src = n)) := by
      intro e he hsrc
      rcases List.mem_append.mp (hstray e he (by omega) (by omega)) with h | h
      · rcases flatten_src env ρ₁ _ _ _ _ e h with h' | ⟨h', _⟩ <;> omega
      · exact List.mem_filter.mpr ⟨h, by simp [hsrc]⟩
    exact Located.seq (by omega : ℓᵢ ≠ n) (by omega : n ≠ ℓₒ)
      (ih₁ (by omega) (by omega) (by omega) (fun y ℓ hy => by have := henv y ℓ hy; omega)
        ⟨hfr.1.1, hfr.2.imp (·.1) id⟩ hcl.1 (fun e he => hsub (List.mem_append_left _ he)) hstray₁)
      (ih₂ (by omega) (by omega) (by omega) (fun y ℓ hy => by have := henv y ℓ hy; omega)
        ⟨hfr.1.2, Or.inr (fun y ℓ hy => by have := henv y ℓ hy; omega)⟩ hcl.2
        (fun e he => hsub (List.mem_append_right _ he)) hstray₂) hown
      (by simp only [rangeL]; omega) (by intro ℓ; simp only [rangeL]; omega)
  case case16 =>
    rename_i ih
    simp only [Proc.closedIn] at hcl
    exact .mu hne (ih hi ho hne (bind_lt henv hi) ⟨hfr.1.2, Or.inl hfr.1.1⟩ (closedIn_bind hcl)
      hsub hstray)
  case case17 =>
    rename_i env y ρ ℓᵢ ℓₒ n g _ ih
    simp only [Proc.closedIn] at hcl
    have hle := flatten_le (env.bind y n) ρ n ℓₒ none (n + 1)
    simp only [List.filter_cons, decide_eq_true_eq, ite_true]
    rw [flatten_filter_src_eq_nil _ ρ (by omega) (by omega)]
    have hst := stray_tail hstray (show (Edge.mk ℓᵢ (some g) none n).src < n from hi)
    refine .eps hne (hsub List.mem_cons_self) (.mu (by omega)
      (ih (by omega) (by omega) (by omega)
        (bind_lt (fun y ℓ hy => Nat.lt_succ_of_lt (henv y ℓ hy)) n.lt_succ_self)
        ⟨hfr.1.2, Or.inl hfr.1.1⟩ (closedIn_bind hcl) (fun e he => hsub (List.mem_cons_of_mem _ he))
        (fun e he hl hu => hst e he (by omega) hu))) ?_ (by intro ℓ; simp only [rangeL]; omega)
    exact fun e he hsrc => List.mem_filter.mpr ⟨hst e he (by omega) (by omega), by simp [hsrc]⟩

/-- **The body of an entry point is located at its head**, exactly, in its
    own graph. -/
theorem toCcfg_located (ρ : Proc) (hcl : ρ.closed) (hg : ρ.allMuGuarded) :
    Located ρ.toCcfg (fun _ => none) ρ 0 1 none
      (ρ.toCcfg.edges.filter (fun e => e.src = 0))
      (rangeL 0 2 (ρ.flatten (fun _ => none) 0 1 none 2).2) ∧
    ρ.toCcfg.Owns 0 (ρ.toCcfg.edges.filter (fun e => e.src = 0)) := by
  refine ⟨?_, fun e he hsrc => List.mem_filter.mpr ⟨he, by simp [hsrc]⟩⟩
  exact flatten_located ρ.toCcfg ρ (fun _ => none) 0 1 none 2 (by decide) (by decide) (by decide)
    (fun _ _ h => absurd h (by simp)) ⟨hg, Or.inr (fun _ _ h => absurd h (by simp))⟩
    (Proc.closedIn_mono (fun _ h => h.elim) ρ ((Proc.closed_iff_closedIn ρ).mp hcl))
    (fun _ h => h) (fun e he _ _ => he)

end Proc

-- ───────────────────────────────────────────────────────────────────
-- Structural lemmas on the relation
-- ───────────────────────────────────────────────────────────────────

/-- A skip-like term sits at its exit, with no edges and no footprint. -/
theorem Located.of_isSkip {G : Ccfg} {env : LoopEnv} {ℓₒ : ℕ} :
    ∀ {ρ : Proc}, ρ.isSkip = true → Located G env ρ ℓₒ ℓₒ none [] (fun _ => False)
  | .skip, _ => .skip_here (fun _ h => h)
  | .seq ρ₁ ρ₂, hs => by
      simp only [Proc.isSkip, Bool.and_eq_true] at hs
      exact .seq_skipL hs.1 (Located.of_isSkip hs.2)
  | .div, h | .rvar _, h | .evtPfx _ _, h | .guard _ _, h | .extChoice _ _, h
  | .mu _ _, h => by simp [Proc.isSkip] at h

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
  | evtPfx_skip hs hne he hL => exact .evtPfx_skip hs hne he hL
  | evtPfx_rvar hne hy he hL => exact .evtPfx_rvar hne (by rw [← hagree]; exact hy) he hL
  | evtPfx hne he _ hown hL ih => exact .evtPfx hne he (ih hagree) hown hL
  | eps hne he _ hown hL ih => exact .eps hne he (ih hagree) hown hL
  | guard _ ih => exact .guard (ih hagree)
  | extChoice _ _ hL ih₁ ih₂ => exact .extChoice (ih₁ hagree.1) (ih₂ hagree.2) hL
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
      simp only [LoopEnv.bind, ite_true, Option.some.injEq] at hy
      subst hy
      simp only [substProc, beq_self_eq_true, ite_true]
      refine ⟨fun ℓ => ℓ = ℓᵢ ∨ L_h ℓ, .eps hne he (hmu env) hown_h (fun _ => Iff.rfl), ?_, ?_⟩
      · exact fun ℓ h => Or.inl ((hL ℓ).mp h)
      · exact fun ℓ h => h.imp (hL ℓ).mpr id
    · have hz' : ¬ (y == z) := by simpa [beq_iff_eq] using hz
      simp only [substProc, hz']
      simp only [LoopEnv.bind, ite_eq_right (Ne.symm hz)] at hy
      exact ⟨_, .rvar hne hy he hL, fun _ h => h, fun _ h => Or.inl h⟩
  | evtPfx_skip hs hne he hL =>
    rw [substProc, substProc_closed_id (Proc.isSkip_closed _ hs)]
    exact ⟨_, .evtPfx_skip hs hne he hL, fun _ h => h, fun _ h => Or.inl h⟩
  | @evtPfx_rvar _ e z ℓᵢ ℓₒ g ℓ' L hne hy he hL =>
    subst henv
    by_cases hz : y = z
    · subst hz
      simp only [LoopEnv.bind, ite_true, Option.some.injEq] at hy
      subst hy
      simp only [substProc, beq_self_eq_true, ite_true]
      refine ⟨fun ℓ => ℓ = ℓᵢ ∨ L_h ℓ, .evtPfx hne he (hmu env) hown_h (fun _ => Iff.rfl), ?_, ?_⟩
      · exact fun ℓ h => Or.inl ((hL ℓ).mp h)
      · exact fun ℓ h => h.imp (hL ℓ).mpr id
    · have hz' : ¬ (y == z) := by simpa [beq_iff_eq] using hz
      simp only [substProc, hz']
      simp only [LoopEnv.bind, ite_eq_right (Ne.symm hz)] at hy
      exact ⟨_, .evtPfx_rvar hne hy he hL, fun _ h => h, fun _ h => Or.inl h⟩
  | @evtPfx _ e k ℓᵢ ℓₒ g ℓ' E' L L' hne he _ hown hL ih =>
    obtain ⟨Lk, hk, hup, hdown⟩ := ih hmu htail henv
    refine ⟨fun ℓ => ℓ = ℓᵢ ∨ Lk ℓ, .evtPfx hne he hk hown (fun _ => Iff.rfl), ?_, ?_⟩
    · exact fun ℓ h => ((hL ℓ).mp h).imp id (hup ℓ)
    · exact fun ℓ h => h.elim (fun h => Or.inl ((hL ℓ).mpr (Or.inl h)))
        (fun h => (hdown ℓ h).imp (fun h => (hL ℓ).mpr (Or.inr h)) id)
  | @eps _ ρ ℓᵢ ℓₒ g ℓ' E' L L' hne he _ hown hL ih =>
    obtain ⟨Lk, hk, hup, hdown⟩ := ih hmu htail henv
    refine ⟨fun ℓ => ℓ = ℓᵢ ∨ Lk ℓ, .eps hne he hk hown (fun _ => Iff.rfl), ?_, ?_⟩
    · exact fun ℓ h => ((hL ℓ).mp h).imp id (hup ℓ)
    · exact fun ℓ h => h.elim (fun h => Or.inl ((hL ℓ).mpr (Or.inl h)))
        (fun h => (hdown ℓ h).imp (fun h => (hL ℓ).mpr (Or.inr h)) id)
  | guard _ ih =>
    obtain ⟨L', h', hup, hdown⟩ := ih hmu htail henv
    exact ⟨L', .guard h', hup, hdown⟩
  | @extChoice _ ρ₁ ρ₂ _ _ _ _ _ L₁ L₂ L _ _ hL ih₁ ih₂ =>
    obtain ⟨L₁', h₁', hup₁, hdown₁⟩ := ih₁ hmu htail.1 henv
    obtain ⟨L₂', h₂', hup₂, hdown₂⟩ := ih₂ hmu htail.2 henv
    refine ⟨fun ℓ => L₁' ℓ ∨ L₂' ℓ, .extChoice h₁' h₂' (fun _ => Iff.rfl), ?_, ?_⟩
    · exact fun ℓ h => ((hL ℓ).mp h).imp (hup₁ ℓ) (hup₂ ℓ)
    · exact fun ℓ h => h.elim (fun h => (hdown₁ ℓ h).imp (fun h => (hL ℓ).mpr (Or.inl h)) id)
        (fun h => (hdown₂ ℓ h).imp (fun h => (hL ℓ).mpr (Or.inr h)) id)
  | @seq _ ρ₁ ρ₂ _ _ _ _ _ _ L₁ L₂ L hne hne' h₁ _ hown hexit hL _ ih₂ =>
    subst henv
    obtain ⟨hcl, _, htail₂⟩ := htail
    obtain ⟨L₂', h₂', hup₂, hdown₂⟩ := ih₂ hmu htail₂ rfl
    rw [substProc, substProc_closed_id hcl]
    refine ⟨fun ℓ => L₁ ℓ ∨ L₂' ℓ, .seq hne hne' (h₁.env_any hcl) h₂' hown hexit (fun _ => Iff.rfl),
      ?_, ?_⟩
    · exact fun ℓ h => ((hL ℓ).mp h).imp id (hup₂ ℓ)
    · exact fun ℓ h => h.elim (fun h => Or.inl ((hL ℓ).mpr (Or.inl h)))
        (fun h => (hdown₂ ℓ h).imp (fun h => (hL ℓ).mpr (Or.inr h)) id)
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
      simp only [LoopEnv.bind, ite_true, Option.some.injEq] at hy
      subst hy
      simp only [substProc, beq_self_eq_true, ite_true]
      have hne' : ℓ_h ≠ ℓₒ := by
        cases hmu env with
        | mu hne _ => exact hne
        | eps hne _ _ _ _ => exact hne
      refine ⟨fun ℓ => L₁ ℓ ∨ L_h ℓ, .seq hne hne' (h₁.env_any hcl) (hmu env) hown_h hexit
        (fun _ => Iff.rfl), fun _ h => Or.inl h, fun _ h => h⟩
    · have hz' : ¬ (y == z) := by simpa [beq_iff_eq] using hz
      simp only [substProc, hz']
      simp only [LoopEnv.bind, ite_eq_right (Ne.symm hz)] at hy
      exact ⟨_, .seq_rvar hne hy (h₁.env_any hcl) hexit, fun _ h => h, fun _ h => Or.inl h⟩
  | @mu env₁ z ρ ℓᵢ ℓₒ E L hne hbody ih =>
    subst henv
    by_cases hz : y = z
    · subst hz
      simp only [substProc, beq_self_eq_true, ite_true]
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
  | evtPfx_skip _ hne _ hL => rw [hL]; exact Ne.symm hne
  | evtPfx_rvar hne _ _ hL => rw [hL]; exact Ne.symm hne
  | evtPfx hne _ _ _ hL ih => rw [hL]; rintro (h | h) <;> [exact hne h.symm; exact ih h]
  | eps hne _ _ _ hL ih => rw [hL]; rintro (h | h) <;> [exact hne h.symm; exact ih h]
  | guard _ ih => exact ih
  | extChoice _ _ hL ih₁ ih₂ => rw [hL]; rintro (h | h) <;> [exact ih₁ h; exact ih₂ h]
  | seq _ _ _ _ _ hexit hL _ ih₂ => rw [hL]; rintro (h | h) <;> [exact hexit h; exact ih₂ h]
  | seq_skipL _ _ ih₂ => exact ih₂
  | seq_skipR _ _ ih₁ => exact ih₁
  | seq_rvar _ _ _ hexit => exact hexit
  | mu _ _ ih => exact ih

/-- The start is in the footprint, unless the term is skip-like at its exit. -/
theorem Located.start_mem {G : Ccfg} {env ρ ℓᵢ ℓₒ g E L}
    (h : Located G env ρ ℓᵢ ℓₒ g E L) (hwf : ρ.choicesLead) :
    L ℓᵢ ∨ (ρ.isSkip = true ∧ ℓᵢ = ℓₒ ∧ g = none ∧ E = []) := by
  induction h with
  | skip _ _ hL => exact Or.inl ((hL _).mpr rfl)
  | skip_here _ => exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
  | div _ _ _ _ _ hL => exact Or.inl ((hL _).mpr (Or.inl rfl))
  | rvar _ _ _ hL => exact Or.inl ((hL _).mpr rfl)
  | evtPfx_skip _ _ _ hL => exact Or.inl ((hL _).mpr rfl)
  | evtPfx_rvar _ _ _ hL => exact Or.inl ((hL _).mpr rfl)
  | evtPfx _ _ _ _ hL _ => exact Or.inl ((hL _).mpr (Or.inl rfl))
  | eps _ _ _ _ hL _ => exact Or.inl ((hL _).mpr (Or.inl rfl))
  | @guard _ b ρ _ _ g _ _ _ ih =>
    rcases ih hwf with h | ⟨_, _, hg, _⟩
    · exact Or.inl h
    · cases g <;> simp [pendGuard] at hg
  | @extChoice _ ρ₁ ρ₂ _ _ _ _ _ _ _ _ _ _ hL ih₁ _ =>
    -- A side of a choice leads, so it is not skip-like.
    rcases ih₁ hwf.2.2.1 with h | ⟨hs, -⟩
    · exact Or.inl ((hL _).mpr (Or.inl h))
    · exact absurd hwf.1 (Proc.isSkip_not_leads _ hs)
  | @seq _ ρ₁ ρ₂ _ _ _ _ _ _ _ _ _ hne _ _ _ _ _ hL ih₁ _ =>
    rcases ih₁ hwf.1 with h | ⟨-, h, -⟩
    · exact Or.inl ((hL _).mpr (Or.inl h))
    · exact absurd h hne
  | @seq_skipL _ ρ₁ ρ₂ _ _ _ _ _ hs _ ih₂ =>
    rcases ih₂ hwf.2 with h | ⟨hs₂, h, hg, hE⟩
    · exact Or.inl h
    · exact Or.inr ⟨by simp [Proc.isSkip, hs, hs₂], h, hg, hE⟩
  | @seq_skipR _ ρ₁ ρ₂ _ _ _ _ _ hs _ ih₁ =>
    rcases ih₁ hwf.1 with h | ⟨hs₁, h, hg, hE⟩
    · exact Or.inl h
    · exact Or.inr ⟨by simp [Proc.isSkip, hs, hs₁], h, hg, hE⟩
  | @seq_rvar _ ρ₁ _ _ _ _ _ _ _ hne _ _ _ ih₁ =>
    rcases ih₁ hwf.1 with h | ⟨-, h, -⟩
    · exact Or.inl h
    · exact absurd h hne
  | @mu _ y ρ _ _ _ _ hne _ ih =>
    rcases ih hwf with h | ⟨-, h, -⟩
    · exact Or.inl h
    · exact absurd h hne

end CoreFi
