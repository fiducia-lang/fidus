module

public import CoreFi.Ccfg
public import CoreFi.WellFormed

/-!
# Flattening process terms to the Ccfg

`Proc.flatten` flattens a process term to Ccfg edges, one edge per SOS rule
instance. Guards and structure emit no edge of their own: a guard pends
(`pendGuard`) and is written onto the next edge that fires an event, a tail
variable is a back-edge to its loop head, and a prefix or `;` joins a
skip-like continuation or operand (`Proc.isSkip`). Silent edges, with no event, arise only for a `Skip`, a
variable or a guarded loop entry; under `Proc.eventful` each carries a guard
(`Proc.flatten_silent_guarded`). The equation lemmas restate one case of the
function each, with its side conditions as hypotheses.

`Proc.toCcfg` is the graph of one invocation; MicroKit's entry points as
graphs, and the system they make, are in `Microkit/Graphs.lean`.
-/

@[expose] public section

namespace CoreFi

-- ───────────────────────────────────────────────────────────────────
-- Guards and events
-- ───────────────────────────────────────────────────────────────────

/-- Conjoin a guard onto the pending guard, enclosing guard on the left, as
    `gmerge` does; `none` stays absent so an unguarded edge has the plain
    label. -/
def pendGuard : Option BExpr → BExpr → Option BExpr
  | none,   b => some b
  | some g, b => some (.and g b)

theorem guardHolds_pendGuard {σ : LocalStore} {γ : ChanView} (g : Option BExpr) (b : BExpr) :
    guardHolds σ γ (pendGuard g b) ↔ guardHolds σ γ g ∧ b.eval σ γ = true := by
  cases g <;> simp [pendGuard, guardHolds, BExpr.eval]


/-- The `hang` event of Ω, with an empty block. -/
def hangEvt : Evt := .comp hangName []

-- ───────────────────────────────────────────────────────────────────
-- Skip-like terms
-- ───────────────────────────────────────────────────────────────────

/-- Skip-like: `Skip`, or `;` of skip-likes. Closed, terminated in every
    state, with no step and never a side of a choice (`isSkip_not_leads`); as
    an operand of `;` it flattens to nothing. -/
def Proc.isSkip : Proc → Bool
  | .skip      => true
  | .seq ρ₁ ρ₂ => ρ₁.isSkip && ρ₂.isSkip
  | _          => false

/-- A skip-like term performs no event. -/
theorem Proc.not_acts_of_isSkip : ∀ {ρ : Proc}, ρ.isSkip = true → ¬ ρ.acts
  | .skip, _ => id
  | .seq ρ₁ ρ₂, h => by
      simp only [Proc.isSkip, Bool.and_eq_true] at h
      rintro (h₁ | h₂)
      · exact Proc.not_acts_of_isSkip h.1 h₁
      · exact Proc.not_acts_of_isSkip h.2 h₂
  | .div, h | .rvar _, h | .evtPfx _ _, h | .guard _ _, h | .extChoice _ _, h | .mu _ _, h => by
      simp [Proc.isSkip] at h

theorem Proc.isSkip_closed : ∀ ρ : Proc, ρ.isSkip = true → ρ.closed
  | .skip, _ => trivial
  | .seq ρ₁ ρ₂, h => by
      simp only [isSkip, Bool.and_eq_true] at h
      exact ⟨isSkip_closed ρ₁ h.1, isSkip_closed ρ₂ h.2⟩
  | .div, h | .rvar _, h | .evtPfx _ _, h | .guard _ _, h | .extChoice _ _, h
  | .mu _ _, h => by simp [isSkip] at h

theorem Proc.isSkip_terminated {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView} :
    ∀ ρ : Proc, ρ.isSkip = true → terminated N σ γ ρ
  | .skip, _ => trivial
  | .seq ρ₁ ρ₂, h => by
      simp only [isSkip, Bool.and_eq_true] at h
      exact ⟨isSkip_terminated ρ₁ h.1, isSkip_terminated ρ₂ h.2⟩
  | .div, h | .rvar _, h | .evtPfx _ _, h | .guard _ _, h | .extChoice _ _, h
  | .mu _ _, h => by simp [isSkip] at h

/-- A skip-like term has no step. -/
theorem Proc.isSkip_not_step {env : FnEnv} {N : ChanId → ℕ} :
    ∀ {ρ : Proc}, ρ.isSkip = true → ∀ {σ γ l s'}, ¬ LocalTr env N ⟨ρ, σ, γ⟩ l s'
  | .skip, _, _, _, _, _, h => by cases h
  | .seq ρ₁ ρ₂, hs, _, _, _, _, h => by
      simp only [isSkip, Bool.and_eq_true] at hs
      cases h with
      | seqStep h₁ => exact isSkip_not_step hs.1 h₁
      | seqTerm _ h₂ => exact isSkip_not_step hs.2 h₂
  | .div, h, _, _, _, _, _ | .rvar _, h, _, _, _, _, _ | .evtPfx _ _, h, _, _, _, _, _
  | .guard _ _, h, _, _, _, _, _ | .extChoice _ _, h, _, _, _, _, _
  | .mu _ _, h, _, _, _, _, _ => by simp [isSkip] at h

/-- A skip-like term begins with no event and no guard. -/
theorem Proc.isSkip_not_leads : ∀ ρ : Proc, ρ.isSkip = true → ¬ ρ.leads
  | .skip, _, h => h
  | .seq ρ₁ _, hs, h => by
      simp only [isSkip, Bool.and_eq_true] at hs
      exact isSkip_not_leads ρ₁ hs.1 h
  | .div, h, _ | .rvar _, h, _ | .evtPfx _ _, h, _ | .guard _ _, h, _ | .extChoice _ _, h, _
  | .mu _ _, h, _ => by simp [isSkip] at h

-- ───────────────────────────────────────────────────────────────────
-- The flattening
-- ───────────────────────────────────────────────────────────────────

/-- Loop heads of the enclosing μ-binders. -/
abbrev LoopEnv := Var → Option ℕ

def LoopEnv.bind (env : LoopEnv) (x : Var) (ℓ : ℕ) : LoopEnv :=
  fun y => if y = x then some ℓ else env y

/-- Flatten `ρ` from `ℓᵢ` under pending guard `g`, terminating at `ℓₒ`; `n` is
    the next fresh location. Returns the edges and the new counter. A
    variable with no head in `env` is free and flattens to a stuck non-exit
    location, as in the llts; a well-formed body is closed. -/
def Proc.flatten (env : LoopEnv) : Proc → ℕ → ℕ → Option BExpr → ℕ → List Edge × ℕ
  | .skip, ℓᵢ, ℓₒ, g, n => ([⟨ℓᵢ, g, none, ℓₒ⟩], n)
  | .div, ℓᵢ, _, g, n => ([⟨ℓᵢ, g, some hangEvt, n⟩, ⟨n, none, some hangEvt, n⟩], n + 1)
  | .rvar y, ℓᵢ, _, g, n =>
      match env y with
      | some ℓ_h => ([⟨ℓᵢ, g, none, ℓ_h⟩], n)
      | none     => ([], n)
  | .evtPfx e k, ℓᵢ, ℓₒ, g, n =>
      if k.isSkip then ([⟨ℓᵢ, g, some e, ℓₒ⟩], n)
      else match k with
        | .rvar y =>
            match env y with
            | some ℓ_h => ([⟨ℓᵢ, g, some e, ℓ_h⟩], n)
            | none     => ([⟨ℓᵢ, g, some e, n⟩], n + 1)
        | _ =>
            let r := k.flatten env n ℓₒ none (n + 1)
            (⟨ℓᵢ, g, some e, n⟩ :: r.1, r.2)
  | .guard b ρ, ℓᵢ, ℓₒ, g, n => ρ.flatten env ℓᵢ ℓₒ (pendGuard g b) n
  | .extChoice ρ₁ ρ₂, ℓᵢ, ℓₒ, g, n =>
      let r₁ := ρ₁.flatten env ℓᵢ ℓₒ g n
      let r₂ := ρ₂.flatten env ℓᵢ ℓₒ g r₁.2
      (r₁.1 ++ r₂.1, r₂.2)
  | .seq ρ₁ ρ₂, ℓᵢ, ℓₒ, g, n =>
      if ρ₁.isSkip then ρ₂.flatten env ℓᵢ ℓₒ g n
      else if ρ₂.isSkip then ρ₁.flatten env ℓᵢ ℓₒ g n
      else match ρ₂ with
        | .rvar y =>
            match env y with
            | some ℓ_h => ρ₁.flatten env ℓᵢ ℓ_h g n
            | none     => ρ₁.flatten env ℓᵢ n g (n + 1)
        | _ =>
            let r₁ := ρ₁.flatten env ℓᵢ n g (n + 1)
            let r₂ := ρ₂.flatten env n ℓₒ none r₁.2
            (r₁.1 ++ r₂.1, r₂.2)
  | .mu y ρ, ℓᵢ, ℓₒ, g, n =>
      match g with
      | none   => ρ.flatten (env.bind y ℓᵢ) ℓᵢ ℓₒ none n
      | some _ =>
          let r := ρ.flatten (env.bind y n) n ℓₒ none (n + 1)
          (⟨ℓᵢ, g, none, n⟩ :: r.1, r.2)

-- ───────────────────────────────────────────────────────────────────
-- Equations of the flattening for the generic cases
-- ───────────────────────────────────────────────────────────────────

namespace Proc

/-- `evt → k` for a skip-like continuation: the event edge goes to the exit. -/
theorem flatten_evtPfx_skip (env : LoopEnv) {e : Evt} {k : Proc} {ℓᵢ ℓₒ : ℕ} {g : Option BExpr}
    {n : ℕ} (hs : k.isSkip = true) :
    (Proc.evtPfx e k).flatten env ℓᵢ ℓₒ g n = ([⟨ℓᵢ, g, some e, ℓₒ⟩], n) := by
  simp [flatten, hs]

/-- `evt → X` for a bound variable: the event edge goes to the loop head. -/
theorem flatten_evtPfx_rvar (env : LoopEnv) {e : Evt} {y : Var} {ℓᵢ ℓₒ ℓ_h : ℕ} {g : Option BExpr}
    {n : ℕ} (hy : env y = some ℓ_h) :
    (Proc.evtPfx e (.rvar y)).flatten env ℓᵢ ℓₒ g n = ([⟨ℓᵢ, g, some e, ℓ_h⟩], n) := by
  simp [flatten, isSkip, hy]

theorem flatten_evtPfx_rvar_none (env : LoopEnv) {e : Evt} {y : Var} {ℓᵢ ℓₒ : ℕ} {g : Option BExpr}
    {n : ℕ} (hy : env y = none) :
    (Proc.evtPfx e (.rvar y)).flatten env ℓᵢ ℓₒ g n = ([⟨ℓᵢ, g, some e, n⟩], n + 1) := by
  simp [flatten, isSkip, hy]

/-- `evt → k` for a continuation that is neither skip-like nor a variable. -/
theorem flatten_evtPfx_gen (env : LoopEnv) {e : Evt} {k : Proc} {ℓᵢ ℓₒ : ℕ} {g : Option BExpr}
    {n : ℕ} (hs : k.isSkip = false) (hr : ∀ y, k ≠ .rvar y) :
    (Proc.evtPfx e k).flatten env ℓᵢ ℓₒ g n =
      (⟨ℓᵢ, g, some e, n⟩ :: (k.flatten env n ℓₒ none (n + 1)).1,
        (k.flatten env n ℓₒ none (n + 1)).2) := by
  cases k <;> first | exact absurd rfl (hr _) | (simp [isSkip] at hs; done) | simp [flatten, hs]

/-- The four shapes of `evt → k`, in the order the flattening tests them. -/
theorem evtPfx_cases (env : LoopEnv) (k : Proc) :
    k.isSkip = true ∨
    (k.isSkip = false ∧ ∃ y ℓ_h, k = .rvar y ∧ env y = some ℓ_h) ∨
    (k.isSkip = false ∧ ∃ y, k = .rvar y ∧ env y = none) ∨
    (k.isSkip = false ∧ ∀ y, k ≠ .rvar y) := by
  by_cases hs : k.isSkip = true
  · exact Or.inl hs
  rw [Bool.not_eq_true] at hs
  by_cases hr : ∃ y, k = .rvar y
  · obtain ⟨y, rfl⟩ := hr
    cases hy : env y with
    | some ℓ_h => exact Or.inr (Or.inl ⟨hs, y, ℓ_h, rfl, hy⟩)
    | none => exact Or.inr (Or.inr (Or.inl ⟨hs, y, rfl, hy⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hs, fun y h => hr ⟨y, h⟩⟩))

/-- The five shapes of `P ; Q`, in the order the flattening tests them. -/
theorem seq_cases (env : LoopEnv) (ρ₁ ρ₂ : Proc) :
    ρ₁.isSkip = true ∨ (ρ₁.isSkip = false ∧ ρ₂.isSkip = true) ∨
    (ρ₁.isSkip = false ∧ ρ₂.isSkip = false ∧ ∃ y ℓ_h, ρ₂ = .rvar y ∧ env y = some ℓ_h) ∨
    (ρ₁.isSkip = false ∧ ρ₂.isSkip = false ∧ ∃ y, ρ₂ = .rvar y ∧ env y = none) ∨
    (ρ₁.isSkip = false ∧ ρ₂.isSkip = false ∧ ∀ y, ρ₂ ≠ .rvar y) := by
  by_cases hs₁ : ρ₁.isSkip = true
  · exact Or.inl hs₁
  rw [Bool.not_eq_true] at hs₁
  by_cases hs₂ : ρ₂.isSkip = true
  · exact Or.inr (Or.inl ⟨hs₁, hs₂⟩)
  rw [Bool.not_eq_true] at hs₂
  by_cases hr : ∃ y, ρ₂ = .rvar y
  · obtain ⟨y, rfl⟩ := hr
    cases hy : env y with
    | some ℓ_h => exact Or.inr (Or.inr (Or.inl ⟨hs₁, hs₂, y, ℓ_h, rfl, hy⟩))
    | none => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hs₁, hs₂, y, rfl, hy⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hs₁, hs₂, fun y h => hr ⟨y, h⟩⟩)))

theorem flatten_seq_skipL (env : LoopEnv) {ρ₁ ρ₂ : Proc} {ℓᵢ ℓₒ : ℕ} {g : Option BExpr} {n : ℕ}
    (hs : ρ₁.isSkip = true) :
    (Proc.seq ρ₁ ρ₂).flatten env ℓᵢ ℓₒ g n = ρ₂.flatten env ℓᵢ ℓₒ g n := by
  simp [flatten, hs]

theorem flatten_seq_skipR (env : LoopEnv) {ρ₁ ρ₂ : Proc} {ℓᵢ ℓₒ : ℕ} {g : Option BExpr} {n : ℕ}
    (hs₁ : ρ₁.isSkip = false) (hs₂ : ρ₂.isSkip = true) :
    (Proc.seq ρ₁ ρ₂).flatten env ℓᵢ ℓₒ g n = ρ₁.flatten env ℓᵢ ℓₒ g n := by
  simp [flatten, hs₁, hs₂]

theorem flatten_seq_rvar (env : LoopEnv) {ρ₁ : Proc} {y : Var} {ℓᵢ ℓₒ ℓ_h : ℕ} {g : Option BExpr}
    {n : ℕ} (hs₁ : ρ₁.isSkip = false) (hy : env y = some ℓ_h) :
    (Proc.seq ρ₁ (.rvar y)).flatten env ℓᵢ ℓₒ g n = ρ₁.flatten env ℓᵢ ℓ_h g n := by
  simp [flatten, Proc.isSkip, hs₁, hy]

theorem flatten_seq_rvar_none (env : LoopEnv) {ρ₁ : Proc} {y : Var} {ℓᵢ ℓₒ : ℕ} {g : Option BExpr}
    {n : ℕ} (hs₁ : ρ₁.isSkip = false) (hy : env y = none) :
    (Proc.seq ρ₁ (.rvar y)).flatten env ℓᵢ ℓₒ g n = ρ₁.flatten env ℓᵢ n g (n + 1) := by
  simp [flatten, Proc.isSkip, hs₁, hy]

/-- `P ; Q` with neither operand skip-like and `Q` not a variable. -/
theorem flatten_seq_gen (env : LoopEnv) {ρ₁ ρ₂ : Proc} {ℓᵢ ℓₒ : ℕ} {g : Option BExpr} {n : ℕ}
    (hs₁ : ρ₁.isSkip = false) (hs₂ : ρ₂.isSkip = false) (hr : ∀ y, ρ₂ ≠ .rvar y) :
    (Proc.seq ρ₁ ρ₂).flatten env ℓᵢ ℓₒ g n =
      ((ρ₁.flatten env ℓᵢ n g (n + 1)).1 ++
          (ρ₂.flatten env n ℓₒ none (ρ₁.flatten env ℓᵢ n g (n + 1)).2).1,
        (ρ₂.flatten env n ℓₒ none (ρ₁.flatten env ℓᵢ n g (n + 1)).2).2) := by
  cases ρ₂ <;> first | exact absurd rfl (hr _) | simp [flatten, hs₁, hs₂]

end Proc

-- ───────────────────────────────────────────────────────────────────
-- Silent edges carry a guard
-- ───────────────────────────────────────────────────────────────────

/-- `eventful gd ρ`, with `gd` saying whether a guard is pending: the
    flattening of `ρ` emits no unguarded silent edge. A bare `Skip` or variable
    needs a pending guard unless a join absorbs it, as the continuation of a
    prefix or an operand of `;`. -/
def Proc.eventful : Bool → Proc → Prop
  | gd, .skip                      => gd = true
  | gd, .rvar _                    => gd = true
  | _,  .div                       => True
  | _,  .evtPfx _ k                => k.isSkip = true ∨ (∃ y, k = .rvar y) ∨ k.eventful false
  | _,  .guard _ ρ                 => ρ.eventful true
  | gd, .extChoice ρ₁ ρ₂           => ρ₁.eventful gd ∧ ρ₂.eventful gd
  | gd, .seq ρ₁ ρ₂                 =>
      if ρ₁.isSkip then ρ₂.eventful gd
      else if ρ₂.isSkip then ρ₁.eventful gd
      else ρ₁.eventful gd ∧ ((∃ y, ρ₂ = .rvar y) ∨ ρ₂.eventful false)
  | _,  .mu _ ρ                    => ρ.eventful false

/-- **Every silent edge carries a guard**: a `Skip` under a guard (what fic
    desugars a `default Skip` to), or the entry of a guarded loop. -/
theorem Proc.flatten_silent_guarded (env : LoopEnv) :
    ∀ (ρ : Proc) (ℓᵢ ℓₒ : ℕ) (g : Option BExpr) (n : ℕ), ρ.eventful g.isSome →
      ∀ e ∈ (ρ.flatten env ℓᵢ ℓₒ g n).1, e.evt = none → e.guard ≠ none
  | .skip, ℓᵢ, ℓₒ, g, n, hevt, e, he, _ => by
      simp only [flatten, List.mem_singleton] at he; subst he
      cases g <;> simp_all [eventful]
  | .rvar y, ℓᵢ, ℓₒ, g, n, hevt, e, he, _ => by
      simp only [flatten] at he
      split at he
      · simp only [List.mem_singleton] at he; subst he
        cases g <;> simp_all [eventful]
      · simp at he
  | .div, ℓᵢ, ℓₒ, g, n, _, e, he, hevt => by
      simp only [flatten, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp at hevt
  | .evtPfx evt k, ℓᵢ, ℓₒ, g, n, hevt, e, he, hnone => by
      rcases Proc.evtPfx_cases env k with hs | ⟨hs, y, ℓ_h, rfl, hy⟩ | ⟨hs, y, rfl, hy⟩ | ⟨hs, hr⟩
      · rw [Proc.flatten_evtPfx_skip env hs] at he
        simp only [List.mem_singleton] at he; subst he; simp at hnone
      · rw [Proc.flatten_evtPfx_rvar env hy] at he
        simp only [List.mem_singleton] at he; subst he; simp at hnone
      · rw [Proc.flatten_evtPfx_rvar_none env hy] at he
        simp only [List.mem_singleton] at he; subst he; simp at hnone
      · have hk : k.eventful false := by
          rcases hevt with h | ⟨y, h⟩ | hk
          · rw [hs] at h; cases h
          · exact absurd h (hr y)
          · exact hk
        rw [Proc.flatten_evtPfx_gen env hs hr] at he
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · simp at hnone
        · exact Proc.flatten_silent_guarded env k n ℓₒ none (n + 1) hk e he hnone
  | .guard b ρ, ℓᵢ, ℓₒ, g, n, hevt, e, he, hnone =>
      Proc.flatten_silent_guarded env ρ ℓᵢ ℓₒ (pendGuard g b) n (by cases g <;> exact hevt) e he hnone
  | .extChoice ρ₁ ρ₂, ℓᵢ, ℓₒ, g, n, hevt, e, he, hnone => by
      simp only [flatten, List.mem_append] at he
      rcases he with he | he
      · exact Proc.flatten_silent_guarded env ρ₁ ℓᵢ ℓₒ g n hevt.1 e he hnone
      · exact Proc.flatten_silent_guarded env ρ₂ ℓᵢ ℓₒ g _ hevt.2 e he hnone
  | .seq ρ₁ ρ₂, ℓᵢ, ℓₒ, g, n, hevt, e, he, hnone => by
      rcases Proc.seq_cases env ρ₁ ρ₂ with hs₁ | ⟨hs₁, hs₂⟩ | ⟨hs₁, hs₂, y, ℓ_h, rfl, hy⟩
        | ⟨hs₁, hs₂, y, rfl, hy⟩ | ⟨hs₁, hs₂, hr⟩
      · rw [Proc.flatten_seq_skipL env hs₁] at he
        simp only [eventful, hs₁, ite_true] at hevt
        exact Proc.flatten_silent_guarded env ρ₂ ℓᵢ ℓₒ g n hevt e he hnone
      · rw [Proc.flatten_seq_skipR env hs₁ hs₂] at he
        simp only [eventful, hs₁, hs₂, Bool.false_eq_true, ite_false, ite_true] at hevt
        exact Proc.flatten_silent_guarded env ρ₁ ℓᵢ ℓₒ g n hevt e he hnone
      · rw [Proc.flatten_seq_rvar env hs₁ hy] at he
        simp only [eventful, hs₁, hs₂, Bool.false_eq_true, ite_false] at hevt
        exact Proc.flatten_silent_guarded env ρ₁ ℓᵢ ℓ_h g n hevt.1 e he hnone
      · rw [Proc.flatten_seq_rvar_none env hs₁ hy] at he
        simp only [eventful, hs₁, hs₂, Bool.false_eq_true, ite_false] at hevt
        exact Proc.flatten_silent_guarded env ρ₁ ℓᵢ n g (n + 1) hevt.1 e he hnone
      · rw [Proc.flatten_seq_gen env hs₁ hs₂ hr] at he
        simp only [eventful, hs₁, hs₂, Bool.false_eq_true, ite_false] at hevt
        simp only [List.mem_append] at he
        rcases he with he | he
        · exact Proc.flatten_silent_guarded env ρ₁ ℓᵢ n g (n + 1) hevt.1 e he hnone
        · exact Proc.flatten_silent_guarded env ρ₂ n ℓₒ none _
            (hevt.2.resolve_left (fun ⟨y, h⟩ => hr y h)) e he hnone
  | .mu y ρ, ℓᵢ, ℓₒ, g, n, hevt, e, he, hnone => by
      cases g with
      | none => exact Proc.flatten_silent_guarded _ ρ ℓᵢ ℓₒ none n hevt e he hnone
      | some g =>
        simp only [flatten, List.mem_cons] at he
        rcases he with rfl | he
        · simp
        · exact Proc.flatten_silent_guarded _ ρ n ℓₒ none (n + 1) hevt e he hnone

-- ───────────────────────────────────────────────────────────────────
-- The graph of one invocation
-- ───────────────────────────────────────────────────────────────────

/-- The graph of one invocation of a term: head `0`, exit `1`, fresh
    from `2`. -/
def Proc.toCcfg (ρ : Proc) : Ccfg :=
  let r := ρ.flatten (fun _ => none) 0 1 none 2
  { init := 0, exits := {1}, edges := r.1 }


-- ───────────────────────────────────────────────────────────────────
-- Examples
-- ───────────────────────────────────────────────────────────────────

section Examples

/-- `μX. c?x → a → X`: two locations, a two-edge cycle. -/
example :
    (Proc.mu "X" (.evtPfx (.recv ⟨0⟩ 0) (.evtPfx (.comp "a" []) (.rvar "X")))).toCcfg.edges =
      [⟨0, none, some (.recv ⟨0⟩ 0), 2⟩, ⟨2, none, some (.comp "a" []), 0⟩] := by
  decide

/-- `a → (Skip ; Skip)`: a skip-like continuation is joined like a literal
    `Skip`; the graph is that of `a → Skip`. -/
example :
    (Proc.evtPfx (.comp "a" []) (.seq .skip .skip)).toCcfg.edges =
      [⟨0, none, some (.comp "a" []), 1⟩] := by
  decide

/-- `μX. a → (b → Skip ; X)`: the tail `X` joins the exit of `b → Skip` to
    the head; the graph is that of `μX. a → b → X`. -/
example :
    (Proc.mu "X" (.evtPfx (.comp "a" [])
      (.seq (.evtPfx (.comp "b" []) .skip) (.rvar "X")))).toCcfg.edges =
      [⟨0, none, some (.comp "a" []), 2⟩, ⟨2, none, some (.comp "b" []), 0⟩] := by
  decide

/-- fic's diode (`demo/datadiode/dd.fi`): `o2d?f -> forward -> d2i!f`, the
    frame received into slot 0 and sent on. A full `d2i` loses it. -/
example :
    let o2d : ChanId := ⟨0⟩
    let d2i : ChanId := ⟨1⟩
    (Proc.evtPfx (.recv o2d 0)
      (.evtPfx (.comp "forward" []) (.evtPfx (.send d2i (.var 0)) .skip))).toCcfg.edges =
      [⟨0, none, some (.recv o2d 0), 2⟩,
       ⟨2, none, some (.comp "forward" []), 3⟩,
       ⟨3, none, some (.send d2i (.var 0)), 1⟩] := by
  decide

/-- A loop in the shape of fic's `Drain` (`demo/datadiode/eth_outer.fi`):
    `poll -> Skip;` then a choice whose branch `[b] Drain()` recurses behind a
    guard alone. The event on the left of `;` guards it (`Proc.recGuarded`). -/
example :
    (Proc.mu "D" (.seq (.evtPfx (.comp "poll" []) .skip)
      (.extChoice (.guard (.eq (.var 1) (.const "1")) (.rvar "D"))
        (.guard (.not (.eq (.var 1) (.const "1"))) .skip)))).grammatical := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Proc.closed, Proc.allMuGuarded, Proc.recGuarded, Proc.acts, Proc.musClosed,
      Proc.closedUnder, Proc.tailRec]

/-- A receive into a loop whose guarded branches forward or drop, and exit
    when neither guard holds (fic's `default Skip`, desugared). The guards
    read the store: slots 1 and 2. -/
example :
    let o2d : ChanId := ⟨0⟩
    let d2i : ChanId := ⟨1⟩
    let hm  : BExpr := .eq (.var 1) (.const "1")
    let full : BExpr := .eq (.var 2) (.const "1")
    let drain : Proc := .mu "D" (.extChoice
        (.extChoice
          (.guard (.and hm (.not full))
            (.evtPfx (.comp "fwd" []) (.evtPfx (.send d2i (.var 0))
              (.evtPfx (.comp "next" []) (.rvar "D")))))
          (.guard (.and hm full) (.evtPfx (.comp "drop" []) .skip)))
        (.guard (.not (.or (.and hm (.not full)) (.and hm full))) .skip))
    let body : Proc := .evtPfx (.recv o2d 0) drain
    body.toCcfg.edges =
      [⟨0, none, some (.recv o2d 0), 2⟩,
       ⟨2, some (.and hm (.not full)), some (.comp "fwd" []), 3⟩,
       ⟨3, none, some (.send d2i (.var 0)), 4⟩,
       ⟨4, none, some (.comp "next" []), 2⟩,
       ⟨2, some (.and hm full), some (.comp "drop" []), 1⟩,
       ⟨2, some (.not (.or (.and hm (.not full)) (.and hm full))), none, 1⟩] := by
  decide

end Examples

end CoreFi
