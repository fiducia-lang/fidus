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
(`Proc.flatten_silent_guarded`). Proofs about the flattening go by functional
induction on it (`fun_induction Proc.flatten`), one case per equation.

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
theorem Proc.flatten_silent_guarded (env : LoopEnv) (ρ : Proc) (ℓᵢ ℓₒ : ℕ) (g : Option BExpr) (n : ℕ) :
    ρ.eventful g.isSome → ∀ e ∈ (ρ.flatten env ℓᵢ ℓₒ g n).1, e.evt = none → e.guard ≠ none := by
  fun_induction Proc.flatten env ρ ℓᵢ ℓₒ g n
  all_goals
    try simp +zetaDelta only at *
    intro hevt e he hnone
    try simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
  case case1 | case3 => subst he; intro hg; simp_all [eventful]
  case case2 => rcases he with rfl | rfl <;> simp at hnone
  case case8 =>
    rename_i hs hr ih
    rcases he with rfl | he
    · simp at hnone
    · exact ih ((hevt.resolve_left hs).resolve_left fun ⟨y, h⟩ => hr y h) e he hnone
  case case9 => rename_i g _ ih; exact ih (by cases g <;> exact hevt) e he hnone
  case case10 => rename_i ih₁ ih₂; exact he.elim (ih₁ hevt.1 e · hnone) (ih₂ hevt.2 e · hnone)
  case case11 => rename_i hs₁ ih; simp only [eventful, hs₁, ite_true] at hevt; exact ih hevt e he hnone
  case case12 =>
    rename_i hs₁ hs₂ ih
    simp only [eventful, hs₁, hs₂, ite_true] at hevt
    exact ih hevt e he hnone
  case case13 =>
    rename_i hs₁ _ _ _ _ ih
    simp [eventful, hs₁, Proc.isSkip] at hevt
    exact ih hevt e he hnone
  case case14 =>
    rename_i hs₁ _ _ _ ih
    simp [eventful, hs₁, Proc.isSkip] at hevt
    exact ih hevt e he hnone
  case case15 =>
    rename_i hs₁ hs₂ _ hr ih₁ ih₂
    simp only [eventful, hs₁, hs₂] at hevt
    exact he.elim (ih₁ hevt.1 e · hnone) (ih₂ (hevt.2.resolve_left fun ⟨y, h⟩ => hr y h) e · hnone)
  case case16 => rename_i ih; exact ih hevt e he hnone
  case case17 =>
    rename_i ih
    rcases he with rfl | he
    · simp
    · exact ih hevt e he hnone
  all_goals (subst he; simp at hnone)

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
