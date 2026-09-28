import CoreFi.Ccfg
import CoreFi.WellFormed

/-!
# Lowering process terms to the Ccfg

The paper's Table "The Ccfg and the lowering of process terms into it", as a
function `Proc.lower`, and the grammatical fragment it is exact for.

## The fragment

* **Tail recursion** (`Proc.tailRec`): a recursion variable never occurs
  inside the left operand of `;`. A self-reference in tail position is a
  back-edge to the loop head; one in non-tail position, as in
  `μX. (a → (X ; c → Skip) □ b → Skip)`, matches `a`s with `c`s and needs a
  stack — no finite graph represents it. Together with `recGuarded` this
  makes every loop a cycle of the graph carrying an event.
* **No receive directly under a default** (`Proc.defaultRecvFree`): the
  fallthrough of `(P □ Q) default R` is lowered to the pure guard
  `¬(b_P ∨ b_Q)` over the ⊤-convention branch guards, which agrees with
  Ext-Default's negative premises exactly when every branch is enabled
  whenever its guard holds — true of computation and async-send heads, not
  of a receive on an empty buffer (sync heads are already excluded by Wf3's
  sync clause).

## The lowering

`lower env ρ ℓᵢ ℓₒ g n` lowers `ρ` from location `ℓᵢ` with pending guard `g`
so that termination of `ρ` reaches `ℓₒ`; `env` maps the enclosing loop
variables to their heads and `n` is the next fresh location. It returns the
edges and the new counter.

| Term | Edges |
|------|-------------|
| `evt → P` | `(g, evt, ℓ')` where `ℓ'` is `ℓₒ` if `P = Skip`, the head of `X` if `P = X`, fresh otherwise; then `P` from `ℓ'` |
| `[b] P` | `P` under pending `g ∧ b` |
| `P □ Q` | both from `ℓᵢ` under `g` |
| `(P □ Q) default R` | branches as above; `(¬(b_P ∨ b_Q), ⊥, ℓ_d)` and `R` from `ℓ_d` under `g` (straight to `ℓₒ` when `R = Skip`) |
| `P ; Q` | `P` to a fresh `ℓₘ`, `Q` from `ℓₘ`; joined when an operand is skip-like or `Q` is a loop variable: `Skip ; Q` is `Q` from `ℓᵢ`, `P ; Skip` is `P` to `ℓₒ`, `P ; X` is `P` to the head of `X` |
| `μX. P` | `P` with `X ↦ ℓᵢ`; under a pending guard, `(g, ⊥, ℓ_h)` first and `X ↦ ℓ_h`, so the guard is checked once |
| `X` | `(g, ⊥, head of X)` |
| `Skip` | `(g, ⊥, ℓₒ)`; as an operand of `;` it lowers to nothing (see `P ; Q`) |
| `Ω` | `(g, hang, ℓ_h)` to a fresh `ℓ_h` with a `hang` self-loop: Ω after its first event is Ω alone, not the choice it was offered in |

The joins keep a silent edge from standing for nothing: a `Skip` that is
an operand of `;` identifies its entry with its exit, and a tail `X` after
`P` makes `P`'s exit the loop head, so every silent edge left carries the
guard it consumes.

A pending guard is the pending guard of the *enclosing* term, conjoined
outermost-first as `gmerge` does. An event-less edge consumes it; the llts
keeps such a guard in the label of the next event (`[g]·ℓ` through Seq-Term),
so the interpretation agrees with the llts on events and effects, and on
labels up to the guard annotation — the labels the glts observes
(`liftLabel`). The default fallthrough is an event-less edge of its own
rather than a guard conjoined onto the arm, so the arm's edges carry
the developer's guards only.

`PDDecl.notifiedCcfg` and `PDDecl.initCcfg` are the two entry-point graphs.
-/

namespace CoreFi

-- ───────────────────────────────────────────────────────────────────
-- The fragment
-- ───────────────────────────────────────────────────────────────────

/-- Every recursion variable is in tail position: none inside the left
    operand of a `;`. -/
def Proc.tailRec : Proc → Prop
  | .skip | .div | .rvar _       => True
  | .evtPfx _ k                  => k.tailRec
  | .guard _ ρ                   => ρ.tailRec
  | .extChoice ρ₁ ρ₂             => ρ₁.tailRec ∧ ρ₂.tailRec
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  => ρ₁.tailRec ∧ ρ₂.tailRec ∧ ρ_d.tailRec
  | .seq ρ₁ ρ₂                   => ρ₁.closed ∧ ρ₁.tailRec ∧ ρ₂.tailRec
  | .mu _ ρ                      => ρ.tailRec

/-- No branch directly under a `default` heads a receive. -/
def Proc.defaultRecvFree : Proc → Prop
  | .skip | .div | .rvar _       => True
  | .evtPfx _ k                  => k.defaultRecvFree
  | .guard _ ρ                   => ρ.defaultRecvFree
  | .extChoice ρ₁ ρ₂             => ρ₁.defaultRecvFree ∧ ρ₂.defaultRecvFree
  | .extChoiceDefault ρ₁ ρ₂ ρ_d  =>
      (∀ pr ∈ branchesOf ρ₁ ++ branchesOf ρ₂, ∀ c, evtHead pr.2 ≠ some (.recv c)) ∧
      ρ₁.defaultRecvFree ∧ ρ₂.defaultRecvFree ∧ ρ_d.defaultRecvFree
  | .seq ρ₁ ρ₂                   => ρ₁.defaultRecvFree ∧ ρ₂.defaultRecvFree
  | .mu _ ρ                      => ρ.defaultRecvFree

/-- The lowerable fragment. -/
structure Proc.Lowerable (ρ : Proc) : Prop where
  tailRec         : ρ.tailRec
  defaultRecvFree : ρ.defaultRecvFree

-- ───────────────────────────────────────────────────────────────────
-- Guards
-- ───────────────────────────────────────────────────────────────────

/-- Conjoin a guard onto a pending guard, enclosing guard first (`gmerge`). -/
def pendGuard : Option BExpr → BExpr → Option BExpr
  | none,   b => some b
  | some g, b => some (.and g b)

/-- The fallthrough guard of a default choice: `¬(b₁ ∨ … ∨ bₙ)` over the
    ⊤-convention branch guards (`branchesOf`). -/
def defaultGuard (bs : List (BExpr × Proc)) : BExpr :=
  .not (bs.foldr (fun p acc => .or p.1 acc) .ff)

/-- The designated `hang` event of Ω (rule Div): an empty block. -/
def hangEvt : Evt := .comp "hang" []

-- ───────────────────────────────────────────────────────────────────
-- The lowering
-- ───────────────────────────────────────────────────────────────────

/-- Skip-like: `Skip`, or `;` of skip-likes. Such a term has no event and is
    terminated; as an operand of `;` it lowers to nothing. -/
def Proc.isSkip : Proc → Bool
  | .skip      => true
  | .seq ρ₁ ρ₂ => ρ₁.isSkip && ρ₂.isSkip
  | _          => false

theorem Proc.isSkip_closed : ∀ ρ : Proc, ρ.isSkip = true → ρ.closed
  | .skip, _ => trivial
  | .seq ρ₁ ρ₂, h => by
      simp only [isSkip, Bool.and_eq_true] at h
      exact ⟨isSkip_closed ρ₁ h.1, isSkip_closed ρ₂ h.2⟩
  | .div, h | .rvar _, h | .evtPfx _ _, h | .guard _ _, h | .extChoice _ _, h
  | .extChoiceDefault _ _ _, h | .mu _ _, h => by simp [isSkip] at h

theorem Proc.isSkip_terminated {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView} :
    ∀ ρ : Proc, ρ.isSkip = true → terminated N σ γ ρ
  | .skip, _ => trivial
  | .seq ρ₁ ρ₂, h => by
      simp only [isSkip, Bool.and_eq_true] at h
      exact ⟨isSkip_terminated ρ₁ h.1, isSkip_terminated ρ₂ h.2⟩
  | .div, h | .rvar _, h | .evtPfx _ _, h | .guard _ _, h | .extChoice _ _, h
  | .extChoiceDefault _ _ _, h | .mu _ _, h => by simp [isSkip] at h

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
  | .extChoiceDefault _ _ _, h, _, _, _, _, _ | .mu _ _, h, _, _, _, _, _ => by simp [isSkip] at h

theorem Proc.isSkip_not_branchWf : ∀ ρ : Proc, ρ.isSkip = true → ¬ branchWf ρ
  | .skip, _, h => h
  | .seq _ _, _, h => h
  | .div, h, _ | .rvar _, h, _ | .evtPfx _ _, h, _ | .guard _ _, h, _ | .extChoice _ _, h, _
  | .extChoiceDefault _ _ _, h, _ | .mu _ _, h, _ => by simp [isSkip] at h

/-- Loop heads of the enclosing μ-binders. -/
abbrev LoopEnv := Var → Option ℕ

def LoopEnv.bind (env : LoopEnv) (x : Var) (ℓ : ℕ) : LoopEnv :=
  fun y => if y = x then some ℓ else env y

/-- Lower `ρ` from `ℓᵢ` under pending guard `g`, terminating at `ℓₒ`; `n` is
    the next fresh location. Returns the edges and the new counter. -/
def Proc.lower (env : LoopEnv) : Proc → ℕ → ℕ → Option BExpr → ℕ → List Edge × ℕ
  | .skip, ℓᵢ, ℓₒ, g, n => ([⟨ℓᵢ, g, none, ℓₒ⟩], n)
  | .div, ℓᵢ, _, g, n => ([⟨ℓᵢ, g, some hangEvt, n⟩, ⟨n, none, some hangEvt, n⟩], n + 1)
  | .rvar y, ℓᵢ, _, g, n =>
      match env y with
      | some ℓ_h => ([⟨ℓᵢ, g, none, ℓ_h⟩], n)
      | none     => ([], n)
  | .evtPfx e .skip, ℓᵢ, ℓₒ, g, n => ([⟨ℓᵢ, g, some e, ℓₒ⟩], n)
  | .evtPfx e (.rvar y), ℓᵢ, _, g, n =>
      match env y with
      | some ℓ_h => ([⟨ℓᵢ, g, some e, ℓ_h⟩], n)
      | none     => ([⟨ℓᵢ, g, some e, n⟩], n + 1)
  | .evtPfx e k, ℓᵢ, ℓₒ, g, n =>
      let r := k.lower env n ℓₒ none (n + 1)
      (⟨ℓᵢ, g, some e, n⟩ :: r.1, r.2)
  | .guard b ρ, ℓᵢ, ℓₒ, g, n => ρ.lower env ℓᵢ ℓₒ (pendGuard g b) n
  | .extChoice ρ₁ ρ₂, ℓᵢ, ℓₒ, g, n =>
      let r₁ := ρ₁.lower env ℓᵢ ℓₒ g n
      let r₂ := ρ₂.lower env ℓᵢ ℓₒ g r₁.2
      (r₁.1 ++ r₂.1, r₂.2)
  | .extChoiceDefault ρ₁ ρ₂ .skip, ℓᵢ, ℓₒ, g, n =>
      let r₁ := ρ₁.lower env ℓᵢ ℓₒ g n
      let r₂ := ρ₂.lower env ℓᵢ ℓₒ g r₁.2
      let d := defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂)
      (r₁.1 ++ r₂.1 ++ [⟨ℓᵢ, pendGuard g d, none, ℓₒ⟩], r₂.2)
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, ℓᵢ, ℓₒ, g, n =>
      let r₁ := ρ₁.lower env ℓᵢ ℓₒ g n
      let r₂ := ρ₂.lower env ℓᵢ ℓₒ g r₁.2
      let d := defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂)
      let r_d := ρ_d.lower env r₂.2 ℓₒ g (r₂.2 + 1)
      (r₁.1 ++ r₂.1 ++ ⟨ℓᵢ, some d, none, r₂.2⟩ :: r_d.1, r_d.2)
  | .seq ρ₁ ρ₂, ℓᵢ, ℓₒ, g, n =>
      if ρ₁.isSkip then ρ₂.lower env ℓᵢ ℓₒ g n
      else if ρ₂.isSkip then ρ₁.lower env ℓᵢ ℓₒ g n
      else match ρ₂ with
        | .rvar y =>
            match env y with
            | some ℓ_h => ρ₁.lower env ℓᵢ ℓ_h g n
            | none     => ρ₁.lower env ℓᵢ n g (n + 1)
        | _ =>
            let r₁ := ρ₁.lower env ℓᵢ n g (n + 1)
            let r₂ := ρ₂.lower env n ℓₒ none r₁.2
            (r₁.1 ++ r₂.1, r₂.2)
  | .mu y ρ, ℓᵢ, ℓₒ, g, n =>
      match g with
      | none   => ρ.lower (env.bind y ℓᵢ) ℓᵢ ℓₒ none n
      | some _ =>
          let r := ρ.lower (env.bind y n) n ℓₒ none (n + 1)
          (⟨ℓᵢ, g, none, n⟩ :: r.1, r.2)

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

/-- The five shapes of `P ; Q`, in the order the lowering tests them. -/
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

theorem lower_seq_skipL (env : LoopEnv) {ρ₁ ρ₂ : Proc} {ℓᵢ ℓₒ : ℕ} {g : Option BExpr} {n : ℕ}
    (hs : ρ₁.isSkip = true) :
    (Proc.seq ρ₁ ρ₂).lower env ℓᵢ ℓₒ g n = ρ₂.lower env ℓᵢ ℓₒ g n := by
  simp [lower, hs]

theorem lower_seq_skipR (env : LoopEnv) {ρ₁ ρ₂ : Proc} {ℓᵢ ℓₒ : ℕ} {g : Option BExpr} {n : ℕ}
    (hs₁ : ρ₁.isSkip = false) (hs₂ : ρ₂.isSkip = true) :
    (Proc.seq ρ₁ ρ₂).lower env ℓᵢ ℓₒ g n = ρ₁.lower env ℓᵢ ℓₒ g n := by
  simp [lower, hs₁, hs₂]

theorem lower_seq_rvar (env : LoopEnv) {ρ₁ : Proc} {y : Var} {ℓᵢ ℓₒ ℓ_h : ℕ} {g : Option BExpr}
    {n : ℕ} (hs₁ : ρ₁.isSkip = false) (hy : env y = some ℓ_h) :
    (Proc.seq ρ₁ (.rvar y)).lower env ℓᵢ ℓₒ g n = ρ₁.lower env ℓᵢ ℓ_h g n := by
  simp [lower, Proc.isSkip, hs₁, hy]

theorem lower_seq_rvar_none (env : LoopEnv) {ρ₁ : Proc} {y : Var} {ℓᵢ ℓₒ : ℕ} {g : Option BExpr}
    {n : ℕ} (hs₁ : ρ₁.isSkip = false) (hy : env y = none) :
    (Proc.seq ρ₁ (.rvar y)).lower env ℓᵢ ℓₒ g n = ρ₁.lower env ℓᵢ n g (n + 1) := by
  simp [lower, Proc.isSkip, hs₁, hy]

/-- `P ; Q` with neither operand skip-like and `Q` not a variable. -/
theorem lower_seq_gen (env : LoopEnv) {ρ₁ ρ₂ : Proc} {ℓᵢ ℓₒ : ℕ} {g : Option BExpr} {n : ℕ}
    (hs₁ : ρ₁.isSkip = false) (hs₂ : ρ₂.isSkip = false) (hr : ∀ y, ρ₂ ≠ .rvar y) :
    (Proc.seq ρ₁ ρ₂).lower env ℓᵢ ℓₒ g n =
      ((ρ₁.lower env ℓᵢ n g (n + 1)).1 ++
          (ρ₂.lower env n ℓₒ none (ρ₁.lower env ℓᵢ n g (n + 1)).2).1,
        (ρ₂.lower env n ℓₒ none (ρ₁.lower env ℓᵢ n g (n + 1)).2).2) := by
  cases ρ₂ <;> first | exact absurd rfl (hr _) | simp [lower, hs₁, hs₂]

end Proc

-- ───────────────────────────────────────────────────────────────────
-- Silent edges carry a guard
-- ───────────────────────────────────────────────────────────────────

/-- `eventful gd ρ`: lowering `ρ` with a pending guard iff `gd` emits no
    silent edge without a guard. A bare `Skip` or variable needs a pending
    guard to consume, unless it is joined: the continuation of a prefix, or
    an operand of `;`. -/
def Proc.eventful : Bool → Proc → Prop
  | gd, .skip                      => gd = true
  | gd, .rvar _                    => gd = true
  | _,  .div                       => True
  | _,  .evtPfx _ k                => k = .skip ∨ (∃ y, k = .rvar y) ∨ k.eventful false
  | _,  .guard _ ρ                 => ρ.eventful true
  | gd, .extChoice ρ₁ ρ₂           => ρ₁.eventful gd ∧ ρ₂.eventful gd
  | gd, .extChoiceDefault ρ₁ ρ₂ ρ_d =>
      ρ₁.eventful gd ∧ ρ₂.eventful gd ∧ (ρ_d = .skip ∨ ρ_d.eventful gd)
  | gd, .seq ρ₁ ρ₂                 =>
      if ρ₁.isSkip then ρ₂.eventful gd
      else if ρ₂.isSkip then ρ₁.eventful gd
      else ρ₁.eventful gd ∧ ((∃ y, ρ₂ = .rvar y) ∨ ρ₂.eventful false)
  | _,  .mu _ ρ                    => ρ.eventful false

/-- **Every silent edge carries a guard**: the guard of a `Skip`, the
    fallthrough of a `default`, or the entry of a guarded loop, each a folded
    premise of the llts. -/
theorem Proc.lower_silent_guarded (env : LoopEnv) :
    ∀ (ρ : Proc) (ℓᵢ ℓₒ : ℕ) (g : Option BExpr) (n : ℕ), ρ.eventful g.isSome →
      ∀ e ∈ (ρ.lower env ℓᵢ ℓₒ g n).1, e.evt = none → e.guard ≠ none
  | .skip, ℓᵢ, ℓₒ, g, n, hev, e, he, _ => by
      simp only [lower, List.mem_singleton] at he; subst he
      cases g <;> simp_all [eventful]
  | .rvar y, ℓᵢ, ℓₒ, g, n, hev, e, he, _ => by
      simp only [lower] at he
      split at he
      · simp only [List.mem_singleton] at he; subst he
        cases g <;> simp_all [eventful]
      · simp at he
  | .div, ℓᵢ, ℓₒ, g, n, _, e, he, hev => by
      simp only [lower, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp at hev
  | .evtPfx ev k, ℓᵢ, ℓₒ, g, n, hev, e, he, hnone => by
      rcases hev with rfl | ⟨y, rfl⟩ | hk
      · simp only [lower, List.mem_singleton] at he; subst he; simp at hnone
      · simp only [lower] at he
        split at he <;> simp only [List.mem_singleton] at he <;> subst he <;> simp at hnone
      · by_cases hs : k = .skip
        · subst hs; simp only [lower, List.mem_singleton] at he; subst he; simp at hnone
        by_cases hr : ∃ y, k = .rvar y
        · obtain ⟨y, rfl⟩ := hr
          simp only [lower] at he
          split at he <;> simp only [List.mem_singleton] at he <;> subst he <;> simp at hnone
        rw [Proc.lower_evtPfx_gen env hs (fun y h => hr ⟨y, h⟩)] at he
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · simp at hnone
        · exact Proc.lower_silent_guarded env k n ℓₒ none (n + 1) hk e he hnone
  | .guard b ρ, ℓᵢ, ℓₒ, g, n, hev, e, he, hnone =>
      Proc.lower_silent_guarded env ρ ℓᵢ ℓₒ (pendGuard g b) n (by cases g <;> exact hev) e he hnone
  | .extChoice ρ₁ ρ₂, ℓᵢ, ℓₒ, g, n, hev, e, he, hnone => by
      simp only [lower, List.mem_append] at he
      rcases he with he | he
      · exact Proc.lower_silent_guarded env ρ₁ ℓᵢ ℓₒ g n hev.1 e he hnone
      · exact Proc.lower_silent_guarded env ρ₂ ℓᵢ ℓₒ g _ hev.2 e he hnone
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, ℓᵢ, ℓₒ, g, n, hev, e, he, hnone => by
      obtain ⟨h₁, h₂, hd⟩ := hev
      by_cases hs : ρ_d = .skip
      · subst hs
        simp only [lower, List.mem_append, List.mem_singleton] at he
        rcases he with (he | he) | rfl
        · exact Proc.lower_silent_guarded env ρ₁ ℓᵢ ℓₒ g n h₁ e he hnone
        · exact Proc.lower_silent_guarded env ρ₂ ℓᵢ ℓₒ g _ h₂ e he hnone
        · cases g <;> simp [pendGuard]
      rw [Proc.lower_default_gen env hs] at he
      simp only [List.mem_append, List.mem_cons] at he
      rcases he with (he | he) | rfl | he
      · exact Proc.lower_silent_guarded env ρ₁ ℓᵢ ℓₒ g n h₁ e he hnone
      · exact Proc.lower_silent_guarded env ρ₂ ℓᵢ ℓₒ g _ h₂ e he hnone
      · simp
      · exact Proc.lower_silent_guarded env ρ_d _ ℓₒ g _ (hd.resolve_left hs) e he hnone
  | .seq ρ₁ ρ₂, ℓᵢ, ℓₒ, g, n, hev, e, he, hnone => by
      rcases Proc.seq_cases env ρ₁ ρ₂ with hs₁ | ⟨hs₁, hs₂⟩ | ⟨hs₁, hs₂, y, ℓ_h, rfl, hy⟩
        | ⟨hs₁, hs₂, y, rfl, hy⟩ | ⟨hs₁, hs₂, hr⟩
      · rw [Proc.lower_seq_skipL env hs₁] at he
        simp only [eventful, hs₁, if_true] at hev
        exact Proc.lower_silent_guarded env ρ₂ ℓᵢ ℓₒ g n hev e he hnone
      · rw [Proc.lower_seq_skipR env hs₁ hs₂] at he
        simp only [eventful, hs₁, hs₂, Bool.false_eq_true, if_false, if_true] at hev
        exact Proc.lower_silent_guarded env ρ₁ ℓᵢ ℓₒ g n hev e he hnone
      · rw [Proc.lower_seq_rvar env hs₁ hy] at he
        simp only [eventful, hs₁, hs₂, Bool.false_eq_true, if_false] at hev
        exact Proc.lower_silent_guarded env ρ₁ ℓᵢ ℓ_h g n hev.1 e he hnone
      · rw [Proc.lower_seq_rvar_none env hs₁ hy] at he
        simp only [eventful, hs₁, hs₂, Bool.false_eq_true, if_false] at hev
        exact Proc.lower_silent_guarded env ρ₁ ℓᵢ n g (n + 1) hev.1 e he hnone
      · rw [Proc.lower_seq_gen env hs₁ hs₂ hr] at he
        simp only [eventful, hs₁, hs₂, Bool.false_eq_true, if_false] at hev
        simp only [List.mem_append] at he
        rcases he with he | he
        · exact Proc.lower_silent_guarded env ρ₁ ℓᵢ n g (n + 1) hev.1 e he hnone
        · exact Proc.lower_silent_guarded env ρ₂ n ℓₒ none _
            (hev.2.resolve_left (fun ⟨y, h⟩ => hr y h)) e he hnone
  | .mu y ρ, ℓᵢ, ℓₒ, g, n, hev, e, he, hnone => by
      cases g with
      | none => exact Proc.lower_silent_guarded _ ρ ℓᵢ ℓₒ none n hev e he hnone
      | some g =>
        simp only [lower, List.mem_cons] at he
        rcases he with rfl | he
        · simp
        · exact Proc.lower_silent_guarded _ ρ n ℓₒ none (n + 1) hev e he hnone

-- ───────────────────────────────────────────────────────────────────
-- Entry points
-- ───────────────────────────────────────────────────────────────────

/-- The graph of one entry point: head `0`, exit `1`, fresh from `2`. -/
def Proc.toCcfg (ρ : Proc) : Ccfg :=
  let r := ρ.lower (fun _ => none) 0 1 none 2
  { init := 0, exits := {1}, edges := r.1 }

/-- The `notified` graph of a PD; the handler loop is the interpretation's
    re-entry (`Ccfg.Step` with `loop = true`), not an edge. -/
def PDDecl.notifiedCcfg (d : PDDecl) : Ccfg := d.notifiedBody.toCcfg

/-- The `init` graph of a PD, run once (`loop = false`). -/
def PDDecl.initCcfg (d : PDDecl) : Ccfg := d.init.toCcfg

-- ───────────────────────────────────────────────────────────────────
-- Examples
-- ───────────────────────────────────────────────────────────────────

section Examples

/-- `μX. c?x → a → X`: two locations, a two-edge cycle. -/
example :
    (Proc.mu "X" (.evtPfx (.recv ⟨0⟩ 0) (.evtPfx (.comp "a" []) (.rvar "X")))).toCcfg.edges =
      [⟨0, none, some (.recv ⟨0⟩ 0), 2⟩, ⟨2, none, some (.comp "a" []), 0⟩] := by
  decide

/-- `μX. a → (b → Skip ; X)`: the tail `X` joins the exit of `b → Skip` to
    the head, so the graph is that of `μX. a → b → X`. -/
example :
    (Proc.mu "X" (.evtPfx (.comp "a" [])
      (.seq (.evtPfx (.comp "b" []) .skip) (.rvar "X")))).toCcfg.edges =
      [⟨0, none, some (.comp "a" []), 2⟩, ⟨2, none, some (.comp "b" []), 0⟩] := by
  decide

/-- The shape of the paper's diode body: a receive into a drain loop whose
    guarded branches forward or drop, with a default exit. The events are
    abstract here (`fwd`, `drop`, `next`; guards `hm`, `full`). -/
example :
    let o2d : ChanId := ⟨0⟩
    let d2i : ChanId := ⟨1⟩
    let hm  : BExpr := .not (.eq (.bufNth o2d 0) (.const ""))
    let full : BExpr := .not (.eq (.bufNth d2i 0) (.const ""))
    let drain : Proc := .mu "D" (.extChoiceDefault
        (.guard (.and hm (.not full))
          (.evtPfx (.comp "fwd" []) (.evtPfx (.send d2i (.var 0))
            (.evtPfx (.comp "next" []) (.rvar "D")))))
        (.guard (.and hm full) (.evtPfx (.comp "drop" []) .skip))
        .skip)
    let body : Proc := .evtPfx (.recv o2d 0) drain
    body.toCcfg.edges =
      [⟨0, none, some (.recv o2d 0), 2⟩,
       ⟨2, some (.and hm (.not full)), some (.comp "fwd" []), 3⟩,
       ⟨3, none, some (.send d2i (.var 0)), 4⟩,
       ⟨4, none, some (.comp "next" []), 2⟩,
       ⟨2, some (.and hm full), some (.comp "drop" []), 1⟩,
       ⟨2, some (.not (.or (.and (.and hm (.not full)) .tt) (.or (.and (.and hm full) .tt) .ff))),
          none, 1⟩] := by
  decide

end Examples

end CoreFi
