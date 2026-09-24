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
transitions and the new counter.

| Term | Transitions |
|------|-------------|
| `evt → P` | `(g, evt, ℓ')` where `ℓ'` is `ℓₒ` if `P = Skip`, the head of `X` if `P = X`, fresh otherwise; then `P` from `ℓ'` |
| `[b] P` | `P` under pending `g ∧ b` |
| `P □ Q` | both from `ℓᵢ` under `g` |
| `(P □ Q) default R` | branches as above; `(¬(b_P ∨ b_Q), ⊥, ℓ_d)` and `R` from `ℓ_d` under `g` (straight to `ℓₒ` when `R = Skip`) |
| `P ; Q` | `P` to a fresh `ℓₘ`, `Q` from `ℓₘ` |
| `μX. P` | `P` with `X ↦ ℓᵢ`; under a pending guard, `(g, ⊥, ℓ_h)` first and `X ↦ ℓ_h`, so the guard is checked once |
| `X` | `(g, ⊥, head of X)` |
| `Skip` | `(g, ⊥, ℓₒ)` |
| `Ω` | a `hang` self-loop |

A pending guard is the pending guard of the *enclosing* term, conjoined
outermost-first as `gmerge` does. An event-less edge consumes it; the llts
keeps such a guard in the label of the next event (`[g]·ℓ` through Seq-Term),
so the interpretation agrees with the llts on events and effects, and on
labels up to the guard annotation — the labels the glts observes
(`liftLabel`). The default fallthrough is an event-less edge of its own
rather than a guard conjoined onto the arm, so the arm's transitions carry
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

/-- Loop heads of the enclosing μ-binders. -/
abbrev LoopEnv := Var → Option Loc

def LoopEnv.bind (env : LoopEnv) (x : Var) (ℓ : Loc) : LoopEnv :=
  fun y => if y = x then some ℓ else env y

/-- Lower `ρ` from `ℓᵢ` under pending guard `g`, terminating at `ℓₒ`; `n` is
    the next fresh location. Returns the transitions and the new counter. -/
def Proc.lower (env : LoopEnv) : Proc → Loc → Loc → Option BExpr → ℕ → List Edge × ℕ
  | .skip, ℓᵢ, ℓₒ, g, n => ([⟨ℓᵢ, g, none, ℓₒ⟩], n)
  | .div, ℓᵢ, _, g, n =>
      match g with
      | none   => ([⟨ℓᵢ, none, some hangEvt, ℓᵢ⟩], n)
      | some _ => ([⟨ℓᵢ, g, some hangEvt, n⟩, ⟨n, none, some hangEvt, n⟩], n + 1)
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
      let (es, n') := k.lower env n ℓₒ none (n + 1)
      (⟨ℓᵢ, g, some e, n⟩ :: es, n')
  | .guard b ρ, ℓᵢ, ℓₒ, g, n => ρ.lower env ℓᵢ ℓₒ (pendGuard g b) n
  | .extChoice ρ₁ ρ₂, ℓᵢ, ℓₒ, g, n =>
      let (es₁, n₁) := ρ₁.lower env ℓᵢ ℓₒ g n
      let (es₂, n₂) := ρ₂.lower env ℓᵢ ℓₒ g n₁
      (es₁ ++ es₂, n₂)
  | .extChoiceDefault ρ₁ ρ₂ .skip, ℓᵢ, ℓₒ, g, n =>
      let (es₁, n₁) := ρ₁.lower env ℓᵢ ℓₒ g n
      let (es₂, n₂) := ρ₂.lower env ℓᵢ ℓₒ g n₁
      let d := defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂)
      (es₁ ++ es₂ ++ [⟨ℓᵢ, pendGuard g d, none, ℓₒ⟩], n₂)
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, ℓᵢ, ℓₒ, g, n =>
      let (es₁, n₁) := ρ₁.lower env ℓᵢ ℓₒ g n
      let (es₂, n₂) := ρ₂.lower env ℓᵢ ℓₒ g n₁
      let d := defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂)
      let (es_d, n₃) := ρ_d.lower env n₂ ℓₒ g (n₂ + 1)
      (es₁ ++ es₂ ++ ⟨ℓᵢ, some d, none, n₂⟩ :: es_d, n₃)
  | .seq ρ₁ ρ₂, ℓᵢ, ℓₒ, g, n =>
      let (es₁, n₁) := ρ₁.lower env ℓᵢ n g (n + 1)
      let (es₂, n₂) := ρ₂.lower env n ℓₒ none n₁
      (es₁ ++ es₂, n₂)
  | .mu y ρ, ℓᵢ, ℓₒ, g, n =>
      match g with
      | none   => ρ.lower (env.bind y ℓᵢ) ℓᵢ ℓₒ none n
      | some _ =>
          let (es, n') := ρ.lower (env.bind y n) n ℓₒ none (n + 1)
          (⟨ℓᵢ, g, none, n⟩ :: es, n')

-- ───────────────────────────────────────────────────────────────────
-- Entry points
-- ───────────────────────────────────────────────────────────────────

/-- The graph of one entry point: head `0`, exit `1`, fresh from `2`. -/
def Proc.toCcfg (ρ : Proc) : Ccfg :=
  let (es, n) := ρ.lower (fun _ => none) 0 1 none 2
  { locs := Finset.range n, init := 0, exits := {1}, edges := es }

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
