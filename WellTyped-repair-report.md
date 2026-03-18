# WellTyped.lean Repair — Session Report

## What Worked

**Diagnosis was correct.** The root cause of all 20+ errors was a single design flaw:
the inline `match` expressions inside `Proc.nsgStrong` for the `extChoice`/`extChoiceDefault` cases.
When branch variables are free (e.g., `ρ₁` in `match ρ₁ with ...`), the match is stuck at WHNF,
so `rcases`/`obtain` cannot see the `∧` constructor — causing every downstream proof to fail.

**Structural fixes that compiled cleanly:**
- `substProc_closedUnder` — Or-nesting depth errors fixed (three wrong `Or.inl` nestings)
- `localTr_nsgStrong | @muUnfold` — explicit type annotation added to resolve ambiguity
- `closedUnder_empty_implies_closed` — moved from `WellTyped.lean` to `DeadlockFree.lean`;
  it references `Proc.closed` which is defined there, and importing the other direction would be circular

## What Failed

### The `mutual` fix is the right idea but hits a Lean 4 transparency wall

Even with:
```lean
mutual
  def Proc.nsgStrong : Proc → Prop
    | .extChoice ρ₁ ρ₂ => ρ₁.nsgOrGuard ∧ ρ₂.nsgOrGuard
    ...
  def Proc.nsgOrGuard : Proc → Prop
    | .guard _ body => body.nsgStrong
    | ρ             => ρ.nsgStrong
end
```

the equation `(extChoice ρ₁ ρ₂).nsgStrong = ρ₁.nsgOrGuard ∧ ρ₂.nsgOrGuard` is **not** provable
by `rfl`. Lean's kernel uses `reducible` transparency for `rfl`, but `def` creates `semireducible`
definitions. So the simp lemmas `@[simp] theorem ... := rfl` all fail with
`"Not a definitional equality"`, and `simp only [Proc.nsgStrong_extChoice] at hscope` achieves nothing.

### `nsgStrong_to_nsgOrGuard` type mismatch

The helper:
```lean
theorem Proc.nsgStrong_to_nsgOrGuard {ρ : Proc} (h : ρ.nsgStrong) : ρ.nsgOrGuard
```
fails in the `| _ => exact h` branch because Lean won't accept `ρ.nsgStrong` where `ρ.nsgOrGuard`
is expected, even though they are definitionally equal for non-guard constructors under the mutual
definition — the kernel won't unify them at `default` transparency in `exact`.

## Root Cause: An Implicit Assumption

`Proc.nsgStrong` encodes a stronger condition than what the proofs actually need, and does so in a
way that blurs two distinct concepts:

1. **`nsgStrong ρ`** — the process `ρ` itself has no standalone guard at top level or in its body
2. **`nsgOrGuard ρ`** — as a *branch* of an external choice, `ρ` is acceptable: either it is a
   guard whose body satisfies `nsgStrong`, or it directly satisfies `nsgStrong`

These two are folded into one definition via inline `match`, making the type opaque to Lean's
elaborator. The **implicit assumption that was never made explicit** is:

> For any branch of an external choice that is a `guard b body`, the body `body` satisfies
> `nsgStrong`. This should be a separate, named type-level invariant rather than being inlined
> into `nsgStrong` via a stuck `match`.

The cleaner formulation would surface this as a predicate (`WfBranch` or `nsgOrGuard`) that is
explicitly part of the well-typedness definition, with its own stated relationship to `nsgStrong`,
rather than being hidden inside a `def` case.
