import Lake
open Lake DSL

package «CoreFi»

/-!
  Dependencies:
  - Mathlib: Finmap (partial functions), List/Queue ops, Finset, WellFounded.
  - CSLib:   Native LTS structure, bisimilarity, trace equivalence, CCS.

  After cloning, run:
    lake update            -- resolves + pins dependencies
    lake exe cache get     -- fetches Mathlib precompiled cache (recommended)
    lake build             -- compiles the project
-/
require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "6cf3ab1c11e19e328c2e535bdd32d66dc7842fb5"

require cslib from git
  "https://github.com/fiducia-lang/cslib" @ "feat/timed-automata"

lean_lib «CoreFi» where
  roots := #[`CoreFi]
