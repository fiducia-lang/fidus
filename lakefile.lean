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
  "https://github.com/leanprover-community/mathlib4" @ "v4.36.0-rc2"

require cslib from git
  "https://github.com/leanprover/cslib" @ "v4.36.0-rc2"

@[default_target]
lean_lib «CoreFi» where
  roots := #[`CoreFi]
