import Lake
open Lake DSL

package «CoreFi»

/-!
  Dependencies:
  - Mathlib: Finmap (partial functions), List/Queue ops, Finset, WellFounded.
  - CSLib:   Native LTS structure, bisimilarity, trace equivalence, CCS.
  - Aeneas:  The library its translation of fic's Rust reads (`CoreFi/Ring/Filib`),
             at the commit of the Aeneas that wrote it.

  After cloning, run:
    lake update            -- resolves + pins dependencies
    lake exe cache get     -- fetches Mathlib precompiled cache (recommended)
    lake build             -- compiles the project
-/
require cslib from git
  "https://github.com/leanprover/cslib" @ "v4.36.0-rc2"

require aeneas from git
  "https://github.com/AeneasVerif/aeneas" @ "0d21a9ec7bbbb110110cacc14464a47fd71c8705" / "backends/lean"

-- Last, so that its versions of the shared dependencies are the ones used.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.36.0-rc2"

@[default_target]
lean_lib «CoreFi» where
  roots := #[`CoreFi]
