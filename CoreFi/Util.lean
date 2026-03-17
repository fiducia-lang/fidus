import Mathlib.Data.Finmap
import Mathlib.Data.List.Basic

/-!
# Utilities — shared type aliases and helpers
-/

namespace CoreFi

/-- Values carried on channels and stored in memory. -/
abbrev Val := String

/-- Variable / event-label names. -/
abbrev Var := String

/-- Memory region identifier. -/
abbrev RegionId := ℕ

end CoreFi
