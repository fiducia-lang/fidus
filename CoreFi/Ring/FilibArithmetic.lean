module

public import CoreFi.Ring.Filib
public import CoreFi.Ring.Arithmetic

/-!
# The code's index arithmetic is the model's

`CoreFi/Ring/Filib.lean` is fic's `filib/src/arithmetic.rs` as Lean, written
by Aeneas and committed unedited: the three functions over `u32`, each a
`Result` that fails where the Rust would panic. Here each is shown to return,
without failing, what `CoreFi/Ring/Arithmetic.lean`'s function returns on the
same numbers. For these three functions, Lamport's counters therefore
describe the code that runs, not a copy of it; the rest of the ring
(`Ends.lean`) is a model written after the Rust.

The hypotheses are the ring's own: a capacity `N` with `1 ≤ N ≤ maxCapacity`,
and for `len` a head index below `2N`. `advance` and `slot_idx` take any
index.

## Regenerating `Filib.lean`

Written from fic `af3abb7d` (v2.80.6) by Aeneas `nightly-2026.11.11-0d21a9e`
(the commit `lakefile.lean` requires) with the Charon it bundles (0.1.315,
`454586e9`), in fic's `filib/`:

```
charon cargo --preset=aeneas --start-from crate::arithmetic --dest-file filib.llbc
aeneas -backend lean filib.llbc -dest <dir>
```

When `arithmetic.rs` changes, rerun both and replace the file; this module
then says whether the equalities still hold.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace filib

/-- `MAX_CAPACITY` of `filib/src/ring.rs`: `2N` fits a `u32`. -/
def maxCapacity : ℕ := 2 ^ 31 - 1

/-- `arithmetic::slot_idx` is `slotIdx`. -/
theorem arithmetic.slot_idx_spec (N i : U32) (hN : 0 < N.val) :
    arithmetic.slot_idx N i ⦃ r => r.val = CoreFi.Ring.slotIdx N.val i.val ⦄ := by
  unfold arithmetic.slot_idx CoreFi.Ring.slotIdx
  step*

/-- `arithmetic::advance` is `advance`. -/
theorem arithmetic.advance_spec (N i : U32) (hN : 0 < N.val) (hmax : N.val ≤ maxCapacity) :
    arithmetic.advance N i ⦃ r => r.val = CoreFi.Ring.advance N.val i.val ⦄ := by
  unfold arithmetic.advance CoreFi.Ring.advance maxCapacity at *
  step*

/-- `arithmetic::len` is `len`, on a head index below `2N`. -/
theorem arithmetic.len_spec (N t h : U32) (hmax : N.val ≤ maxCapacity)
    (hh : h.val < 2 * N.val) :
    arithmetic.len N t h ⦃ r => r.val = CoreFi.Ring.len N.val t.val h.val ⦄ := by
  unfold arithmetic.len CoreFi.Ring.len maxCapacity at *
  step*
  split
  · scalar_tac
  · have hsz : UScalar.size .U32 = 4294967296 := by scalar_tac
    simp only [i1_post, core.num.U32.wrapping_sub_val_eq, core.num.U32.wrapping_add_val_eq, hsz]
    omega

end filib
