module

public import Mathlib.Data.Nat.Basic

/-!
# The ring's index arithmetic

A buffered channel's ring in fic's runtime (`filib/src/ring.rs`) is Lamport's
single-producer single-consumer queue. Lamport's proof keeps two unbounded
counters, the number of values ever enqueued `T` and ever dequeued `H`, with
`H ≤ T ≤ H + N` for a ring of `N` slots; he remarks that the counters may be
kept "modulo 2m" instead (TOPLAS 1983, p. 205). The code keeps them so: its
indices `tail` and `head` run mod `2N`, by the three functions of
`filib/src/arithmetic.rs`.

This module turns the remark into a proof. The three functions below have the
shapes of the code's (a compare, not a `%`, where the code has one), and each is
shown to compute on the indices what Lamport's counters give:

* `len` is the count `T - H` (`len_mod`), so the code's tests for a full
  and an empty ring are Lamport's (`len_mod_eq_zero`, `len_mod_full`);
* `advance` is the counter's `+ 1` (`advance_mod`);
* `slotIdx` is the counter mod `N` (`slotIdx_mod`), as `N` divides `2N`.

Nothing here depends on the rest of CoreFi.
-/

@[expose] public section

namespace CoreFi.Ring

/-- The count of values held, `(t - h) mod 2N` by a compare (`arithmetic::len`). -/
def len (N t h : ℕ) : ℕ :=
  if h ≤ t then t - h else t + 2 * N - h

/-- The next index, `(i + 1) mod 2N` by a compare (`arithmetic::advance`). -/
def advance (N i : ℕ) : ℕ :=
  if 2 * N - 1 ≤ i then 0 else i + 1

/-- The slot of an index, `i mod N` (`arithmetic::slot_idx`, for `Ring::msg_at`). -/
def slotIdx (N i : ℕ) : ℕ :=
  i % N

/-- A sum of two residues wraps at most once. -/
private theorem add_mod_of_lt {m x d : ℕ} (hx : x < m) (hd : d < m) :
    (x + d) % m = if x + d < m then x + d else x + d - m := by
  split
  · next h => exact Nat.mod_eq_of_lt h
  · next h =>
    rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

/-- `len` on the indices is the count of Lamport's counters. -/
theorem len_mod {N H T : ℕ} (hN : 0 < N) (hle : H ≤ T) (hbound : T ≤ H + N) :
    len N (T % (2 * N)) (H % (2 * N)) = T - H := by
  have hh : H % (2 * N) < 2 * N := Nat.mod_lt _ (by omega)
  have ht : T % (2 * N) = (H % (2 * N) + (T - H)) % (2 * N) := by
    rw [Nat.mod_add_mod]
    congr 1
    omega
  rw [ht, add_mod_of_lt hh (by omega)]
  unfold len
  split <;> split <;> omega

/-- The receiver's test: the ring is empty when the counters agree. -/
theorem len_mod_eq_zero {N H T : ℕ} (hN : 0 < N) (hle : H ≤ T) (hbound : T ≤ H + N) :
    len N (T % (2 * N)) (H % (2 * N)) = 0 ↔ T = H := by
  rw [len_mod hN hle hbound]
  omega

/-- The sender's test: the ring is full when the counters are `N` apart. -/
theorem len_mod_full {N H T : ℕ} (hN : 0 < N) (hle : H ≤ T) (hbound : T ≤ H + N) :
    N ≤ len N (T % (2 * N)) (H % (2 * N)) ↔ T = H + N := by
  rw [len_mod hN hle hbound]
  omega

/-- `advance` on an index is the counter's `+ 1`. -/
theorem advance_mod {N : ℕ} (hN : 0 < N) (X : ℕ) :
    advance N (X % (2 * N)) = (X + 1) % (2 * N) := by
  have hx : X % (2 * N) < 2 * N := Nat.mod_lt _ (by omega)
  rw [← Nat.mod_add_mod, add_mod_of_lt hx (by omega)]
  unfold advance
  split <;> split <;> omega

/-- An advanced index is an index. -/
theorem advance_lt {N i : ℕ} (hN : 0 < N) (hi : i < 2 * N) : advance N i < 2 * N := by
  unfold advance
  split <;> omega

/-- `slotIdx` on an index is the counter mod `N`. -/
theorem slotIdx_mod (N X : ℕ) : slotIdx N (X % (2 * N)) = X % N :=
  Nat.mod_mod_of_dvd X (Nat.dvd_mul_left N 2)

/-- A slot is in the ring. -/
theorem slotIdx_lt {N : ℕ} (hN : 0 < N) (i : ℕ) : slotIdx N i < N :=
  Nat.mod_lt i hN

end CoreFi.Ring
