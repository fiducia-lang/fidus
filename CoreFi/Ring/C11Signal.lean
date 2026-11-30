module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Order.Nat
public import Mathlib.Order.Basic

/-!
# No lost wake-up under C11: the two fences

`Ring/Ends.lean` proves that no wake-up is lost when the two ends interleave.
Under C11's weaker orderings that rests on two `SeqCst` fences
(`filib/src/ring.rs`), and on nothing in Lê et al.'s proof, whose queue has no
signalling:

* the sender, after a send that went in: store `tail`, **fence**, swap the
  signal word to 1, and notify if the swap read 0 (`take_signal`);
* the receiver, having found the ring empty: store 0 to the signal word,
  **fence**, load `tail` again, and park if the ring is still empty
  (`request_signal`). If it is not, it stores 1 and receives.

Both the swap and the stores are relaxed, and without the fences each end
could miss the other's store: the store-buffering shape.

## The model

`SigExec` is the part of an execution this needs. The writes to the signal
word are `SigW`: the initial value, a request (the store of 0) and a cancel
(the store of 1) per attempt of the receiver, a swap per send that went in.
The execution gives the writes that occur, their modification order `mo`
(a time each), the write every swap reads, the order of each sender's fence
against each receiver's, the `tail` every send published and the `tail`
every re-check read.

The axioms (`SigConsistent`) are C++20's, which Rust's atomics follow:

* `rmw`: a swap reads the write just before it in modification order;
* `fence_tail`, `fence_sig`: if a store is sequenced before a fence, that
  fence precedes a second, and the second is sequenced before a load of the
  same word, the load reads that store or a later one ([atomics.order]/4).
  For `tail`, with one writer that only counts up, a later store is a larger
  value.

## The result

`no_lost_wakeup`: the receiver has requested a signal in attempt `j` and not
written the signal word since; a send published a value that attempt's
re-check did not see, and did its swap. Then some send's swap read the
request, so that send notifies. `once_consistent` shows the axioms can be
met.

The argument: the send's fence is not before the receiver's, or the re-check
would have seen the value; so it is after, and the send's swap reads the
request or a later write. The first swap after the request in modification
order reads the write just before it, which is the request, since the
receiver wrote nothing after it.
-/

@[expose] public section

namespace CoreFi.Ring.C11

/-- A write to the signal word. -/
inductive SigW
  /-- The initial value. -/
  | init
  /-- The receiver's attempt `j` stores 0: it requests a signal. -/
  | req (j : ℕ)
  /-- The receiver's attempt `j` stores 1: its re-check found a value. -/
  | cancel (j : ℕ)
  /-- The send `k` swaps to 1. -/
  | swap (k : ℕ)
  deriving DecidableEq

/-- A write of the receiver's. -/
def SigW.isRcv : SigW → Prop
  | .req _ | .cancel _ => True
  | _ => False

/-- The signalling part of an execution. Sends are those that went in, in
    order; attempts are the receiver's calls to `request_signal`. -/
structure SigExec where
  /-- The writes that occur. -/
  W : SigW → Prop
  /-- Modification order of the signal word, as a time for each write. -/
  mo : SigW → ℕ
  /-- The write the swap of send `k` reads. -/
  swapSrc : ℕ → SigW
  /-- The fence of send `k` precedes the fence of attempt `j`; if not, it
      follows it. -/
  fenceBefore : ℕ → ℕ → Prop
  /-- The `tail` send `k` published. -/
  pub : ℕ → ℕ
  /-- The `tail` the re-check of attempt `j` read. -/
  recheck : ℕ → ℕ

/-- The axioms of the memory model for the signal word and the fences. -/
structure SigConsistent (E : SigExec) : Prop where
  mo_inj : Function.Injective E.mo
  init_first : ∀ w, w ≠ .init → E.mo .init < E.mo w
  src_occurs : ∀ k, E.W (.swap k) → E.W (E.swapSrc k)
  rmw : ∀ k, E.W (.swap k) → E.mo (E.swapSrc k) < E.mo (.swap k) ∧
    ∀ w, E.W w → E.mo (E.swapSrc k) < E.mo w → E.mo w < E.mo (.swap k) → False
  fence_tail : ∀ k j, E.W (.swap k) → E.W (.req j) → E.fenceBefore k j →
    E.pub k ≤ E.recheck j
  fence_sig : ∀ k j, E.W (.swap k) → E.W (.req j) → ¬ E.fenceBefore k j →
    E.mo (.req j) ≤ E.mo (E.swapSrc k)

variable {E : SigExec}

/-- **No lost wake-up.** The receiver requested a signal in attempt `j` and
    has not written the signal word since. A send published a value the
    re-check of that attempt did not see. Then some send's swap read the
    request: that send notifies. -/
theorem no_lost_wakeup (hc : SigConsistent E) {j k : ℕ} (hreq : E.W (.req j))
    (hswap : E.W (.swap k)) (hunseen : E.recheck j < E.pub k)
    (hlast : ∀ w, E.W w → w.isRcv → E.mo w ≤ E.mo (.req j)) :
    ∃ k', E.W (.swap k') ∧ E.swapSrc k' = .req j := by
  classical
  -- The send's fence follows the receiver's, so its swap is after the request.
  have hafter : ¬ E.fenceBefore k j := fun h =>
    absurd (hc.fence_tail k j hswap hreq h) (Nat.not_le_of_lt hunseen)
  have hk : E.mo (.req j) < E.mo (.swap k) :=
    Nat.lt_of_le_of_lt (hc.fence_sig k j hswap hreq hafter) (hc.rmw k hswap).1
  -- The first swap after the request.
  have hex : ∃ n, ∃ k', E.W (.swap k') ∧ E.mo (.req j) < n ∧ E.mo (.swap k') = n :=
    ⟨_, k, hswap, hk, rfl⟩
  obtain ⟨k', hswap', hlt, heq⟩ := Nat.find_spec hex
  have hmin : ∀ k'', E.W (.swap k'') → E.mo (.req j) < E.mo (.swap k'') →
      E.mo (.swap k') ≤ E.mo (.swap k'') := fun k'' h₁ h₂ =>
    heq ▸ Nat.find_min' hex ⟨k'', h₁, h₂, rfl⟩
  rw [← heq] at hlt
  obtain ⟨hsrc, hbetween⟩ := hc.rmw k' hswap'
  refine ⟨k', hswap', ?_⟩
  -- It reads the write just before it, which is not before the request…
  have hge : E.mo (.req j) ≤ E.mo (E.swapSrc k') := by
    by_contra h
    exact hbetween _ hreq (Nat.lt_of_not_le h) hlt
  -- … and not after it: a write after the request is a swap, and this is the first.
  rcases Nat.eq_or_lt_of_le hge with h | h
  · exact (hc.mo_inj h).symm
  · exfalso
    have hocc := hc.src_occurs k' hswap'
    cases hw : E.swapSrc k' with
    | init =>
      rw [hw] at h
      exact absurd (hc.init_first (.req j) (by simp)) (Nat.lt_asymm h)
    | req j' =>
      rw [hw] at h hocc
      exact absurd (hlast _ hocc trivial) (Nat.not_le_of_lt h)
    | cancel j' =>
      rw [hw] at h hocc
      exact absurd (hlast _ hocc trivial) (Nat.not_le_of_lt h)
    | swap k'' =>
      rw [hw] at h hocc hsrc
      exact absurd (hmin k'' hocc h) (Nat.not_le_of_lt hsrc)

/-- One request, then one send whose swap reads it. -/
def once : SigExec where
  W w := w = .init ∨ w = .req 0 ∨ w = .swap 0
  mo
    | .init => 0
    | .req j => 3 * j + 1
    | .cancel j => 3 * j + 2
    | .swap k => 3 * k + 3
  swapSrc _ := .req 0
  fenceBefore _ _ := False
  pub _ := 1
  recheck _ := 0

/-- **The axioms can be met.** -/
theorem once_consistent : SigConsistent once where
  mo_inj := by
    intro a b h
    cases a <;> cases b <;> simp only [once] at h <;> first | rfl | (congr; omega)
  init_first w hw := by cases w <;> simp_all [once]
  src_occurs k _ := by simp [once]
  rmw k hk := by
    obtain rfl : k = 0 := by simpa [once] using hk
    refine ⟨by simp [once], fun w hw h₁ h₂ => ?_⟩
    rcases hw with rfl | rfl | rfl <;> simp [once] at h₁ h₂
  fence_tail k j _ _ h := h.elim
  fence_sig k j hk hj _ := by
    obtain rfl : j = 0 := by simpa [once] using hj
    simp [once]

end CoreFi.Ring.C11
