module

public import Mathlib.Logic.Relation
public import CoreFi.Ring.Arithmetic

/-!
# The ring's indices under C11's acquire and release

`Ring/Ends.lean` runs the ring's two ends as interleaved steps, which is
sequential consistency. The code asks for less (`filib/src/ring.rs`): each
end loads its own index relaxed and the peer's with acquire, and publishes
its own with a release store. This module follows Lê, Guatto, Cohen and Pop
("Correct and Efficient Bounded FIFO Queues", SBAC-PAD 2013) on our case of
their WeakRB: one value per call and no cached index.

An execution (`Exec`) is, for each end, a sequence of calls. A call loads its
own index, loads the peer's, and, if the ring is not full (not empty),
accesses a slot and publishes its index plus one. The execution says which
store every load reads from. Indices are Lamport's counters, as in `Ends`;
`Ring/Arithmetic.lean` carries them to the code's `mod 2N`
(`Runs.sender_len`, `Runs.receiver_len`).

The memory model is the part of C11's the paper uses: sequenced-before
(`sb`), reads-from, and happens-before (`hb`: `sb` and a release store read
by an acquire load, closed under transitivity), with three axioms
(`Consistent`):

* `acyclic`: nothing happens before itself (the paper's Axiom 1);
* `coh`, `coh_init`: a load does not read a store when a later store to the
  same location happens before the load (Axiom 2);
* `no_future`: a load does not read a store that happens after it. The paper
  leaves this one to the standard.

What is proved of every consistent execution:

* `own_src`, `own_src_none`: an end reads its own latest store, though the
  load is relaxed;
* `peer_mono`: the peer's index, as an end sees it, never goes back;
* `Runs.sender_bounds`, `Runs.receiver_bounds`: in every call the two indices
  read satisfy `head ≤ tail ≤ head + N` (the paper's Corollary 1), so the
  code's `len` on them is their difference.

A sequence of calls is infinite here; a finite execution is one whose later
calls are never read from.
-/

@[expose] public section

namespace CoreFi.Ring.C11

/-- The ring's two ends. -/
inductive Side
  | snd
  | rcv
  deriving DecidableEq

/-- The other end. -/
def Side.other : Side → Side
  | .snd => .rcv
  | .rcv => .snd

/-- The accesses of one call, in order: the load of the own index, the load
    of the peer's, the slot, the store that publishes. -/
inductive Step
  | own
  | peer
  | slot
  | pub
  deriving DecidableEq

/-- A step's place in its call. -/
def Step.pos : Step → ℕ
  | .own => 0
  | .peer => 1
  | .slot => 2
  | .pub => 3

/-- An access: which end, which of its calls, which step. -/
structure Ev where
  side : Side
  call : ℕ
  step : Step

/-- One end's calls. Call `k` reads `own k` from its own store `ownSrc k` and
    `peer k` from the peer's store `peerSrc k` (`none`: the initial value);
    `ok k` says it went on to the slot and published `own k + 1`. -/
structure End where
  ok : ℕ → Prop
  own : ℕ → ℕ
  peer : ℕ → ℕ
  ownSrc : ℕ → Option ℕ
  peerSrc : ℕ → Option ℕ

/-- An execution: the calls of each end. -/
abbrev Exec := Side → End

/-- Sequenced-before: the order of one end's accesses. -/
def sb (a b : Ev) : Prop :=
  a.side = b.side ∧ (a.call < b.call ∨ a.call = b.call ∧ a.step.pos < b.step.pos)

/-- `a` is the release store that the acquire load `c` reads. -/
def rfAcq (X : Exec) (a c : Ev) : Prop :=
  a.step = .pub ∧ c.step = .peer ∧ a.side = c.side.other ∧
    (X c.side).peerSrc c.call = some a.call

/-- `a` is the store that the load `c` reads, relaxed or acquire. -/
def rf (X : Exec) (a c : Ev) : Prop :=
  rfAcq X a c ∨
    (a.step = .pub ∧ c.step = .own ∧ a.side = c.side ∧ (X c.side).ownSrc c.call = some a.call)

/-- `b` is a store to the location that `c` loads. -/
def StoreTo (X : Exec) (b c : Ev) : Prop :=
  b.step = .pub ∧ (X b.side).ok b.call ∧
    ((c.step = .own ∧ b.side = c.side) ∨ (c.step = .peer ∧ b.side = c.side.other))

/-- `c` loads the initial value. -/
def ReadsInit (X : Exec) (c : Ev) : Prop :=
  (c.step = .own ∧ (X c.side).ownSrc c.call = none) ∨
    (c.step = .peer ∧ (X c.side).peerSrc c.call = none)

/-- Happens-before. -/
def hb (X : Exec) : Ev → Ev → Prop :=
  Relation.TransGen fun a b => sb a b ∨ rfAcq X a b

/-- Every load reads a store that was made, and the value it wrote: a call
    that publishes writes its own index plus one, and the initial value is 0. -/
structure WellFormed (X : Exec) : Prop where
  own_none : ∀ p k, (X p).ownSrc k = none → (X p).own k = 0
  own_some : ∀ p k k', (X p).ownSrc k = some k' →
    (X p).ok k' ∧ (X p).own k = (X p).own k' + 1
  peer_none : ∀ p k, (X p).peerSrc k = none → (X p).peer k = 0
  peer_some : ∀ p k j, (X p).peerSrc k = some j →
    (X p.other).ok j ∧ (X p).peer k = (X p.other).own j + 1

/-- The axioms of the memory model. -/
structure Consistent (X : Exec) : Prop where
  acyclic : ∀ e, ¬ hb X e e
  coh : ∀ a b c, rf X a c → StoreTo X b c → hb X a b → hb X b c → False
  coh_init : ∀ b c, ReadsInit X c → StoreTo X b c → hb X b c → False
  no_future : ∀ a c, rf X a c → ¬ hb X c a

/-- The code's two tests, on the indices a call read: the sender publishes
    unless the ring is full, the receiver unless it is empty. -/
structure Runs (N : ℕ) (X : Exec) : Prop where
  snd_ok : ∀ k, (X .snd).ok k ↔ (X .snd).own k < (X .snd).peer k + N
  rcv_ok : ∀ j, (X .rcv).ok j ↔ (X .rcv).own j < (X .rcv).peer j

variable {X : Exec}

theorem hb_of_sb {a b : Ev} (h : sb a b) : hb X a b :=
  .single (.inl h)

theorem hb_of_rfAcq {a b : Ev} (h : rfAcq X a b) : hb X a b :=
  .single (.inr h)

theorem hb_trans {a b c : Ev} (h₁ : hb X a b) (h₂ : hb X b c) : hb X a c :=
  Relation.TransGen.trans h₁ h₂

/-- A store happens before a later call's load of it by the peer that read
    it earlier. -/
private theorem hb_pub_peer {p : Side} {k k₂ j : ℕ} (hsrc : (X p).peerSrc k = some j)
    (hlt : k < k₂) : hb X ⟨p.other, j, .pub⟩ ⟨p, k₂, .peer⟩ :=
  hb_trans (hb_of_rfAcq (b := ⟨p, k, .peer⟩) ⟨rfl, rfl, rfl, hsrc⟩)
    (hb_of_sb ⟨rfl, .inl hlt⟩)

/-- **An end reads its own latest store.** The store a call reads its own
    index from is an earlier call's, and no call between them published. -/
theorem own_src (hwf : WellFormed X) (hc : Consistent X) {p : Side} {k k' : ℕ}
    (hsrc : (X p).ownSrc k = some k') :
    k' < k ∧ (X p).ok k' ∧ ∀ m, k' < m → m < k → ¬ (X p).ok m := by
  have hrf : rf X ⟨p, k', .pub⟩ ⟨p, k, .own⟩ := .inr ⟨rfl, rfl, rfl, hsrc⟩
  have hlt : k' < k := by
    by_contra hge
    refine hc.no_future _ _ hrf (hb_of_sb ⟨rfl, ?_⟩)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hge) with h | h
    · exact .inl h
    · exact .inr ⟨h, by simp [Step.pos]⟩
  refine ⟨hlt, (hwf.own_some p k k' hsrc).1, fun m hkm hmk hok => ?_⟩
  exact hc.coh _ ⟨p, m, .pub⟩ _ hrf ⟨rfl, hok, .inl ⟨rfl, rfl⟩⟩
    (hb_of_sb ⟨rfl, .inl hkm⟩) (hb_of_sb ⟨rfl, .inl hmk⟩)

/-- A call that reads its own initial index follows no call that published. -/
theorem own_src_none (hc : Consistent X) {p : Side} {k : ℕ}
    (hsrc : (X p).ownSrc k = none) : ∀ m, m < k → ¬ (X p).ok m := fun m hmk hok =>
  hc.coh_init ⟨p, m, .pub⟩ ⟨p, k, .own⟩ (.inl ⟨rfl, hsrc⟩) ⟨rfl, hok, .inl ⟨rfl, rfl⟩⟩
    (hb_of_sb ⟨rfl, .inl hmk⟩)

/-- A later call reads an own index past what an earlier call published. -/
theorem own_succ_le (hwf : WellFormed X) (hc : Consistent X) {p : Side} {k' k : ℕ}
    (hlt : k' < k) (hok : (X p).ok k') : (X p).own k' + 1 ≤ (X p).own k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases hsrc : (X p).ownSrc k with
    | none => exact absurd hok (own_src_none hc hsrc k' hlt)
    | some m =>
      obtain ⟨hmk, -, hbetween⟩ := own_src hwf hc hsrc
      have hval := (hwf.own_some p k m hsrc).2
      rcases Nat.lt_trichotomy k' m with h | h | h
      · have := ih m hmk h
        omega
      · subst h
        omega
      · exact absurd hok (hbetween k' h hlt)

/-- The own index, as its end reads it, never goes back. -/
theorem own_mono (hwf : WellFormed X) (hc : Consistent X) {p : Side} {k' k : ℕ}
    (hle : k' ≤ k) : (X p).own k' ≤ (X p).own k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact Nat.le_refl _
    cases hsrc : (X p).ownSrc k with
    | none =>
      cases hsrc' : (X p).ownSrc k' with
      | none => rw [hwf.own_none p k' hsrc']; exact Nat.zero_le _
      | some m =>
        obtain ⟨hmk', hokm, -⟩ := own_src hwf hc hsrc'
        exact absurd hokm (own_src_none hc hsrc m (Nat.lt_trans hmk' hlt))
    | some m =>
      obtain ⟨hmk, hokm, hbetween⟩ := own_src hwf hc hsrc
      have hval := (hwf.own_some p k m hsrc).2
      rcases Nat.lt_or_ge m k' with h | h
      · cases hsrc' : (X p).ownSrc k' with
        | none => exact absurd hokm (own_src_none hc hsrc' m h)
        | some m' =>
          obtain ⟨hmk', hokm', hbetween'⟩ := own_src hwf hc hsrc'
          have hval' := (hwf.own_some p k' m' hsrc').2
          have h₁ : ¬ m < m' := fun hlt' => hbetween m' hlt' (Nat.lt_trans hmk' hlt) hokm'
          have h₂ : ¬ m' < m := fun hlt' => hbetween' m hlt' h hokm
          obtain rfl : m' = m := by omega
          omega
      · have := ih m hmk h
        omega

/-- **The peer's index never goes back**, as an end sees it (the paper's
    Lemma 1, for calls that do not cache). -/
theorem peer_mono (hwf : WellFormed X) (hc : Consistent X) {p : Side} {k k₂ : ℕ}
    (hle : k ≤ k₂) : (X p).peer k ≤ (X p).peer k₂ := by
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · exact Nat.le_refl _
  cases hsrc : (X p).peerSrc k with
  | none => rw [hwf.peer_none p k hsrc]; exact Nat.zero_le _
  | some j =>
    obtain ⟨hokj, hval⟩ := hwf.peer_some p k j hsrc
    have hbc := hb_pub_peer hsrc hlt
    have hst : StoreTo X ⟨p.other, j, .pub⟩ ⟨p, k₂, .peer⟩ := ⟨rfl, hokj, .inr ⟨rfl, rfl⟩⟩
    cases hsrc₂ : (X p).peerSrc k₂ with
    | none => exact (hc.coh_init _ _ (.inr ⟨rfl, hsrc₂⟩) hst hbc).elim
    | some j₂ =>
      have hval₂ := (hwf.peer_some p k₂ j₂ hsrc₂).2
      rcases Nat.lt_or_ge j₂ j with h | h
      · exact (hc.coh ⟨p.other, j₂, .pub⟩ _ _ (.inl ⟨rfl, rfl, rfl, hsrc₂⟩) hst
          (hb_of_sb ⟨rfl, .inl h⟩) hbc).elim
      · have := own_mono hwf hc (p := p.other) h
        omega

/-- If a call reads the peer's store, and the peer's call that made it read
    a store of this end, that store is an earlier call's. -/
theorem peer_peer_lt (hc : Consistent X) {p : Side} {k j k' : ℕ}
    (hsrc : (X p).peerSrc k = some j) (hsrc' : (X p.other).peerSrc j = some k') :
    k' < k := by
  by_contra hge
  have hpp : p.other.other = p := by cases p <;> rfl
  have h₁ : hb X ⟨p, k', .pub⟩ ⟨p.other, j, .peer⟩ :=
    hb_of_rfAcq ⟨rfl, rfl, hpp.symm, hsrc'⟩
  have h₂ : hb X ⟨p.other, j, .peer⟩ ⟨p.other, j, .pub⟩ :=
    hb_of_sb ⟨rfl, .inr ⟨rfl, by simp [Step.pos]⟩⟩
  have h₃ : hb X ⟨p.other, j, .pub⟩ ⟨p, k, .peer⟩ := hb_of_rfAcq ⟨rfl, rfl, rfl, hsrc⟩
  have h₄ : hb X ⟨p, k, .peer⟩ ⟨p, k', .pub⟩ := by
    refine hb_of_sb ⟨rfl, ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hge) with h | h
    · exact .inl h
    · exact .inr ⟨h, by simp [Step.pos]⟩
  exact hc.acyclic _ (hb_trans (hb_trans (hb_trans h₁ h₂) h₃) h₄)

namespace Runs

variable {N : ℕ}

/-- **The sender's bounds**: on the indices a send reads,
    `head ≤ tail ≤ head + N`. -/
theorem sender_bounds (hwf : WellFormed X) (hc : Consistent X) (hr : Runs N X) (k : ℕ) :
    (X .snd).peer k ≤ (X .snd).own k ∧ (X .snd).own k ≤ (X .snd).peer k + N := by
  constructor
  · cases hsrc : (X .snd).peerSrc k with
    | none => rw [hwf.peer_none .snd k hsrc]; exact Nat.zero_le _
    | some j =>
      obtain ⟨hokj, hval⟩ := hwf.peer_some .snd k j hsrc
      have hne := (hr.rcv_ok j).mp hokj
      cases hsrc' : (X .rcv).peerSrc j with
      | none =>
        have := hwf.peer_none .rcv j hsrc'
        omega
      | some k' =>
        obtain ⟨hokk', hval'⟩ := hwf.peer_some .rcv j k' hsrc'
        have hlt := own_succ_le hwf hc (peer_peer_lt hc (p := .snd) hsrc hsrc') hokk'
        simp only [Side.other] at hval hval' hlt
        omega
  · cases hsrc : (X .snd).ownSrc k with
    | none => rw [hwf.own_none .snd k hsrc]; exact Nat.zero_le _
    | some k' =>
      obtain ⟨hlt, hok, -⟩ := own_src hwf hc hsrc
      have hval := (hwf.own_some .snd k k' hsrc).2
      have := (hr.snd_ok k').mp hok
      have := peer_mono hwf hc (p := .snd) (Nat.le_of_lt hlt)
      omega

/-- **The receiver's bounds**: on the indices a receive reads,
    `head ≤ tail ≤ head + N`. -/
theorem receiver_bounds (hwf : WellFormed X) (hc : Consistent X) (hr : Runs N X) (j : ℕ) :
    (X .rcv).own j ≤ (X .rcv).peer j ∧ (X .rcv).peer j ≤ (X .rcv).own j + N := by
  constructor
  · cases hsrc : (X .rcv).ownSrc j with
    | none => rw [hwf.own_none .rcv j hsrc]; exact Nat.zero_le _
    | some j' =>
      obtain ⟨hlt, hok, -⟩ := own_src hwf hc hsrc
      have hval := (hwf.own_some .rcv j j' hsrc).2
      have := (hr.rcv_ok j').mp hok
      have := peer_mono hwf hc (p := .rcv) (Nat.le_of_lt hlt)
      omega
  · cases hsrc : (X .rcv).peerSrc j with
    | none => rw [hwf.peer_none .rcv j hsrc]; exact Nat.zero_le _
    | some k' =>
      obtain ⟨hokk', hval⟩ := hwf.peer_some .rcv j k' hsrc
      have hroom := (hr.snd_ok k').mp hokk'
      simp only [Side.other] at hval
      cases hsrc' : (X .snd).peerSrc k' with
      | none =>
        have := hwf.peer_none .snd k' hsrc'
        omega
      | some j'' =>
        obtain ⟨hokj'', hval'⟩ := hwf.peer_some .snd k' j'' hsrc'
        have hlt := own_succ_le hwf hc (peer_peer_lt hc (p := .rcv) hsrc hsrc') hokj''
        simp only [Side.other] at hval' hlt
        omega

/-- The code's `len`, on the sender's indices mod `2N`, is their difference. -/
theorem sender_len (hwf : WellFormed X) (hc : Consistent X) (hr : Runs N X) (hN : 0 < N)
    (k : ℕ) :
    len N ((X .snd).own k % (2 * N)) ((X .snd).peer k % (2 * N)) =
      (X .snd).own k - (X .snd).peer k :=
  have ⟨hle, hbound⟩ := hr.sender_bounds hwf hc k
  len_mod hN hle hbound

/-- The code's `len`, on the receiver's indices mod `2N`, is their difference. -/
theorem receiver_len (hwf : WellFormed X) (hc : Consistent X) (hr : Runs N X) (hN : 0 < N)
    (j : ℕ) :
    len N ((X .rcv).peer j % (2 * N)) ((X .rcv).own j % (2 * N)) =
      (X .rcv).peer j - (X .rcv).own j :=
  have ⟨hle, hbound⟩ := hr.receiver_bounds hwf hc j
  len_mod hN hle hbound

end Runs

end CoreFi.Ring.C11
