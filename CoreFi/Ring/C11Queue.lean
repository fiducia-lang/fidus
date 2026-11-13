module

public import CoreFi.Ring.C11
public import CoreFi.Ring.Queue

/-!
# Under acquire and release, the ring is still the queue

`Ring/Linearizable.lean` shows that the ring's two ends, interleaved, are the
queue of `Ring/Queue.lean`, with four visible steps: Send, Loss, Recv and a
receive that finds nothing. Under C11's acquire and release
(`Ring/C11.lean`) that fails for the fourth. With `N = 2`, a sender can make
two sends and lose a third because it read an old `head`, while the receiver
takes one value and then finds nothing because it read an old `tail`. No
interleaving gives both answers.

What holds is the statement without the receives that find nothing, and a
program cannot see those (it parks). **A send acts when the `head` it read
was current**: place the send of call `k` after as many receives as the
`head` it read, `peer k`. Then

* the queue holds `own k - peer k` values at that point, between `0` and `N`
  (`Runs.sender_bounds`);
* the send goes in exactly when that is below `N`, which is the code's test,
  and is lost exactly when it is `N`;
* every receive placed before it finds a value, because the sender has
  already sent more than it has seen received (`peer k ≤ own k`).

`ops` builds that order for the first `K` calls of the sender, with the
values `val k` they send, and `queue_run` shows it is a run of the queue from
empty. `linearizable` adds the receives the sender has not seen yet: for any
number `H` of receives between what the sender has seen and what it has
sent, there is a run of the queue with the sender's `K` calls, in order and
with the outcomes the code gave them, and `H` receives. By `Queue.fifo_empty`
the receives take the values sent, in order.

The two lemmas that say which `H` an execution has: `recv_exists` (every
receive the sender has seen was made) and `recv_lt_own` (a receive that was
made took a value some send had published).

Executions are finite here: the order puts a send that read an old `head`
before the receives it did not see, and an execution in which the sender
reads an old `head` for ever has no such order of type `ω`.
-/

@[expose] public section

namespace CoreFi.Ring.C11

open Cslib

variable {α : Type} {X : Exec} {N : ℕ}

/-- The own index of an end's first call is the initial one. -/
theorem own_zero (hwf : WellFormed X) (hc : Consistent X) (p : Side) : (X p).own 0 = 0 := by
  cases hsrc : (X p).ownSrc 0 with
  | none => exact hwf.own_none p 0 hsrc
  | some m => exact absurd (own_src hwf hc hsrc).1 (Nat.not_lt_zero _)

/-- The own index goes up by one after a call that published, and stays
    after one that did not. -/
theorem own_succ (hwf : WellFormed X) (hc : Consistent X) (p : Side) (k : ℕ) :
    ((X p).ok k → (X p).own (k + 1) = (X p).own k + 1) ∧
      (¬ (X p).ok k → (X p).own (k + 1) = (X p).own k) := by
  have hmono := own_mono hwf hc (p := p) (Nat.le_add_right k 1)
  cases hsrc : (X p).ownSrc (k + 1) with
  | none =>
    have hno := own_src_none hc hsrc k (Nat.lt_succ_self k)
    have := hwf.own_none p (k + 1) hsrc
    exact ⟨fun h => absurd h hno, fun _ => by omega⟩
  | some m =>
    obtain ⟨hmk, hokm, hbetween⟩ := own_src hwf hc hsrc
    have hval := (hwf.own_some p (k + 1) m hsrc).2
    refine ⟨fun hok => ?_, fun hno => ?_⟩
    · have : m = k := by
        by_contra hne
        exact hbetween k (by omega) (Nat.lt_succ_self k) hok
      subst this
      exact hval
    · have hlt : m < k := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hmk) with h | h
        · exact h
        · exact absurd (h ▸ hokm) hno
      have := own_succ_le hwf hc hlt hokm
      omega

/-- Every own index up to that of a call that published is that of a call
    that published. -/
theorem own_exists (hwf : WellFormed X) (hc : Consistent X) {p : Side} {j h : ℕ}
    (hok : (X p).ok j) (hle : h ≤ (X p).own j) : ∃ j', (X p).ok j' ∧ (X p).own j' = h := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact ⟨j, hok, rfl⟩
    cases hsrc : (X p).ownSrc j with
    | none =>
      have := hwf.own_none p j hsrc
      omega
    | some m =>
      obtain ⟨hmj, hokm, -⟩ := own_src hwf hc hsrc
      have hval := (hwf.own_some p j m hsrc).2
      exact ih m hmj hokm (by omega)

/-- **Every receive the sender has seen was made.** -/
theorem recv_exists (hwf : WellFormed X) (hc : Consistent X) {k h : ℕ}
    (hlt : h < (X .snd).peer k) : ∃ j, (X .rcv).ok j ∧ (X .rcv).own j = h := by
  cases hsrc : (X .snd).peerSrc k with
  | none =>
    have := hwf.peer_none .snd k hsrc
    omega
  | some j =>
    obtain ⟨hokj, hval⟩ := hwf.peer_some .snd k j hsrc
    simp only [Side.other] at hokj hval
    exact own_exists hwf hc hokj (by omega)

/-- **A receive that was made took a value some send had published**: its
    index is below the sender's, after the send whose store it read. -/
theorem recv_lt_own (hwf : WellFormed X) (hc : Consistent X) (hr : Runs N X) {j k' K : ℕ}
    (hok : (X .rcv).ok j) (hsrc : (X .rcv).peerSrc j = some k') (hlt : k' < K) :
    (X .rcv).own j < (X .snd).own K := by
  obtain ⟨hokk', hval⟩ := hwf.peer_some .rcv j k' hsrc
  simp only [Side.other] at hokk' hval
  have := (hr.rcv_ok j).mp hok
  have := own_succ_le hwf hc hlt hokk'
  omega

/-- The receives the sender has seen before its call `K`: the `head` its
    last call read. -/
def seen (X : Exec) : ℕ → ℕ
  | 0 => 0
  | K + 1 => (X .snd).peer K

theorem seen_le_peer (hwf : WellFormed X) (hc : Consistent X) (K : ℕ) :
    seen X K ≤ (X .snd).peer K := by
  cases K with
  | zero => exact Nat.zero_le _
  | succ K => exact peer_mono hwf hc (Nat.le_succ K)

/-- `d` receives, taking the queue's first `d` values. -/
def recvs (q : List α) (d : ℕ) : List (Op α) :=
  (q.take d).map .recv

/-- The receives are steps of the queue. -/
theorem recvs_run (N : ℕ) (q : List α) (d : ℕ) (hd : d ≤ q.length) :
    (queueLTS α N).MTr q (recvs q d) (q.drop d) := by
  induction d generalizing q with
  | zero => exact .refl
  | succ d ih =>
    cases q with
    | nil => simp at hd
    | cons v q =>
      exact .stepL (QueueTr.recv (N := N)) (ih q (by simpa using hd))

/-- What the sender's call `k` is to the queue: a Send if the code's test
    found room, a Loss if not. -/
def outcome (X : Exec) (N : ℕ) (val : ℕ → α) (k : ℕ) : Op α :=
  if (X .snd).own k < (X .snd).peer k + N then .send (val k) else .loss (val k)

/-- The order for the sender's first `K` calls, and the queue it leaves:
    before call `k`, the receives that call saw and the one before it did
    not; then the call. -/
def ops (X : Exec) (N : ℕ) (val : ℕ → α) : ℕ → List (Op α) × List α
  | 0 => ([], [])
  | K + 1 =>
    let r := ops X N val K
    let d := (X .snd).peer K - seen X K
    (r.1 ++ recvs r.2 d ++ [outcome X N val K],
      if (X .snd).own K < (X .snd).peer K + N then r.2.drop d ++ [val K] else r.2.drop d)

/-- **The order is a run of the queue**, which then holds what the sender has
    sent and not seen received. -/
theorem queue_run (hwf : WellFormed X) (hc : Consistent X) (hr : Runs N X) (val : ℕ → α)
    (K : ℕ) :
    (queueLTS α N).MTr [] (ops X N val K).1 (ops X N val K).2 ∧
      (ops X N val K).2.length + seen X K = (X .snd).own K := by
  induction K with
  | zero => exact ⟨.refl, by simp [ops, seen, own_zero hwf hc]⟩
  | succ K ih =>
    obtain ⟨hrun, hlen⟩ := ih
    obtain ⟨hlo, hhi⟩ := hr.sender_bounds hwf hc K
    have hseen := seen_le_peer hwf hc K
    obtain ⟨hsucc, hstay⟩ := own_succ hwf hc .snd K
    have hd : (X .snd).peer K - seen X K ≤ (ops X N val K).2.length := by omega
    have hpop := recvs_run N _ _ hd
    have hlen' : ((ops X N val K).2.drop ((X .snd).peer K - seen X K)).length +
        (X .snd).peer K = (X .snd).own K := by
      rw [List.length_drop]
      omega
    have hs : seen X (K + 1) = (X .snd).peer K := rfl
    by_cases htest : (X .snd).own K < (X .snd).peer K + N
    · have hok := (hr.snd_ok K).mpr htest
      refine ⟨?_, ?_⟩
      · simp only [ops, outcome, htest, ↓reduceIte]
        exact LTS.MTr.stepR _ (LTS.MTr.comp _ hrun hpop) (QueueTr.send (by omega))
      · simp only [ops, htest, ↓reduceIte, hs, List.length_append, List.length_singleton]
        have := hsucc hok
        omega
    · have hno : ¬ (X .snd).ok K := fun h => htest ((hr.snd_ok K).mp h)
      refine ⟨?_, ?_⟩
      · simp only [ops, outcome, htest, ↓reduceIte]
        exact LTS.MTr.stepR _ (LTS.MTr.comp _ hrun hpop) (QueueTr.loss (by omega))
      · simp only [ops, htest, ↓reduceIte, hs]
        have := hstay hno
        omega

/-- A send, in or lost. -/
def _root_.CoreFi.Ring.Op.isCall : Op α → Bool
  | .send _ | .loss _ => true
  | _ => false

/-- A receive that took a value. -/
def _root_.CoreFi.Ring.Op.isRecv : Op α → Bool
  | .recv _ => true
  | _ => false

theorem recvs_isRecv (q : List α) (d : ℕ) : ∀ μ ∈ recvs q d, μ.isRecv = true := by
  intro μ hμ
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hμ
  rfl

theorem recvs_length (q : List α) (d : ℕ) (hd : d ≤ q.length) : (recvs q d).length = d := by
  simp [recvs, hd]

theorem outcome_isCall (val : ℕ → α) (k : ℕ) : (outcome X N val k).isCall = true := by
  unfold outcome
  split <;> rfl

/-- The sender's calls in the order are its first `K`, in order, with the
    outcomes the code gave them. -/
theorem ops_calls (val : ℕ → α) (K : ℕ) :
    (ops X N val K).1.filter Op.isCall = (List.range K).map (outcome X N val) := by
  induction K with
  | zero => simp [ops]
  | succ K ih =>
    have hnone : (recvs (ops X N val K).2 ((X .snd).peer K - seen X K)).filter Op.isCall = [] := by
      rw [List.filter_eq_nil_iff]
      intro μ hμ
      have := recvs_isRecv _ _ μ hμ
      cases μ <;> simp_all [Op.isRecv, Op.isCall]
    simp [ops, List.range_succ, ih, hnone, outcome_isCall]

/-- The order holds only sends and receives that took a value. -/
theorem ops_visible (val : ℕ → α) (K : ℕ) :
    ∀ μ ∈ (ops X N val K).1, μ.isCall = true ∨ μ.isRecv = true := by
  induction K with
  | zero => simp [ops]
  | succ K ih =>
    intro μ hμ
    simp only [ops, List.mem_append, List.mem_singleton] at hμ
    rcases hμ with (hμ | hμ) | rfl
    · exact ih μ hμ
    · exact .inr (recvs_isRecv _ _ μ hμ)
    · exact .inl (outcome_isCall val K)

/-- The receives in the order are those the sender has seen. -/
theorem ops_recvs (hwf : WellFormed X) (hc : Consistent X) (hr : Runs N X) (val : ℕ → α)
    (K : ℕ) : ((ops X N val K).1.filter Op.isRecv).length = seen X K := by
  induction K with
  | zero => simp [ops, seen]
  | succ K ih =>
    obtain ⟨-, hlen⟩ := queue_run hwf hc hr val K
    obtain ⟨hlo, -⟩ := hr.sender_bounds hwf hc K
    have hseen := seen_le_peer hwf hc K
    have hd : (X .snd).peer K - seen X K ≤ (ops X N val K).2.length := by omega
    have hall : (recvs (ops X N val K).2 ((X .snd).peer K - seen X K)).filter Op.isRecv =
        recvs (ops X N val K).2 ((X .snd).peer K - seen X K) :=
      List.filter_eq_self.mpr (recvs_isRecv _ _)
    have hcall : (outcome X N val K).isRecv = false := by
      unfold outcome
      split <;> rfl
    have hs : seen X (K + 1) = (X .snd).peer K := rfl
    simp only [ops, List.filter_append, List.length_append, ih, hall, recvs_length _ _ hd,
      List.filter_cons, hcall, List.filter_nil, hs]
    simp
    omega

/-- **Under acquire and release, the ring is the queue**, the receives that
    find nothing left out. For the sender's first `K` calls and any number
    `H` of receives between what the sender has seen and what it has sent,
    there is a run of the queue from empty with exactly those: the sender's
    calls in order with the code's outcomes, `H` receives, and nothing else. -/
theorem linearizable (hwf : WellFormed X) (hc : Consistent X) (hr : Runs N X) (val : ℕ → α)
    (K H : ℕ) (hseen : seen X K ≤ H) (hsent : H ≤ (X .snd).own K) :
    ∃ μs q, (queueLTS α N).MTr [] μs q ∧
      μs.filter Op.isCall = (List.range K).map (outcome X N val) ∧
      (μs.filter Op.isRecv).length = H ∧
      ∀ μ ∈ μs, μ.isCall = true ∨ μ.isRecv = true := by
  obtain ⟨hrun, hlen⟩ := queue_run hwf hc hr val K
  have hd : H - seen X K ≤ (ops X N val K).2.length := by omega
  have hall : (recvs (ops X N val K).2 (H - seen X K)).filter Op.isRecv =
      recvs (ops X N val K).2 (H - seen X K) :=
    List.filter_eq_self.mpr (recvs_isRecv _ _)
  have hnone : (recvs (ops X N val K).2 (H - seen X K)).filter Op.isCall = [] := by
    rw [List.filter_eq_nil_iff]
    intro μ hμ
    have := recvs_isRecv _ _ μ hμ
    cases μ <;> simp_all [Op.isRecv, Op.isCall]
  refine ⟨(ops X N val K).1 ++ recvs (ops X N val K).2 (H - seen X K), _,
    LTS.MTr.comp _ hrun (recvs_run N _ _ hd), ?_, ?_, ?_⟩
  · rw [List.filter_append, hnone, List.append_nil, ops_calls]
  · rw [List.filter_append, List.length_append, ops_recvs hwf hc hr, hall, recvs_length _ _ hd]
    omega
  · intro μ hμ
    rcases List.mem_append.mp hμ with hμ | hμ
    · exact ops_visible val K μ hμ
    · exact .inr (recvs_isRecv _ _ μ hμ)

end CoreFi.Ring.C11
