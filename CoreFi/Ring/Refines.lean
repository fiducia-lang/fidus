import CoreFi.Llts
import CoreFi.Ring.Queue

/-!
# The queue is the llts's channel buffer

The queue the ring implements (`Queue.lean`) is the buffer `γ(c)` of
CoreFi's local semantics (`Llts.lean`, paper §2.5): on a channel `c` with
buffer `q` and bound `N c`, a send prefix steps exactly as the queue's Send
or Loss, and a receive prefix exactly as its Recv; a receive is blocked
exactly when the queue's `empty` is its step.

With `Linearizable.lean` this closes the chain from the code to the
semantics: the ring's two ends implement the queue, and the queue's steps
are the rules Send, Loss and Recv.

The signal word, the pending notification and parking have no counterpart
here: the llts has no notion of them, and the queue has none either.
-/

namespace CoreFi.Ring

/-- Send, read off its outcome. -/
theorem send_iff {α : Type} {N : ℕ} {q q' : List α} {v : α} :
    QueueTr N q (.send v) q' ↔ q.length < N ∧ q' = q ++ [v] :=
  ⟨fun h => by cases h with | send hroom => exact ⟨hroom, rfl⟩,
   by rintro ⟨hroom, rfl⟩; exact .send hroom⟩

/-- Loss, read off its outcome. -/
theorem loss_iff {α : Type} {N : ℕ} {q q' : List α} {v : α} :
    QueueTr N q (.loss v) q' ↔ q.length = N ∧ q' = q :=
  ⟨fun h => by cases h with | loss hfull => exact ⟨hfull, rfl⟩,
   by rintro ⟨hfull, rfl⟩; exact .loss hfull⟩

variable {env : FnEnv} {N : ChanId → ℕ} {c : ChanId} {k : Proc} {σ : LocalStore}
  {γ : ChanView} {q : List Val} {l : LocalLabel} {s' : LocalState}

/-- **Send and Loss.** A send prefix on a channel with buffer `q` steps as
    the queue's Send, the buffer becoming the queue's, or as its Loss, the
    buffer unchanged; the label is the same. -/
theorem send_step {e : Expr} (hq : γ.lookup c = some q) :
    LocalTr env N ⟨.evtPfx (.send c e) k, σ, γ⟩ l s' ↔
      l = .ev (.send c (e.eval σ γ)) ∧ ∃ q',
        (QueueTr (N c) q (.send (e.eval σ γ)) q' ∧ s' = ⟨k, σ, γ.insert c q'⟩) ∨
        (QueueTr (N c) q (.loss (e.eval σ γ)) q' ∧ s' = ⟨k, σ, γ⟩) := by
  constructor
  · intro h
    cases h with
    | evtSend hq' hlt =>
      obtain rfl : _ = q := Option.some.inj (hq' ▸ hq)
      exact ⟨rfl, _, .inl ⟨.send hlt, rfl⟩⟩
    | evtLoss hq' hfull =>
      obtain rfl : _ = q := Option.some.inj (hq' ▸ hq)
      exact ⟨rfl, _, .inr ⟨.loss hfull, rfl⟩⟩
  · rintro ⟨rfl, q', ⟨hs, rfl⟩ | ⟨hl, rfl⟩⟩
    · obtain ⟨hroom, rfl⟩ := send_iff.mp hs
      exact .evtSend hq hroom
    · obtain ⟨hfull, rfl⟩ := loss_iff.mp hl
      exact .evtLoss hq hfull

/-- **Recv.** A receive prefix on a channel with buffer `q` steps as the
    queue's Recv: it takes the front value, binds it, and the buffer becomes
    the queue's. -/
theorem recv_step {x : ℕ} (hq : γ.lookup c = some q) :
    LocalTr env N ⟨.evtPfx (.recv c x) k, σ, γ⟩ l s' ↔
      ∃ v q', QueueTr (N c) q (.recv v) q' ∧ l = .ev (.recv c v) ∧
        s' = ⟨k, storeUpdate σ x v, γ.insert c q'⟩ := by
  constructor
  · intro h
    cases h with
    | evtRecv hq' =>
      obtain rfl : _ = q := Option.some.inj (hq' ▸ hq)
      exact ⟨_, _, .recv, rfl, rfl⟩
  · rintro ⟨v, q', hr, rfl, rfl⟩
    obtain rfl := recv_iff.mp hr
    exact .evtRecv hq

/-- **A blocked receive.** A receive prefix has no step exactly when the
    queue's step is `empty`: `fi_recv` finds nothing where the llts's receive
    is not enabled. -/
theorem recv_blocked_iff {x : ℕ} (hq : γ.lookup c = some q) :
    (¬ ∃ l s', LocalTr env N ⟨.evtPfx (.recv c x) k, σ, γ⟩ l s') ↔
      QueueTr (N c) q .empty q := by
  constructor
  · intro h
    cases q with
    | nil => exact .empty
    | cons v q' => exact absurd ⟨_, _, .evtRecv hq⟩ h
  · rintro he ⟨l, s', h⟩
    obtain ⟨rfl, _⟩ := empty_iff.mp he
    obtain ⟨v, q', hr, _⟩ := (recv_step hq).mp h
    cases hr

end CoreFi.Ring
