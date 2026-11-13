module

public import CoreFi.Glts
public import CoreFi.Ring.Queue

/-!
# The queue is the llts's channel buffer

The queue the ring implements (`Queue.lean`) is the buffer `γ(c)` of
CoreFi's local semantics (`Llts.lean`). On a channel `c` with buffer `q` and
bound `N c`:

* **Any step.** A step that sends on `c` acts on the buffer as the queue's
  Send or Loss, and one that receives on `c` as its Recv, wherever in the term
  the event is and whatever guards it (`localTr_send_queue`,
  `localTr_recv_queue`).
* **At a prefix, exactly.** A send prefix steps exactly as the queue's Send or
  Loss, and a receive prefix exactly as its Recv (`send_step`, `recv_step`);
  a receive is blocked exactly when the queue's `empty` is its step
  (`recv_blocked_iff`).

With `Linearizable.lean` this closes the chain from the code to the
semantics: the ring's two ends implement the queue, and the queue's steps
are the rules Send, Loss and Recv.

The signal word, the pending notification and parking have no counterpart
here: the llts has no notion of them, and the queue has none either.
-/

@[expose] public section

namespace CoreFi.Ring

variable {env : FnEnv} {N : ChanId → ℕ} {c : ChanId} {k : Proc} {σ : LocalStore}
  {γ : ChanView} {q : List Val} {l : LocalLabel} {s' : LocalState}

/-- **Send and Loss.** A send prefix on a channel with buffer `q` steps as
    the queue's Send, the buffer becoming the queue's, or as its Loss, the
    buffer unchanged; the label is the same. -/
theorem send_step {e : Expr} (hq : γ.lookup c = some q) :
    LocalTr env N ⟨.evtPfx (.send c e) k, σ, γ⟩ l s' ↔
      l = .evt (.send c (e.eval σ γ)) ∧ ∃ q',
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
      ∃ v q', QueueTr (N c) q (.recv v) q' ∧ l = .evt (.recv c v) ∧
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

-- ───────────────────────────────────────────────────────────────────
-- Any step of any term
-- ───────────────────────────────────────────────────────────────────

/-- **Any send.** A step whose event is a send on `c`, guarded or not and
    anywhere in the term, acts on the buffer of `c` as the queue's Send or
    Loss. -/
theorem localTr_send_queue {s : LocalState} {v : Val}
    (h : LocalTr env N s l s') (hl : l.base = .send c v) (hq : s.view.lookup c = some q) :
    ∃ q', (QueueTr (N c) q (.send v) q' ∧ s'.view = s.view.insert c q') ∨
      (QueueTr (N c) q (.loss v) q' ∧ s'.view = s.view) := by
  induction h with
  | evtSend hq' hlt =>
    simp only [LocalLabel.base, PrimEvent.send.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    obtain rfl : _ = q := Option.some.inj (hq'.symm.trans hq)
    exact ⟨_, .inl ⟨.send hlt, rfl⟩⟩
  | evtLoss hq' hfull =>
    simp only [LocalLabel.base, PrimEvent.send.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    obtain rfl : _ = q := Option.some.inj (hq'.symm.trans hq)
    exact ⟨_, .inr ⟨.loss hfull, rfl⟩⟩
  | guardT _ _ ih => exact ih (by rwa [gmerge_base] at hl) hq
  | divStep => simp [LocalLabel.base] at hl
  | evtComp => simp [LocalLabel.base] at hl
  | evtRecv _ => simp [LocalLabel.base] at hl
  | extL _ ih => exact ih hl hq
  | extR _ ih => exact ih hl hq
  | extDefaultL _ ih => exact ih hl hq
  | extDefaultR _ ih => exact ih hl hq
  | extDefault _ _ _ ih => exact ih hl hq
  | seqStep _ ih => exact ih hl hq
  | seqTerm _ _ ih => exact ih hl hq
  | muUnfold _ ih => exact ih hl hq

/-- **Any receive.** A step whose event is a receive on `c`, guarded or not
    and anywhere in the term, acts on the buffer of `c` as the queue's Recv. -/
theorem localTr_recv_queue {s : LocalState} {v : Val}
    (h : LocalTr env N s l s') (hl : l.base = .recv c v) (hq : s.view.lookup c = some q) :
    ∃ q', QueueTr (N c) q (.recv v) q' ∧ s'.view = s.view.insert c q' := by
  induction h with
  | evtRecv hq' =>
    simp only [LocalLabel.base, PrimEvent.recv.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    obtain rfl : _ = q := Option.some.inj (hq'.symm.trans hq)
    exact ⟨_, .recv, rfl⟩
  | guardT _ _ ih => exact ih (by rwa [gmerge_base] at hl) hq
  | divStep => simp [LocalLabel.base] at hl
  | evtComp => simp [LocalLabel.base] at hl
  | evtSend _ _ => simp [LocalLabel.base] at hl
  | evtLoss _ _ => simp [LocalLabel.base] at hl
  | extL _ ih => exact ih hl hq
  | extR _ ih => exact ih hl hq
  | extDefaultL _ ih => exact ih hl hq
  | extDefaultR _ ih => exact ih hl hq
  | extDefault _ _ _ ih => exact ih hl hq
  | seqStep _ ih => exact ih hl hq
  | seqTerm _ _ ih => exact ih hl hq
  | muUnfold _ ih => exact ih hl hq

end CoreFi.Ring
