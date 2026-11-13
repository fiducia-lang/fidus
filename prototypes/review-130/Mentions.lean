import CoreFi
open CoreFi Cslib

namespace T13

variable {env : FnEnv} {N : ChanId → ℕ}

/-- A channel-labelled step starts from a term that mentions an event with the label's head. -/
theorem localTr_mentions {P : Evt → Prop} {s s' : LocalState} {l : LocalLabel}
    (h : LocalTr env N s l s') (hl : ∀ a, l.base ≠ .comp a)
    (hP : ∀ e : Evt, e.head = l.base.head → P e) : mentions P s.proc := by
  induction h with
  | divStep | evtComp => exact absurd rfl (hl _)
  | evtSend _ _ | evtLoss _ _ | evtRecv _ => exact Or.inl (hP _ rfl)
  | guardT _ _ ih => rw [gmerge_base] at hl hP; exact ih hl hP
  | extL _ ih => exact Or.inl (ih hl hP)
  | extR _ ih => exact Or.inr (ih hl hP)
  | seqStep _ ih => exact Or.inl (ih hl hP)
  | seqTerm _ _ ih => exact Or.inr (ih hl hP)
  | @muUnfold x ρ _ _ _ _ _ _ _ ih => exact (mentions_substProc ρ (ih hl hP)).elim id id

example {s s' : LocalState} {l : LocalLabel} {c : ChanId} {v : Val}
    (h : LocalTr env N s l s') (hbase : l.base = .send c v) : mentionsSend c s.proc :=
  localTr_mentions h (by simp [hbase]) fun e he => by
    rw [hbase] at he; cases e <;> simp_all [Evt.head, PrimEvent.head, Evt.sendsOn]

example {s s' : LocalState} {l : LocalLabel} {c : ChanId} {v : Val}
    (h : LocalTr env N s l s') (hbase : l.base = .recv c v) : mentionsRecv c s.proc :=
  localTr_mentions h (by simp [hbase]) fun e he => by
    rw [hbase] at he; cases e <;> simp_all [Evt.head, PrimEvent.head, Evt.recvsOn]

end T13
