module

public import CoreFi.Llts

/-!
# The offers at a process's frontier

`waitsOn` and `waitsOnSend`: the receive-offers and the send-offers at the
enabled frontier of a term, by the same descent as `canStep` (guards true,
seq-left terminated). An offer with its buffer premise met is an enabled
step (`canStep_of_waitsOn`), and an offer is a
syntactic mention (`waitsOn_mentionsRecv`, `waitsOnSend_mentionsSend`).

MicroKit's handler loop reads them (`Microkit/Scheduler.lean`): a run that is
back at a receive is over. Deadlock freedom (`Metatheory/DeadlockFree.lean`)
reads them as what a quiet PD waits on.
-/

@[expose] public section

namespace CoreFi

-- ───────────────────────────────────────────────────────────────────
-- waitsOn: the ready receive-offers at a process's enabled frontier
-- ───────────────────────────────────────────────────────────────────

/-- `waitsOn N σ γ ρ c`: at the enabled frontier of `ρ` (guards true, seq-left
    terminated — the same descent as `canStep`) there is a receive-offer on
    channel `c`. Whether the offer can *fire* depends on `γ(c)`; a blocked
    process is one all of whose offers have empty buffers
    (`canStep_of_waitsOn`). -/
def waitsOn (N : ChanId → ℕ) (σ : LocalStore) (γ : ChanView) : Proc → ChanId → Prop
  | .evtPfx (.recv c' _) _, c   => c' = c
  | .guard b ρ, c               => b.eval σ γ = true ∧ waitsOn N σ γ ρ c
  | .extChoice ρ₁ ρ₂, c         => waitsOn N σ γ ρ₁ c ∨ waitsOn N σ γ ρ₂ c
  | .seq ρ₁ ρ₂, c               =>
      waitsOn N σ γ ρ₁ c ∨ (terminated N σ γ ρ₁ ∧ waitsOn N σ γ ρ₂ c)
  | .mu _ ρ, c                  => waitsOn N σ γ ρ c
  | _, _                        => False

/-- A ready receive-offer on a channel with a message available is an enabled
    transition: `waitsOn` mirrors `canStep`'s descent, and at the offer's
    `recv` leaf the non-empty buffer is exactly Recv's premise. -/
theorem canStep_of_waitsOn {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView} :
    ∀ ρ : Proc, ∀ c : ChanId, waitsOn N σ γ ρ c →
      (∃ v q', γ.lookup c = some (v :: q')) → canStep N σ γ ρ
  | .skip, _, hw, _ | .div, _, hw, _ | .rvar _, _, hw, _ => hw.elim
  | .evtPfx (.comp _ _) _, _, hw, _ => hw.elim
  | .evtPfx (.send _ _) _, _, hw, _ => hw.elim
  | .evtPfx (.recv c' x) k, c, hw, hne => by
      rw [waitsOn] at hw
      subst hw
      exact hne
  | .guard b ρ, c, hw, hne => by
      rw [waitsOn] at hw
      exact ⟨hw.1, canStep_of_waitsOn ρ c hw.2 hne⟩
  | .extChoice ρ₁ ρ₂, c, hw, hne => by
      rw [waitsOn] at hw
      rcases hw with hw | hw
      · exact Or.inl (canStep_of_waitsOn ρ₁ c hw hne)
      · exact Or.inr (canStep_of_waitsOn ρ₂ c hw hne)
  | .seq ρ₁ ρ₂, c, hw, hne => by
      rw [waitsOn] at hw
      rcases hw with hw | ⟨ht, hw⟩
      · exact Or.inl (canStep_of_waitsOn ρ₁ c hw hne)
      · exact Or.inr ⟨ht, canStep_of_waitsOn ρ₂ c hw hne⟩
  | .mu x ρ, c, hw, hne => by
      rw [waitsOn] at hw
      rw [canStep]
      exact canStep_of_waitsOn ρ c hw hne

/-- A ready receive-offer is a syntactic receive mention (feeding
    `ChanUsageWf` through the mention invariant). -/
theorem waitsOn_mentionsRecv {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView} :
    ∀ ρ : Proc, ∀ c : ChanId, waitsOn N σ γ ρ c → mentionsRecv c ρ
  | .skip, _, hw | .div, _, hw | .rvar _, _, hw => hw.elim
  | .evtPfx (.comp _ _) _, _, hw => hw.elim
  | .evtPfx (.send _ _) _, _, hw => hw.elim
  | .evtPfx (.recv c' x) k, c, hw => by
      rw [waitsOn] at hw
      exact Or.inl hw
  | .guard b ρ, c, hw => by
      rw [waitsOn] at hw
      exact waitsOn_mentionsRecv ρ c hw.2
  | .extChoice ρ₁ ρ₂, c, hw => by
      rw [waitsOn] at hw
      exact hw.imp (waitsOn_mentionsRecv ρ₁ c) (waitsOn_mentionsRecv ρ₂ c)
  | .seq ρ₁ ρ₂, c, hw => by
      rw [waitsOn] at hw
      exact hw.imp (waitsOn_mentionsRecv ρ₁ c) (fun h => waitsOn_mentionsRecv ρ₂ c h.2)
  | .mu x ρ, c, hw => by
      rw [waitsOn] at hw
      exact waitsOn_mentionsRecv ρ c hw

-- ───────────────────────────────────────────────────────────────────
-- waitsOnSend: the ready send-offers at a process's enabled frontier
-- ───────────────────────────────────────────────────────────────────

/-- `waitsOnSend N σ γ ρ c`: at the enabled frontier of `ρ` (the same descent
    as `waitsOn`) there is a send-offer on channel `c`. A frontier send on a
    channel *with* a buffer entry always steps (Send or Loss), so the only
    send frontier that does not step is one on an entry-less channel: a
    declared **sync** channel awaiting its rendezvous partner (`GammaBufWf`'s
    domain clause). A bufferless send-offer is a genuine *waiting* state,
    blocked on the receiver's readiness. -/
def waitsOnSend (N : ChanId → ℕ) (σ : LocalStore) (γ : ChanView) : Proc → ChanId → Prop
  | .evtPfx (.send c' _) _, c   => c' = c
  | .guard b ρ, c               => b.eval σ γ = true ∧ waitsOnSend N σ γ ρ c
  | .extChoice ρ₁ ρ₂, c         => waitsOnSend N σ γ ρ₁ c ∨ waitsOnSend N σ γ ρ₂ c
  | .seq ρ₁ ρ₂, c               =>
      waitsOnSend N σ γ ρ₁ c ∨ (terminated N σ γ ρ₁ ∧ waitsOnSend N σ γ ρ₂ c)
  | .mu _ ρ, c                  => waitsOnSend N σ γ ρ c
  | _, _                        => False

/-- A ready send-offer is a syntactic send mention (feeding `ChanUsageWf`
    through the mention invariant — the send analogue of
    `waitsOn_mentionsRecv`). -/
theorem waitsOnSend_mentionsSend {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView} :
    ∀ ρ : Proc, ∀ c : ChanId, waitsOnSend N σ γ ρ c → mentionsSend c ρ
  | .skip, _, hw | .div, _, hw | .rvar _, _, hw => hw.elim
  | .evtPfx (.comp _ _) _, _, hw => hw.elim
  | .evtPfx (.recv _ _) _, _, hw => hw.elim
  | .evtPfx (.send c' e) k, c, hw => by
      rw [waitsOnSend] at hw
      exact Or.inl hw
  | .guard b ρ, c, hw => by
      rw [waitsOnSend] at hw
      exact waitsOnSend_mentionsSend ρ c hw.2
  | .extChoice ρ₁ ρ₂, c, hw => by
      rw [waitsOnSend] at hw
      exact hw.imp (waitsOnSend_mentionsSend ρ₁ c) (waitsOnSend_mentionsSend ρ₂ c)
  | .seq ρ₁ ρ₂, c, hw => by
      rw [waitsOnSend] at hw
      exact hw.imp (waitsOnSend_mentionsSend ρ₁ c) (fun h => waitsOnSend_mentionsSend ρ₂ c h.2)
  | .mu x ρ, c, hw => by
      rw [waitsOnSend] at hw
      exact waitsOnSend_mentionsSend ρ c hw

-- ───────────────────────────────────────────────────────────────────
-- What waiting reads, and the step a wait becomes
-- ───────────────────────────────────────────────────────────────────

/-- What a term waits on reads the guards alone. -/
theorem waitsOn_view {N : ChanId → ℕ} {σ : LocalStore} (γ γ' : ChanView) (c : ChanId) :
    ∀ ρ : Proc, waitsOn N σ γ ρ c ↔ waitsOn N σ γ' ρ c
  | .skip | .div | .rvar _ => Iff.rfl
  | .evtPfx e _ => by cases e <;> exact Iff.rfl
  | .guard b ρ => and_congr (by rw [BExpr.eval_view σ γ γ' b]) (waitsOn_view γ γ' c ρ)
  | .extChoice ρ₁ ρ₂ => or_congr (waitsOn_view γ γ' c ρ₁) (waitsOn_view γ γ' c ρ₂)
  | .seq ρ₁ ρ₂ =>
      or_congr (waitsOn_view γ γ' c ρ₁)
        (and_congr (terminated_view γ γ' ρ₁) (waitsOn_view γ γ' c ρ₂))
  | .mu _ ρ => waitsOn_view γ γ' c ρ

/-- `waitsOn` reads the shallow structure only, as `canStep` does: under
    guarded recursion, substitution does not change it. -/
theorem waitsOn_subst {N : ChanId → ℕ} {x : Var} {A : Proc} {σ : LocalStore} {γ : ChanView} {c : ChanId} :
    ∀ ρ : Proc, ρ.recGuarded → (waitsOn N σ γ (substProc x A ρ) c ↔ waitsOn N σ γ ρ c)
  | .skip, _ | .div, _ => Iff.rfl
  | .rvar _, hg => hg.elim
  | .evtPfx e k, _ => by cases e <;> exact Iff.rfl
  | .guard _ ρ, hg => and_congr Iff.rfl (waitsOn_subst ρ hg)
  | .extChoice ρ₁ ρ₂, hg => or_congr (waitsOn_subst ρ₁ hg.1) (waitsOn_subst ρ₂ hg.2)
  | .seq ρ₁ ρ₂, hg =>
      or_congr (waitsOn_subst ρ₁ hg.1) (by
        rcases hg.2 with hg₂ | ⟨hact, -⟩
        · exact and_congr (by rw [terminated_subst hg.1]) (waitsOn_subst ρ₂ hg₂)
        · rw [terminated_subst hg.1]
          exact ⟨fun h => absurd h.1 hact.not_terminated,
            fun h => absurd h.1 hact.not_terminated⟩)
  | .mu y ρ, hg => by
      by_cases h : x == y
      · simp only [substProc, h, ite_true]
      · simp only [substProc, h]
        exact waitsOn_subst ρ hg

/-- **A receive waited on, its buffer holding `v` first, is a step that
    receives `v`**: the descent of `waitsOn` is the llts's. -/
theorem localTr_recv_of_waitsOn {env : FnEnv} {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView}
    {c : ChanId} {v : Val} {q : List Val} (hq : γ.lookup c = some (v :: q)) :
    ∀ ρ : Proc, ρ.recGuarded → ρ.musClosed → waitsOn N σ γ ρ c →
      ∃ l s', LocalTr env N ⟨ρ, σ, γ⟩ l s' ∧ l.base = .recv c v
  | .evtPfx (.recv c' x) k, _, _, hw => by
      obtain rfl : c' = c := hw
      exact ⟨_, _, .evtRecv hq, rfl⟩
  | .evtPfx (.comp _ _) _, _, _, hw | .evtPfx (.send _ _) _, _, _, hw => hw.elim
  | .skip, _, _, hw | .div, _, _, hw | .rvar _, _, _, hw => hw.elim
  | .guard b ρ, hr, hm, hw => by
      obtain ⟨l, ⟨_, _, _⟩, h, hl⟩ := localTr_recv_of_waitsOn hq ρ hr hm hw.2
      exact ⟨_, _, .guardT hw.1 h, by rw [gmerge_base, hl]⟩
  | .extChoice ρ₁ ρ₂, hr, hm, hw => by
      rcases hw with hw | hw
      · obtain ⟨l, ⟨_, _, _⟩, h, hl⟩ := localTr_recv_of_waitsOn hq ρ₁ hr.1 hm.1 hw
        exact ⟨_, _, .extL h, hl⟩
      · obtain ⟨l, ⟨_, _, _⟩, h, hl⟩ := localTr_recv_of_waitsOn hq ρ₂ hr.2 hm.2 hw
        exact ⟨_, _, .extR h, hl⟩
  | .seq ρ₁ ρ₂, hr, hm, hw => by
      rcases hw with hw | ⟨ht, hw⟩
      · obtain ⟨l, ⟨_, _, _⟩, h, hl⟩ := localTr_recv_of_waitsOn hq ρ₁ hr.1 hm.1 hw
        exact ⟨_, _, .seqStep h, hl⟩
      · obtain ⟨l, ⟨_, _, _⟩, h, hl⟩ := localTr_recv_of_waitsOn hq ρ₂ (hr.right ht) hm.2 hw
        exact ⟨_, _, .seqTerm ht h, hl⟩
  | .mu y ρ, hr, hm, hw => by
      obtain ⟨l, s', h, hl⟩ := localTr_recv_of_waitsOn hq ρ hr hm.2 hw
      obtain ⟨s'', h'⟩ := localTr_subst_fwd (x := y) (A := .mu y ρ) h hr hm.2
      exact ⟨l, s'', .muUnfold h', hl⟩

/-- A term that receives on `c` waits on `c`. -/
theorem localTr_recv_waitsOn {env : FnEnv} {N : ChanId → ℕ} {s s' : LocalState} {l : LocalLabel} (h : LocalTr env N s l s')
    {c : ChanId} {v : Val} (hl : l.base = .recv c v) :
    s.proc.recGuarded → waitsOn N s.store s.view s.proc c := by
  induction h with
  | divStep | evtComp | evtSend _ _ | evtLoss _ _ => simp [LocalLabel.base] at hl
  | evtRecv _ =>
    simp only [LocalLabel.base, PrimEvent.recv.injEq] at hl
    exact fun _ => hl.1
  | guardT hb _ ih => exact fun hr => ⟨hb, ih (by rwa [gmerge_base] at hl) hr⟩
  | extL _ ih => exact fun hr => .inl (ih hl hr.1)
  | extR _ ih => exact fun hr => .inr (ih hl hr.2)
  | seqStep _ ih => exact fun hr => .inl (ih hl hr.1)
  | seqTerm ht _ ih => exact fun hr => .inr ⟨ht, ih hl (hr.right ht)⟩
  | @muUnfold y ρ _ _ _ _ _ _ _ ih =>
    exact fun hr => (waitsOn_subst ρ hr).mp (ih hl (recGuarded_subst ρ hr))

end CoreFi
