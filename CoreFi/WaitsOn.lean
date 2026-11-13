module

public import CoreFi.Llts

/-!
# The offers at a process's frontier

`waitsOn` and `waitsOnSend`: the receive-offers and the send-offers at the
enabled frontier of a term, by the same descent as `canStep` (guards true,
seq-left terminated). An offer with its buffer premise met is an enabled
step (`canStep_of_waitsOn`, `canStep_of_waitsOnSend`), and an offer is a
syntactic mention (`waitsOn_mentionsRecv`, `waitsOnSend_mentionsSend`).

The module sits below the glts, whose G-Sync reads them
(`Microkit/PPCall.lean`): a protected run that is back at a receive is over,
and a PD that offers a send is not idle. Deadlock freedom
(`Metatheory/DeadlockFree.lean`) reads them as what a quiet PD waits on.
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
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, c =>
      waitsOn N σ γ ρ₁ c ∨ waitsOn N σ γ ρ₂ c ∨ waitsOn N σ γ ρ_d c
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
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, c, hw, hne => by
      rw [waitsOn] at hw
      rcases hw with hw | hw | hw
      · exact Or.inl (canStep_of_waitsOn ρ₁ c hw hne)
      · exact Or.inr (Or.inl (canStep_of_waitsOn ρ₂ c hw hne))
      · exact Or.inr (Or.inr (canStep_of_waitsOn ρ_d c hw hne))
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
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, c, hw => by
      rw [waitsOn] at hw
      exact hw.imp (waitsOn_mentionsRecv ρ₁ c)
        (fun h => h.imp (waitsOn_mentionsRecv ρ₂ c) (waitsOn_mentionsRecv ρ_d c))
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
    channel *with* a buffer entry always steps (Send or Loss —
    `canStep_of_waitsOnSend`), so the only send frontier that does not step is
    one on an entry-less channel: a declared **sync** channel awaiting its
    rendezvous partner (`GammaBufWf`'s domain clause). That dichotomy is the
    heart of the sync-aware deadlock-freedom rework: a bufferless send-offer
    is a genuine *waiting* state, blocked on the receiver's readiness. -/
def waitsOnSend (N : ChanId → ℕ) (σ : LocalStore) (γ : ChanView) : Proc → ChanId → Prop
  | .evtPfx (.send c' _) _, c   => c' = c
  | .guard b ρ, c               => b.eval σ γ = true ∧ waitsOnSend N σ γ ρ c
  | .extChoice ρ₁ ρ₂, c         => waitsOnSend N σ γ ρ₁ c ∨ waitsOnSend N σ γ ρ₂ c
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, c =>
      waitsOnSend N σ γ ρ₁ c ∨ waitsOnSend N σ γ ρ₂ c ∨ waitsOnSend N σ γ ρ_d c
  | .seq ρ₁ ρ₂, c               =>
      waitsOnSend N σ γ ρ₁ c ∨ (terminated N σ γ ρ₁ ∧ waitsOnSend N σ γ ρ₂ c)
  | .mu _ ρ, c                  => waitsOnSend N σ γ ρ c
  | _, _                        => False

/-- A ready send-offer on a channel with a buffer entry within capacity is an
    enabled transition (Send, or Loss at capacity): `waitsOnSend` mirrors
    `canStep`'s descent, and at the offer's `send` leaf the buffer entry is
    exactly the Send/Loss premise. Contrapositive: a quiet send-offer sits on
    an entry-less — i.e. declared-sync — channel. -/
theorem canStep_of_waitsOnSend {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView} :
    ∀ ρ : Proc, ∀ c : ChanId, waitsOnSend N σ γ ρ c →
      (∃ q, γ.lookup c = some q ∧ q.length ≤ N c) → canStep N σ γ ρ
  | .skip, _, hw, _ | .div, _, hw, _ | .rvar _, _, hw, _ => hw.elim
  | .evtPfx (.comp _ _) _, _, hw, _ => hw.elim
  | .evtPfx (.recv _ _) _, _, hw, _ => hw.elim
  | .evtPfx (.send c' e) k, c, hw, hbuf => by
      rw [waitsOnSend] at hw
      subst hw
      exact hbuf
  | .guard b ρ, c, hw, hbuf => by
      rw [waitsOnSend] at hw
      exact ⟨hw.1, canStep_of_waitsOnSend ρ c hw.2 hbuf⟩
  | .extChoice ρ₁ ρ₂, c, hw, hbuf => by
      rw [waitsOnSend] at hw
      rcases hw with hw | hw
      · exact Or.inl (canStep_of_waitsOnSend ρ₁ c hw hbuf)
      · exact Or.inr (canStep_of_waitsOnSend ρ₂ c hw hbuf)
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, c, hw, hbuf => by
      rw [waitsOnSend] at hw
      rcases hw with hw | hw | hw
      · exact Or.inl (canStep_of_waitsOnSend ρ₁ c hw hbuf)
      · exact Or.inr (Or.inl (canStep_of_waitsOnSend ρ₂ c hw hbuf))
      · exact Or.inr (Or.inr (canStep_of_waitsOnSend ρ_d c hw hbuf))
  | .seq ρ₁ ρ₂, c, hw, hbuf => by
      rw [waitsOnSend] at hw
      rcases hw with hw | ⟨ht, hw⟩
      · exact Or.inl (canStep_of_waitsOnSend ρ₁ c hw hbuf)
      · exact Or.inr ⟨ht, canStep_of_waitsOnSend ρ₂ c hw hbuf⟩
  | .mu x ρ, c, hw, hbuf => by
      rw [waitsOnSend] at hw
      rw [canStep]
      exact canStep_of_waitsOnSend ρ c hw hbuf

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
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, c, hw => by
      rw [waitsOnSend] at hw
      exact hw.imp (waitsOnSend_mentionsSend ρ₁ c)
        (fun h => h.imp (waitsOnSend_mentionsSend ρ₂ c) (waitsOnSend_mentionsSend ρ_d c))
  | .seq ρ₁ ρ₂, c, hw => by
      rw [waitsOnSend] at hw
      exact hw.imp (waitsOnSend_mentionsSend ρ₁ c) (fun h => waitsOnSend_mentionsSend ρ₂ c h.2)
  | .mu x ρ, c, hw => by
      rw [waitsOnSend] at hw
      exact waitsOnSend_mentionsSend ρ c hw

end CoreFi
