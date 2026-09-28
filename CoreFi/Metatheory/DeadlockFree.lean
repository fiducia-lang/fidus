import CoreFi.Glts
import CoreFi.WellFormed
import CoreFi.Invariants
import CoreFi.Metatheory.Preservation
import CoreFi.Metatheory.SubjectReduction
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Deadlock freedom (thm:deadlock-freedom)

> Every reachable configuration of a well-formed system has an enabled global
> transition, **or** some PD waits on an environment channel (parked awaiting
> an interrupt).

The open-system assumption is made explicit in the conclusion rather than as
an environment transition rule, which would make the theorem trivially true
whenever an interrupt channel exists. The platform's receive-headed dispatch
(`recvHeaded`, carried by `WellFormed`) is what excludes silently quiescent
PDs.

## Proof structure

1. **Blocked trichotomy** (`blocked_trichotomy`): a shallowly-guarded process
   with Wf3-disciplined choices, each of whose mentioned send channels is
   buffered within capacity (async) or entry-less (sync), either `canStep`s,
   is `terminated`, waits on a receive (`waitsOn`) or holds a ready send-offer
   on an entry-less channel (`waitsOnSend`, a blocked rendezvous sender).
   Buffered sends never block; the blocking primitives are an empty-buffer
   receive and a bufferless send.
2. **The invocation** (`DFInv`, `GlobalState.invocation`): at every reachable
   state a declared PD's residual satisfies the `LocalWf` bundle
   (`SubjectReduction`), and so does its invocation — the residual, or the
   fresh body once the residual has terminated (MK-Restart). An invocation is
   never `terminated`: a fresh body is receive-headed.
3. **Channel-mention invariant** (`MentionsBounded`): runtime processes
   mention only channels their declared body mentions, so a wait certifies
   declaredness (`ChanUsageWf`) and the channel's kind is read off the buffer
   invariant (buffered ⇒ async, entry-less ⇒ sync).
4. **Core** (`waitsEnv_of_quiet`): if every declared PD is quiet, each waits —
   receive-side with no message, or sync-send-side with no buffer entry. If no
   receive-wait faces the environment, every wait yields a `dependsOn` edge
   inside `pds`, and a finite edge-total set has a cycle, against Wf2.
   `deadlock_freedom` discharges quietness by lifting a local step to an
   `Ileave` step.
-/

namespace CoreFi

open Cslib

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

-- ───────────────────────────────────────────────────────────────────
-- Receive-headed bodies: never terminated, always offering
-- ───────────────────────────────────────────────────────────────────

/-- A receive-headed process is never `terminated`: its head positions are
    receive prefixes (or choices/seqs of them), none of which terminate. -/
theorem recvHeaded_not_terminated {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView} :
    ∀ ρ : Proc, recvHeaded ρ → ¬ terminated N σ γ ρ
  | .evtPfx (.recv _ _) _, _, ht => by rw [terminated] at ht; exact ht
  | .extChoice _ _, _, ht => by rw [terminated] at ht; exact ht
  | .seq ρ₁ ρ₂, hr, ht => by
      rw [terminated] at ht
      exact recvHeaded_not_terminated ρ₁ hr ht.1
  | .mu x ρ, hr, ht => by
      rw [terminated] at ht
      exact recvHeaded_not_terminated ρ hr ht
  | .skip, hr, _ | .div, hr, _ | .rvar _, hr, _ => hr.elim
  | .evtPfx (.comp _ _) _, hr, _ => hr.elim
  | .evtPfx (.send _ _) _, hr, _ => hr.elim
  | .guard _ _, hr, _ => hr.elim
  | .extChoiceDefault _ _ _, hr, _ => hr.elim

/-- A receive-headed process always has a ready receive-offer — its head
    receives are unguarded, so they sit at the enabled frontier regardless of
    the state. -/
theorem recvHeaded_waits {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView} :
    ∀ ρ : Proc, recvHeaded ρ → ∃ c, waitsOn N σ γ ρ c
  | .evtPfx (.recv c _) k, _ => ⟨c, by rw [waitsOn]⟩
  | .extChoice ρ₁ ρ₂, hr => by
      obtain ⟨c, hw⟩ := recvHeaded_waits ρ₁ hr.1
      exact ⟨c, by rw [waitsOn]; exact Or.inl hw⟩
  | .seq ρ₁ ρ₂, hr => by
      obtain ⟨c, hw⟩ := recvHeaded_waits ρ₁ hr
      exact ⟨c, by rw [waitsOn]; exact Or.inl hw⟩
  | .mu x ρ, hr => by
      obtain ⟨c, hw⟩ := recvHeaded_waits ρ hr
      exact ⟨c, by rw [waitsOn]; exact hw⟩
  | .skip, hr | .div, hr | .rvar _, hr => hr.elim
  | .evtPfx (.comp _ _) _, hr => hr.elim
  | .evtPfx (.send _ _) _, hr => hr.elim
  | .guard _ _, hr => hr.elim
  | .extChoiceDefault _ _ _, hr => hr.elim

-- ───────────────────────────────────────────────────────────────────
-- Blocked trichotomy (now four dispositions):
-- canStep ∨ terminated ∨ waitsOn ∨ bufferless waitsOnSend
-- ───────────────────────────────────────────────────────────────────

/-- An enabled branch (true collected guard) of a well-formed branch tree
    yields a step or a ready offer: the leaf under the true guards is an event
    prefix or `Ω` (`branchWf`); computations, `Ω` and buffered sends step,
    receives offer, and a *bufferless* (declared-sync) send is a ready
    send-offer awaiting its rendezvous partner. The send hypothesis is
    kind-split: every mentioned send channel is either buffered within
    capacity (async, via `GammaBufWf`) or entry-less (sync). -/
theorem branch_enabled {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView} :
    ∀ ρ : Proc, branchWf ρ → ∀ pr ∈ branchesOf ρ, pr.1.eval σ γ = true →
      (∀ c, mentionsSend c ρ →
        (∃ q, γ.lookup c = some q ∧ q.length ≤ N c) ∨ γ.lookup c = none) →
      canStep N σ γ ρ ∨ (∃ c, waitsOn N σ γ ρ c) ∨
        (∃ c, waitsOnSend N σ γ ρ c ∧ γ.lookup c = none)
  | .evtPfx (.comp _ _) _, _, _, _, _, _ => Or.inl trivial
  | .evtPfx (.send c e) k, _, _, _, _, hsb => by
      rcases hsb c (Or.inl rfl) with hbuf | hnone
      · exact Or.inl hbuf
      · exact Or.inr (Or.inr ⟨c, rfl, hnone⟩)
  | .evtPfx (.recv c x) k, _, _, _, _, _ => Or.inr (Or.inl ⟨c, rfl⟩)
  | .div, _, _, _, _, _ => Or.inl trivial
  | .guard b ρ, hb, pr, hpr, heval, hsb => by
      rw [branchesOf] at hpr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpr
      simp only [BExpr.eval, Bool.and_eq_true] at heval
      have hsb' : ∀ c, mentionsSend c ρ →
          (∃ qq, γ.lookup c = some qq ∧ qq.length ≤ N c) ∨ γ.lookup c = none :=
        fun c hc => hsb c hc
      rcases branch_enabled ρ hb q hq heval.2 hsb' with hc | ⟨c, hw⟩ | ⟨c, hw, hn⟩
      · exact Or.inl (by rw [canStep]; exact ⟨heval.1, hc⟩)
      · exact Or.inr (Or.inl ⟨c, by rw [waitsOn]; exact ⟨heval.1, hw⟩⟩)
      · exact Or.inr (Or.inr ⟨c, by rw [waitsOnSend]; exact ⟨heval.1, hw⟩, hn⟩)
  | .extChoice ρ₁ ρ₂, hb, pr, hpr, heval, hsb => by
      rw [branchesOf] at hpr
      have hsb₁ : ∀ c, mentionsSend c ρ₁ →
          (∃ q, γ.lookup c = some q ∧ q.length ≤ N c) ∨ γ.lookup c = none :=
        fun c hc => hsb c (Or.inl hc)
      have hsb₂ : ∀ c, mentionsSend c ρ₂ →
          (∃ q, γ.lookup c = some q ∧ q.length ≤ N c) ∨ γ.lookup c = none :=
        fun c hc => hsb c (Or.inr hc)
      rcases List.mem_append.mp hpr with hin | hin
      · rcases branch_enabled ρ₁ hb.1 pr hin heval hsb₁ with hc | ⟨c, hw⟩ | ⟨c, hw, hn⟩
        · exact Or.inl (by rw [canStep]; exact Or.inl hc)
        · exact Or.inr (Or.inl ⟨c, by rw [waitsOn]; exact Or.inl hw⟩)
        · exact Or.inr (Or.inr ⟨c, by rw [waitsOnSend]; exact Or.inl hw, hn⟩)
      · rcases branch_enabled ρ₂ hb.2 pr hin heval hsb₂ with hc | ⟨c, hw⟩ | ⟨c, hw, hn⟩
        · exact Or.inl (by rw [canStep]; exact Or.inr hc)
        · exact Or.inr (Or.inl ⟨c, by rw [waitsOn]; exact Or.inr hw⟩)
        · exact Or.inr (Or.inr ⟨c, by rw [waitsOnSend]; exact Or.inr hw, hn⟩)
  | .skip, hb, _, _, _, _ => hb.elim
  | .rvar _, hb, _, _, _, _ => hb.elim
  | .seq _ _, hb, _, _, _, _ => hb.elim
  | .mu _ _, hb, _, _, _, _ => hb.elim
  | .extChoiceDefault _ _ _, hb, _, _, _, _ => hb.elim

/-- With every collected guard false, a well-formed branch tree has no enabled
    transition (leaves carry the ⊤-guard, so an all-false tree has no exposed
    leaf at all). -/
theorem branches_disabled {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView} :
    ∀ ρ : Proc, branchWf ρ → (∀ pr ∈ branchesOf ρ, ¬ pr.1.eval σ γ = true) →
      ¬ canStep N σ γ ρ
  | .evtPfx e k, _, hall, _ => by
      exact hall (.tt, .evtPfx e k) (by simp [branchesOf]) (by simp [BExpr.eval])
  | .div, _, hall, _ => by
      exact hall (.tt, .div) (by simp [branchesOf]) (by simp [BExpr.eval])
  | .guard b ρ, hb, hall, hc => by
      rw [canStep] at hc
      refine branches_disabled ρ hb ?_ hc.2
      intro pr hpr heval
      refine hall (.and b pr.1, pr.2) ?_ ?_
      · rw [branchesOf]
        exact List.mem_map.mpr ⟨pr, hpr, rfl⟩
      · simp only [BExpr.eval, Bool.and_eq_true]
        exact ⟨hc.1, heval⟩
  | .extChoice ρ₁ ρ₂, hb, hall, hc => by
      rw [canStep] at hc
      have hall₁ : ∀ pr ∈ branchesOf ρ₁, ¬ pr.1.eval σ γ = true := fun pr hpr =>
        hall pr (by rw [branchesOf]; exact List.mem_append.mpr (Or.inl hpr))
      have hall₂ : ∀ pr ∈ branchesOf ρ₂, ¬ pr.1.eval σ γ = true := fun pr hpr =>
        hall pr (by rw [branchesOf]; exact List.mem_append.mpr (Or.inr hpr))
      rcases hc with hc | hc
      · exact branches_disabled ρ₁ hb.1 hall₁ hc
      · exact branches_disabled ρ₂ hb.2 hall₂ hc
  | .skip, hb, _, _ => hb.elim
  | .rvar _, hb, _, _ => hb.elim
  | .seq _ _, hb, _, _ => hb.elim
  | .mu _ _, hb, _, _ => hb.elim
  | .extChoiceDefault _ _ _, hb, _, _ => hb.elim

/-- **Blocked trichotomy** — now *four* dispositions. A shallowly-guarded
    process with Wf3-disciplined choices, each of whose mentioned send channels
    is either buffered within capacity (async) or entry-less (declared sync),
    either steps, has successfully finished, waits on a receive, or holds a
    ready send-offer on an entry-less channel (a blocked sync rendezvous
    sender). The blocking primitives are an empty-buffer receive and a
    bufferless send: computations and `Ω` always step, buffered sends never
    block (Send/Loss), false-guard branch trees are rescued by Wf3
    exhaustiveness (plain choice) or the default escape. -/
theorem blocked_trichotomy {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView} :
    ∀ ρ : Proc, ρ.recGuarded → choicesWf ρ →
      (∀ c, mentionsSend c ρ →
        (∃ q, γ.lookup c = some q ∧ q.length ≤ N c) ∨ γ.lookup c = none) →
      canStep N σ γ ρ ∨ terminated N σ γ ρ ∨ (∃ c, waitsOn N σ γ ρ c) ∨
        (∃ c, waitsOnSend N σ γ ρ c ∧ γ.lookup c = none)
  | .skip, _, _, _ => Or.inr (Or.inl trivial)
  | .div, _, _, _ => Or.inl trivial
  | .rvar _, hg, _, _ => hg.elim
  | .evtPfx (.comp _ _) _, _, _, _ => Or.inl trivial
  | .evtPfx (.send c e) k, _, _, hsb => by
      rcases hsb c (Or.inl rfl) with hbuf | hnone
      · exact Or.inl hbuf
      · exact Or.inr (Or.inr (Or.inr ⟨c, rfl, hnone⟩))
  | .evtPfx (.recv c x) k, _, _, _ => Or.inr (Or.inr (Or.inl ⟨c, rfl⟩))
  | .guard _ _, _, hw, _ => hw.elim
  | .extChoice ρ₁ ρ₂, hg, hw, hsb => by
      obtain ⟨hb₁, hb₂, hdisj, hex⟩ := hw
      obtain ⟨pr, hpr, heval⟩ := hex σ γ
      have hsb₁ : ∀ c, mentionsSend c ρ₁ →
          (∃ q, γ.lookup c = some q ∧ q.length ≤ N c) ∨ γ.lookup c = none :=
        fun c hc => hsb c (Or.inl hc)
      have hsb₂ : ∀ c, mentionsSend c ρ₂ →
          (∃ q, γ.lookup c = some q ∧ q.length ≤ N c) ∨ γ.lookup c = none :=
        fun c hc => hsb c (Or.inr hc)
      rcases List.mem_append.mp hpr with hin | hin
      · rcases branch_enabled ρ₁ hb₁ pr hin heval hsb₁ with hc | ⟨c, hw'⟩ | ⟨c, hw', hn⟩
        · exact Or.inl (by rw [canStep]; exact Or.inl hc)
        · exact Or.inr (Or.inr (Or.inl ⟨c, by rw [waitsOn]; exact Or.inl hw'⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨c, by rw [waitsOnSend]; exact Or.inl hw', hn⟩))
      · rcases branch_enabled ρ₂ hb₂ pr hin heval hsb₂ with hc | ⟨c, hw'⟩ | ⟨c, hw', hn⟩
        · exact Or.inl (by rw [canStep]; exact Or.inr hc)
        · exact Or.inr (Or.inr (Or.inl ⟨c, by rw [waitsOn]; exact Or.inr hw'⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨c, by rw [waitsOnSend]; exact Or.inr hw', hn⟩))
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, hg, hw, hsb => by
      obtain ⟨hb₁, hb₂, hdisj, hwd⟩ := hw
      have hsb₁ : ∀ c, mentionsSend c ρ₁ →
          (∃ q, γ.lookup c = some q ∧ q.length ≤ N c) ∨ γ.lookup c = none :=
        fun c hc => hsb c (Or.inl hc)
      have hsb₂ : ∀ c, mentionsSend c ρ₂ →
          (∃ q, γ.lookup c = some q ∧ q.length ≤ N c) ∨ γ.lookup c = none :=
        fun c hc => hsb c (Or.inr (Or.inl hc))
      have hsbd : ∀ c, mentionsSend c ρ_d →
          (∃ q, γ.lookup c = some q ∧ q.length ≤ N c) ∨ γ.lookup c = none :=
        fun c hc => hsb c (Or.inr (Or.inr hc))
      by_cases hen : ∃ pr ∈ branchesOf ρ₁ ++ branchesOf ρ₂, pr.1.eval σ γ = true
      · obtain ⟨pr, hpr, heval⟩ := hen
        rcases List.mem_append.mp hpr with hin | hin
        · rcases branch_enabled ρ₁ hb₁ pr hin heval hsb₁ with hc | ⟨c, hw'⟩ | ⟨c, hw', hn⟩
          · exact Or.inl (by rw [canStep]; exact Or.inl hc)
          · exact Or.inr (Or.inr (Or.inl ⟨c, by rw [waitsOn]; exact Or.inl hw'⟩))
          · exact Or.inr (Or.inr (Or.inr
              ⟨c, by rw [waitsOnSend]; exact Or.inl hw', hn⟩))
        · rcases branch_enabled ρ₂ hb₂ pr hin heval hsb₂ with hc | ⟨c, hw'⟩ | ⟨c, hw', hn⟩
          · exact Or.inl (by rw [canStep]; exact Or.inr (Or.inl hc))
          · exact Or.inr (Or.inr (Or.inl ⟨c, by rw [waitsOn]; exact Or.inr (Or.inl hw')⟩))
          · exact Or.inr (Or.inr (Or.inr
              ⟨c, by rw [waitsOnSend]; exact Or.inr (Or.inl hw'), hn⟩))
      · push_neg at hen
        have hnc₁ : ¬ canStep N σ γ ρ₁ := branches_disabled ρ₁ hb₁
          (fun pr hpr => hen pr (List.mem_append.mpr (Or.inl hpr)))
        have hnc₂ : ¬ canStep N σ γ ρ₂ := branches_disabled ρ₂ hb₂
          (fun pr hpr => hen pr (List.mem_append.mpr (Or.inr hpr)))
        rcases blocked_trichotomy ρ_d hg.2.2 hwd hsbd with hc | ht | ⟨c, hw'⟩ | ⟨c, hw', hn⟩
        · exact Or.inl (by rw [canStep]; exact Or.inr (Or.inr hc))
        · exact Or.inr (Or.inl (by rw [terminated]; exact ⟨hnc₁, hnc₂, ht⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨c, by rw [waitsOn]; exact Or.inr (Or.inr hw')⟩))
        · exact Or.inr (Or.inr (Or.inr
            ⟨c, by rw [waitsOnSend]; exact Or.inr (Or.inr hw'), hn⟩))
  | .seq ρ₁ ρ₂, hg, hw, hsb => by
      have hsb₁ : ∀ c, mentionsSend c ρ₁ →
          (∃ q, γ.lookup c = some q ∧ q.length ≤ N c) ∨ γ.lookup c = none :=
        fun c hc => hsb c (Or.inl hc)
      have hsb₂ : ∀ c, mentionsSend c ρ₂ →
          (∃ q, γ.lookup c = some q ∧ q.length ≤ N c) ∨ γ.lookup c = none :=
        fun c hc => hsb c (Or.inr hc)
      rcases blocked_trichotomy ρ₁ hg.1 hw.1 hsb₁ with hc | ht | ⟨c, hw'⟩ | ⟨c, hw', hn⟩
      · exact Or.inl (by rw [canStep]; exact Or.inl hc)
      · rcases blocked_trichotomy ρ₂ hg.2 hw.2 hsb₂ with hc | ht₂ | ⟨c, hw'⟩ | ⟨c, hw', hn⟩
        · exact Or.inl (by rw [canStep]; exact Or.inr ⟨ht, hc⟩)
        · exact Or.inr (Or.inl (by rw [terminated]; exact ⟨ht, ht₂⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨c, by rw [waitsOn]; exact Or.inr ⟨ht, hw'⟩⟩))
        · exact Or.inr (Or.inr (Or.inr
            ⟨c, by rw [waitsOnSend]; exact Or.inr ⟨ht, hw'⟩, hn⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨c, by rw [waitsOn]; exact Or.inl hw'⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨c, by rw [waitsOnSend]; exact Or.inl hw', hn⟩))
  | .mu x ρ, hg, hw, hsb => by
      have hsb' : ∀ c, mentionsSend c ρ →
          (∃ q, γ.lookup c = some q ∧ q.length ≤ N c) ∨ γ.lookup c = none :=
        fun c hc => hsb c hc
      rcases blocked_trichotomy ρ hg hw hsb' with hc | ht | ⟨c, hw'⟩ | ⟨c, hw', hn⟩
      · exact Or.inl (by rw [canStep]; exact hc)
      · exact Or.inr (Or.inl (by rw [terminated]; exact ht))
      · exact Or.inr (Or.inr (Or.inl ⟨c, by rw [waitsOn]; exact hw'⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨c, by rw [waitsOnSend]; exact hw', hn⟩))

-- ───────────────────────────────────────────────────────────────────
-- The invocation: bundle, mentions, non-termination, steps, waits
-- ───────────────────────────────────────────────────────────────────

/-- The body's `LocalWf` bundle, from the `WellFormed` by-construction facts. -/
theorem WellFormed.bodyWf {prog : Program} (hwf : WellFormed prog) {p : PDId}
    {pd : Orchestration} (hpd : prog.orchestrations.lookup p = some pd) :
    LocalWf pd.notifiedBody :=
  ⟨hwf.notifiedClosed p pd hpd, hwf.notifiedGuarded p pd hpd,
   hwf.notifiedMusClosed p pd hpd, hwf.wf3 p pd hpd⟩

theorem bodyOf_eq {prog : Program} {p : PDId} {pd : Orchestration}
    (hpd : prog.orchestrations.lookup p = some pd) :
    bodyOf prog p = pd.notifiedBody := by
  simp [bodyOf, hpd]

theorem exists_orchestration_of_mem_pds {prog : Program} {p : PDId} (hp : p ∈ prog.pds) :
    ∃ pd, prog.orchestrations.lookup p = some pd :=
  Finmap.mem_iff.mp (Finmap.mem_keys.mp hp)

/-- Runtime channel usage is bounded by the declared body's. -/
def MentionsBounded (prog : Program) (p : PDId) (ρ : Proc) : Prop :=
  (∀ c, mentionsSend c ρ → mentionsSend c (bodyOf prog p)) ∧
  (∀ c, mentionsRecv c ρ → mentionsRecv c (bodyOf prog p))

/-- The deadlock-freedom runtime invariant: every declared PD's residual
    satisfies the `LocalWf` bundle, with body-bounded channel mentions. -/
def DFInv (prog : Program) (gs : GlobalState) : Prop :=
  ∀ p ∈ prog.pds, LocalWf (gs.proc p) ∧ MentionsBounded prog p (gs.proc p)

/-- The bundle of a declared PD's invocation: the residual's, or the body's. -/
theorem DFInv.invocation_localWf {prog : Program} {gs : GlobalState}
    (hwf : WellFormed prog) (hdf : DFInv prog gs) {p : PDId} (hp : p ∈ prog.pds) :
    LocalWf (gs.invocation prog p) := by
  obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
  rcases gs.invocation_cases prog p with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h]
  · rw [bodyOf_eq hpd]; exact hwf.bodyWf hpd
  · exact (hdf p hp).1

/-- The mentions of an invocation are bounded by the body's. -/
theorem DFInv.invocation_mentionsBounded {prog : Program} {gs : GlobalState}
    (hdf : DFInv prog gs) {p : PDId} (hp : p ∈ prog.pds) :
    MentionsBounded prog p (gs.invocation prog p) := by
  rcases gs.invocation_cases prog p with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h]
  · exact ⟨fun _ h => h, fun _ h => h⟩
  · exact (hdf p hp).2

/-- A declared PD's invocation is never `terminated`: a terminated residual
    restarts, and the fresh body is receive-headed. -/
theorem WellFormed.invocation_not_terminated {prog : Program} {gs : GlobalState}
    (hwf : WellFormed prog) {p : PDId} (hp : p ∈ prog.pds) :
    ¬ terminated prog.capacity (gs.store p) gs.chan (gs.invocation prog p) := by
  obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
  refine gs.invocation_not_terminated ?_
  rw [bodyOf_eq hpd]
  exact recvHeaded_not_terminated _ (hwf.recvHeadedBodies p pd hpd)

/-- A `canStep`-enabled invocation has an actual local step (agreement,
    `localTr_of_canStep`, which needs the bundle). -/
theorem DFInv.invocation_localTr_of_canStep {prog : Program} {env : FnEnv} {gs : GlobalState}
    (hwf : WellFormed prog) (hdf : DFInv prog gs) {p : PDId} (hp : p ∈ prog.pds)
    (hc : canStep prog.capacity (gs.store p) gs.chan (gs.invocation prog p)) :
    ∃ l s', LocalTr env prog.capacity (gs.invocationState prog p) l s' := by
  have hk := hdf.invocation_localWf hwf hp
  exact localTr_of_canStep _ (recGuarded_of_closed_allMuGuarded _ hk.1 hk.2.1) hk.2.2.1 hc

/-- A quiet invocation waits on some channel — a ready receive-offer, or a
    ready send-offer on an entry-less (declared sync) channel: the trichotomy
    cannot land on `canStep` (quiet) nor on `terminated` (an invocation never
    is). -/
theorem DFInv.invocation_waits {prog : Program} {gs : GlobalState}
    (hwf : WellFormed prog) (hdf : DFInv prog gs) {p : PDId} (hp : p ∈ prog.pds)
    (hnc : ¬ canStep prog.capacity (gs.store p) gs.chan (gs.invocation prog p))
    (hsb : ∀ c, mentionsSend c (gs.invocation prog p) →
      (∃ q, gs.chan.lookup c = some q ∧ q.length ≤ prog.capacity c) ∨
        gs.chan.lookup c = none) :
    (∃ c, waitsOn prog.capacity (gs.store p) gs.chan (gs.invocation prog p) c) ∨
      (∃ c, waitsOnSend prog.capacity (gs.store p) gs.chan (gs.invocation prog p) c ∧
        gs.chan.lookup c = none) := by
  have hk := hdf.invocation_localWf hwf hp
  rcases blocked_trichotomy _ (recGuarded_of_closed_allMuGuarded _ hk.1 hk.2.1) hk.2.2.2 hsb
      with hc | ht | ⟨c, hw⟩ | ⟨c, hw, hn⟩
  · exact absurd hc hnc
  · exact absurd ht (hwf.invocation_not_terminated hp)
  · exact Or.inl ⟨c, hw⟩
  · exact Or.inr ⟨c, hw, hn⟩

-- ───────────────────────────────────────────────────────────────────
-- Channel mentions: substitution and backwards preservation
-- ───────────────────────────────────────────────────────────────────

/-- Mentions of a substituted term come from the term or the substituend
    (generic in the event predicate `P` — substitution rewrites no events). -/
theorem mentions_substProc {P : Evt → Prop} {x : Var} {A : Proc} :
    ∀ ρ : Proc, mentions P (substProc x A ρ) → mentions P A ∨ mentions P ρ
  | .skip, h => by rw [substProc, mentions] at h; exact h.elim
  | .div, h => by rw [substProc, mentions] at h; exact h.elim
  | .rvar y, h => by
      rw [substProc] at h
      by_cases hxy : x == y
      · rw [if_pos hxy] at h; exact Or.inl h
      · rw [if_neg hxy, mentions] at h; exact h.elim
  | .seq ρ₁ ρ₂, h => by
      rw [substProc, mentions] at h
      rw [mentions]
      rcases h with h | h
      · exact (mentions_substProc ρ₁ h).imp_right Or.inl
      · exact (mentions_substProc ρ₂ h).imp_right Or.inr
  | .evtPfx e k, h => by
      rw [substProc, mentions] at h
      rw [mentions]
      rcases h with h | h
      · exact Or.inr (Or.inl h)
      · exact (mentions_substProc k h).imp_right Or.inr
  | .guard b ρ, h => by
      rw [substProc, mentions] at h
      rw [mentions]
      exact mentions_substProc ρ h
  | .extChoice ρ₁ ρ₂, h => by
      rw [substProc, mentions] at h
      rw [mentions]
      rcases h with h | h
      · exact (mentions_substProc ρ₁ h).imp_right Or.inl
      · exact (mentions_substProc ρ₂ h).imp_right Or.inr
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, h => by
      rw [substProc, mentions] at h
      rw [mentions]
      rcases h with h | h | h
      · exact (mentions_substProc ρ₁ h).imp_right Or.inl
      · exact (mentions_substProc ρ₂ h).imp_right (Or.inr ∘ Or.inl)
      · exact (mentions_substProc ρ_d h).imp_right (Or.inr ∘ Or.inr)
  | .mu y ρ, h => by
      rw [substProc] at h
      by_cases hxy : x == y
      · rw [if_pos hxy] at h; exact Or.inr h
      · rw [if_neg hxy, mentions] at h
        rw [mentions]
        exact mentions_substProc ρ h

/-- Local steps only shrink mentions (μ-unfolding duplicates the loop, whose
    mentions the loop already has) — generic in the event predicate `P`. -/
theorem localTr_mentions_back {env : FnEnv} {N : ChanId → ℕ} {P : Evt → Prop}
    {s s' : LocalState} {l : LocalLabel} (h : LocalTr env N s l s') :
    mentions P s'.proc → mentions P s.proc := by
  induction h with
  | divStep => exact id
  | evtComp => exact fun hc => by rw [mentions]; exact Or.inr hc
  | evtSend _ _ => exact fun hc => by rw [mentions]; exact Or.inr hc
  | evtLoss _ _ => exact fun hc => by rw [mentions]; exact Or.inr hc
  | evtRecv _ => exact fun hc => by rw [mentions]; exact Or.inr hc
  | guardT _ _ ih => exact fun hc => by rw [mentions]; exact ih hc
  | extL _ ih => exact fun hc => by rw [mentions]; exact Or.inl (ih hc)
  | extR _ ih => exact fun hc => by rw [mentions]; exact Or.inr (ih hc)
  | extDefaultL _ ih => exact fun hc => by rw [mentions]; exact Or.inl (ih hc)
  | extDefaultR _ ih =>
      exact fun hc => by rw [mentions]; exact Or.inr (Or.inl (ih hc))
  | extDefault _ _ _ ih =>
      exact fun hc => by rw [mentions]; exact Or.inr (Or.inr (ih hc))
  | seqStep _ ih =>
      intro hc
      rw [mentions] at hc
      rw [mentions]
      exact hc.imp_left ih
  | seqTerm _ _ ih => exact fun hc => by rw [mentions]; exact Or.inr (ih hc)
  | @muUnfold x ρ _ _ _ _ _ _ _ ih =>
      intro hc
      rcases mentions_substProc ρ (ih hc) with h | h
      · exact h
      · rw [mentions]; exact h

-- ───────────────────────────────────────────────────────────────────
-- Sync offers: the DF runtime invariant survives a rendezvous
-- ───────────────────────────────────────────────────────────────────

/-- The `LocalWf` bundle survives firing a send offer (offer analogue of
    `localWf_preserved`; the offer constructors have the same structural
    shape as the llts rules, so the induction is identical). -/
theorem localWf_sendOffer {env : FnEnv} {N : ChanId → ℕ}
    {s : LocalState} {c : ChanId} {v : Val} {s' : LocalState}
    (h : SendOffer env N s c v s') :
    s.proc.closed → s.proc.allMuGuarded → s.proc.musClosed →
    (choicesWf s.proc ∨ branchWf s.proc) →
    LocalWf s'.proc := by
  induction h with
  | here =>
      intro hc hg hm hw
      exact ⟨hc, hg, hm, hw.elim id id⟩
  | guardT _ _ ih =>
      intro hc hg hm hw
      exact ih hc hg hm (Or.inr (hw.elim (fun h => h.elim) id))
  | extL _ ih =>
      intro hc hg hm hw
      exact ih hc.1 hg.1 hm.1 (Or.inr (hw.elim (fun h => h.1) (fun h => h.1)))
  | extR _ ih =>
      intro hc hg hm hw
      exact ih hc.2 hg.2 hm.2 (Or.inr (hw.elim (fun h => h.2.1) (fun h => h.2)))
  | extDefaultL _ ih =>
      intro hc hg hm hw
      exact ih hc.1 hg.1 hm.1 (Or.inr (hw.elim (fun h => h.1) (fun h => h.elim)))
  | extDefaultR _ ih =>
      intro hc hg hm hw
      exact ih hc.2.1 hg.2.1 hm.2.1 (Or.inr (hw.elim (fun h => h.2.1) (fun h => h.elim)))
  | extDefault _ _ _ ih =>
      intro hc hg hm hw
      exact ih hc.2.2 hg.2.2 hm.2.2 (Or.inl (hw.elim (fun h => h.2.2.2) (fun h => h.elim)))
  | seqStep _ ih =>
      intro hc hg hm hw
      have hw' := hw.elim id (fun h => h.elim)
      obtain ⟨hc', hg', hm', hcw'⟩ := ih hc.1 hg.1 hm.1 (Or.inl hw'.1)
      exact ⟨⟨hc', hc.2⟩, ⟨hg', hg.2⟩, ⟨hm', hm.2⟩, ⟨hcw', hw'.2⟩⟩
  | seqTerm _ _ ih =>
      intro hc hg hm hw
      have hw' := hw.elim id (fun h => h.elim)
      exact ih hc.2 hg.2 hm.2 (Or.inl hw'.2)
  | @muUnfold y ρ _ _ _ _ _ _ ih =>
      intro hc hg hm hw
      have hw' : choicesWf (Proc.mu y ρ) := hw.elim id (fun h => h.elim)
      exact ih
        (Proc.closed_substProc hc hc)
        (allMuGuarded_subst hg ρ hm.2 hg.2)
        (musClosed_subst hm ρ hm.2)
        (Or.inl (choicesWf_subst hw' hm ρ hm.2 hw'))

/-- `RecvOffer` analogue of `localWf_sendOffer`. -/
theorem localWf_recvOffer {env : FnEnv} {N : ChanId → ℕ}
    {s : LocalState} {c : ChanId} {v : Val} {s' : LocalState}
    (h : RecvOffer env N s c v s') :
    s.proc.closed → s.proc.allMuGuarded → s.proc.musClosed →
    (choicesWf s.proc ∨ branchWf s.proc) →
    LocalWf s'.proc := by
  induction h with
  | here =>
      intro hc hg hm hw
      exact ⟨hc, hg, hm, hw.elim id id⟩
  | guardT _ _ ih =>
      intro hc hg hm hw
      exact ih hc hg hm (Or.inr (hw.elim (fun h => h.elim) id))
  | extL _ ih =>
      intro hc hg hm hw
      exact ih hc.1 hg.1 hm.1 (Or.inr (hw.elim (fun h => h.1) (fun h => h.1)))
  | extR _ ih =>
      intro hc hg hm hw
      exact ih hc.2 hg.2 hm.2 (Or.inr (hw.elim (fun h => h.2.1) (fun h => h.2)))
  | extDefaultL _ ih =>
      intro hc hg hm hw
      exact ih hc.1 hg.1 hm.1 (Or.inr (hw.elim (fun h => h.1) (fun h => h.elim)))
  | extDefaultR _ ih =>
      intro hc hg hm hw
      exact ih hc.2.1 hg.2.1 hm.2.1 (Or.inr (hw.elim (fun h => h.2.1) (fun h => h.elim)))
  | extDefault _ _ _ ih =>
      intro hc hg hm hw
      exact ih hc.2.2 hg.2.2 hm.2.2 (Or.inl (hw.elim (fun h => h.2.2.2) (fun h => h.elim)))
  | seqStep _ ih =>
      intro hc hg hm hw
      have hw' := hw.elim id (fun h => h.elim)
      obtain ⟨hc', hg', hm', hcw'⟩ := ih hc.1 hg.1 hm.1 (Or.inl hw'.1)
      exact ⟨⟨hc', hc.2⟩, ⟨hg', hg.2⟩, ⟨hm', hm.2⟩, ⟨hcw', hw'.2⟩⟩
  | seqTerm _ _ ih =>
      intro hc hg hm hw
      have hw' := hw.elim id (fun h => h.elim)
      exact ih hc.2 hg.2 hm.2 (Or.inl hw'.2)
  | @muUnfold y ρ _ _ _ _ _ _ ih =>
      intro hc hg hm hw
      have hw' : choicesWf (Proc.mu y ρ) := hw.elim id (fun h => h.elim)
      exact ih
        (Proc.closed_substProc hc hc)
        (allMuGuarded_subst hg ρ hm.2 hg.2)
        (musClosed_subst hm ρ hm.2)
        (Or.inl (choicesWf_subst hw' hm ρ hm.2 hw'))

/-- Bundle form, for chaining. -/
theorem localWf_sendOffer' {env : FnEnv} {N : ChanId → ℕ}
    {s : LocalState} {c : ChanId} {v : Val} {s' : LocalState}
    (h : SendOffer env N s c v s') (hΓwf : LocalWf s.proc) : LocalWf s'.proc :=
  localWf_sendOffer h hΓwf.1 hΓwf.2.1 hΓwf.2.2.1 (Or.inl hΓwf.2.2.2)

theorem localWf_recvOffer' {env : FnEnv} {N : ChanId → ℕ}
    {s : LocalState} {c : ChanId} {v : Val} {s' : LocalState}
    (h : RecvOffer env N s c v s') (hΓwf : LocalWf s.proc) : LocalWf s'.proc :=
  localWf_recvOffer h hΓwf.1 hΓwf.2.1 hΓwf.2.2.1 (Or.inl hΓwf.2.2.2)

/-- Firing an offer only shrinks mentions (offer analogue of
    `localTr_mentions_back`). -/
theorem sendOffer_mentions_back {env : FnEnv} {N : ChanId → ℕ} {P : Evt → Prop}
    {s : LocalState} {c : ChanId} {v : Val} {s' : LocalState}
    (h : SendOffer env N s c v s') :
    mentions P s'.proc → mentions P s.proc := by
  induction h with
  | here => exact fun hc => Or.inr hc
  | guardT _ _ ih => exact fun hc => ih hc
  | extL _ ih => exact fun hc => Or.inl (ih hc)
  | extR _ ih => exact fun hc => Or.inr (ih hc)
  | extDefaultL _ ih => exact fun hc => Or.inl (ih hc)
  | extDefaultR _ ih => exact fun hc => Or.inr (Or.inl (ih hc))
  | extDefault _ _ _ ih => exact fun hc => Or.inr (Or.inr (ih hc))
  | seqStep _ ih =>
      intro hc
      rw [mentions] at hc
      rw [mentions]
      exact hc.imp_left ih
  | seqTerm _ _ ih => exact fun hc => Or.inr (ih hc)
  | @muUnfold x ρ _ _ _ _ _ _ ih =>
      intro hc
      rcases mentions_substProc ρ (ih hc) with h | h
      · exact h
      · exact h

theorem recvOffer_mentions_back {env : FnEnv} {N : ChanId → ℕ} {P : Evt → Prop}
    {s : LocalState} {c : ChanId} {v : Val} {s' : LocalState}
    (h : RecvOffer env N s c v s') :
    mentions P s'.proc → mentions P s.proc := by
  induction h with
  | here => exact fun hc => Or.inr hc
  | guardT _ _ ih => exact fun hc => ih hc
  | extL _ ih => exact fun hc => Or.inl (ih hc)
  | extR _ ih => exact fun hc => Or.inr (ih hc)
  | extDefaultL _ ih => exact fun hc => Or.inl (ih hc)
  | extDefaultR _ ih => exact fun hc => Or.inr (Or.inl (ih hc))
  | extDefault _ _ _ ih => exact fun hc => Or.inr (Or.inr (ih hc))
  | seqStep _ ih =>
      intro hc
      rw [mentions] at hc
      rw [mentions]
      exact hc.imp_left ih
  | seqTerm _ _ ih => exact fun hc => Or.inr (ih hc)
  | @muUnfold x ρ _ _ _ _ _ _ ih =>
      intro hc
      rcases mentions_substProc ρ (ih hc) with h | h
      · exact h
      · exact h

/-- `DFInv` is preserved by every global transition: `Ileave` moves exactly the
    stepping PD by one local step of its invocation, which carries the bundle
    (`localWf_step`) and bounds the mentions (`localTr_mentions_back`); `G-Sync`
    moves the two endpoints by one offer each. -/
theorem dfInv_step {prog : Program} {env : FnEnv} {gs gs' : GlobalState}
    {α : GlobalLabel} (hwf : WellFormed prog)
    (h : GlobalTr prog env gs α gs') (hdf : DFInv prog gs) : DFInv prog gs' := by
  cases h with
  | @ileave p₀ l sp' gs hloc =>
      intro q hq
      by_cases hqp : q = p₀
      · subst hqp
        have hmb := hdf.invocation_mentionsBounded hq
        rw [GlobalState.setLocalFrom_proc_self]
        exact ⟨localWf_step hloc (hdf.invocation_localWf hwf hq),
          fun c hc => hmb.1 c (localTr_mentions_back hloc hc),
          fun c hc => hmb.2 c (localTr_mentions_back hloc hc)⟩
      · rw [gs.setLocalFrom_proc_ne sp' hqp]
        exact hdf q hq
  | @gSync c ch v ss' sr' gs hch hkind hΓ hne hs hr =>
      intro q hq
      by_cases hqr : q = ch.receiver
      · subst hqr
        have hmb := hdf.invocation_mentionsBounded hq
        rw [GlobalState.setLocalFrom_proc_self]
        exact ⟨localWf_recvOffer' hr (hdf.invocation_localWf hwf hq),
          fun c' hc' => hmb.1 c' (recvOffer_mentions_back hr hc'),
          fun c' hc' => hmb.2 c' (recvOffer_mentions_back hr hc')⟩
      · rw [(gs.setLocalFrom ch.sender ss').setLocalFrom_proc_ne sr' hqr]
        by_cases hqs : q = ch.sender
        · subst hqs
          have hmb := hdf.invocation_mentionsBounded hq
          rw [GlobalState.setLocalFrom_proc_self]
          exact ⟨localWf_sendOffer' hs (hdf.invocation_localWf hwf hq),
            fun c' hc' => hmb.1 c' (sendOffer_mentions_back hs hc'),
            fun c' hc' => hmb.2 c' (sendOffer_mentions_back hs hc')⟩
        · rw [gs.setLocalFrom_proc_ne ss' hqs]
          exact hdf q hq

/-- `Skip` satisfies the bundle. -/
theorem localWf_skip : LocalWf .skip := ⟨trivial, trivial, trivial, trivial⟩

/-- `DFInv` holds at the initial configuration: every PD is parked at `Skip`,
    which mentions nothing. -/
theorem dfInv_init (prog : Program) (initStore : InitStoreFn) (Γ₀ : ChanState) :
    DFInv prog (initGlobalState initStore Γ₀) :=
  fun _ _ => ⟨localWf_skip, fun _ h => h.elim, fun _ h => h.elim⟩

/-- `DFInv` holds at every reachable configuration. -/
theorem dfInv_reachable {prog : Program} {env : FnEnv} {gs₀ gs : GlobalState}
    (hwf : WellFormed prog) (hdf₀ : DFInv prog gs₀)
    (hreach : Reachable prog env gs₀ gs) : DFInv prog gs := by
  obtain ⟨μs, hsteps⟩ := hreach
  revert hdf₀
  induction hsteps with
  | refl => exact id
  | stepL hstep _ ih => exact fun h => ih (dfInv_step hwf hstep h)

-- ───────────────────────────────────────────────────────────────────
-- Finite acyclic relations have sinks
-- ───────────────────────────────────────────────────────────────────

/-- In a finite non-empty set with a globally acyclic relation, there exists a
    **sink**: an element with no R-successor within the set. -/
theorem dag_has_sink {α : Type*} [DecidableEq α] {R : α → α → Prop}
    (S : Finset α) (hne : S.Nonempty)
    (hacyclic : ∀ x, ¬ Relation.TransGen R x x) :
    ∃ p ∈ S, ∀ q ∈ S, ¬ R p q := by
  by_contra hall
  push_neg at hall
  choose f hfmem hfR using
    show ∀ p, p ∈ S → ∃ q, q ∈ S ∧ R p q from
      fun p hp => let ⟨q, hq, hr⟩ := hall p hp; ⟨q, hq, hr⟩
  obtain ⟨p₀, hp₀⟩ := hne
  let g : ℕ → ↑S := fun n => n.rec ⟨p₀, hp₀⟩ fun _ ⟨x, hx⟩ => ⟨f x hx, hfmem x hx⟩
  have hgR : ∀ n, R (g n).val (g (n + 1)).val := fun n => hfR (g n).val (g n).prop
  have hchain : ∀ i j, i < j → Relation.TransGen R (g i).val (g j).val := by
    intro i j hij; induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
      · exact .single (hgR i)
      · exact (ih hlt).tail (hgR j)
  have hcard : Fintype.card ↑S < Fintype.card (Fin (S.card + 1)) := by
    simp [Fintype.card_fin, Fintype.card_coe]
  obtain ⟨⟨i, _⟩, ⟨j, _⟩, hne_ij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (f := fun i : Fin (S.card + 1) => g i.val) hcard
  have heq' : (g i).val = (g j).val := congr_arg Subtype.val heq
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with hij | hij
  · exact hacyclic _ (heq' ▸ hchain i j hij)
  · exact hacyclic _ (heq'.symm ▸ hchain j i hij)

-- ───────────────────────────────────────────────────────────────────
-- Deadlock freedom
-- ───────────────────────────────────────────────────────────────────

/-- PD `p` is parked on environment channel `c`: its invocation has a ready
    receive-offer on `c`, `c`'s sender is the (unmodelled) environment, and no message is
    available — the "idle awaiting an interrupt" configuration, distinguished
    from deadlock in thm:deadlock-freedom's conclusion. -/
def WaitsOnEnv (prog : Program) (gs : GlobalState) (p : PDId) (c : ChanId) : Prop :=
  waitsOn prog.capacity (gs.store p) gs.chan (gs.invocation prog p) c ∧
  prog.envChan c ∧
  ∀ v q', gs.chan.lookup c ≠ some (v :: q')

/-- **Core of thm:deadlock-freedom, independent of the composition.** If every
    declared PD is *quiet* — none of their invocations has an enabled local
    step — then some PD is parked on an environment channel. The argument:
    every quiet declared PD waits, receive-side with no message available or
    sync-send-side with no buffer entry (`DFInv.invocation_waits`); if no receive-wait faces the environment,
    every wait yields a `dependsOn` edge inside `pds` — receive-waits point at
    the declared sender, sync send-waits at the declared receiver — and a
    finite edge-total set has a cycle, against Wf2.

    `deadlock_freedom` discharges the quietness hypothesis by lifting a local
    step to an `Ileave` step. -/
theorem waitsEnv_of_quiet {prog : Program} {gs : GlobalState}
    (hwf : WellFormed prog) (hne : prog.pds.Nonempty)
    (hinv : Invariants prog prog.capacity gs) (hdf : DFInv prog gs)
    (hquiet : ∀ p ∈ prog.pds,
      ¬ canStep prog.capacity (gs.store p) gs.chan (gs.invocation prog p)) :
    ∃ p ∈ prog.pds, ∃ c, WaitsOnEnv prog gs p c := by
  classical
  -- Kind-split send bound: every mentioned send channel is declared
  -- (mention invariant → `ChanUsageWf`); by kind it is either buffered
  -- within capacity (async, ΓBufWf) or entry-less (sync, ΓBufWf's domain
  -- clause).
  have hsb : ∀ p ∈ prog.pds, ∀ c, mentionsSend c (gs.invocation prog p) →
      (∃ q, gs.chan.lookup c = some q ∧ q.length ≤ prog.capacity c) ∨
      gs.chan.lookup c = none := by
    intro p hp c hc
    obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
    have hcbody : mentionsSend c pd.notifiedBody := by
      have := (hdf.invocation_mentionsBounded hp).1 c hc
      rwa [bodyOf_eq hpd] at this
    obtain ⟨ch, hch, -⟩ := (hwf.chanUsage p pd hpd).1 c hcbody
    cases hkind : ch.kind with
    | async =>
        left
        have hasync : c ∈ prog.asyncChans :=
          Program.mem_asyncChans_of_lookup hch hkind
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp ((hinv.gamWf.1 c).mpr hasync)
        refine ⟨q, hq, ?_⟩
        have := hinv.gamWf.2 c hasync
        rwa [ChanState.qlen, hq, Option.getD_some] at this
    | sync =>
        exact Or.inr (hinv.gamWf.lookup_none_of_sync hch hkind)
  -- Every declared PD waits: on a receive with no message available (for a
  -- sync receive the buffer is *absent*, which the `≠ some (v :: q')`
  -- phrasing covers), or on a sync send with no buffer entry — a blocked
  -- rendezvous sender.
  have hwaits : ∀ p ∈ prog.pds,
      (∃ c, waitsOn prog.capacity (gs.store p) gs.chan (gs.invocation prog p) c ∧
        ∀ v q', gs.chan.lookup c ≠ some (v :: q')) ∨
      (∃ c, waitsOnSend prog.capacity (gs.store p) gs.chan (gs.invocation prog p) c ∧
        gs.chan.lookup c = none) := by
    intro p hp
    rcases hdf.invocation_waits hwf hp (hquiet p hp) (hsb p hp)
        with ⟨c, hw⟩ | ⟨c, hw, hn⟩
    · refine Or.inl ⟨c, hw, fun v q' hlk => hquiet p hp ?_⟩
      exact canStep_of_waitsOn _ c hw ⟨v, q', hlk⟩
    · exact Or.inr ⟨c, hw, hn⟩
  by_cases henv : ∃ p ∈ prog.pds, ∃ c,
      waitsOn prog.capacity (gs.store p) gs.chan (gs.invocation prog p) c ∧ prog.envChan c
  · -- Some PD is parked on an environment channel (receiver-side only:
    -- send-waiters never face the environment — `ChanEndpointsWf` puts
    -- every declared receiver inside pds).
    obtain ⟨p, hp, c, hw, hec⟩ := henv
    refine ⟨p, hp, c, hw, hec, fun v q' hlk => hquiet p hp ?_⟩
    exact canStep_of_waitsOn _ c hw ⟨v, q', hlk⟩
  · -- No environment waiter: every waited channel yields a dependency edge
    -- inside pds — receive-waits point at the declared sender (as before);
    -- sync send-waits point at the declared receiver, the NEW
    -- sender→receiver edge of the strengthened Wf2 (`dependsOn`). A finite
    -- non-empty edge-total set has a cycle, against Wf2.
    exfalso
    push_neg at henv
    have hedge : ∀ p ∈ prog.pds, ∃ q ∈ prog.pds, dependsOn prog p q := by
      intro p hp
      have hmb := hdf.invocation_mentionsBounded hp
      obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
      rcases hwaits p hp with ⟨c, hw, _⟩ | ⟨c, hw, hnone⟩
      · -- Receive-wait: edge p → sender(c).
        have hcbody : mentionsRecv c pd.notifiedBody := by
          have := hmb.2 c (waitsOn_mentionsRecv _ c hw)
          rwa [bodyOf_eq hpd] at this
        obtain ⟨ch, hch, hrecv⟩ := (hwf.chanUsage p pd hpd).2 c hcbody
        have hsender : ch.sender ∈ prog.pds := by
          by_contra hout
          exact henv p hp c hw ⟨ch, hch, hout⟩
        refine ⟨ch.sender, hsender, c, ?_, ?_⟩
        · simp only [Program.chans]
          exact Finmap.mem_keys.mpr (Finmap.mem_iff.mpr ⟨_, hch⟩)
        · simp only [hch]
          exact Or.inl ⟨hrecv.symm, trivial⟩
      · -- Sync send-wait: edge p → receiver(c). The channel is declared
        -- (mention + `ChanUsageWf`); its kind is sync because it has no
        -- buffer entry (ΓBufWf's domain clause); its receiver is a
        -- declared PD (`ChanEndpointsWf`) — no environment case for sends.
        have hcbody : mentionsSend c pd.notifiedBody := by
          have := hmb.1 c (waitsOnSend_mentionsSend _ c hw)
          rwa [bodyOf_eq hpd] at this
        obtain ⟨ch, hch, hsend⟩ := (hwf.chanUsage p pd hpd).1 c hcbody
        have hkind : ch.kind = .sync := hinv.gamWf.sync_of_lookup_none hch hnone
        have hrecvr : ch.receiver ∈ prog.pds := hwf.chanEp c ch hch
        refine ⟨ch.receiver, hrecvr, c, ?_, ?_⟩
        · simp only [Program.chans]
          exact Finmap.mem_keys.mpr (Finmap.mem_iff.mpr ⟨_, hch⟩)
        · simp only [hch]
          exact Or.inr ⟨hkind, hsend.symm, trivial⟩
    obtain ⟨pstar, hpstar, hsink⟩ := dag_has_sink prog.pds hne hwf.wf2
    obtain ⟨q, hq, hdep⟩ := hedge pstar hpstar
    exact hsink q hq hdep

/-- **thm:deadlock-freedom.** In a well-formed system, every reachable
    configuration has an enabled global transition, or some PD is parked on an
    environment channel (the open-system idle — awaiting an interrupt). -/
theorem deadlock_freedom {prog : Program} {env : FnEnv} {gs₀ gs : GlobalState}
    (hwf : WellFormed prog) (hne : prog.pds.Nonempty)
    (hinv₀ : Invariants prog prog.capacity gs₀) (hdf₀ : DFInv prog gs₀)
    (hreach : Reachable prog env gs₀ gs) :
    (∃ α gs', GlobalTr prog env gs α gs') ∨
    (∃ p ∈ prog.pds, ∃ c, WaitsOnEnv prog gs p c) := by
  have hinv := invariants_reachable hinv₀ hreach
  have hdf := dfInv_reachable hwf hdf₀ hreach
  by_cases hstep : ∃ α gs', GlobalTr prog env gs α gs'
  · exact Or.inl hstep
  · -- No global step: every declared PD is quiet — a `canStep` would lift
    -- to an `Ileave` step.
    refine Or.inr (waitsEnv_of_quiet hwf hne hinv hdf ?_)
    intro p hp hc
    obtain ⟨l, sp', hstep'⟩ := hdf.invocation_localTr_of_canStep (env := env) hwf hp hc
    exact hstep ⟨_, _, GlobalTr.ileave (p := p) hstep'⟩

/-- Deadlock freedom anchored at the initial configuration. -/
theorem deadlock_freedom_init {prog : Program} {env : FnEnv}
    {initStore : InitStoreFn} {Γ₀ : ChanState} {gs : GlobalState}
    (hwf : WellFormed prog) (hne : prog.pds.Nonempty)
    (hΓ₀ : GammaBufWf prog prog.capacity Γ₀)
    (hreach : Reachable prog env (initGlobalState initStore Γ₀) gs) :
    (∃ α gs', GlobalTr prog env gs α gs') ∨
    (∃ p ∈ prog.pds, ∃ c, WaitsOnEnv prog gs p c) :=
  deadlock_freedom hwf hne ⟨hΓ₀⟩ (dfInv_init prog initStore Γ₀) hreach

/-- **Progress** for closed systems: with no environment channels (every
    declared channel has a declared sender), every reachable configuration has
    an enabled global transition. -/
theorem progress {prog : Program} {env : FnEnv} {gs₀ gs : GlobalState}
    (hwf : WellFormed prog) (hne : prog.pds.Nonempty)
    (hinv₀ : Invariants prog prog.capacity gs₀) (hdf₀ : DFInv prog gs₀)
    (hreach : Reachable prog env gs₀ gs)
    (hclosed : ∀ c, ¬ prog.envChan c) :
    ∃ α gs', GlobalTr prog env gs α gs' :=
  (deadlock_freedom hwf hne hinv₀ hdf₀ hreach).resolve_right
    (fun ⟨_, _, c, _, hec, _⟩ => hclosed c hec)

end CoreFi
