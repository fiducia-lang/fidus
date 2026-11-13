module

public import CoreFi.WellFormed
public import CoreFi.Invariants
public import CoreFi.Metatheory.Preservation
public import CoreFi.Metatheory.Offers
public import Mathlib.Data.Fintype.Pigeonhole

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
   fresh body when the PD is in its event loop (HandlerLoop). An invocation is
   never `terminated`: a fresh body is receive-headed, and a run that is over
   has been reset to `Skip` (`Settled`).
3. **Channel-mention invariant** (`MentionsBounded`): a residual — of a
   `notified` run, or of a `protected` run after a rendezvous — sends only on
   channels its PD is the sender of, and receives only on channels it is the
   receiver of (`ChanUsageWf`, `ProtectedWf`); the channel's kind is read off
   the buffer invariant (buffered ⇒ async, entry-less ⇒ sync).
4. **Core** (`waitsEnv_of_stuck`): if no PD can step, every declared PD
   depends on another: by a send on a sync channel that is not taken, or by
   a receive with no message. If no receive faces the environment, every PD
   has a `dependsOn` edge inside `pds`, and a finite edge-total set has a
   cycle, against Wf2. `deadlock_freedom` discharges the hypothesis by
   lifting a local step to an `Ileave` step.

The theorems are stated for the glts on MicroKit (`GlobalTr MicroKit`).
-/

@[expose] public section

namespace CoreFi

open Cslib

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
      · push Not at hen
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

theorem protectedOf_eq {prog : Program} {p : PDId} {pd : Orchestration}
    (hpd : prog.orchestrations.lookup p = some pd) : protectedOf prog p = pd.protectedBody := by
  simp [protectedOf, hpd]

/-- The bundle of a declared PD's protected body. -/
theorem WellFormed.protectedLocalWf {prog : Program} (hwf : WellFormed prog) {p : PDId}
    {pd : Orchestration} (hpd : prog.orchestrations.lookup p = some pd) :
    LocalWf pd.protectedBody :=
  ⟨(hwf.protectedWf.grammatical p pd hpd).1, (hwf.protectedWf.grammatical p pd hpd).2.1,
   (hwf.protectedWf.grammatical p pd hpd).2.2.1, hwf.protectedWf.wf3 p pd hpd⟩

/-- A process uses only its PD's channels: it sends only on channels the PD
    is the sender of, and receives only on channels it is the receiver of. -/
def MentionsBounded (prog : Program) (p : PDId) (ρ : Proc) : Prop :=
  (∀ c, mentionsSend c ρ → ∃ ch, prog.channels.lookup c = some ch ∧ ch.sender = p) ∧
  (∀ c, mentionsRecv c ρ → ∃ ch, prog.channels.lookup c = some ch ∧ ch.receiver = p)

/-- A declared PD's notified body uses only its channels (`ChanUsageWf`). -/
theorem WellFormed.bodyMentionsBounded {prog : Program} (hwf : WellFormed prog) {p : PDId}
    (hp : p ∈ prog.pds) : MentionsBounded prog p (bodyOf prog p) := by
  obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
  rw [bodyOf_eq hpd]
  exact hwf.chanUsage p pd hpd

/-- A declared PD's protected body uses only its channels (`ProtectedWf`). -/
theorem WellFormed.protectedMentionsBounded {prog : Program} (hwf : WellFormed prog)
    {p : PDId} (hp : p ∈ prog.pds) : MentionsBounded prog p (protectedOf prog p) := by
  obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
  rw [protectedOf_eq hpd]
  refine ⟨(hwf.protectedWf.chanUsage p pd hpd).1, fun c hc => ?_⟩
  obtain ⟨ch, hch, hr, -⟩ := (hwf.protectedWf.chanUsage p pd hpd).2 c hc
  exact ⟨ch, hch, hr⟩

/-- The deadlock-freedom runtime invariant: every declared PD's residual
    satisfies the `LocalWf` bundle, and uses only its PD's channels. -/
def DFInv (prog : Program) (gs : GlobalState) : Prop :=
  ∀ p ∈ prog.pds, LocalWf (gs.proc p) ∧ MentionsBounded prog p (gs.proc p)

/-- **No run that is over is left**: a residual is `Skip`, or its run is on. -/
def Settled (prog : Program) (gs : GlobalState) : Prop :=
  ∀ p, gs.proc p = .skip ∨ ¬ returned prog.capacity (gs.store p) gs.chan (gs.proc p)

/-- The bundle of a declared PD's invocation: the residual's, or the body's. -/
theorem DFInv.invocation_localWf {prog : Program} {gs : GlobalState}
    (hwf : WellFormed prog) (hdf : DFInv prog gs) {p : PDId} (hp : p ∈ prog.pds) :
    LocalWf (gs.invocation prog p) := by
  obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
  rcases gs.invocation_cases prog p with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h]
  · rw [bodyOf_eq hpd]; exact hwf.bodyWf hpd
  · exact (hdf p hp).1

/-- The invocation of a declared PD uses only its channels. -/
theorem DFInv.invocation_mentionsBounded {prog : Program} {gs : GlobalState}
    (hwf : WellFormed prog) (hdf : DFInv prog gs) {p : PDId} (hp : p ∈ prog.pds) :
    MentionsBounded prog p (gs.invocation prog p) := by
  rcases gs.invocation_cases prog p with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h]
  · exact hwf.bodyMentionsBounded hp
  · exact (hdf p hp).2

/-- A declared PD's invocation is never `terminated`: in its event loop it
    is the fresh body, which is receive-headed; in a run, the run is on
    (`Settled`). -/
theorem WellFormed.invocation_not_terminated {prog : Program} {gs : GlobalState}
    (hwf : WellFormed prog) {p : PDId} (hp : p ∈ prog.pds)
    (hs : gs.proc p = .skip ∨ ¬ returned prog.capacity (gs.store p) gs.chan (gs.proc p)) :
    ¬ terminated prog.capacity (gs.store p) gs.chan (gs.invocation prog p) := by
  obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
  rcases gs.invocation_cases prog p with ⟨-, h⟩ | ⟨hne, h⟩ <;> rw [h]
  · rw [bodyOf_eq hpd]
    exact recvHeaded_not_terminated _ (hwf.recvHeadedBodies p pd hpd)
  · exact fun ht => hs.elim hne (fun hnr => hnr (Or.inl ht))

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
    (hs : gs.proc p = .skip ∨ ¬ returned prog.capacity (gs.store p) gs.chan (gs.proc p))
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
  · exact absurd ht (hwf.invocation_not_terminated hp hs)
  · exact Or.inl ⟨c, hw⟩
  · exact Or.inr ⟨c, hw, hn⟩

/-- `DFInv` is preserved by every step of the glts on MicroKit. A step or a
    send offer of a PD's invocation moves its residual, which keeps the
    bundle (`localWf_step`, `localWf_sendOffer'`) and mentions no more
    (`localTr_mentions_back`, `sendOffer_mentions_back`). The receiver of a
    rendezvous takes up the rest of its `protected` body, which has the
    bundle (`localWf_recvOffer'`) and uses only its channels. Settling resets
    some residuals to `Skip`. -/
theorem dfInv_step {prog : Program} {env : FnEnv} {gs gs' : GlobalState}
    {α : GlobalLabel} (hwf : WellFormed prog)
    (h : GlobalTr MicroKit prog env gs α gs') (hdf : DFInv prog gs) : DFInv prog gs' := by
  -- Settling leaves a residual as it is or resets it to `Skip`, which has the
  -- bundle and mentions nothing.
  have hsettle : ∀ (gs₁ : GlobalState) (q : PDId),
      LocalWf (gs₁.proc q) ∧ MentionsBounded prog q (gs₁.proc q) →
      LocalWf ((gs₁.settle prog).proc q) ∧ MentionsBounded prog q ((gs₁.settle prog).proc q) := by
    intro gs₁ q hq
    rcases GlobalState.settle_proc_cases prog gs₁ q with h | h <;> rw [h]
    · exact ⟨⟨trivial, trivial, trivial, trivial⟩, fun _ h => h.elim, fun _ h => h.elim⟩
    · exact hq
  cases h with
  | @ileave p₀ l sp' gs hloc =>
      intro q hq
      refine hsettle _ q ?_
      by_cases hqp : q = p₀
      · subst hqp
        have hmb := hdf.invocation_mentionsBounded hwf hq
        rw [GlobalState.setLocalFrom_proc_self]
        exact ⟨localWf_step hloc (hdf.invocation_localWf hwf hq),
          fun c hc => hmb.1 c (localTr_mentions_back hloc hc),
          fun c hc => hmb.2 c (localTr_mentions_back hloc hc)⟩
      · rw [gs.setLocalFrom_proc_ne sp' hqp]
        exact hdf q hq
  | @gSync c ch v ss' sr' gs hch hkind hΓ hne hready hs hr =>
      intro q hq
      refine hsettle _ q ?_
      by_cases hqr : q = ch.receiver
      · subst hqr
        rw [GlobalState.setLocalFrom_proc_self]
        obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hq
        have hbody : LocalWf (protectedOf prog ch.receiver) := by
          rw [protectedOf_eq hpd]; exact hwf.protectedLocalWf hpd
        have hmb := hwf.protectedMentionsBounded hq
        exact ⟨localWf_recvOffer' hr hbody,
          fun c' hc' => hmb.1 c' (recvOffer_mentions_back hr hc'),
          fun c' hc' => hmb.2 c' (recvOffer_mentions_back hr hc')⟩
      · rw [GlobalState.setLocalFrom_proc_ne _ sr' hqr]
        by_cases hqs : q = ch.sender
        · subst hqs
          have hmb := hdf.invocation_mentionsBounded hwf hq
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
    (hreach : Reachable MicroKit prog env gs₀ gs) : DFInv prog gs := by
  obtain ⟨μs, hsteps⟩ := hreach
  revert hdf₀
  induction hsteps with
  | refl => exact id
  | stepL hstep _ ih => exact fun h => ih (dfInv_step hwf hstep h)

/-- Initially every PD is in its event loop. -/
theorem settled_init (prog : Program) (initStore : InitStoreFn) (Γ₀ : ChanState) :
    Settled prog (initGlobalState initStore Γ₀) :=
  fun _ => .inl rfl

/-- Every step of the glts on MicroKit ends settled: it settles. -/
theorem settled_step {prog : Program} {env : FnEnv} {gs gs' : GlobalState} {α : GlobalLabel}
    (h : GlobalTr MicroKit prog env gs α gs') : Settled prog gs' := by
  cases h with
  | ileave => exact GlobalState.settle_proc_settled prog _
  | gSync => exact GlobalState.settle_proc_settled prog _

/-- No run that is over is left, at every reachable configuration. -/
theorem settled_reachable {prog : Program} {env : FnEnv} {gs₀ gs : GlobalState}
    (hset₀ : Settled prog gs₀) (hreach : Reachable MicroKit prog env gs₀ gs) :
    Settled prog gs := by
  obtain ⟨μs, hsteps⟩ := hreach
  revert hset₀
  induction hsteps with
  | refl => exact id
  | stepL hstep _ ih => exact fun _ => ih (settled_step hstep)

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
  push Not at hall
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

/-- A sync channel from `a` to `b` is declared. -/
def SyncEdge (prog : Program) (a b : PDId) : Prop :=
  ∃ c ch, prog.channels.lookup c = some ch ∧ ch.kind = .sync ∧ ch.sender = a ∧ ch.receiver = b

/-- A declared sync channel is a dependency of its sender on its receiver. -/
theorem dependsOn_of_syncEdge {prog : Program} {a b : PDId} (h : SyncEdge prog a b) :
    dependsOn prog a b := by
  obtain ⟨c, ch, hch, hkind, rfl, rfl⟩ := h
  refine ⟨c, ?_, ?_⟩
  · simp only [Program.chans]
    exact Finmap.mem_keys.mpr (Finmap.mem_iff.mpr ⟨_, hch⟩)
  · simp only [hch]
    exact Or.inr ⟨hkind, trivial, trivial⟩

/-- Every send a PD's code mentions is on a channel it is the sender of, so by
    its kind the channel is buffered within capacity (async) or has no buffer
    entry (sync). -/
theorem send_bound {prog : Program} {gs : GlobalState}
    (hinv : Invariants prog prog.capacity gs) {q : PDId} {ρ : Proc}
    (huse : ∀ c, mentionsSend c ρ → ∃ ch, prog.channels.lookup c = some ch ∧ ch.sender = q) :
    ∀ c, mentionsSend c ρ →
      (∃ qq, gs.chan.lookup c = some qq ∧ qq.length ≤ prog.capacity c) ∨
      gs.chan.lookup c = none := by
  intro c hc
  obtain ⟨ch, hch, -⟩ := huse c hc
  cases hkind : ch.kind with
  | async =>
      left
      have hasync : c ∈ prog.asyncChans := Program.mem_asyncChans_of_lookup hch hkind
      obtain ⟨qq, hq⟩ := Option.isSome_iff_exists.mp ((hinv.gamWf.1 c).mpr hasync)
      refine ⟨qq, hq, ?_⟩
      have := hinv.gamWf.2 c hasync
      rwa [ChanState.qlen, hq, Option.getD_some] at this
  | sync => exact Or.inr (hinv.gamWf.lookup_none_of_sync hch hkind)

/-- A send offer on a channel with no buffer entry is a call that is not
    taken: the sender depends on the receiver. -/
theorem dependsOn_of_waitsOnSend {prog : Program} {gs : GlobalState} (hwf : WellFormed prog)
    (hinv : Invariants prog prog.capacity gs) {q : PDId} {ρ : Proc} {σ : LocalStore}
    (huse : ∀ c, mentionsSend c ρ → ∃ ch, prog.channels.lookup c = some ch ∧ ch.sender = q)
    {c : ChanId} (hw : waitsOnSend prog.capacity σ gs.chan ρ c) (hnone : gs.chan.lookup c = none) :
    ∃ r ∈ prog.pds, dependsOn prog q r := by
  obtain ⟨ch, hch, hsend⟩ := huse c (waitsOnSend_mentionsSend _ c hw)
  exact ⟨ch.receiver, hwf.chanEp c ch hch,
    dependsOn_of_syncEdge ⟨c, ch, hch, hinv.gamWf.sync_of_lookup_none hch hnone, hsend, rfl⟩⟩

/-- The sends of a declared PD's invocation are on channels it is the sender
    of (`MentionsBounded`). -/
theorem DFInv.invocation_sends {prog : Program} {gs : GlobalState} (hwf : WellFormed prog)
    (hdf : DFInv prog gs) {p : PDId} (hp : p ∈ prog.pds) :
    ∀ c, mentionsSend c (gs.invocation prog p) →
      ∃ ch, prog.channels.lookup c = some ch ∧ ch.sender = p :=
  (hdf.invocation_mentionsBounded hwf hp).1

/-- **Core of thm:deadlock-freedom, independent of the composition.** If no
    declared PD can step, then some PD is parked on an environment channel.
    Every declared PD depends on another: it waits on a receive with no
    message, whose sender it depends on, or on a send on a sync channel that
    is not taken, whose receiver it depends on (`DFInv.invocation_waits`). If
    no receive faces the environment these are `dependsOn` edges inside
    `pds`, and a finite edge-total set has a cycle, against Wf2.

    `deadlock_freedom` discharges the hypothesis by lifting a local step to
    an `Ileave` step. -/
theorem waitsEnv_of_stuck {prog : Program} {gs : GlobalState}
    (hwf : WellFormed prog) (hne : prog.pds.Nonempty)
    (hinv : Invariants prog prog.capacity gs) (hdf : DFInv prog gs) (hset : Settled prog gs)
    (hquiet : ∀ p ∈ prog.pds,
      ¬ canStep prog.capacity (gs.store p) gs.chan (gs.invocation prog p)) :
    ∃ p ∈ prog.pds, ∃ c, WaitsOnEnv prog gs p c := by
  classical
  by_contra hno
  have hedge : ∀ p ∈ prog.pds, ∃ q ∈ prog.pds, dependsOn prog p q := by
    intro p hp
    have hq := hquiet p hp
    rcases hdf.invocation_waits hwf hp (hset p) hq (send_bound hinv (hdf.invocation_sends hwf hp))
        with ⟨c, hw⟩ | ⟨c, hw, hn⟩
    · -- A receive with no message: its sender, unless it is the environment.
      obtain ⟨ch, hch, hrecv⟩ :=
        (hdf.invocation_mentionsBounded hwf hp).2 c (waitsOn_mentionsRecv _ c hw)
      by_cases hs : ch.sender ∈ prog.pds
      · refine ⟨ch.sender, hs, c, ?_, ?_⟩
        · simp only [Program.chans]
          exact Finmap.mem_keys.mpr (Finmap.mem_iff.mpr ⟨_, hch⟩)
        · simp only [hch]
          exact Or.inl ⟨hrecv.symm, trivial⟩
      · exact absurd ⟨p, hp, c, hw, ⟨ch, hch, hs⟩, fun v q' hlk =>
          hq (canStep_of_waitsOn _ c hw ⟨v, q', hlk⟩)⟩ hno
    · exact dependsOn_of_waitsOnSend hwf hinv (hdf.invocation_sends hwf hp) hw hn
  obtain ⟨pstar, hpstar, hsink⟩ := dag_has_sink prog.pds hne hwf.wf2
  obtain ⟨q, hq, hdep⟩ := hedge pstar hpstar
  exact hsink q hq hdep

/-- **thm:deadlock-freedom.** In a well-formed system, every reachable
    configuration of the glts on MicroKit has an enabled transition, or some
    PD is parked on an environment channel (the open-system idle — awaiting
    an interrupt). -/
theorem deadlock_freedom {prog : Program} {env : FnEnv} {gs₀ gs : GlobalState}
    (hwf : WellFormed prog) (hne : prog.pds.Nonempty)
    (hinv₀ : Invariants prog prog.capacity gs₀) (hdf₀ : DFInv prog gs₀)
    (hset₀ : Settled prog gs₀) (hreach : Reachable MicroKit prog env gs₀ gs) :
    (∃ α gs', GlobalTr MicroKit prog env gs α gs') ∨
    (∃ p ∈ prog.pds, ∃ c, WaitsOnEnv prog gs p c) := by
  have hinv := invariants_reachable hinv₀ hreach
  have hdf := dfInv_reachable hwf hdf₀ hreach
  have hset := settled_reachable hset₀ hreach
  by_cases hstep : ∃ α gs', GlobalTr MicroKit prog env gs α gs'
  · exact Or.inl hstep
  · -- No step: no PD can step — a `canStep` would lift to an `Ileave` step.
    refine Or.inr (waitsEnv_of_stuck hwf hne hinv hdf hset ?_)
    intro p hp hcan
    obtain ⟨l, sp', hstep'⟩ := hdf.invocation_localTr_of_canStep (env := env) hwf hp hcan
    exact hstep ⟨_, _, GlobalTr.ileave (p := p) hstep'⟩

/-- Deadlock freedom anchored at the initial configuration. -/
theorem deadlock_freedom_init {prog : Program} {env : FnEnv}
    {initStore : InitStoreFn} {Γ₀ : ChanState} {gs : GlobalState}
    (hwf : WellFormed prog) (hne : prog.pds.Nonempty)
    (hΓ₀ : GammaBufWf prog prog.capacity Γ₀)
    (hreach : Reachable MicroKit prog env (initGlobalState initStore Γ₀) gs) :
    (∃ α gs', GlobalTr MicroKit prog env gs α gs') ∨
    (∃ p ∈ prog.pds, ∃ c, WaitsOnEnv prog gs p c) :=
  deadlock_freedom hwf hne ⟨hΓ₀⟩ (dfInv_init prog initStore Γ₀)
    (settled_init prog initStore Γ₀) hreach

/-- **Progress** for closed systems: with no environment channels (every
    declared channel has a declared sender), every reachable configuration has
    an enabled transition. -/
theorem progress {prog : Program} {env : FnEnv} {gs₀ gs : GlobalState}
    (hwf : WellFormed prog) (hne : prog.pds.Nonempty)
    (hinv₀ : Invariants prog prog.capacity gs₀) (hdf₀ : DFInv prog gs₀)
    (hset₀ : Settled prog gs₀) (hreach : Reachable MicroKit prog env gs₀ gs)
    (hclosed : ∀ c, ¬ prog.envChan c) :
    ∃ α gs', GlobalTr MicroKit prog env gs α gs' :=
  (deadlock_freedom hwf hne hinv₀ hdf₀ hset₀ hreach).resolve_right
    (fun ⟨_, _, c, _, hec, _⟩ => hclosed c hec)

end CoreFi
