module

public import CoreFi.WellFormed
public import CoreFi.Invariants
public import CoreFi.Metatheory.Preservation
public import CoreFi.Metatheory.Offers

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
   whose choices meet Wf3, each of whose mentioned send channels is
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
-- Receive-headed bodies: never terminated
-- ───────────────────────────────────────────────────────────────────

/-- A receive-headed process is never `terminated`: its head positions are
    receive prefixes (or choices/seqs of them), none of which terminate. -/
theorem recvHeaded_not_terminated {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView} :
    ∀ ρ : Proc, recvHeaded ρ → ¬ terminated N σ γ ρ :=
  fun ρ h => (recvHeaded_acts ρ h).not_terminated

-- ───────────────────────────────────────────────────────────────────
-- Blocked trichotomy (four dispositions):
-- canStep ∨ terminated ∨ waitsOn ∨ bufferless waitsOnSend
-- ───────────────────────────────────────────────────────────────────

/-- **The trichotomy, below a choice.** As `blocked_trichotomy`, for a term
    whose choices meet Wf3, or for a branch of a choice — guards and nested
    choices, the rule checked above it — one of whose collected branches is
    enabled: exhaustiveness supplies that branch at the top of the tree, and
    the descent keeps it, through true guards and into the side of a choice
    that holds it, down to a leaf. -/
theorem branch_trichotomy {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView} :
    ∀ ρ : Proc, ρ.recGuarded →
      (choicesWf ρ ∨ (branchWf ρ ∧ ∃ pr ∈ branchesOf ρ, pr.1.eval σ γ = true)) →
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
  | .guard b ρ, hg, hw, hsb => by
      -- An enabled collected branch: from exhaustiveness, or given.
      obtain ⟨hb, pr, hpr, heval⟩ : branchWf ρ ∧ ∃ pr ∈ branchesOf (.guard b ρ),
          pr.1.eval σ γ = true :=
        hw.elim (fun ⟨hb, _, hex⟩ => ⟨hb, hex σ γ⟩) id
      rw [branchesOf] at hpr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpr
      simp only [BExpr.eval, Bool.and_eq_true] at heval
      rcases branch_trichotomy ρ hg (Or.inr ⟨hb, q, hq, heval.2⟩) hsb with
        hc | ht | ⟨c, hw'⟩ | ⟨c, hw', hn⟩
      · exact Or.inl ⟨heval.1, hc⟩
      · exact Or.inr (Or.inl ⟨heval.1, ht⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨c, heval.1, hw'⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨c, ⟨heval.1, hw'⟩, hn⟩))
  | .extChoice ρ₁ ρ₂, hg, hw, hsb => by
      obtain ⟨hb₁, hb₂, pr, hpr, heval⟩ : branchWf ρ₁ ∧ branchWf ρ₂ ∧
          ∃ pr ∈ branchesOf ρ₁ ++ branchesOf ρ₂, pr.1.eval σ γ = true :=
        hw.elim (fun ⟨hb₁, hb₂, _, hex⟩ => ⟨hb₁, hb₂, hex σ γ⟩)
          (fun ⟨⟨hb₁, hb₂⟩, hex⟩ => ⟨hb₁, hb₂, hex⟩)
      rcases List.mem_append.mp hpr with hin | hin
      · rcases branch_trichotomy ρ₁ hg.1 (Or.inr ⟨hb₁, pr, hin, heval⟩)
            (fun c hc => hsb c (Or.inl hc)) with hc | ht | ⟨c, hw'⟩ | ⟨c, hw', hn⟩
        · exact Or.inl (Or.inl hc)
        · exact Or.inr (Or.inl (Or.inl ht))
        · exact Or.inr (Or.inr (Or.inl ⟨c, Or.inl hw'⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨c, Or.inl hw', hn⟩))
      · rcases branch_trichotomy ρ₂ hg.2 (Or.inr ⟨hb₂, pr, hin, heval⟩)
            (fun c hc => hsb c (Or.inr hc)) with hc | ht | ⟨c, hw'⟩ | ⟨c, hw', hn⟩
        · exact Or.inl (Or.inr hc)
        · exact Or.inr (Or.inl (Or.inr ht))
        · exact Or.inr (Or.inr (Or.inl ⟨c, Or.inr hw'⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨c, Or.inr hw', hn⟩))
  | .seq ρ₁ ρ₂, hg, hw, hsb => by
      have hw' : choicesWf ρ₁ ∧ choicesWf ρ₂ := hw.elim id (·.1)
      rcases branch_trichotomy ρ₁ hg.1 (Or.inl hw'.1) (fun c hc => hsb c (Or.inl hc)) with
        hc | ht | ⟨c, hw₁⟩ | ⟨c, hw₁, hn⟩
      · exact Or.inl (Or.inl hc)
      · rcases branch_trichotomy ρ₂ (hg.right ht) (Or.inl hw'.2) (fun c hc => hsb c (Or.inr hc)) with
          hc | ht₂ | ⟨c, hw₂⟩ | ⟨c, hw₂, hn⟩
        · exact Or.inl (Or.inr ⟨ht, hc⟩)
        · exact Or.inr (Or.inl ⟨ht, ht₂⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨c, Or.inr ⟨ht, hw₂⟩⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨c, Or.inr ⟨ht, hw₂⟩, hn⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨c, Or.inl hw₁⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨c, Or.inl hw₁, hn⟩))
  | .mu x ρ, hg, hw, hsb => branch_trichotomy ρ hg (Or.inl (hw.elim id (·.1))) hsb

/-- **Blocked trichotomy**, with four dispositions. A shallowly-guarded
    process whose choices meet Wf3, each of whose mentioned send channels
    is either buffered within capacity (async) or entry-less (declared sync),
    either steps, has successfully finished, waits on a receive, or holds a
    ready send-offer on an entry-less channel (a blocked sync rendezvous
    sender). The blocking primitives are an empty-buffer receive and a
    bufferless send: computations and `Ω` always step, buffered sends never
    block (Send/Loss), and a choice always has an enabled branch (Wf3
    exhaustiveness), which steps, has terminated or waits. -/
theorem blocked_trichotomy {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView} :
    ∀ ρ : Proc, ρ.recGuarded → choicesWf ρ →
      (∀ c, mentionsSend c ρ →
        (∃ q, γ.lookup c = some q ∧ q.length ≤ N c) ∨ γ.lookup c = none) →
      canStep N σ γ ρ ∨ terminated N σ γ ρ ∨ (∃ c, waitsOn N σ γ ρ c) ∨
        (∃ c, waitsOnSend N σ γ ρ c ∧ γ.lookup c = none) :=
  fun ρ hg hw hsb => branch_trichotomy ρ hg (Or.inl hw) hsb

-- ───────────────────────────────────────────────────────────────────
-- The invocation: bundle, mentions, non-termination, steps, waits
-- ───────────────────────────────────────────────────────────────────

/-- The body's `LocalWf` bundle, from the `WellFormed` by-construction facts. -/
theorem WellFormed.bodyWf {prog : Program} (hwf : WellFormed prog) {p : PDId}
    {pd : Orchestration} (hpd : prog.orchestrations.lookup p = some pd) :
    LocalWf pd.notifiedBody :=
  ⟨hwf.notifiedClosed p pd hpd, hwf.notifiedGuarded p pd hpd,
   hwf.notifiedMusClosed p pd hpd, (hwf.wf3 p pd hpd).1⟩

/-- The bundle of a declared PD's protected body. -/
theorem WellFormed.protectedLocalWf {prog : Program} (hwf : WellFormed prog) {p : PDId}
    {pd : Orchestration} (hpd : prog.orchestrations.lookup p = some pd) :
    LocalWf pd.protectedBody :=
  ⟨(hwf.protectedWf.grammatical p pd hpd).1, (hwf.protectedWf.grammatical p pd hpd).2.1,
   (hwf.protectedWf.grammatical p pd hpd).2.2.1, (hwf.protectedWf.wf3 p pd hpd).1⟩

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
  exact localTr_of_canStep _ (hk.recGuarded) hk.2.2.1 hc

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
  rcases blocked_trichotomy _ (hk.recGuarded) hk.2.2.2 hsb
      with hc | ht | ⟨c, hw⟩ | ⟨c, hw, hn⟩
  · exact absurd hc hnc
  · exact absurd ht (hwf.invocation_not_terminated hp hs)
  · exact Or.inl ⟨c, hw⟩
  · exact Or.inr ⟨c, hw, hn⟩

/-- **What a step of the glts leaves of a PD's residual**: `Skip` (its run
    is over), what it was, what a step or an offer leaves of its invocation,
    or — for the receiver of a rendezvous — what an offer leaves of its
    `protected` body. -/
theorem GlobalTr.proc_cases {prog : Program} {env : FnEnv} {gs gs' : GlobalState}
    {α : GlobalLabel} (h : GlobalTr MicroKit prog env gs α gs') (q : PDId) :
    gs'.proc q = .skip ∨ gs'.proc q = gs.proc q ∨
      (gs.invocation prog q).Residual (gs'.proc q) ∨
      ((∃ c ch, prog.channels.lookup c = some ch ∧ ch.receiver = q) ∧
        (protectedOf prog q).Residual (gs'.proc q)) := by
  cases h with
  | @ileave p l sp' gs hloc =>
      rcases GlobalState.settle_proc_cases prog (gs.setLocalFrom p sp') q with h | h
      · exact .inl h
      · refine .inr ?_
        rw [HandlerLoop.settle_microkit, h]
        by_cases hqp : q = p
        · subst hqp
          rw [GlobalState.setLocalFrom_proc_self]
          exact .inr (.inl hloc.residual)
        · exact .inl (gs.setLocalFrom_proc_ne sp' hqp)
  | @gSync c ch v ss' sr' gs hch hkind hΓ hne hready hs hr =>
      rcases GlobalState.settle_proc_cases prog
        ((gs.setLocalFrom ch.sender ss').setLocalFrom ch.receiver sr') q with h | h
      · exact .inl h
      · refine .inr ?_
        rw [HandlerLoop.settle_microkit, h]
        by_cases hqr : q = ch.receiver
        · subst hqr
          rw [GlobalState.setLocalFrom_proc_self]
          exact .inr (.inr ⟨⟨c, ch, hch, rfl⟩, hr.toEvtOffer.residual⟩)
        · rw [GlobalState.setLocalFrom_proc_ne _ sr' hqr]
          by_cases hqs : q = ch.sender
          · subst hqs
            rw [GlobalState.setLocalFrom_proc_self]
            exact .inr (.inl hs.toEvtOffer.residual)
          · exact .inl (gs.setLocalFrom_proc_ne ss' hqs)

/-- `DFInv` is preserved by every step of the glts on MicroKit
    (`GlobalTr.proc_cases`). What a step or an offer leaves of a PD's
    invocation, or of the `protected` body the receiver of a rendezvous takes
    up, keeps the bundle (`Proc.Residual.localWf`) and mentions no more
    (`Proc.Residual.mentions_back`). A residual reset to `Skip` has the bundle
    and mentions nothing. -/
theorem dfInv_step {prog : Program} {env : FnEnv} {gs gs' : GlobalState}
    {α : GlobalLabel} (hwf : WellFormed prog)
    (h : GlobalTr MicroKit prog env gs α gs') (hdf : DFInv prog gs) : DFInv prog gs' := by
  intro q hq
  have key : ∀ {ρ ρ'}, Proc.Residual ρ ρ' → LocalWf ρ ∧ MentionsBounded prog q ρ →
      LocalWf ρ' ∧ MentionsBounded prog q ρ' := fun r ⟨hw, hmb⟩ =>
    ⟨r.localWf hw, fun c hc => hmb.1 c (r.mentions_back hc),
      fun c hc => hmb.2 c (r.mentions_back hc)⟩
  rcases h.proc_cases q with h | h | r | ⟨-, r⟩
  · rw [h]; exact ⟨localWf_skip, fun _ h => h.elim, fun _ h => h.elim⟩
  · rw [h]; exact hdf q hq
  · exact key r ⟨hdf.invocation_localWf hwf hq, hdf.invocation_mentionsBounded hwf hq⟩
  · obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hq
    exact key r ⟨by rw [protectedOf_eq hpd]; exact hwf.protectedLocalWf hpd,
      hwf.protectedMentionsBounded hq⟩

/-- `DFInv` holds at the initial configuration: every PD is parked at `Skip`,
    which mentions nothing. -/
theorem dfInv_init (prog : Program) (initStore : InitStoreFn) (Γ₀ : ChanState) :
    DFInv prog (initGlobalState initStore Γ₀) :=
  fun _ _ => ⟨localWf_skip, fun _ h => h.elim, fun _ h => h.elim⟩

/-- `DFInv` holds at every reachable configuration. -/
theorem dfInv_reachable {prog : Program} {env : FnEnv} {gs₀ gs : GlobalState}
    (hwf : WellFormed prog) (hdf₀ : DFInv prog gs₀)
    (hreach : Reachable MicroKit prog env gs₀ gs) : DFInv prog gs :=
  Reachable.invariant (fun _ _ _ h => dfInv_step hwf h) hreach hdf₀

/-- Initially every PD is in its event loop. -/
theorem settled_init (prog : Program) (initStore : InitStoreFn) (Γ₀ : ChanState) :
    Settled prog (initGlobalState initStore Γ₀) :=
  fun _ => .inl rfl

/-- Every step of the glts on MicroKit ends settled: it settles. -/
theorem settled_step {prog : Program} {env : FnEnv} {gs gs' : GlobalState} {α : GlobalLabel}
    (h : GlobalTr MicroKit prog env gs α gs') : Settled prog gs' := by
  cases h <;> exact GlobalState.settle_proc_settled prog _

/-- No run that is over is left, at every reachable configuration. -/
theorem settled_reachable {prog : Program} {env : FnEnv} {gs₀ gs : GlobalState}
    (hset₀ : Settled prog gs₀) (hreach : Reachable MicroKit prog env gs₀ gs) :
    Settled prog gs :=
  Reachable.invariant (fun _ _ _ h _ => settled_step h) hreach hset₀

-- ───────────────────────────────────────────────────────────────────
-- Finite acyclic relations have sinks
-- ───────────────────────────────────────────────────────────────────

/-- In a finite non-empty set with a globally acyclic relation, there exists a
    **sink**: an element with no R-successor within the set. -/
theorem dag_has_sink {α : Type*} {R : α → α → Prop}
    (S : Finset α) (hne : S.Nonempty)
    (hacyclic : ∀ x, ¬ Relation.TransGen R x x) :
    ∃ p ∈ S, ∀ q ∈ S, ¬ R p q := by
  -- A finite transitive irreflexive relation is well-founded: take a minimal element.
  let r : S → S → Prop := fun a b => Relation.TransGen R b a
  have : IsTrans S r := ⟨fun _ _ _ hab hbc => hbc.trans hab⟩
  have : Std.Irrefl r := ⟨fun a => hacyclic a⟩
  obtain ⟨p, -, hp⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min Set.univ
    ⟨⟨_, hne.choose_spec⟩, trivial⟩
  exact ⟨p, p.2, fun q hq hR => hp ⟨q, hq⟩ trivial (.single hR)⟩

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

/-- A receive that a declared PD waits on is on an async channel. Its run
    is not over, so it waits on none in a run: it is in its event loop, at
    the head of its `notified` body, which receives on no sync channel. -/
theorem waitsOn_async {prog : Program} {gs : GlobalState} (hwf : WellFormed prog)
    {p : PDId} (hp : p ∈ prog.pds)
    (hs : gs.proc p = .skip ∨ ¬ returned prog.capacity (gs.store p) gs.chan (gs.proc p))
    {c : ChanId} (hw : waitsOn prog.capacity (gs.store p) gs.chan (gs.invocation prog p) c)
    {ch : Chan} (hch : prog.channels.lookup c = some ch) : ch.kind = .async := by
  have hskip : gs.proc p = .skip := by
    by_contra hne
    rw [gs.invocation_of_ne_skip hne] at hw
    exact hs.elim hne (fun hnr => hnr (Or.inr ⟨c, hw⟩))
  obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
  rw [gs.invocation_of_skip hskip, bodyOf_eq hpd] at hw
  have hns := hwf.protectedWf.notifiedAsync p pd hpd c (waitsOn_mentionsRecv _ c hw)
  cases hk : ch.kind with
  | async => rfl
  | sync => exact absurd (Program.mem_syncChans_of_lookup hch hk) hns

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
  | async => exact .inl (hinv.gamWf.buffer (Program.mem_asyncChans_of_lookup hch hkind))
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

/-- **A quiet PD depends on another, or waits on the environment.** It waits
    on a receive with no message, whose sender it depends on unless that is
    the environment, or on a send on a sync channel that is not taken, whose
    receiver it depends on (`DFInv.invocation_waits`). -/
theorem quiet_dependsOn {prog : Program} {gs : GlobalState} (hwf : WellFormed prog)
    (hinv : Invariants prog prog.capacity gs) (hdf : DFInv prog gs) {p : PDId}
    (hp : p ∈ prog.pds)
    (hs : gs.proc p = .skip ∨ ¬ returned prog.capacity (gs.store p) gs.chan (gs.proc p))
    (hq : ¬ canStep prog.capacity (gs.store p) gs.chan (gs.invocation prog p)) :
    (∃ q ∈ prog.pds, dependsOn prog p q) ∨ ∃ c, WaitsOnEnv prog gs p c := by
  rcases hdf.invocation_waits hwf hp hs hq (send_bound hinv (hdf.invocation_sends hwf hp))
      with ⟨c, hw⟩ | ⟨c, hw, hn⟩
  · -- A receive with no message: its sender, unless it is the environment.
    obtain ⟨ch, hch, hrecv⟩ :=
      (hdf.invocation_mentionsBounded hwf hp).2 c (waitsOn_mentionsRecv _ c hw)
    by_cases hsnd : ch.sender ∈ prog.pds
    · refine .inl ⟨ch.sender, hsnd, c, ?_, ?_⟩
      · simp only [Program.chans]
        exact Finmap.mem_keys.mpr (Finmap.mem_iff.mpr ⟨_, hch⟩)
      · simp only [hch]
        exact Or.inl ⟨waitsOn_async hwf hp hs hw hch, hrecv.symm, trivial⟩
    · exact .inr ⟨c, hw, ⟨ch, hch, hsnd⟩, fun v q' hlk =>
        hq (canStep_of_waitsOn _ c hw ⟨v, q', hlk⟩)⟩
  · exact .inl (dependsOn_of_waitsOnSend hwf hinv (hdf.invocation_sends hwf hp) hw hn)

/-- **Core of thm:deadlock-freedom, independent of the composition.** If no
    declared PD can step, then some PD is parked on an environment channel.
    Every declared PD depends on another (`quiet_dependsOn`). If no receive
    faces the environment these are `dependsOn` edges inside `pds`, and a
    finite edge-total set has a cycle, against Wf2.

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
  have hedge : ∀ p ∈ prog.pds, ∃ q ∈ prog.pds, dependsOn prog p q := fun p hp =>
    (quiet_dependsOn hwf hinv hdf hp (hset p) (hquiet p hp)).resolve_right
      fun ⟨c, hc⟩ => hno ⟨p, hp, c, hc⟩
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
