module

public import CoreFi.Glts
public import CoreFi.WellFormed
public import CoreFi.Metatheory.Offers

/-!
# The invariant of the calls

What every reachable configuration keeps of the protected procedure calls in
progress (`GlobalState.calls`, `Microkit/PPCall.lean`):

* `frames`: a frame's callee is declared, its residual has the `LocalWf`
  bundle, and it mentions only what the callee's protected body mentions.
* `linked`: each call was made on a declared sync channel (`SyncEdge`): a
  thread's outermost callee by the thread's own PD, each inner one by the
  callee below it.
* `unique`: a PD's `protected` runs on one thread at most.
* `settled`, `settledProc`: no run that is over is left. A thread's
  innermost call is on, and a `notified` residual is `Skip` or its run is on.

The first three are `CallsWf`; a step and an entry keep them
(`CallsWf.setRun`, `CallsWf.enter`), and settling adds the fourth
(`CallsWf.settle`). So every step of the glts keeps `CallInv`
(`callInv_step`).
-/

@[expose] public section

namespace CoreFi

open Cslib

/-- A sync channel from `a` to `b` is declared. -/
def SyncEdge (prog : Program) (a b : PDId) : Prop :=
  ∃ c ch, prog.channels.lookup c = some ch ∧ ch.kind = .sync ∧ ch.sender = a ∧ ch.receiver = b

/-- `ρ` mentions only the channels `B` mentions. -/
def MentionsWithin (B ρ : Proc) : Prop :=
  (∀ c, mentionsSend c ρ → mentionsSend c B) ∧ (∀ c, mentionsRecv c ρ → mentionsRecv c B)

/-- A frame of a declared callee, whose residual has the bundle and mentions
    only what the callee's protected body does. -/
def FrameWf (prog : Program) (f : Frame) : Prop :=
  f.pd ∈ prog.pds ∧ LocalWf f.proc ∧ MentionsWithin (protectedOf prog f.pd) f.proc

/-- Each call of PD `p`'s thread was made on a declared sync channel: the
    outermost callee by `p`, each inner one by the callee below it. -/
def Linked (prog : Program) (p : PDId) : List Frame → Prop
  | [] => True
  | f :: rest =>
    SyncEdge prog (match rest with | [] => p | g :: _ => g.pd) f.pd ∧ Linked prog p rest

/-- The outermost callee was called by the thread's own PD. -/
theorem Linked.outer {prog : Program} {p : PDId} :
    ∀ {l : List Frame}, Linked prog p l → l ≠ [] → ∃ g ∈ l, SyncEdge prog p g.pd
  | [g], h, _ => ⟨g, List.mem_singleton.mpr rfl, h.1⟩
  | _ :: g :: rest, h, _ => by
      obtain ⟨g', hg', he⟩ := Linked.outer (l := g :: rest) h.2 (by simp)
      exact ⟨g', List.mem_cons_of_mem _ hg', he⟩

/-- A callee is the innermost of its thread, or it called the one above. -/
theorem Linked.above {prog : Program} {p : PDId} {f : Frame} :
    ∀ {l : List Frame}, Linked prog p l → f ∈ l →
      (∃ rest, l = f :: rest) ∨ ∃ g ∈ l, SyncEdge prog f.pd g.pd
  | h :: rest, hl, hf => by
      rcases List.mem_cons.mp hf with rfl | hf
      · exact .inl ⟨rest, rfl⟩
      · rcases Linked.above (l := rest) hl.2 hf with ⟨rest', rfl⟩ | ⟨g, hg, he⟩
        · exact .inr ⟨h, List.mem_cons_self, hl.1⟩
        · exact .inr ⟨g, List.mem_cons_of_mem _ hg, he⟩

/-- Dropping inner calls keeps the outer ones linked. -/
theorem Linked.dropWhile {prog : Program} {p : PDId} (q : Frame → Bool) :
    ∀ {l : List Frame}, Linked prog p l → Linked prog p (l.dropWhile q)
  | [], _ => trivial
  | f :: rest, h => by
      by_cases hq : q f = true
      · rw [List.dropWhile_cons_of_pos hq]
        exact Linked.dropWhile q h.2
      · rw [List.dropWhile_cons_of_neg hq]
        exact h

/-- What a step and an entry keep of the calls. -/
structure CallsWf (prog : Program) (gs : GlobalState) : Prop where
  frames : ∀ p, ∀ f ∈ gs.calls p, FrameWf prog f
  linked : ∀ p, Linked prog p (gs.calls p)
  unique : ∀ p₁ p₂, ∀ f₁ ∈ gs.calls p₁, ∀ f₂ ∈ gs.calls p₂, f₁.pd = f₂.pd → p₁ = p₂

/-- **The invariant of the runs.** The calls are well-formed, and no run
    that is over is left: a thread's innermost call is on, and a `notified`
    residual is `Skip` or its run is on. -/
structure CallInv (prog : Program) (gs : GlobalState) : Prop extends CallsWf prog gs where
  settled : ∀ p f rest, gs.calls p = f :: rest →
    ¬ returned prog.capacity (gs.store f.pd) gs.chan f.proc
  settledProc : ∀ p, gs.proc p = .skip ∨
    ¬ returned prog.capacity (gs.store p) gs.chan (gs.proc p)

/-- With no call in progress and no `notified` run over, the invariant
    holds. -/
theorem callInv_of_no_calls {prog : Program} {gs : GlobalState} (h : ∀ p, gs.calls p = [])
    (hs : ∀ p, gs.proc p = .skip ∨ ¬ returned prog.capacity (gs.store p) gs.chan (gs.proc p)) :
    CallInv prog gs where
  frames p f hf := by rw [h p] at hf; simp at hf
  linked p := by rw [h p]; trivial
  unique p₁ _ f₁ hf₁ := by rw [h p₁] at hf₁; simp at hf₁
  settled p f rest hc := by rw [h p] at hc; simp at hc
  settledProc := hs

theorem callInv_init (prog : Program) (initStore : InitStoreFn) (Γ₀ : ChanState) :
    CallInv prog (initGlobalState initStore Γ₀) :=
  callInv_of_no_calls (fun _ => rfl) (fun _ => .inl rfl)

namespace CallsWf

variable {prog : Program} {gs : GlobalState}

/-- **Settling keeps the calls well-formed, and leaves no innermost run
    over.** -/
theorem settle (h : CallsWf prog gs) : CallInv prog (gs.settle prog) where
  frames p f hf := h.frames p f (GlobalState.mem_settle_calls hf)
  linked p := Linked.dropWhile _ (h.linked p)
  unique p₁ p₂ f₁ hf₁ f₂ hf₂ :=
    h.unique p₁ p₂ f₁ (GlobalState.mem_settle_calls hf₁) f₂ (GlobalState.mem_settle_calls hf₂)
  settled _ _ _ hc := GlobalState.settle_head (gs := gs) hc
  settledProc p := GlobalState.settle_proc_settled prog gs p

/-- **A step keeps the calls well-formed**, when its target has the bundle
    and mentions no more: the innermost frame is rewritten in place. -/
theorem setRun (h : CallsWf prog gs) {p : PDId} {sp' : LocalState}
    (hstep : ∀ f rest, gs.calls p = f :: rest →
      LocalWf sp'.proc ∧ MentionsWithin (protectedOf prog f.pd) sp'.proc) :
    CallsWf prog (gs.setRun p sp') := by
  cases hc : gs.calls p with
  | nil =>
    have hcalls := GlobalState.setRun_calls_of_nil hc sp'
    exact ⟨fun q => by rw [hcalls]; exact h.frames q, fun q => by rw [hcalls]; exact h.linked q,
      fun q₁ q₂ => by rw [hcalls]; exact h.unique q₁ q₂⟩
  | cons f rest =>
    have hcalls := GlobalState.setRun_calls_of_cons hc sp'
    obtain ⟨hwf', hm'⟩ := hstep f rest hc
    have hf : f ∈ gs.calls p := by rw [hc]; exact List.mem_cons_self
    -- A frame after the step is one before it, with the same callee.
    have hold : ∀ q, ∀ g ∈ (gs.setRun p sp').calls q, ∃ g₀ ∈ gs.calls q, g₀.pd = g.pd := by
      intro q g hg
      rw [hcalls] at hg
      by_cases hq : q = p
      · subst hq
        rw [Function.update_self] at hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨f, hf, rfl⟩
        · exact ⟨g, by rw [hc]; exact List.mem_cons_of_mem _ hg, rfl⟩
      · rw [Function.update_of_ne hq] at hg
        exact ⟨g, hg, rfl⟩
    refine ⟨fun q g hg => ?_, fun q => ?_, fun q₁ q₂ g₁ hg₁ g₂ hg₂ heq => ?_⟩
    · rw [hcalls] at hg
      by_cases hq : q = p
      · subst hq
        rw [Function.update_self] at hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨(h.frames q f hf).1, hwf', hm'⟩
        · exact h.frames q g (by rw [hc]; exact List.mem_cons_of_mem _ hg)
      · rw [Function.update_of_ne hq] at hg
        exact h.frames q g hg
    · rw [hcalls]
      by_cases hq : q = p
      · subst hq
        rw [Function.update_self]
        have := h.linked q
        rw [hc] at this
        exact this
      · rw [Function.update_of_ne hq]
        exact h.linked q
    · obtain ⟨g₁', hg₁', h₁⟩ := hold q₁ g₁ hg₁
      obtain ⟨g₂', hg₂', h₂⟩ := hold q₂ g₂ hg₂
      exact h.unique q₁ q₂ g₁' hg₁' g₂' hg₂' (by rw [h₁, h₂, heq])

/-- **An entry keeps the calls well-formed**: the callee serves no call, and
    was called on a declared sync channel by the PD whose code the thread
    runs. -/
theorem enter (h : CallsWf prog gs) {p r : PDId} {sr' : LocalState}
    (hframe : FrameWf prog ⟨r, sr'.proc⟩) (hedge : SyncEdge prog (gs.runner p) r)
    (hfree : ¬ gs.serving r) : CallsWf prog (gs.enter p r sr') := by
  have hcalls : (gs.enter p r sr').calls =
      Function.update gs.calls p (⟨r, sr'.proc⟩ :: gs.calls p) := rfl
  -- A frame after the entry is the new one, or one from before.
  have hold : ∀ q, ∀ g ∈ (gs.enter p r sr').calls q,
      (q = p ∧ g = ⟨r, sr'.proc⟩) ∨ g ∈ gs.calls q := by
    intro q g hg
    rw [hcalls] at hg
    by_cases hq : q = p
    · subst hq
      rw [Function.update_self] at hg
      exact (List.mem_cons.mp hg).imp (fun h => ⟨rfl, h⟩) id
    · rw [Function.update_of_ne hq] at hg
      exact .inr hg
  refine ⟨fun q g hg => ?_, fun q => ?_, fun q₁ q₂ g₁ hg₁ g₂ hg₂ heq => ?_⟩
  · rcases hold q g hg with ⟨-, rfl⟩ | hg
    · exact hframe
    · exact h.frames q g hg
  · rw [hcalls]
    by_cases hq : q = p
    · subst hq
      rw [Function.update_self]
      exact ⟨by unfold GlobalState.runner at hedge; exact hedge, h.linked q⟩
    · rw [Function.update_of_ne hq]
      exact h.linked q
  · rcases hold q₁ g₁ hg₁ with ⟨rfl, rfl⟩ | ho₁ <;> rcases hold q₂ g₂ hg₂ with ⟨rfl, rfl⟩ | ho₂
    · rfl
    · exact absurd ⟨q₂, g₂, ho₂, heq.symm⟩ hfree
    · exact absurd ⟨q₁, g₁, ho₁, heq⟩ hfree
    · exact h.unique q₁ q₂ g₁ ho₁ g₂ ho₂ heq

end CallsWf

/-- A step keeps who serves: the callees are those of before. -/
theorem GlobalState.serving_setRun {gs : GlobalState} {p r : PDId} {sp' : LocalState}
    (h : (gs.setRun p sp').serving r) : gs.serving r := by
  obtain ⟨q, g, hg, rfl⟩ := h
  cases hc : gs.calls p with
  | nil => rw [GlobalState.setRun_calls_of_nil hc] at hg; exact ⟨q, g, hg, rfl⟩
  | cons f rest =>
    rw [GlobalState.setRun_calls_of_cons hc] at hg
    by_cases hq : q = p
    · subst hq
      rw [Function.update_self] at hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨q, f, by rw [hc]; exact List.mem_cons_self, rfl⟩
      · exact ⟨q, g, by rw [hc]; exact List.mem_cons_of_mem _ hg, rfl⟩
    · rw [Function.update_of_ne hq] at hg
      exact ⟨q, g, hg, rfl⟩

/-- A step keeps whose code a thread runs. -/
theorem GlobalState.runner_setRun (gs : GlobalState) (p q : PDId) (sp' : LocalState) :
    (gs.setRun p sp').runner q = gs.runner q := by
  cases hc : gs.calls p with
  | nil => unfold GlobalState.runner; rw [GlobalState.setRun_calls_of_nil hc]
  | cons f rest =>
    unfold GlobalState.runner
    rw [GlobalState.setRun_calls_of_cons hc]
    by_cases hq : q = p
    · subst hq; rw [Function.update_self, hc]
    · rw [Function.update_of_ne hq]

/-- The body, the bundle and the mentions of a declared PD's protected body. -/
theorem WellFormed.protectedLocalWf {prog : Program} (hwf : WellFormed prog) {p : PDId}
    {pd : Orchestration} (hpd : prog.orchestrations.lookup p = some pd) :
    LocalWf pd.protectedBody :=
  ⟨(hwf.protectedWf.grammatical p pd hpd).1, (hwf.protectedWf.grammatical p pd hpd).2.1,
   (hwf.protectedWf.grammatical p pd hpd).2.2.1, hwf.protectedWf.wf3 p pd hpd⟩

theorem protectedOf_eq {prog : Program} {p : PDId} {pd : Orchestration}
    (hpd : prog.orchestrations.lookup p = some pd) : protectedOf prog p = pd.protectedBody := by
  simp [protectedOf, hpd]

/-- **Every step of the glts keeps the invariant of the calls.** -/
theorem callInv_step {prog : Program} {env : FnEnv} {gs gs' : GlobalState} {α : GlobalLabel}
    (hwf : WellFormed prog) (h : GlobalTr prog env gs α gs') (hc : CallInv prog gs) :
    CallInv prog gs' := by
  cases h with
  | @ileave p l sp' gs hruns hloc =>
    refine (hc.toCallsWf.setRun fun f rest hcalls => ?_).settle
    rw [GlobalState.runState_of_cons hcalls] at hloc
    obtain ⟨-, hlw, hm⟩ := hc.frames p f (by rw [hcalls]; exact List.mem_cons_self)
    exact ⟨localWf_step hloc hlw, fun c hm' => hm.1 c (localTr_mentions_back hloc hm'),
      fun c hm' => hm.2 c (localTr_mentions_back hloc hm')⟩
  | @gSync c ch v p ss' sr' gs hch hkind hΓ hne hruns hsender hidle hs hr =>
    have hrun : CallsWf prog (gs.setRun p ss') := by
      refine hc.toCallsWf.setRun fun f rest hcalls => ?_
      rw [GlobalState.runState_of_cons hcalls] at hs
      obtain ⟨-, hlw, hm⟩ := hc.frames p f (by rw [hcalls]; exact List.mem_cons_self)
      exact ⟨localWf_sendOffer' hs hlw, fun c hm' => hm.1 c (sendOffer_mentions_back hs hm'),
        fun c hm' => hm.2 c (sendOffer_mentions_back hs hm')⟩
    have hr_mem : ch.receiver ∈ prog.pds := hwf.chanEp c ch hch
    obtain ⟨pd, hpd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hr_mem)
    have hbody : LocalWf (protectedOf prog ch.receiver) := by
      rw [protectedOf_eq hpd]; exact hwf.protectedLocalWf hpd
    refine (hrun.enter ⟨hr_mem, localWf_recvOffer' hr hbody,
      fun c hm' => recvOffer_mentions_back hr hm', fun c hm' => recvOffer_mentions_back hr hm'⟩
      ?_ (fun hs' => hidle.2.1 (GlobalState.serving_setRun hs'))).settle
    rw [GlobalState.runner_setRun, hsender]
    exact ⟨c, ch, hch, hkind, rfl, rfl⟩

/-- The invariant of the calls holds at every reachable configuration. -/
theorem callInv_reachable {prog : Program} {env : FnEnv} {gs₀ gs : GlobalState}
    (hwf : WellFormed prog) (hc₀ : CallInv prog gs₀) (hreach : Reachable prog env gs₀ gs) :
    CallInv prog gs := by
  obtain ⟨μs, hsteps⟩ := hreach
  revert hc₀
  induction hsteps with
  | refl => exact id
  | stepL hstep _ ih => exact fun h => ih (callInv_step hwf hstep h)

end CoreFi
