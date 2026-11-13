module

public import CoreFi.Microkit.Scheduler
public import CoreFi.WaitsOn

/-!
# MicroKit's protected procedure call

A send on a sync channel is a protected procedure call: the kernel invokes
the receiver's `protected`, and the sender waits until it returns. One thread
runs a PD's `notified` and its `protected`, and a caller's thread waits for
its callee. So the configuration records, per PD, the calls its thread is in
(`GlobalState.calls`, innermost first), and the glts reads it through:

* `runner`, `runState`: what PD `p`'s thread runs. In a call, the innermost
  frame's residual, on the callee's store; in no call, `p`'s own invocation
  (HandlerLoop).
* `runs`: the thread may run. In a call it always may; in none, only while
  its PD serves no call.
* `returned` (`Scheduler.lean`): a run is over when its residual has
  terminated, or is back at a receive. A `protected` that loops back to its
  head has answered the call.
* `idle`: a PD can take a call. Its thread is in no call, it serves none,
  and its `notified` has no step enabled and offers no send.
* `setRun`, `enter`, `settle`: the write-back of a step, the entry into a
  callee's `protected`, and the recording of the runs that are over. Every
  step of the glts settles: a `notified` residual whose run is over is reset
  to `Skip`, and the calls whose run is over are dropped. So a residual is
  `Skip` or its run is on (`settle_proc_settled`), the innermost frame of a
  thread is never over (`settle_head`), and a caller's next step is its own:
  the return has no label.
-/

@[expose] public section

namespace CoreFi

namespace GlobalState

-- ───────────────────────────────────────────────────────────────────
-- What a thread runs
-- ───────────────────────────────────────────────────────────────────

/-- PD `r` serves a call: its `protected` runs on some thread. -/
def serving (gs : GlobalState) (r : PDId) : Prop :=
  ∃ p, ∃ f ∈ gs.calls p, f.pd = r

/-- The PD whose code PD `p`'s thread runs: its innermost callee, or `p`. -/
def runner (gs : GlobalState) (p : PDId) : PDId :=
  match gs.calls p with
  | [] => p
  | f :: _ => f.pd

/-- The local state PD `p`'s thread runs: the innermost frame's residual on
    the callee's store, or `p`'s invocation. -/
noncomputable def runState (prog : Program) (gs : GlobalState) (p : PDId) : LocalState :=
  match gs.calls p with
  | [] => gs.invocationState prog p
  | f :: _ => ⟨f.proc, gs.store f.pd, gs.chan⟩

/-- PD `p`'s thread may run: it is in a call, or its PD serves none. -/
def runs (gs : GlobalState) (p : PDId) : Prop :=
  gs.calls p = [] → ¬ gs.serving p

/-- **Idle.** PD `r` can take a call: its thread is in no call, it serves
    none, and its `notified` has no step enabled and offers no send. -/
def idle (prog : Program) (gs : GlobalState) (r : PDId) : Prop :=
  gs.calls r = [] ∧ ¬ gs.serving r ∧
    ¬ canStep prog.capacity (gs.store r) gs.chan (gs.invocation prog r) ∧
    ∀ c, ¬ waitsOnSend prog.capacity (gs.store r) gs.chan (gs.invocation prog r) c

theorem runner_of_nil {gs : GlobalState} {p : PDId} (h : gs.calls p = []) :
    gs.runner p = p := by
  simp [runner, h]

theorem runner_of_cons {gs : GlobalState} {p : PDId} {f : Frame} {rest : List Frame}
    (h : gs.calls p = f :: rest) : gs.runner p = f.pd := by
  simp [runner, h]

theorem runState_of_nil {prog : Program} {gs : GlobalState} {p : PDId}
    (h : gs.calls p = []) : gs.runState prog p = gs.invocationState prog p := by
  simp [runState, h]

theorem runState_of_cons {prog : Program} {gs : GlobalState} {p : PDId} {f : Frame}
    {rest : List Frame} (h : gs.calls p = f :: rest) :
    gs.runState prog p = ⟨f.proc, gs.store f.pd, gs.chan⟩ := by
  simp [runState, h]

@[simp] theorem runState_store (prog : Program) (gs : GlobalState) (p : PDId) :
    (gs.runState prog p).store = gs.store (gs.runner p) := by
  unfold runState runner
  split <;> rfl

@[simp] theorem runState_view (prog : Program) (gs : GlobalState) (p : PDId) :
    (gs.runState prog p).view = gs.chan := by
  unfold runState
  split <;> rfl

/-- The callee of a thread's innermost frame serves a call. -/
theorem serving_runner {gs : GlobalState} {p : PDId} {f : Frame} {rest : List Frame}
    (h : gs.calls p = f :: rest) : gs.serving f.pd :=
  ⟨p, f, by rw [h]; exact List.mem_cons_self, rfl⟩

-- ───────────────────────────────────────────────────────────────────
-- The write-backs
-- ───────────────────────────────────────────────────────────────────

/-- Write back a step of PD `p`'s thread: into `p`'s own process and store,
    or into its innermost frame and the callee's store. -/
def setRun (gs : GlobalState) (p : PDId) (sp' : LocalState) : GlobalState :=
  match gs.calls p with
  | [] => gs.setLocalFrom p sp'
  | f :: rest =>
    { gs with
      store := Function.update gs.store f.pd sp'.store
      chan := sp'.view
      calls := Function.update gs.calls p (⟨f.pd, sp'.proc⟩ :: rest) }

/-- PD `p`'s thread enters the `protected` of `r`: a frame is pushed, and the
    received value is bound in `r`'s store. -/
def enter (gs : GlobalState) (p r : PDId) (sr' : LocalState) : GlobalState :=
  { gs with
    store := Function.update gs.store r sr'.store
    calls := Function.update gs.calls p (⟨r, sr'.proc⟩ :: gs.calls p) }

open Classical in
/-- **Settle.** Record the runs that are over: a `notified` residual whose
    run is over is reset to `Skip`, and the calls whose run is over are
    dropped, on every thread. -/
noncomputable def settle (prog : Program) (gs : GlobalState) : GlobalState :=
  { gs with
    proc := fun p =>
      if returned prog.capacity (gs.store p) gs.chan (gs.proc p) then .skip else gs.proc p
    calls := fun p => (gs.calls p).dropWhile fun f =>
      decide (returned prog.capacity (gs.store f.pd) gs.chan f.proc) }

theorem setRun_of_nil {gs : GlobalState} {p : PDId} (h : gs.calls p = []) (sp' : LocalState) :
    gs.setRun p sp' = gs.setLocalFrom p sp' := by
  simp [setRun, h]

@[simp] theorem setRun_chan (gs : GlobalState) (p : PDId) (sp' : LocalState) :
    (gs.setRun p sp').chan = sp'.view := by
  unfold setRun
  split <;> rfl

/-- A step writes the store of the PD whose code ran, and no other. -/
theorem setRun_store (gs : GlobalState) (p : PDId) (sp' : LocalState) :
    (gs.setRun p sp').store = Function.update gs.store (gs.runner p) sp'.store := by
  unfold setRun runner
  split
  · funext q
    by_cases hq : q = p
    · subst hq; simp [setLocalFrom]
    · simp [setLocalFrom, hq]
  · rfl

/-- A step in a call leaves every `notified` residual as it is. -/
theorem setRun_proc_of_cons {gs : GlobalState} {p : PDId} {f : Frame} {rest : List Frame}
    (h : gs.calls p = f :: rest) (sp' : LocalState) : (gs.setRun p sp').proc = gs.proc := by
  simp [setRun, h]

theorem setRun_calls_of_cons {gs : GlobalState} {p : PDId} {f : Frame} {rest : List Frame}
    (h : gs.calls p = f :: rest) (sp' : LocalState) :
    (gs.setRun p sp').calls = Function.update gs.calls p (⟨f.pd, sp'.proc⟩ :: rest) := by
  simp [setRun, h]

/-- A step of `notified` leaves the calls as they are. -/
theorem setRun_calls_of_nil {gs : GlobalState} {p : PDId} (h : gs.calls p = [])
    (sp' : LocalState) : (gs.setRun p sp').calls = gs.calls := by
  rw [setRun_of_nil h]; rfl

/-- A frame after a step is one from before, or the innermost one rewritten. -/
theorem mem_setRun_calls {gs : GlobalState} {p q : PDId} {sp' : LocalState} {g : Frame}
    (h : g ∈ (gs.setRun p sp').calls q) :
    g ∈ gs.calls q ∨ ∃ f rest, q = p ∧ gs.calls p = f :: rest ∧ g = ⟨f.pd, sp'.proc⟩ := by
  cases hc : gs.calls p with
  | nil => rw [setRun_calls_of_nil hc] at h; exact .inl h
  | cons f rest =>
    rw [setRun_calls_of_cons hc] at h
    by_cases hq : q = p
    · subst hq
      rw [Function.update_self] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact .inr ⟨f, rest, rfl, rfl, rfl⟩
      · exact .inl (by rw [hc]; exact List.mem_cons_of_mem _ h)
    · rw [Function.update_of_ne hq] at h
      exact .inl h

/-- A frame after an entry is one from before, or the callee's. -/
theorem mem_enter_calls {gs : GlobalState} {p r q : PDId} {sr' : LocalState} {g : Frame}
    (h : g ∈ (gs.enter p r sr').calls q) :
    g ∈ gs.calls q ∨ (q = p ∧ g = ⟨r, sr'.proc⟩) := by
  have hcalls : (gs.enter p r sr').calls =
      Function.update gs.calls p (⟨r, sr'.proc⟩ :: gs.calls p) := rfl
  rw [hcalls] at h
  by_cases hq : q = p
  · subst hq
    rw [Function.update_self] at h
    exact (List.mem_cons.mp h).symm.imp id (fun h => ⟨rfl, h⟩)
  · rw [Function.update_of_ne hq] at h
    exact .inl h

/-- Settling leaves a residual as it is, or resets it to `Skip`. -/
theorem settle_proc_cases (prog : Program) (gs : GlobalState) (p : PDId) :
    (gs.settle prog).proc p = .skip ∨ (gs.settle prog).proc p = gs.proc p := by
  simp only [settle]
  split
  · exact .inl rfl
  · exact .inr rfl

/-- A PD in its event loop stays there. -/
theorem settle_proc_of_skip {prog : Program} {gs : GlobalState} {p : PDId}
    (h : gs.proc p = .skip) : (gs.settle prog).proc p = .skip := by
  rcases settle_proc_cases prog gs p with h' | h'
  · exact h'
  · rw [h', h]

/-- **After settling, a residual is `Skip` or its run is not over.** -/
theorem settle_proc_settled (prog : Program) (gs : GlobalState) (p : PDId) :
    (gs.settle prog).proc p = .skip ∨
      ¬ returned prog.capacity (gs.store p) gs.chan ((gs.settle prog).proc p) := by
  simp only [settle]
  split
  · exact .inl rfl
  · next h => exact .inr h

@[simp] theorem settle_store (prog : Program) (gs : GlobalState) :
    (gs.settle prog).store = gs.store := rfl
@[simp] theorem settle_chan (prog : Program) (gs : GlobalState) :
    (gs.settle prog).chan = gs.chan := rfl

/-- A thread in no call is in none after settling. -/
theorem settle_calls_nil {prog : Program} {gs : GlobalState} {p : PDId}
    (h : gs.calls p = []) : (gs.settle prog).calls p = [] := by
  simp [settle, h]

/-- Settling keeps a suffix of each thread's calls: the outer ones. -/
theorem settle_calls_suffix (prog : Program) (gs : GlobalState) (p : PDId) :
    (gs.settle prog).calls p <:+ gs.calls p :=
  List.dropWhile_suffix _

theorem mem_settle_calls {prog : Program} {gs : GlobalState} {p : PDId} {f : Frame}
    (h : f ∈ (gs.settle prog).calls p) : f ∈ gs.calls p :=
  (settle_calls_suffix prog gs p).mem h

/-- What is left after dropping a prefix starts with an element that was not
    to be dropped. -/
theorem _root_.List.dropWhile_head_false {α : Type*} (q : α → Bool) :
    ∀ (l : List α) {a : α} {rest : List α}, l.dropWhile q = a :: rest → q a = false
  | [], _, _, h => by simp at h
  | b :: l, a, rest, h => by
      by_cases hb : q b = true
      · rw [List.dropWhile_cons_of_pos hb] at h
        exact List.dropWhile_head_false q l h
      · rw [List.dropWhile_cons_of_neg hb] at h
        obtain ⟨rfl, -⟩ := List.cons.inj h
        simpa using hb

/-- **After settling, a thread's innermost run is not over.** -/
theorem settle_head {prog : Program} {gs : GlobalState} {p : PDId} {f : Frame}
    {rest : List Frame} (h : (gs.settle prog).calls p = f :: rest) :
    ¬ returned prog.capacity (gs.store f.pd) gs.chan f.proc := by
  classical
  simpa using List.dropWhile_head_false _ (gs.calls p) h

end GlobalState

end CoreFi
