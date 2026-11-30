module

public import CoreFi.Platform
public import CoreFi.WaitsOn
public import CoreFi.Microkit.Entry

/-!
# MicroKit's handler loop

The name is libmicrokit's: `handler_loop` is the loop in which a PD waits
for its next message and runs the entry point for it. The glts reads it
through its `HandlerLoop` interface (`Platform.lean`); MicroKit's
implementation is here.

The scheduler invokes `notified` for a message, and an invocation that is
done is done. A PD in its event loop has the residual `Skip`, and its next
step is the first step of a fresh run of its body (`GlobalState.invocation`):
the kernel's invocation, folded into that step as Σ_g has no silent label.
The body is receive-headed, so a fresh run starts by taking a message.

A run is over (`returned`) when its residual has terminated, or is back at a
receive: a body that loops back to its head has returned to the kernel. The
end is recorded when it happens: every step of the glts resets a residual
whose run is over to `Skip` (`GlobalState.settle`). It is not tested again,
so a later change of the store or of a buffer cannot bring a finished run
back. The same holds of a `protected` run after a rendezvous
(`PPCall.lean`). Initially every PD is in its event loop.

The boot is in `Boot.lean`, and the machine with notifications in
`Park.lean`.
-/

@[expose] public section

namespace CoreFi

open Cslib

-- ───────────────────────────────────────────────────────────────────
-- HandlerLoop: when a run is over, the invocation a PD is in, settling
-- ───────────────────────────────────────────────────────────────────

/-- **A run of an entry point is over** when its residual has terminated, or
    is back at a receive: a loop back to the head returns to the kernel. -/
def returned (N : ChanId → ℕ) (σ : LocalStore) (γ : ChanView) (ρ : Proc) : Prop :=
  terminated N σ γ ρ ∨ ∃ c, waitsOn N σ γ ρ c

/-- Whether a run is over does not read the buffers. -/
theorem returned_view {N : ChanId → ℕ} {σ : LocalStore} (γ γ' : ChanView) (ρ : Proc) :
    returned N σ γ ρ ↔ returned N σ γ' ρ :=
  or_congr (terminated_view γ γ' ρ) (exists_congr fun c => waitsOn_view γ γ' c ρ)

/-- **HandlerLoop.** The invocation PD `p` is in: its residual, or — in its
    event loop, the residual `Skip` — a fresh run of its notified body. The
    invocation is no step of its own (Σ_g has no silent label): it is folded
    into the first step of the fresh body, which takes a message. -/
def GlobalState.invocation (prog : Program) (gs : GlobalState) (p : PDId) : Proc :=
  match gs.proc p with
  | .skip => bodyOf prog p
  | ρ => ρ

/-- The local state of `p`'s invocation, with `Γ` as its channel view. -/
def GlobalState.invocationState (prog : Program) (gs : GlobalState) (p : PDId) :
    LocalState :=
  ⟨gs.invocation prog p, gs.store p, gs.chan⟩

/-- A PD in its event loop is in a fresh run of its body. -/
theorem GlobalState.invocation_of_skip {prog : Program} {gs : GlobalState} {p : PDId}
    (h : gs.proc p = .skip) : gs.invocation prog p = bodyOf prog p := by
  simp [GlobalState.invocation, h]

/-- A PD in a run is in that run. -/
theorem GlobalState.invocation_of_ne_skip {prog : Program} {gs : GlobalState} {p : PDId}
    (h : gs.proc p ≠ .skip) : gs.invocation prog p = gs.proc p := by
  unfold GlobalState.invocation
  split
  · next heq => exact absurd heq h
  · rfl

/-- The two shapes of an invocation. -/
theorem GlobalState.invocation_cases (prog : Program) (gs : GlobalState) (p : PDId) :
    (gs.proc p = .skip ∧ gs.invocation prog p = bodyOf prog p) ∨
    (gs.proc p ≠ .skip ∧ gs.invocation prog p = gs.proc p) := by
  by_cases h : gs.proc p = .skip
  · exact Or.inl ⟨h, gs.invocation_of_skip h⟩
  · exact Or.inr ⟨h, gs.invocation_of_ne_skip h⟩

@[simp] theorem GlobalState.invocationState_view (prog : Program) (gs : GlobalState) (p : PDId) :
    (gs.invocationState prog p).view = gs.chan := rfl

open Classical in
/-- **Settle.** Record the runs that are over: a residual whose run is over
    is reset to `Skip`, and the PD is back in its event loop. -/
noncomputable def GlobalState.settle (prog : Program) (gs : GlobalState) : GlobalState :=
  { gs with
    proc := fun p =>
      if returned prog.capacity (gs.store p) gs.chan (gs.proc p) then .skip else gs.proc p }

/-- Settling leaves a residual as it is, or resets it to `Skip`. -/
theorem GlobalState.settle_proc_cases (prog : Program) (gs : GlobalState) (p : PDId) :
    (gs.settle prog).proc p = .skip ∨ (gs.settle prog).proc p = gs.proc p := by
  simp only [GlobalState.settle]
  split
  · exact .inl rfl
  · exact .inr rfl

/-- A PD in its event loop stays there. -/
theorem GlobalState.settle_proc_of_skip {prog : Program} {gs : GlobalState} {p : PDId}
    (h : gs.proc p = .skip) : (gs.settle prog).proc p = .skip := by
  rcases GlobalState.settle_proc_cases prog gs p with h' | h'
  · exact h'
  · rw [h', h]

/-- **After settling, a residual is `Skip` or its run is not over.** -/
theorem GlobalState.settle_proc_settled (prog : Program) (gs : GlobalState) (p : PDId) :
    (gs.settle prog).proc p = .skip ∨
      ¬ returned prog.capacity (gs.store p) gs.chan ((gs.settle prog).proc p) := by
  simp only [GlobalState.settle]
  split
  · exact .inl rfl
  · next h => exact .inr h

@[simp] theorem GlobalState.settle_store (prog : Program) (gs : GlobalState) :
    (gs.settle prog).store = gs.store := rfl

/-- Another PD's step leaves `p`'s process: in its event loop it stays there,
    and a run that is not over stays not over, whatever the buffers. -/
theorem proc_settle_ne {prog : Program} {gs : GlobalState} {p q : PDId} {sp' : LocalState} (hqp : p ≠ q)
    (hset : gs.proc p = .skip ∨ ¬ returned prog.capacity (gs.store p) gs.chan (gs.proc p)) :
    ((gs.setLocalFrom q sp').settle prog).proc p = gs.proc p := by
  have hproc : (gs.setLocalFrom q sp').proc p = gs.proc p := gs.setLocalFrom_proc_ne sp' hqp
  have hstore : (gs.setLocalFrom q sp').store p = gs.store p := by
    simp [GlobalState.setLocalFrom, hqp]
  simp only [GlobalState.settle]
  rw [hproc, hstore]
  split
  · rename_i hret
    rcases hset with h | h
    · exact h.symm
    · exact absurd ((returned_view _ _ _).mp hret) h
  · rfl

theorem store_settle_ne {prog : Program} {gs : GlobalState} {p q : PDId} {sp' : LocalState} (hqp : p ≠ q) :
    ((gs.setLocalFrom q sp').settle prog).store p = gs.store p := by
  simp [GlobalState.setLocalFrom, hqp]
@[simp] theorem GlobalState.settle_chan (prog : Program) (gs : GlobalState) :
    (gs.settle prog).chan = gs.chan := rfl

/-- **MicroKit's handler loop**, the glts's `HandlerLoop` on MicroKit. -/
noncomputable instance : HandlerLoop MicroKit where
  invocation prog gs p := gs.invocation prog p
  settle := GlobalState.settle

@[simp] theorem HandlerLoop.settle_microkit (prog : Program) (gs : GlobalState) :
    HandlerLoop.settle (π := MicroKit) prog gs = gs.settle prog := rfl
@[simp] theorem GlobalState.runState_microkit (prog : Program) (gs : GlobalState) (p : PDId) :
    gs.runState MicroKit prog p = gs.invocationState prog p := rfl

/-- PD `p` has no local step enabled. -/
def GlobalState.quiet (prog : Program) (gs : GlobalState) (p : PDId) : Prop :=
  ¬ canStep prog.capacity (gs.store p) gs.chan (gs.invocation prog p)

/-- PD `p` offers a receive on `c` at its frontier. -/
def GlobalState.waits (prog : Program) (gs : GlobalState) (p : PDId) (c : ChanId) : Prop :=
  waitsOn prog.capacity (gs.store p) gs.chan (gs.invocation prog p) c

end CoreFi
