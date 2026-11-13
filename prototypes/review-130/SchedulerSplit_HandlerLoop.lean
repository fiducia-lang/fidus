module

public import CoreFi.Platform
public import CoreFi.WaitsOn
public import CoreFi.Microkit.Entry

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

/-- The invocation reads the residual only: not the store, not the buffers. -/
theorem GlobalState.invocation_congr {prog : Program} {gs gs' : GlobalState} {p : PDId}
    (h : gs'.proc p = gs.proc p) : gs'.invocation prog p = gs.invocation prog p := by
  unfold GlobalState.invocation
  rw [h]

@[simp] theorem GlobalState.invocationState_proc (prog : Program) (gs : GlobalState) (p : PDId) :
    (gs.invocationState prog p).proc = gs.invocation prog p := rfl
@[simp] theorem GlobalState.invocationState_store (prog : Program) (gs : GlobalState) (p : PDId) :
    (gs.invocationState prog p).store = gs.store p := rfl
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
@[simp] theorem GlobalState.settle_chan (prog : Program) (gs : GlobalState) :
    (gs.settle prog).chan = gs.chan := rfl

/-- **MicroKit's handler loop**, the glts's `HandlerLoop` on MicroKit. -/
noncomputable instance : HandlerLoop MicroKit where
  invocation prog gs p := gs.invocation prog p
  settle := GlobalState.settle

@[simp] theorem HandlerLoop.invocation_microkit (prog : Program) (gs : GlobalState) (p : PDId) :
    HandlerLoop.invocation (π := MicroKit) prog gs p = gs.invocation prog p := rfl
@[simp] theorem HandlerLoop.settle_microkit (prog : Program) (gs : GlobalState) :
    HandlerLoop.settle (π := MicroKit) prog gs = gs.settle prog := rfl
@[simp] theorem GlobalState.runState_microkit (prog : Program) (gs : GlobalState) (p : PDId) :
    gs.runState MicroKit prog p = gs.invocationState prog p := rfl

end CoreFi
