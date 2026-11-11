import CoreFi.GlobalState

/-!
# MK-Restart: the invocation a PD is in

A PD's process is the residual of its current invocation of `notified`. When
that residual is `terminated` the PD has returned to the kernel, and its next
step is the first step of a fresh run of its body (`GlobalState.invocation`):
the kernel's re-invocation, folded into the next event as Σ_g has no silent
label. Initially every PD is parked this way, its residual `Skip`.

The glts reads the invocation in its rules (`Glts.lean`); the boot that parks
every PD is `Microkit/Boot.lean` (MK-Init).
-/

namespace CoreFi

/-- The notified body of PD `p`, or `Skip` if undeclared. -/
def bodyOf (prog : Program) (p : PDId) : Proc :=
  (prog.orchestrations.lookup p).map (·.notifiedBody) |>.getD .skip

open Classical in
/-- **MK-Restart.** The invocation PD `p` is in: its residual, or — when that
    has terminated, the PD having returned to the kernel — a fresh run of its
    notified body. The restart is no step of its own (Σ_g has no silent
    label): it is folded into the next step of the fresh body, as the kernel
    folds the re-invocation into the next notification. -/
noncomputable def GlobalState.invocation (prog : Program) (gs : GlobalState) (p : PDId) : Proc :=
  if terminated prog.capacity (gs.store p) gs.chan (gs.proc p) then bodyOf prog p
  else gs.proc p

/-- The local state of `p`'s invocation, with `Γ` as its channel view. -/
noncomputable def GlobalState.invocationState (prog : Program) (gs : GlobalState) (p : PDId) :
    LocalState :=
  ⟨gs.invocation prog p, gs.store p, gs.chan⟩

theorem GlobalState.invocation_of_terminated {prog : Program} {gs : GlobalState} {p : PDId}
    (ht : terminated prog.capacity (gs.store p) gs.chan (gs.proc p)) :
    gs.invocation prog p = bodyOf prog p := by
  simp [GlobalState.invocation, ht]

theorem GlobalState.invocation_of_not_terminated {prog : Program} {gs : GlobalState} {p : PDId}
    (ht : ¬ terminated prog.capacity (gs.store p) gs.chan (gs.proc p)) :
    gs.invocation prog p = gs.proc p := by
  simp [GlobalState.invocation, ht]

/-- The two shapes of an invocation. -/
theorem GlobalState.invocation_cases (prog : Program) (gs : GlobalState) (p : PDId) :
    (terminated prog.capacity (gs.store p) gs.chan (gs.proc p) ∧
      gs.invocation prog p = bodyOf prog p) ∨
    (¬ terminated prog.capacity (gs.store p) gs.chan (gs.proc p) ∧
      gs.invocation prog p = gs.proc p) := by
  by_cases ht : terminated prog.capacity (gs.store p) gs.chan (gs.proc p)
  · exact Or.inl ⟨ht, gs.invocation_of_terminated ht⟩
  · exact Or.inr ⟨ht, gs.invocation_of_not_terminated ht⟩

/-- An invocation is never terminated once the body is not: a terminated
    residual restarts. -/
theorem GlobalState.invocation_not_terminated {prog : Program} {gs : GlobalState} {p : PDId}
    (hbody : ¬ terminated prog.capacity (gs.store p) gs.chan (bodyOf prog p)) :
    ¬ terminated prog.capacity (gs.store p) gs.chan (gs.invocation prog p) := by
  rcases gs.invocation_cases prog p with ⟨_, h⟩ | ⟨ht, h⟩ <;> rw [h]
  · exact hbody
  · exact ht

@[simp] theorem GlobalState.invocationState_proc (prog : Program) (gs : GlobalState) (p : PDId) :
    (gs.invocationState prog p).proc = gs.invocation prog p := rfl
@[simp] theorem GlobalState.invocationState_store (prog : Program) (gs : GlobalState) (p : PDId) :
    (gs.invocationState prog p).store = gs.store p := rfl
@[simp] theorem GlobalState.invocationState_view (prog : Program) (gs : GlobalState) (p : PDId) :
    (gs.invocationState prog p).view = gs.chan := rfl

end CoreFi
