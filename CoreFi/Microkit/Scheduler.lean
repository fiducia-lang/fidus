import CoreFi.GlobalState
import Mathlib.Data.List.Sort

/-!
# MicroKit's scheduler: MK-Restart and MK-Init

The two rules of MicroKit's scheduler, as definitions. What is proved of them
is elsewhere: the glts reads the invocation in its rules (`Glts.lean`), and
the boot's properties are in `BootSound.lean`.

## MK-Restart

A PD's process is the residual of its current invocation of `notified`. When
that residual is `terminated` the PD has returned to the kernel, and its next
step is the first step of a fresh run of its body (`GlobalState.invocation`):
the kernel's re-invocation, folded into the next event as Σ_g has no silent
label. Initially every PD is parked this way, its residual `Skip`.

## MK-Init

`Boot prog env gs₀` runs each declared PD's constructor, in priority order
(`bootOrder`), from the empty store over the buffers the previous
constructors left, starting from empty buffers (`emptyBuffers`); the result
parks every PD (`initGlobalState`). A constructor run (`InitRun`) is an llts
run of `init` to a terminated residual.
-/

namespace CoreFi

-- ───────────────────────────────────────────────────────────────────
-- MK-Restart: the invocation a PD is in
-- ───────────────────────────────────────────────────────────────────

/-- The notified body of PD `p`, or `Skip` if undeclared. -/
def bodyOf (prog : Program) (p : PDId) : Proc :=
  (prog.orchestrations.lookup p).map (·.notifiedBody) |>.getD .skip

/-- The protected body of PD `p`, or `Skip` if undeclared. -/
def protectedOf (prog : Program) (p : PDId) : Proc :=
  (prog.orchestrations.lookup p).map (·.protectedBody) |>.getD .skip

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

-- ───────────────────────────────────────────────────────────────────
-- MK-Init: the boot
-- ───────────────────────────────────────────────────────────────────

/-- Every async channel holds `[]`; nothing else is in the domain. -/
noncomputable def emptyBuffers (prog : Program) : ChanState :=
  prog.asyncChans.toList.foldr (fun c Γ => Γ.insert c []) ∅

/-- The constructor body of PD `p`, or `Skip` if undeclared. -/
def initOf (prog : Program) (p : PDId) : Proc :=
  (prog.orchestrations.lookup p).map (·.init) |>.getD .skip

/-- The priority of PD `p`, `0` if undeclared. -/
def priorityOf (prog : Program) (p : PDId) : Priority :=
  (prog.orchestrations.lookup p).map (·.priority) |>.getD 0

/-- One constructor run: from the empty store over `Γ`, the llts runs `ρ` to a
    terminated residual, leaving the store `σ'` and the buffers `Γ'`. -/
def InitRun (env : FnEnv) (N : ChanId → ℕ) (ρ : Proc) (Γ : ChanState)
    (σ' : LocalStore) (Γ' : ChanState) : Prop :=
  ∃ (μs : List LocalLabel) (ρ' : Proc),
    (localLTS env N).MTr ⟨ρ, LocalStore.empty, Γ⟩ μs ⟨ρ', σ', Γ'⟩ ∧ terminated N σ' Γ' ρ'

/-- Higher priority first. -/
def bootLE (prog : Program) (p q : PDId) : Prop := priorityOf prog q ≤ priorityOf prog p

instance (prog : Program) : DecidableRel (bootLE prog) :=
  fun _ _ => inferInstanceAs (Decidable (_ ≤ _))
instance (prog : Program) : Std.Total (bootLE prog) := ⟨fun _ _ => le_total _ _⟩
instance (prog : Program) : IsTrans PDId (bootLE prog) := ⟨fun _ _ _ h₁ h₂ => le_trans h₂ h₁⟩

/-- The boot order: the declared PDs by priority, highest first — MicroKit
    runs a PD's constructor when the PD first runs. -/
noncomputable def bootOrder (prog : Program) : List PDId :=
  prog.pds.toList.insertionSort (bootLE prog)

/-- **MK-Init.** The constructors of `ps` run in order, each from the empty
    store over the buffers the previous ones left; when all have run, every
    PD is parked over its constructor's store (`initGlobalState`). -/
inductive BootFrom (prog : Program) (env : FnEnv) :
    List PDId → InitStoreFn → ChanState → GlobalState → Prop
  | nil {store : InitStoreFn} {Γ : ChanState} :
      BootFrom prog env [] store Γ (initGlobalState store Γ)
  | cons {p : PDId} {ps : List PDId} {store : InitStoreFn} {Γ : ChanState}
      {σ' : LocalStore} {Γ' : ChanState} {gs : GlobalState}
      (hrun : InitRun env prog.capacity (initOf prog p) Γ σ' Γ')
      (hrest : BootFrom prog env ps (Function.update store p σ') Γ' gs) :
      BootFrom prog env (p :: ps) store Γ gs

/-- The booted configuration: every declared constructor has run, in boot
    order, from the empty stores and empty buffers. -/
def Boot (prog : Program) (env : FnEnv) (gs₀ : GlobalState) : Prop :=
  BootFrom prog env (bootOrder prog) (fun _ => LocalStore.empty) (emptyBuffers prog) gs₀

end CoreFi
