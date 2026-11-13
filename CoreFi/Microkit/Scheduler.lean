module

public import CoreFi.GlobalState
public import CoreFi.WaitsOn
public import Mathlib.Data.List.Sort

/-!
# MicroKit's scheduler: HandlerLoop and MK-Init

The two rules of MicroKit's scheduler, as definitions. What is proved of them
is elsewhere: the glts reads the invocation in its rules (`Glts.lean`), and
the boot's properties are in `BootSound.lean`.

## HandlerLoop

The name is libmicrokit's: `handler_loop` is the loop in which a PD waits
for its next message and runs the entry point for it.

The scheduler invokes `notified` for a message, and an invocation that is
done is done. A PD in its event loop has the residual `Skip`, and its next
step is the first step of a fresh run of its body (`GlobalState.invocation`):
the kernel's invocation, folded into that step as Σ_g has no silent label.
The body is receive-headed, so a fresh run starts by taking a message.

A run is over (`returned`) when its residual has terminated, or is back at a
receive: a body that loops back to its head has returned to the kernel. The
end is recorded when it happens: every step of the glts resets a residual
whose run is over to `Skip` (`GlobalState.settle`, `PPCall.lean`). It is not
tested again, so a later change of the store or of a buffer cannot bring a
finished run back. Initially every PD is in its event loop.

## MK-Init

`Boot prog env gs₀` runs each declared PD's constructor, in priority order
(`bootOrder`), from the empty store over the buffers the previous
constructors left, starting from empty buffers (`emptyBuffers`); the result
parks every PD (`initGlobalState`). A constructor run (`InitRun`) is an llts
run of `init` to a terminated residual.
-/

@[expose] public section

namespace CoreFi

-- ───────────────────────────────────────────────────────────────────
-- HandlerLoop: when a run is over, and the invocation a PD is in
-- ───────────────────────────────────────────────────────────────────

/-- The notified body of PD `p`, or `Skip` if undeclared. -/
def bodyOf (prog : Program) (p : PDId) : Proc :=
  (prog.orchestrations.lookup p).map (·.notifiedBody) |>.getD .skip

/-- The protected body of PD `p`, or `Skip` if undeclared. -/
def protectedOf (prog : Program) (p : PDId) : Proc :=
  (prog.orchestrations.lookup p).map (·.protectedBody) |>.getD .skip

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
