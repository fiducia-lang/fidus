module

public import CoreFi.GlobalState
public import CoreFi.Microkit.Entry
public import Mathlib.Data.List.Sort

/-!
# MicroKit's boot: Init

`Boot prog env gs₀` runs each declared PD's constructor, in priority order
(`bootOrder`), from the empty store over the buffers the previous
constructors left, starting from empty buffers (`emptyBuffers`); the result
parks every PD (`initGlobalState`). A constructor run (`InitRun`) is an llts
run of `init` to a terminated residual.

These are the definitions. What is proved of the boot is in `BootSound.lean`.
-/

@[expose] public section

namespace CoreFi

open Cslib

-- ───────────────────────────────────────────────────────────────────
-- Init: the boot
-- ───────────────────────────────────────────────────────────────────

/-- Every async channel holds `[]`; nothing else is in the domain. -/
noncomputable def emptyBuffers (prog : Program) : ChanState :=
  prog.asyncChans.toList.foldr (fun c Γ => Γ.insert c []) ∅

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

/-- **Init.** The constructors of `ps` run in order, each from the empty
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
