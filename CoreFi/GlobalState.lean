module

public import CoreFi.Llts

/-!
# The global configuration `⟨ (ρ_p, σ_p)_p , Γ ⟩`

(def:global-store, def:global-lts)

`⟨ (ρ_p, σ_p)_p , Γ ⟩` — each PD contributes a process term and local store;
the channel-buffer view `γ_p` is **not stored**: it is `Γ` at the moment a
step runs (`invocationState`), and the step's result view is written back as the
new `Γ` (`setLocalFrom`). (G-Coh) therefore holds by construction.

The write-back and its algebra are here, and the initial configuration
(`initGlobalState`); the invocation a step reads (`invocationState`) is
MicroKit's, in `Microkit/Scheduler.lean`, and the rules are in `Glts.lean`.
-/

@[expose] public section

namespace CoreFi

-- ───────────────────────────────────────────────────────────────────
-- Global channel store Γ
-- ───────────────────────────────────────────────────────────────────

/-- Global channel-buffer state `Γ : ChanId ⇀ Val*` (async channels only;
    sync channels are not in the domain). Reuses the local `ChanView` type. -/
abbrev ChanState := ChanView

-- ───────────────────────────────────────────────────────────────────
-- Global configuration
-- ───────────────────────────────────────────────────────────────────

/-- A protected procedure call in progress: the PD whose `protected` runs, and
    the residual of that run. -/
structure Frame where
  pd   : PDId
  proc : Proc

/-- Global configuration `⟨ (ρ_p, σ_p)_p , Γ ⟩`. The per-PD channel view is not
    stored; it is `Γ` when a step runs (G-Coh by construction). `calls p` is
    the protected procedure calls PD `p`'s thread is in, innermost first
    (G-Sync, read through `Microkit/PPCall.lean`). -/
structure GlobalState where
  proc  : PDId → Proc
  store : PDId → LocalStore
  chan  : ChanState
  calls : PDId → List Frame

/-- The local state of PD `p`, synthesised with `Γ` as its channel view. -/
def GlobalState.localStateOf (gs : GlobalState) (p : PDId) : LocalState :=
  ⟨gs.proc p, gs.store p, gs.chan⟩

/-- Write back a local step's result `sp' = ⟨ρ', σ', Γ'⟩`: update `p`'s process
    and store, and set the global `Γ` to the step's result view (`Γ ⊕ γ'^p` in
    the paper: `Γ` with the touched channel updated for a channel step;
    unchanged for a computation step). -/
def GlobalState.setLocalFrom (gs : GlobalState) (p : PDId) (sp' : LocalState) :
    GlobalState :=
  { proc  := fun p' => if p' = p then sp'.proc  else gs.proc p',
    store := fun p' => if p' = p then sp'.store else gs.store p',
    chan  := sp'.view,
    calls := gs.calls }

-- ── Write-back algebra ───────────────────────────────────────────────

theorem GlobalState.setLocalFrom_proc_self (gs : GlobalState) (p : PDId)
    (sp' : LocalState) : (gs.setLocalFrom p sp').proc p = sp'.proc := by
  simp [GlobalState.setLocalFrom]

theorem GlobalState.setLocalFrom_proc_ne (gs : GlobalState) {p q : PDId}
    (sp' : LocalState) (hqp : q ≠ p) :
    (gs.setLocalFrom p sp').proc q = gs.proc q := by
  simp [GlobalState.setLocalFrom, hqp]

/-- Reading back a written local state returns it (proc/store by the if-true
    branch; the view is exactly the written-back `Γ`). -/
@[simp] theorem GlobalState.localStateOf_setLocalFrom_self
    (gs : GlobalState) (p : PDId) (sp' : LocalState) :
    (gs.setLocalFrom p sp').localStateOf p = sp' := by
  simp [GlobalState.setLocalFrom, GlobalState.localStateOf]

/-- Two consecutive write-backs at the same PD collapse to the last one. -/
theorem GlobalState.setLocalFrom_setLocalFrom_self
    (gs : GlobalState) (p : PDId) (s₁ s₂ : LocalState) :
    (gs.setLocalFrom p s₁).setLocalFrom p s₂ = gs.setLocalFrom p s₂ := by
  simp only [GlobalState.setLocalFrom]
  congr 1 <;> funext p' <;> by_cases h : p' = p <;> simp [h]

/-- Writing back the local state just read is the identity (in particular the
    view read out is exactly `Γ`, which is then written back unchanged). -/
theorem GlobalState.setLocalFrom_localStateOf_self
    (gs : GlobalState) (p : PDId) :
    gs.setLocalFrom p (gs.localStateOf p) = gs := by
  cases gs with
  | mk proc store chan calls =>
      simp only [GlobalState.setLocalFrom, GlobalState.localStateOf]
      congr 1 <;> funext p' <;> by_cases h : p' = p <;> simp [h]

-- ───────────────────────────────────────────────────────────────────
-- Initial configuration
-- ───────────────────────────────────────────────────────────────────

/-- Post-constructor local stores, one per PD (the store after `init` runs). -/
abbrev InitStoreFn := PDId → LocalStore

/-- Initial global configuration: every PD is parked, its residual `Skip`,
    so its first step is its body's (HandlerLoop); the stores are the
    post-constructor ones and channel buffers start at `Γ₀` (possibly
    non-empty if constructors enqueue); no PD is in a call. -/
def initGlobalState (initStore : InitStoreFn) (Γ₀ : ChanState) : GlobalState where
  proc  := fun _ => .skip
  store := initStore
  chan  := Γ₀
  calls := fun _ => []

end CoreFi
