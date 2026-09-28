import CoreFi.Metatheory.DeadlockFree
import CoreFi.Metatheory.DeterminismGlobal

/-!
# Boot: the constructors define the initial configuration (MK-Init)

The paper's `G₀` is the configuration reached once every `init()` has run
(def:global-lts). Here it is defined rather than assumed: `Boot prog env gs₀`
runs each declared PD's constructor, in priority order, from the empty store
over the buffers the previous constructors left, starting from empty buffers
(`emptyBuffers`); the result parks every PD (`initGlobalState`).

A constructor run (`InitRun`) is an llts run of `init` to a terminated
residual. What MicroKit fixes about a constructor is `InitWf`: receive-free,
sync-free and straight-line (`Proc.straight`, `Microkit.lean`). Straight-line
runs are bounded by the term's size (`straight_mtr_length`,
`InitWf.initRun_bounded`); whether a run reaches a terminated residual — no
guard stuck on a false condition — is the program's, as `Boot`'s existence.

The buffer invariant holds at boot (`Boot.invariants`): empty buffers satisfy
it and a local step preserves it (`localTr_gammaBufWf`, the local half of
`preservation`). Deadlock freedom and determinism are then anchored at the
booted configuration (`deadlock_freedom_boot`, `determinism_boot`) with
well-formedness and the boot as their only hypotheses.
-/

namespace CoreFi

open Cslib

-- ───────────────────────────────────────────────────────────────────
-- Empty buffers
-- ───────────────────────────────────────────────────────────────────

/-- Every async channel holds `[]`; nothing else is in the domain. -/
noncomputable def emptyBuffers (prog : Program) : ChanState :=
  prog.asyncChans.toList.foldr (fun c Γ => Γ.insert c []) ∅

open Classical in
theorem lookup_foldr_insert_nil (l : List ChanId) (c : ChanId) :
    (l.foldr (fun c (Γ : ChanState) => Γ.insert c []) ∅).lookup c =
      (if c ∈ l then some [] else none) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    by_cases hca : c = a
    · subst hca; simp [Finmap.lookup_insert]
    · rw [Finmap.lookup_insert_of_ne _ hca, ih]; simp [hca]

theorem lookup_emptyBuffers_of_mem {prog : Program} {c : ChanId} (hc : c ∈ prog.asyncChans) :
    (emptyBuffers prog).lookup c = some [] := by
  classical
  rw [emptyBuffers, lookup_foldr_insert_nil, if_pos (Finset.mem_toList.mpr hc)]

theorem lookup_emptyBuffers_of_not_mem {prog : Program} {c : ChanId}
    (hc : c ∉ prog.asyncChans) : (emptyBuffers prog).lookup c = none := by
  classical
  rw [emptyBuffers, lookup_foldr_insert_nil, if_neg (fun h => hc (Finset.mem_toList.mp h))]

/-- Empty buffers satisfy the buffer invariant. -/
theorem gammaBufWf_emptyBuffers (prog : Program) (N : ChanId → ℕ) :
    GammaBufWf prog N (emptyBuffers prog) := by
  refine ⟨fun c => ?_, fun c hc => ?_⟩
  · by_cases hc : c ∈ prog.asyncChans
    · simp [lookup_emptyBuffers_of_mem hc, hc]
    · simp [lookup_emptyBuffers_of_not_mem hc, hc]
  · simp [ChanState.qlen, lookup_emptyBuffers_of_mem hc]

-- ───────────────────────────────────────────────────────────────────
-- The buffer invariant along local steps
-- ───────────────────────────────────────────────────────────────────

/-- The local half of `preservation`: a local step changes the view by at
    most one bounded send or one receive. -/
theorem localTr_gammaBufWf {prog : Program} {env : FnEnv} {s : LocalState} {l : LocalLabel}
    {s' : LocalState} (h : LocalTr env prog.capacity s l s')
    (hΓ : GammaBufWf prog prog.capacity s.view) : GammaBufWf prog prog.capacity s'.view := by
  rcases localTr_view_cases h with heq | ⟨c, v, q, hlk, hroom, hins⟩ | ⟨c, v, q', hlk, hins⟩
  · rw [heq]; exact hΓ
  · rw [hins]; exact gammaBufWf_send hΓ hlk hroom
  · rw [hins]; exact gammaBufWf_recv hΓ hlk

theorem mtr_gammaBufWf {prog : Program} {env : FnEnv} {s s' : LocalState}
    {μs : List LocalLabel} (h : (localLTS env prog.capacity).MTr s μs s')
    (hΓ : GammaBufWf prog prog.capacity s.view) : GammaBufWf prog prog.capacity s'.view := by
  induction h with
  | refl => exact hΓ
  | stepL hstep _ ih => exact ih (localTr_gammaBufWf hstep hΓ)

-- ───────────────────────────────────────────────────────────────────
-- What MicroKit fixes about a constructor
-- ───────────────────────────────────────────────────────────────────

/-- The platform facts about `init`, by construction: it runs once at boot,
    before any notification, so it never receives; no PD is in `notified` to
    meet it, so it never synchronises; and it returns, so it is straight-line.
    Kept with the boot, which alone concerns them. -/
structure InitWf (prog : Program) : Prop where
  recvFree : prog.allPDs fun pd => ∀ c, ¬ mentionsRecv c pd.init
  syncFree : prog.allPDs fun pd => ∀ c ∈ prog.syncChans, ¬ mentionsSend c pd.init
  straight : prog.allPDs fun pd => pd.init.straight

-- ───────────────────────────────────────────────────────────────────
-- Constructor runs and the boot
-- ───────────────────────────────────────────────────────────────────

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

/-- A constructor run keeps the buffer invariant. -/
theorem InitRun.gammaBufWf {prog : Program} {env : FnEnv} {ρ : Proc} {Γ : ChanState}
    {σ' : LocalStore} {Γ' : ChanState} (h : InitRun env prog.capacity ρ Γ σ' Γ')
    (hΓ : GammaBufWf prog prog.capacity Γ) : GammaBufWf prog prog.capacity Γ' := by
  obtain ⟨μs, ρ', hrun, -⟩ := h
  exact mtr_gammaBufWf hrun hΓ

/-- The boot order: by priority, highest first — MicroKit runs a PD's
    constructor when the PD first runs — and by id among equals. -/
noncomputable def bootOrder (prog : Program) : List PDId :=
  prog.pds.toList.mergeSort fun p q =>
    decide (priorityOf prog q < priorityOf prog p ∨
      (priorityOf prog p = priorityOf prog q ∧ p.id ≤ q.id))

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

theorem BootFrom.exists_init {prog : Program} {env : FnEnv} {ps : List PDId}
    {store : InitStoreFn} {Γ : ChanState} {gs : GlobalState}
    (h : BootFrom prog env ps store Γ gs) :
    ∃ (store' : InitStoreFn) (Γ' : ChanState), gs = initGlobalState store' Γ' := by
  induction h with
  | nil => exact ⟨_, _, rfl⟩
  | cons _ _ ih => exact ih

theorem BootFrom.gammaBufWf {prog : Program} {env : FnEnv} {ps : List PDId}
    {store : InitStoreFn} {Γ : ChanState} {gs : GlobalState}
    (h : BootFrom prog env ps store Γ gs) (hΓ : GammaBufWf prog prog.capacity Γ) :
    GammaBufWf prog prog.capacity gs.chan := by
  induction h with
  | nil => exact hΓ
  | cons hrun _ ih => exact ih (hrun.gammaBufWf hΓ)

/-- **The booted configuration satisfies the invariants.** -/
theorem Boot.invariants {prog : Program} {env : FnEnv} {gs₀ : GlobalState}
    (h : Boot prog env gs₀) : Invariants prog prog.capacity gs₀ :=
  ⟨h.gammaBufWf (gammaBufWf_emptyBuffers prog _)⟩

theorem Boot.exists_init {prog : Program} {env : FnEnv} {gs₀ : GlobalState}
    (h : Boot prog env gs₀) :
    ∃ (store : InitStoreFn) (Γ₀ : ChanState), gs₀ = initGlobalState store Γ₀ :=
  BootFrom.exists_init h

-- ───────────────────────────────────────────────────────────────────
-- The theorems, anchored at the booted configuration
-- ───────────────────────────────────────────────────────────────────

/-- Deadlock freedom from well-formedness and the boot alone. -/
theorem deadlock_freedom_boot {prog : Program} {env : FnEnv} {gs₀ gs : GlobalState}
    (hwf : WellFormed prog) (hne : prog.pds.Nonempty)
    (hboot : Boot prog env gs₀) (hreach : Reachable prog env gs₀ gs) :
    (∃ α gs', GlobalTr prog env gs α gs') ∨
    (∃ p ∈ prog.pds, ∃ c, WaitsOnEnv prog gs p c) := by
  obtain ⟨store, Γ₀, rfl⟩ := hboot.exists_init
  exact deadlock_freedom hwf hne hboot.invariants (dfInv_init prog store Γ₀) hreach

/-- Determinism from well-formedness and the boot alone. -/
theorem determinism_boot {prog : Program} {env : FnEnv} {gs₀ gs gs₁ gs₂ : GlobalState}
    {α : GlobalLabel} (hwf : WellFormed prog) (hboot : Boot prog env gs₀)
    (hreach : Reachable prog env gs₀ gs)
    (h₁ : GlobalTr prog env gs α gs₁) (h₂ : GlobalTr prog env gs α gs₂) : gs₁ = gs₂ := by
  obtain ⟨store, Γ₀, rfl⟩ := hboot.exists_init
  exact determinism_init hwf hreach h₁ h₂

-- ───────────────────────────────────────────────────────────────────
-- Straight-line terms: every run is bounded
-- ───────────────────────────────────────────────────────────────────

/-- The size of a term. -/
def Proc.size : Proc → ℕ
  | .skip | .div | .rvar _        => 1
  | .evtPfx _ k                   => k.size + 1
  | .guard _ ρ                    => ρ.size + 1
  | .extChoice ρ₁ ρ₂              => ρ₁.size + ρ₂.size + 1
  | .extChoiceDefault ρ₁ ρ₂ ρ_d   => ρ₁.size + ρ₂.size + ρ_d.size + 1
  | .seq ρ₁ ρ₂                    => ρ₁.size + ρ₂.size + 1
  | .mu _ ρ                       => ρ.size + 1

/-- A step of a straight-line term shrinks it and keeps it straight-line:
    no rule unfolds, and Ω never steps. -/
theorem straight_localTr_size {env : FnEnv} {N : ChanId → ℕ} {s s' : LocalState}
    {l : LocalLabel} (h : LocalTr env N s l s') (hs : s.proc.straight) :
    s'.proc.straight ∧ s'.proc.size < s.proc.size := by
  induction h with
  | divStep => exact hs.elim
  | evtComp => exact ⟨hs, by simp [Proc.size]⟩
  | evtSend _ _ => exact ⟨hs, by simp [Proc.size]⟩
  | evtLoss _ _ => exact ⟨hs, by simp [Proc.size]⟩
  | evtRecv _ => exact ⟨hs, by simp [Proc.size]⟩
  | guardT _ _ ih =>
    obtain ⟨h₁, h₂⟩ := ih hs; dsimp only at h₂ ⊢
    exact ⟨h₁, by simp only [Proc.size]; omega⟩
  | extL _ ih =>
    obtain ⟨h₁, h₂⟩ := ih hs.1; dsimp only at h₂ ⊢
    exact ⟨h₁, by simp only [Proc.size]; omega⟩
  | extR _ ih =>
    obtain ⟨h₁, h₂⟩ := ih hs.2; dsimp only at h₂ ⊢
    exact ⟨h₁, by simp only [Proc.size]; omega⟩
  | extDefaultL _ ih =>
    obtain ⟨h₁, h₂⟩ := ih hs.1; dsimp only at h₂ ⊢
    exact ⟨h₁, by simp only [Proc.size]; omega⟩
  | extDefaultR _ ih =>
    obtain ⟨h₁, h₂⟩ := ih hs.2.1; dsimp only at h₂ ⊢
    exact ⟨h₁, by simp only [Proc.size]; omega⟩
  | extDefault _ _ _ ih =>
    obtain ⟨h₁, h₂⟩ := ih hs.2.2; dsimp only at h₂ ⊢
    exact ⟨h₁, by simp only [Proc.size]; omega⟩
  | seqStep _ ih =>
    obtain ⟨h₁, h₂⟩ := ih hs.1; dsimp only at h₂ ⊢
    exact ⟨⟨h₁, hs.2⟩, by simp only [Proc.size]; omega⟩
  | seqTerm _ _ ih =>
    obtain ⟨h₁, h₂⟩ := ih hs.2; dsimp only at h₂ ⊢
    exact ⟨h₁, by simp only [Proc.size]; omega⟩
  | muUnfold _ _ => exact hs.elim

/-- **A straight-line term's runs are bounded by its size**: a constructor
    cannot diverge. -/
theorem straight_mtr_length {env : FnEnv} {N : ChanId → ℕ} {s s' : LocalState}
    {μs : List LocalLabel} (h : (localLTS env N).MTr s μs s') (hs : s.proc.straight) :
    μs.length < s.proc.size := by
  induction h with
  | refl => cases ‹LocalState›.proc <;> simp [Proc.size]
  | stepL hstep _ ih =>
    obtain ⟨h₁, h₂⟩ := straight_localTr_size hstep hs
    have := ih h₁
    simp only [List.length_cons]
    omega

/-- A declared constructor's runs are bounded by its size. -/
theorem InitWf.initRun_bounded {prog : Program} {env : FnEnv} (hinit : InitWf prog)
    {p : PDId} {pd : Orchestration} (hpd : prog.orchestrations.lookup p = some pd)
    {σ : LocalStore} {Γ : ChanState} {s' : LocalState} {μs : List LocalLabel}
    (h : (localLTS env prog.capacity).MTr ⟨initOf prog p, σ, Γ⟩ μs s') :
    μs.length < (initOf prog p).size :=
  straight_mtr_length h (by
    show (initOf prog p).straight
    simp only [initOf, hpd, Option.map_some, Option.getD_some]
    exact hinit.straight p pd hpd)

end CoreFi
