import CoreFi.Glts
import CoreFi.Refinement
import CoreFi.Metatheory.DeadlockFree
import CoreFi.Metatheory.DeterminismGlobal

/-!
# Composition refinement: `|||ₚ A_p` against the glts

The glts composes the llts directly (`GlobalTr`, `Glts.lean`). This module
composes the **alts** instead (`GlobalTrA`): the same two rules over the
invocations, lifting alts big-steps in place of llts steps, with a silent
big-step as the silent label of the composition. The two compositions have
the same Σ_c-trace set (`composition_traces_eq`); the paper's corollary
`|||ₚ A_p ⊒_T ζ` (`composition_refinement`) and its converse
(`composition_completeness`) follow.

* **glts ⊆ alts composition** — an llts step is an alts big-step at
  `hideLabel l` (`altsTr_of_localTr`), so every `GlobalTr` step is a
  `GlobalTrA` step at the Σ_c-projection of its label
  (`globalTr_to_globalTrA`).
* **alts composition ⊆ glts** — an alts big-step unfolds to a non-empty llts
  run with the same Σ_c-projection (`altsTr_to_localMTr_cons`); the run
  lifts step by step through `Ileave` under the same PD
  (`localMTr_lift_globalMTr`). The first step reads the invocation; every
  later state of the run is a residual that still steps, hence not
  terminated, so it is its own invocation. That a stepping residual is not
  terminated needs guarded recursion, which the well-formedness bundle of
  every residual supplies (`DFInv`, `UndeclaredSkip`, carried along runs),
  so the trace equality is stated at configurations carrying the bundle, as
  the theorems over the glts are.
-/

namespace CoreFi

open Cslib

-- ───────────────────────────────────────────────────────────────────
-- Labels of the alts composition and the Σ_c-projection of Σ_g
-- ───────────────────────────────────────────────────────────────────

/-- Labels of the alts composition: `none` is the silent big-step τ̂, and
    `some α` a channel or rendezvous label of Σ_g. -/
abbrev GlobalLabelA := Option GlobalLabel

/-- Σ_c-projection of a global label: a computation event projects out. -/
def GlobalLabel.obsC : GlobalLabel → Option GlobalLabel
  | .comp _ _ => none
  | α         => some α

@[simp] theorem GlobalLabel.obsC_comp (p : PDId) (a : Var) :
    GlobalLabel.obsC (.comp p a) = none := rfl
@[simp] theorem GlobalLabel.obsC_send (c : ChanId) (v : Val) :
    GlobalLabel.obsC (.send c v) = some (.send c v) := rfl
@[simp] theorem GlobalLabel.obsC_recv (c : ChanId) (v : Val) :
    GlobalLabel.obsC (.recv c v) = some (.recv c v) := rfl
@[simp] theorem GlobalLabel.obsC_sync (c : ChanId) (v : Val) :
    GlobalLabel.obsC (.sync c v) = some (.sync c v) := rfl

/-- The global label of an alts big-step of any PD: silent big-steps are
    silent, a channel label lifts as in Σ_g. -/
def glabelA : AltsLabel → GlobalLabelA
  | .evt    (.send c v) => some (.send c v)
  | .gevt _ (.send c v) => some (.send c v)
  | .evt    (.recv c v) => some (.recv c v)
  | .gevt _ (.recv c v) => some (.recv c v)
  | _                  => none

/-- A primitive event as a global label of PD `p`. -/
def primToGlobal (p : PDId) : PrimEvent → GlobalLabel
  | .comp a   => .comp p a
  | .send c v => .send c v
  | .recv c v => .recv c v

/-- The alts label of an llts label of `p` and the Σ_c-projection of its
    global label agree. -/
theorem glabelA_hideLabel (p : PDId) (l : LocalLabel) :
    glabelA (hideLabel l) = (liftLabel p l).obsC := by
  rcases l with ℓ | ⟨b, ℓ⟩ <;> rcases ℓ with a | ⟨c, v⟩ | ⟨c, v⟩ <;> rfl

/-- The Σ_c-projection of a lifted label is the lifted Σ_c-projection. -/
theorem obsC_liftLabel (p : PDId) (l : LocalLabel) :
    (liftLabel p l).obsC = l.obsC.map (primToGlobal p) := by
  rcases l with ℓ | ⟨b, ℓ⟩ <;> rcases ℓ with a | ⟨c, v⟩ | ⟨c, v⟩ <;> rfl

/-- For a label the alts composition emits (silent or channel), its global
    label is its Σ_c-projection lifted. -/
theorem glabelA_toList (p : PDId) (lab : AltsLabel) (h : lab.silent ∨ lab.isChan) :
    (glabelA lab).toList = (lab.obsC.toList).map (primToGlobal p) := by
  rcases lab with _ | b | ℓ | ⟨b, ℓ⟩
  · rfl
  · rfl
  · rcases ℓ with a | ⟨c, v⟩ | ⟨c, v⟩
    · rcases h with h | h <;> simp [AltsLabel.silent, AltsLabel.isChan] at h
    · rfl
    · rfl
  · rcases ℓ with a | ⟨c, v⟩ | ⟨c, v⟩
    · rcases h with h | h <;> simp [AltsLabel.silent, AltsLabel.isChan] at h
    · rfl
    · rfl

/-- Guard merge keeps a channel label a channel label. -/
theorem agmerge_isChan {b : BExpr} {lab : AltsLabel} (h : lab.isChan) :
    (agmerge b lab).isChan := by
  cases lab with
  | tau => simp [AltsLabel.isChan] at h
  | gtau _ => simp [AltsLabel.isChan] at h
  | evt ℓ => rcases ℓ with a | ⟨c, v⟩ | ⟨c, v⟩ <;> simp_all [agmerge, AltsLabel.isChan]
  | gevt _ ℓ => rcases ℓ with a | ⟨c, v⟩ | ⟨c, v⟩ <;> simp_all [agmerge, AltsLabel.isChan]

/-- Every alts big-step is silent or a channel label. -/
theorem AltsTr.silent_or_chan {env : FnEnv} {N : ChanId → ℕ} {s s' : LocalState}
    {lab : AltsLabel} (h : AltsTr env N s lab s') : lab.silent ∨ lab.isChan := by
  cases h with
  | collapse _ => exact Or.inl trivial
  | collapseG _ _ => exact Or.inl trivial
  | seqPre _ _ hchan => exact Or.inr hchan
  | seqG _ _ _ hchan => exact Or.inr (agmerge_isChan hchan)

-- ───────────────────────────────────────────────────────────────────
-- Σ_c-traces of the two compositions
-- ───────────────────────────────────────────────────────────────────

/-- Σ_c-trace of a glts run: computation events dropped. -/
def obsTraceG (αs : List GlobalLabel) : List GlobalLabel :=
  αs.filterMap GlobalLabel.obsC

/-- Σ_c-trace of a run of the alts composition: silent big-steps dropped. -/
def obsTraceGA (αs : List GlobalLabelA) : List GlobalLabel :=
  αs.filterMap id

@[simp] theorem obsTraceG_nil : obsTraceG [] = [] := rfl
@[simp] theorem obsTraceG_cons (α : GlobalLabel) (αs : List GlobalLabel) :
    obsTraceG (α :: αs) = α.obsC.toList ++ obsTraceG αs := by
  simp only [obsTraceG, List.filterMap_cons]; cases α.obsC <;> simp
@[simp] theorem obsTraceG_append (xs ys : List GlobalLabel) :
    obsTraceG (xs ++ ys) = obsTraceG xs ++ obsTraceG ys := by
  simp [obsTraceG, List.filterMap_append]

@[simp] theorem obsTraceGA_nil : obsTraceGA [] = [] := rfl
@[simp] theorem obsTraceGA_cons (α : GlobalLabelA) (αs : List GlobalLabelA) :
    obsTraceGA (α :: αs) = α.toList ++ obsTraceGA αs := by
  simp only [obsTraceGA, List.filterMap_cons]; cases α <;> simp
@[simp] theorem obsTraceGA_append (xs ys : List GlobalLabelA) :
    obsTraceGA (xs ++ ys) = obsTraceGA xs ++ obsTraceGA ys := by
  simp [obsTraceGA, List.filterMap_append]

/-- The Σ_c-trace of a lifted llts run is its local Σ_c-trace, lifted. -/
theorem obsTraceG_map_liftLabel (p : PDId) (μs : List LocalLabel) :
    obsTraceG (μs.map (liftLabel p)) = (obsTraceL μs).map (primToGlobal p) := by
  induction μs with
  | nil => rfl
  | cons l μs ih =>
      simp only [List.map_cons, obsTraceG_cons, obsTraceL_cons, List.map_append, ih,
        obsC_liftLabel]
      cases l.obsC <;> simp

-- ───────────────────────────────────────────────────────────────────
-- The alts composition  |||ₚ A_p
-- ───────────────────────────────────────────────────────────────────

/-- The alts composition: `Ileave` lifting an alts big-step of one PD's
    invocation, and `G-Sync` verbatim (it matches offers on the terms, which
    the abstraction does not change). -/
inductive GlobalTrA (prog : Program) (env : FnEnv) :
    GlobalState → GlobalLabelA → GlobalState → Prop where
  | ileaveA {p : PDId} {lab : AltsLabel} {sp' : LocalState} {gs : GlobalState}
      (h : AltsTr env prog.capacity (gs.invocationState prog p) lab sp') :
      GlobalTrA prog env gs (glabelA lab) (gs.setLocalFrom p sp')
  | gSyncA {c : ChanId} {ch : Chan} {v : Val} {ss' sr' : LocalState}
      {gs : GlobalState}
      (hch : prog.channels.lookup c = some ch) (hkind : ch.kind = .sync)
      (hΓ : gs.chan.lookup c = none)
      (hne : ch.sender ≠ ch.receiver)
      (hs : SendOffer env prog.capacity (gs.invocationState prog ch.sender) c v ss')
      (hr : RecvOffer env prog.capacity (gs.invocationState prog ch.receiver) c v sr') :
      GlobalTrA prog env gs (some (.sync c v))
        ((gs.setLocalFrom ch.sender ss').setLocalFrom ch.receiver sr')

/-- The alts composition as a CSLib `LTS`. -/
def globalLTSA (prog : Program) (env : FnEnv) : LTS GlobalState GlobalLabelA :=
  ⟨GlobalTrA prog env⟩

-- ───────────────────────────────────────────────────────────────────
-- Direction 1: glts ⊆ alts composition, labels by Σ_c-projection
-- ───────────────────────────────────────────────────────────────────

section ConcreteToAbstract
variable {prog : Program} {env : FnEnv}

/-- Every glts step is a step of the alts composition at the Σ_c-projection
    of its label. -/
theorem globalTr_to_globalTrA {gs gs' : GlobalState} {α : GlobalLabel}
    (h : GlobalTr prog env gs α gs') :
    GlobalTrA prog env gs α.obsC gs' := by
  cases h with
  | @ileave p l sp' gs hloc =>
      have := GlobalTrA.ileaveA (prog := prog) (env := env) (altsTr_of_localTr hloc)
      rwa [glabelA_hideLabel p] at this
  | gSync hch hkind hΓ hne hs hr => exact .gSyncA hch hkind hΓ hne hs hr

/-- Every glts run is a run of the alts composition over the projected
    labels. -/
theorem globalMTr_to_globalMTrA {gs gs' : GlobalState} {αs : List GlobalLabel}
    (h : (globalLTS prog env).MTr gs αs gs') :
    (globalLTSA prog env).MTr gs (αs.map GlobalLabel.obsC) gs' := by
  induction h with
  | refl => exact .refl
  | stepL hstep _ ih => exact .stepL (globalTr_to_globalTrA hstep) ih

end ConcreteToAbstract

-- ───────────────────────────────────────────────────────────────────
-- Direction 2: alts composition ⊆ glts, same Σ_c-trace
-- ───────────────────────────────────────────────────────────────────

section AbstractToConcrete
variable {prog : Program} {env : FnEnv}

/-- An alts big-step unfolds to a **non-empty** llts run with the same
    Σ_c-projection. -/
theorem altsTr_to_localMTr_cons {N : ChanId → ℕ} {s s' : LocalState} {lab : AltsLabel}
    (h : AltsTr env N s lab s') :
    ∃ l s₁ μs, LocalTr env N s l s₁ ∧ (localLTS env N).MTr s₁ μs s' ∧
      obsTraceL (l :: μs) = lab.obsC.toList := by
  cases h with
  | collapse chain =>
      obtain ⟨s₁, hhead, hrest⟩ := Relation.TransGen.head'_iff.mp chain
      obtain ⟨a, hloc⟩ := tauStep_to_localTr hhead
      obtain ⟨μs, hmtr, hobs⟩ := tauChain_to_localMTr hrest
      exact ⟨_, s₁, μs, hloc, hmtr,
        by simp [obsTraceL_cons, hobs, LocalLabel.obsC, LocalLabel.base, AltsLabel.obsC]⟩
  | collapseG head chain =>
      obtain ⟨lh, hlh, heqh⟩ := head
      obtain ⟨μs, hmtr, hobs⟩ := tauChain_to_localMTr chain
      exact ⟨lh, _, μs, hlh, hmtr,
        by simp [obsTraceL_cons, hobs, hideGtau_obsC_none heqh, AltsLabel.obsC]⟩
  | seqPre chain step _ =>
      obtain ⟨l, hl, hlobs⟩ := hideStep_to_localTr step
      rcases Relation.ReflTransGen.cases_head chain with rfl | ⟨s₂, hhead, hrest⟩
      · exact ⟨l, _, [], hl, .refl, by simp [obsTraceL_cons, hlobs]⟩
      · obtain ⟨a, hloc⟩ := tauStep_to_localTr hhead.1
        obtain ⟨μs, hmtr, hobs⟩ := tauChain_to_localMTr (hrest.mono fun _ _ h => h.1)
        have h0 : (LocalLabel.evt (PrimEvent.comp a)).obsC = none := rfl
        exact ⟨_, s₂, μs ++ [l], hloc, LTS.MTr.comp _ hmtr (.stepL hl .refl),
          by simp [obsTraceL_cons, hobs, hlobs, h0]⟩
  | seqG head _ step _ =>
      obtain ⟨lh, hlh, heqh⟩ := head
      obtain ⟨l, hl, hlobs⟩ := hideStep_to_localTr step
      exact ⟨lh, _, [l], hlh, .stepL hl .refl,
        by simp [obsTraceL_cons, hideGtau_obsC_none heqh, hlobs, agmerge_obsC]⟩

/-- A guarded residual that steps is its own invocation. -/
theorem invocationState_setLocalFrom_of_localTr {gs : GlobalState} {p : PDId}
    {s₁ s₂ : LocalState} {l : LocalLabel}
    (h : LocalTr env prog.capacity s₁ l s₂) (hg : s₁.proc.recGuarded) :
    (gs.setLocalFrom p s₁).invocationState prog p = s₁ := by
  have hnt : ¬ terminated prog.capacity s₁.store s₁.view s₁.proc :=
    fun ht => terminated_no_localTr ht hg h
  simp [GlobalState.invocationState, GlobalState.invocation, GlobalState.setLocalFrom, hnt]

/-- **Lift kernel.** A non-empty llts run of one PD, starting at its
    invocation and carrying the well-formedness bundle, lifts to a glts run
    under the same PD, ending at the write-back of the run's final local
    state. -/
theorem localMTr_lift_globalMTr {s₁ s' : LocalState} {μs : List LocalLabel}
    (h : (localLTS env prog.capacity).MTr s₁ μs s') :
    ∀ {p : PDId} {gs : GlobalState} {l : LocalLabel},
      LocalWf s₁.proc →
      LocalTr env prog.capacity (gs.invocationState prog p) l s₁ →
      (globalLTS prog env).MTr gs (liftLabel p l :: μs.map (liftLabel p))
        (gs.setLocalFrom p s') := by
  induction h with
  | refl =>
      intro p gs l _ h₀
      exact .stepL (.ileave h₀) .refl
  | @stepL s₁ l₂ s₂ μs s' hstep _ ih =>
      intro p gs l hwf₁ h₀
      have hg : s₁.proc.recGuarded :=
        recGuarded_of_closed_allMuGuarded _ hwf₁.1 hwf₁.2.1
      have hstep' : LocalTr env prog.capacity
          ((gs.setLocalFrom p s₁).invocationState prog p) l₂ s₂ := by
        rw [invocationState_setLocalFrom_of_localTr hstep hg]; exact hstep
      have h₂ := ih (localWf_step hstep hwf₁) hstep'
      rw [GlobalState.setLocalFrom_setLocalFrom_self] at h₂
      exact .stepL (.ileave h₀) h₂

/-- Every invocation carries the well-formedness bundle: a declared PD's by
    `DFInv`, an undeclared PD's because it is `Skip`. -/
theorem invocation_localWf {gs : GlobalState} (hwf : WellFormed prog)
    (hdf : DFInv prog gs) (hus : UndeclaredSkip prog gs) (p : PDId) :
    LocalWf (gs.invocation prog p) := by
  by_cases hp : p ∈ prog.pds
  · exact hdf.invocation_localWf hwf hp
  · rw [hus.invocation hp]; exact localWf_skip

/-- **Unfold kernel.** A step of the alts composition is realised by a glts
    run with the same Σ_c-trace. -/
theorem globalTrA_to_globalMTr {gs gs' : GlobalState} {α : GlobalLabelA}
    (hwf : WellFormed prog) (hdf : DFInv prog gs) (hus : UndeclaredSkip prog gs)
    (h : GlobalTrA prog env gs α gs') :
    ∃ αs, (globalLTS prog env).MTr gs αs gs' ∧ obsTraceG αs = α.toList := by
  cases h with
  | @ileaveA p lab sp' gs halts =>
      obtain ⟨l, s₁, μs, hl, hmtr, hobs⟩ := altsTr_to_localMTr_cons halts
      have hwf₁ : LocalWf s₁.proc := localWf_step hl (invocation_localWf hwf hdf hus p)
      refine ⟨liftLabel p l :: μs.map (liftLabel p),
        localMTr_lift_globalMTr hmtr hwf₁ hl, ?_⟩
      rw [glabelA_toList p lab halts.silent_or_chan, ← hobs, ← obsTraceG_map_liftLabel]
      rfl
  | gSyncA hch hkind hΓ hne hs hr =>
      exact ⟨[.sync _ _], .stepL (.gSync hch hkind hΓ hne hs hr) .refl, rfl⟩

/-- Every run of the alts composition is realised by a glts run with the
    same Σ_c-trace. -/
theorem globalMTrA_to_globalMTr {gs gs' : GlobalState} {αs : List GlobalLabelA}
    (hwf : WellFormed prog)
    (h : (globalLTSA prog env).MTr gs αs gs') :
    DFInv prog gs → UndeclaredSkip prog gs →
    ∃ βs, (globalLTS prog env).MTr gs βs gs' ∧ obsTraceG βs = obsTraceGA αs := by
  induction h with
  | refl => intro _ _; exact ⟨[], .refl, rfl⟩
  | stepL hstep _ ih =>
      intro hdf hus
      obtain ⟨βs₁, hm₁, ho₁⟩ := globalTrA_to_globalMTr hwf hdf hus hstep
      obtain ⟨βs₂, hm₂, ho₂⟩ :=
        ih (dfInv_reachable hwf hdf ⟨βs₁, hm₁⟩) (undeclaredSkip_reachable hus ⟨βs₁, hm₁⟩)
      exact ⟨βs₁ ++ βs₂, LTS.MTr.comp _ hm₁ hm₂, by simp [ho₁, ho₂]⟩

end AbstractToConcrete

-- ───────────────────────────────────────────────────────────────────
-- Trace sets and the corollary
-- ───────────────────────────────────────────────────────────────────

/-- Σ_c-traces of the glts from `gs`. -/
def globalObsTraces (prog : Program) (env : FnEnv) (gs : GlobalState) :
    Set (List GlobalLabel) :=
  { t | ∃ αs gs', (globalLTS prog env).MTr gs αs gs' ∧ obsTraceG αs = t }

/-- Σ_c-traces of the alts composition from `gs`. -/
def altsCompObsTraces (prog : Program) (env : FnEnv) (gs : GlobalState) :
    Set (List GlobalLabel) :=
  { t | ∃ αs gs', (globalLTSA prog env).MTr gs αs gs' ∧ obsTraceGA αs = t }

/-- The alts composition and the glts have the same Σ_c-trace set, from any
    configuration carrying the well-formedness bundle; every reachable
    configuration does (`dfInv_reachable`, `undeclaredSkip_reachable`), and
    the booted one by construction. The inclusion of the glts needs no
    hypothesis. -/
theorem composition_traces_eq {prog : Program} {env : FnEnv} {gs : GlobalState}
    (hwf : WellFormed prog) (hdf : DFInv prog gs) (hus : UndeclaredSkip prog gs) :
    altsCompObsTraces prog env gs = globalObsTraces prog env gs := by
  apply Set.Subset.antisymm
  · rintro t ⟨αs, gs', hmtr, rfl⟩
    obtain ⟨βs, hmtr', hobs⟩ := globalMTrA_to_globalMTr hwf hmtr hdf hus
    exact ⟨βs, gs', hmtr', hobs⟩
  · rintro t ⟨αs, gs', hmtr, rfl⟩
    refine ⟨αs.map GlobalLabel.obsC, gs', globalMTr_to_globalMTrA hmtr, ?_⟩
    simp [obsTraceGA, obsTraceG, List.filterMap_map]

/-- `|||ₚ A_p ⊒_T ζ`: every Σ_c-trace of the alts composition is a Σ_c-trace
    of the glts. -/
theorem composition_refinement {prog : Program} {env : FnEnv} {gs : GlobalState}
    (hwf : WellFormed prog) (hdf : DFInv prog gs) (hus : UndeclaredSkip prog gs) :
    altsCompObsTraces prog env gs ⊆ globalObsTraces prog env gs :=
  (composition_traces_eq (env := env) hwf hdf hus).subset

/-- Every Σ_c-trace of the glts is a Σ_c-trace of the alts composition, from
    any configuration. -/
theorem composition_completeness (prog : Program) (env : FnEnv) (gs : GlobalState) :
    globalObsTraces prog env gs ⊆ altsCompObsTraces prog env gs := by
  rintro t ⟨αs, gs', hmtr, rfl⟩
  refine ⟨αs.map GlobalLabel.obsC, gs', globalMTr_to_globalMTrA hmtr, ?_⟩
  simp [obsTraceGA, obsTraceG, List.filterMap_map]

/-- The trace equality at the initial configuration, from well-formedness
    alone. -/
theorem composition_traces_eq_init {prog : Program} {env : FnEnv}
    {initStore : InitStoreFn} {Γ₀ : ChanState} (hwf : WellFormed prog) :
    altsCompObsTraces prog env (initGlobalState initStore Γ₀) =
      globalObsTraces prog env (initGlobalState initStore Γ₀) :=
  composition_traces_eq hwf (dfInv_init prog initStore Γ₀)
    (undeclaredSkip_init prog initStore Γ₀)

end CoreFi
