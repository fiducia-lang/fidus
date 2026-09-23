import CoreFi.AltsGlts
import CoreFi.Refinement

/-!
# cor:composition-refinement: `|||_p A_p` vs `|||_p llts_p`

The glts of the paper composes the llts directly (`GlobalTr`, `Glts.lean`).
The archived line composed the *abstracted* local LTSs instead
(`AltsGlobalTr`, `AltsGlts.lean`). This module proves that the two
compositions have the **same observable-trace set** (`composition_traces_eq`),
so every trace-level statement about one holds of the other. The paper's
former corollary `|||_p A_p ⊒_T |||_p p` (`composition_refinement`) and its
converse (`composition_completeness`) are immediate consequences.

* **direct ⊆ abstract** — a single llts step is an alts big-step at exactly
  `hideLabel l` (`altsTr_of_localTr`), so every `GlobalTr` step is an
  `AltsGlobalTr` step with the *same observable* label
  (`globalTr_to_altsGlobalTr`): a computation event `p.α` on the direct side
  observes as nothing, exactly like the `τ` the abstract side emits for it.
* **abstract ⊆ direct** — each alts big-step unfolds to an llts run with the
  same Σ_c-projection (`altsTr_to_localMTr`, `Refinement.lean`); that run lifts
  step-by-step into `GlobalTr` under the same PD, threading the global state
  through the write-back algebra of `setLocalFrom`
  (`localMTr_lift_globalMTr`). The lifted labels project to the same
  observable global trace (`globalObsTrace_map_liftLabel`).
-/

namespace CoreFi

open Cslib

-- ───────────────────────────────────────────────────────────────────
-- Observable projection for global label lists
-- ───────────────────────────────────────────────────────────────────

/-- Observability projection on global labels: `τ` and computation events are
    unobservable (Σ_c-observation: channel events only); every other label
    observes as itself. -/
def GlobalLabel.obs : GlobalLabel → Option GlobalLabel := fun α =>
  match α with
  | .tau      => none
  | .comp _ _ => none
  | x         => some x

/-- Observable trace of a global label sequence. -/
def globalObsTrace (αs : List GlobalLabel) : List GlobalLabel :=
  αs.filterMap GlobalLabel.obs

@[simp] theorem globalObsTrace_nil : globalObsTrace [] = [] := rfl

@[simp] theorem globalObsTrace_cons (α : GlobalLabel) (αs : List GlobalLabel) :
    globalObsTrace (α :: αs) = (GlobalLabel.obs α).toList ++ globalObsTrace αs := by
  simp [globalObsTrace, List.filterMap_cons]; cases GlobalLabel.obs α <;> simp

@[simp] theorem globalObsTrace_append (xs ys : List GlobalLabel) :
    globalObsTrace (xs ++ ys) = globalObsTrace xs ++ globalObsTrace ys := by
  simp [globalObsTrace, List.filterMap_append]

/-- Injection of an observable primitive event into the global alphabet
    (`comp` never survives Σ_c-projection; mapped to `τ` for totality). -/
def primToGlobal : PrimEvent → GlobalLabel
  | .send c v => .send c v
  | .recv c v => .recv c v
  | .comp _   => .tau

-- ───────────────────────────────────────────────────────────────────
-- Label algebra: liftLabel / glabel / hideLabel / Σ_c-projection agreement
-- ───────────────────────────────────────────────────────────────────

/-- Silent alts labels project to the global `τ`. -/
theorem glabel_eq_tau_of_silent {lab : AltsLabel} (hsil : lab.silent) :
    glabel lab = .tau := by
  rcases lab with _ | b | ℓ | ⟨b, ℓ⟩
  · rfl
  · rfl
  · simp [AltsLabel.silent] at hsil
  · simp [AltsLabel.silent] at hsil

/-- The global observation of a lifted llts label agrees with the label's
    Σ_c-projection, transported by `primToGlobal`. -/
theorem obs_liftLabel (p : PDId) (l : LocalLabel) :
    GlobalLabel.obs (liftLabel p l) = (l.obsC).map primToGlobal := by
  rcases l with ℓ | ⟨b, ℓ⟩ <;> rcases ℓ with a | ⟨c, v⟩ | ⟨c, v⟩ <;> rfl

/-- The global observation of the alts-side label of an llts step agrees with
    the label's Σ_c-projection as well. -/
theorem obs_glabel_hideLabel (l : LocalLabel) :
    GlobalLabel.obs (glabel (hideLabel l)) = (l.obsC).map primToGlobal := by
  rcases l with ℓ | ⟨b, ℓ⟩ <;> rcases ℓ with a | ⟨c, v⟩ | ⟨c, v⟩ <;> rfl

/-- Singleton form of the projection agreement, at the alts level: for a label
    the alts-composed glts can emit (silent or channel), its Σ_c-projection
    transported by `primToGlobal` is exactly the observable content of its
    global label. -/
theorem obsC_singleton_glabel (lab : AltsLabel) (h : lab.silent ∨ lab.isChan) :
    (lab.obsC.toList).map primToGlobal = globalObsTrace [glabel lab] := by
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

/-- The observable global trace of a lifted llts run is its Σ_c-trace,
    transported by `primToGlobal`. -/
theorem globalObsTrace_map_liftLabel (p : PDId) (μs : List LocalLabel) :
    globalObsTrace (μs.map (liftLabel p)) = (obsTraceL μs).map primToGlobal := by
  induction μs with
  | nil => rfl
  | cons l μs ih =>
      simp only [List.map_cons, globalObsTrace_cons, obsTraceL_cons,
        List.map_append, ih, obs_liftLabel]
      cases l.obsC <;> simp

-- ───────────────────────────────────────────────────────────────────
-- Direction 1: direct ⊆ abstract, same observable label
-- ───────────────────────────────────────────────────────────────────

section DirectToAbstract
variable {prog : Program} {env : FnEnv}

/-- Every direct global step is an abstract global step with the same
    observable label — a single llts step is an alts big-step at exactly
    `hideLabel l`. -/
theorem globalTr_to_altsGlobalTr {gs : GlobalState} {α : GlobalLabel}
    {gs' : GlobalState} (h : GlobalTr prog env gs α gs') :
    ∃ β, AltsGlobalTr prog env gs β gs' ∧ β.obs = α.obs := by
  cases h with
  | @ileave p l sp' gs hloc =>
      rcases hideLabel_silent_or_chan l with hsil | hchan
      · refine ⟨.tau, .gTau hsil (altsTr_of_localTr hloc), ?_⟩
        rw [← glabel_eq_tau_of_silent hsil, obs_glabel_hideLabel, obs_liftLabel]
      · exact ⟨_, .gIleave hchan (altsTr_of_localTr hloc),
          by rw [obs_glabel_hideLabel, obs_liftLabel]⟩
  | gSync hch hkind hΓ hne hs hr => exact ⟨_, .gSync hch hkind hΓ hne hs hr, rfl⟩

/-- Multi-step lift of `globalTr_to_altsGlobalTr`: every direct global run is
    an abstract global run with the same observable trace. -/
theorem globalMTr_to_altsGlobalMTr {gs : GlobalState} {αs : List GlobalLabel}
    {gs' : GlobalState} (h : (globalLTS prog env).MTr gs αs gs') :
    ∃ βs, (altsGlobalLTS prog env).MTr gs βs gs' ∧
      globalObsTrace βs = globalObsTrace αs := by
  induction h with
  | refl => exact ⟨[], .refl, rfl⟩
  | stepL hstep _ ih =>
      obtain ⟨β, hβ, hobs⟩ := globalTr_to_altsGlobalTr hstep
      obtain ⟨βs, hm, ho⟩ := ih
      exact ⟨β :: βs, .stepL hβ hm, by simp [hobs, ho]⟩

end DirectToAbstract

-- ───────────────────────────────────────────────────────────────────
-- Direction 2: abstract ⊆ direct, same observable trace
-- ───────────────────────────────────────────────────────────────────

section AbstractToDirect
variable {prog : Program} {env : FnEnv}

/-- **Lift kernel.** An llts run of one PD lifts to a direct global run: the
    global state threads through `setLocalFrom` (each step reads the current
    `Γ` as its view and writes its result view back), and the run ends at a
    single write-back of the run's final local state. -/
theorem localMTr_lift_globalMTr {s s' : LocalState} {μs : List LocalLabel}
    (h : (localLTS env prog.capacity).MTr s μs s') :
    ∀ {p : PDId} {gs : GlobalState}, gs.localStateOf p = s →
      (globalLTS prog env).MTr gs (μs.map (liftLabel p)) (gs.setLocalFrom p s') := by
  induction h with
  | refl =>
      intro p gs hgs
      rw [← hgs, GlobalState.setLocalFrom_localStateOf_self]
      exact .refl
  | stepL hstep _ ih =>
      intro p gs hgs
      rw [← hgs] at hstep
      have h₂ := ih (GlobalState.localStateOf_setLocalFrom_self gs p _)
      rw [GlobalState.setLocalFrom_setLocalFrom_self] at h₂
      exact .stepL (globalTr_of_localTr hstep) h₂

/-- **Unfold kernel.** A single abstract global step unfolds to a direct
    global run with the same observable content: the alts big-step is realised
    by an llts run (`altsTr_to_localMTr`), which lifts under the same PD. -/
theorem altsGlobalTr_to_globalMTr {gs : GlobalState} {α : GlobalLabel}
    {gs' : GlobalState} (h : AltsGlobalTr prog env gs α gs') :
    ∃ αs, (globalLTS prog env).MTr gs αs gs' ∧
      globalObsTrace αs = globalObsTrace [α] := by
  cases h with
  | @gTau p lab sp' gs hsil halts =>
      obtain ⟨μs, hmtr, hobs⟩ := altsTr_to_localMTr halts
      refine ⟨μs.map (liftLabel p), localMTr_lift_globalMTr hmtr rfl, ?_⟩
      rw [globalObsTrace_map_liftLabel, hobs, ← glabel_eq_tau_of_silent hsil]
      exact obsC_singleton_glabel _ (Or.inl hsil)
  | @gIleave p lab sp' gs hchan halts =>
      obtain ⟨μs, hmtr, hobs⟩ := altsTr_to_localMTr halts
      refine ⟨μs.map (liftLabel p), localMTr_lift_globalMTr hmtr rfl, ?_⟩
      rw [globalObsTrace_map_liftLabel, hobs]
      exact obsC_singleton_glabel _ (Or.inr hchan)
  | gSync hch hkind hΓ hne hs hr =>
      exact ⟨[.sync _ _], .stepL (.gSync hch hkind hΓ hne hs hr) .refl, rfl⟩

/-- Multi-step unfold: every abstract global run is realised by a direct
    global run with the same observable global trace. -/
theorem altsGlobalMTr_to_globalMTr {gs : GlobalState} {αs : List GlobalLabel}
    {gs' : GlobalState} (h : (altsGlobalLTS prog env).MTr gs αs gs') :
    ∃ βs, (globalLTS prog env).MTr gs βs gs' ∧
      globalObsTrace βs = globalObsTrace αs := by
  induction h with
  | refl => exact ⟨[], .refl, rfl⟩
  | stepL hstep _ ih =>
      obtain ⟨βs₁, hm₁, ho₁⟩ := altsGlobalTr_to_globalMTr hstep
      obtain ⟨βs₂, hm₂, ho₂⟩ := ih
      refine ⟨βs₁ ++ βs₂, LTS.MTr.comp _ hm₁ hm₂, ?_⟩
      simp only [globalObsTrace_append, globalObsTrace_cons, ho₁, ho₂]
      simp

end AbstractToDirect

-- ───────────────────────────────────────────────────────────────────
-- Trace sets and cor:composition-refinement
-- ───────────────────────────────────────────────────────────────────

/-- Observable global traces of a composed system from state `gs`. -/
def globalObsTraces (lts : LTS GlobalState GlobalLabel) (gs : GlobalState) :
    Set (List GlobalLabel) :=
  { t | ∃ αs gs', lts.MTr gs αs gs' ∧ globalObsTrace αs = t }

/-- The alts-composition and the direct composition have the **same**
    observable-trace set. -/
theorem composition_traces_eq (prog : Program) (env : FnEnv) (gs : GlobalState) :
    globalObsTraces (altsGlobalLTS prog env) gs =
      globalObsTraces (globalLTS prog env) gs := by
  apply Set.Subset.antisymm
  · rintro t ⟨αs, gs', hmtr, rfl⟩
    obtain ⟨βs, hmtr', hobs⟩ := altsGlobalMTr_to_globalMTr hmtr
    exact ⟨βs, gs', hmtr', hobs⟩
  · rintro t ⟨αs, gs', hmtr, rfl⟩
    obtain ⟨βs, hmtr', hobs⟩ := globalMTr_to_altsGlobalMTr hmtr
    exact ⟨βs, gs', hmtr', hobs⟩

/-- **cor:composition-refinement** — `|||_p A_p ⊒_T |||_p p`: every observable
    trace of the alts-composition is an observable trace of the direct
    composition (the abstraction adds no observable global behaviour). -/
theorem composition_refinement (prog : Program) (env : FnEnv) (gs : GlobalState) :
    globalObsTraces (altsGlobalLTS prog env) gs ⊆
      globalObsTraces (globalLTS prog env) gs :=
  (composition_traces_eq prog env gs).subset

/-- Converse of cor:composition-refinement: every observable trace of the
    direct composition is an observable trace of the alts-composition (the
    abstraction loses no observable global behaviour). -/
theorem composition_completeness (prog : Program) (env : FnEnv) (gs : GlobalState) :
    globalObsTraces (globalLTS prog env) gs ⊆
      globalObsTraces (altsGlobalLTS prog env) gs :=
  (composition_traces_eq prog env gs).symm.subset

end CoreFi
