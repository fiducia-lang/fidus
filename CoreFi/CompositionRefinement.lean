import CoreFi.Glts
import CoreFi.Refinement

/-!
# §5.4 cor:composition-refinement: `|||_p A_p` vs `|||_p p`

The glts composes the *abstracted* local LTSs (`GlobalTr`, `Glts.lean`). This
module defines the **concrete** composition `|||_p p` — the same global rules,
but lifting *single llts steps* instead of alts big-steps (`GlobalTrL`) — and
proves that the two compositions have the **same observable-trace set**
(`composition_traces_eq`). The paper's corollary `|||_p A_p ⊒_T |||_p p`
(`composition_refinement`) and its converse (`composition_completeness`) are
immediate consequences.

The paper proves the refinement direction via monotonicity of interleaving over
the per-PD refinements (thm:refinement). The mechanisation obtains the stronger
trace *equality* directly, by unfolding each alts big-step in place:

* **concrete ⊆ abstract** — a single llts step is an alts big-step at exactly
  `hideLabel l` (`altsTr_of_localTr`), so every `GlobalTrL` step is a
  `GlobalTr` step with the *same* label (`globalTrL_to_globalTr`).
* **abstract ⊆ concrete** — each alts big-step unfolds to an llts run with the
  same Σ_c-projection (`altsTr_to_localMTr`, `Refinement.lean`); that run lifts
  step-by-step into `GlobalTrL` under the same PD, threading the global state
  through the write-back algebra of `setLocalFrom`
  (`localMTr_lift_globalMTrL`). The lifted labels project to the same
  observable global trace (`globalObsTrace_map_glabel_hide`).
-/

namespace CoreFi

open Cslib

-- ───────────────────────────────────────────────────────────────────
-- Observable projection for global label lists
-- ───────────────────────────────────────────────────────────────────

/-- Observability projection on global labels: `τ` is unobservable, every
    other label observes as itself. -/
def GlobalLabel.obs : GlobalLabel → Option GlobalLabel := fun α =>
  match α with
  | .tau => none
  | x    => some x

/-- Observable trace of a global label sequence (drops `τ`). -/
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
-- The concrete (llts-composed) global system  |||_p p
-- ───────────────────────────────────────────────────────────────────

/-- The llts-composed global system: single local steps lifted directly —
    G-Tau for hidden (computation) steps, G-Ileave for channel steps, and
    G-Sync verbatim (it is already stated over `LocalState` offers, not over
    `AltsTr`, so it needs no unfolding between the two layers). This is
    `|||_p p`, the concrete composition of cor:composition-refinement. -/
inductive GlobalTrL (prog : Program) (env : FnEnv) :
    GlobalState → GlobalLabel → GlobalState → Prop where
  | gTauL {p : PDId} {l : LocalLabel} {sp' : LocalState} {gs : GlobalState}
      (hsil : (hideLabel l).silent)
      (h : LocalTr env prog.capacity (gs.localStateOf p) l sp') :
      GlobalTrL prog env gs .tau (gs.setLocalFrom p sp')
  | gIleaveL {p l sp' gs}
      (hchan : (hideLabel l).isChan)
      (h : LocalTr env prog.capacity (gs.localStateOf p) l sp') :
      GlobalTrL prog env gs (glabel (hideLabel l)) (gs.setLocalFrom p sp')
  | gSyncL {c : ChanId} {ch : Chan} {v : Val} {ss' sr' : LocalState}
      {gs : GlobalState}
      (hch : prog.chanDecl.lookup c = some ch) (hkind : ch.kind = .sync)
      (hΓ : gs.chan.lookup c = none)
      (hne : ch.sender ≠ ch.receiver)
      (hs : SendOffer env prog.capacity (gs.localStateOf ch.sender) c v ss')
      (hr : RecvOffer env prog.capacity (gs.localStateOf ch.receiver) c v sr') :
      GlobalTrL prog env gs (.sync c v)
        ((gs.setLocalFrom ch.sender ss').setLocalFrom ch.receiver sr')

/-- The concrete composition as a CSLib `LTS`. -/
def globalLTSL (prog : Program) (env : FnEnv) : LTS GlobalState GlobalLabel :=
  ⟨GlobalTrL prog env⟩

-- ───────────────────────────────────────────────────────────────────
-- Write-back algebra for `setLocalFrom`
-- ───────────────────────────────────────────────────────────────────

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
  | mk proc store chan =>
      simp only [GlobalState.setLocalFrom, GlobalState.localStateOf]
      congr 1 <;> funext p' <;> by_cases h : p' = p <;> simp [h]

-- ───────────────────────────────────────────────────────────────────
-- Label algebra: glabel / hideLabel / Σ_c-projection agreement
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
theorem obs_glabel_hideLabel (l : LocalLabel) :
    GlobalLabel.obs (glabel (hideLabel l)) = (l.obsC).map primToGlobal := by
  rcases l with ℓ | ⟨b, ℓ⟩ <;> rcases ℓ with a | ⟨c, v⟩ | ⟨c, v⟩ <;> rfl

/-- Singleton form of the projection agreement, at the alts level: for a label
    the glts can emit (silent or channel), its Σ_c-projection transported by
    `primToGlobal` is exactly the observable content of its global label. -/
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
theorem globalObsTrace_map_glabel_hide (μs : List LocalLabel) :
    globalObsTrace (μs.map fun l => glabel (hideLabel l)) =
      (obsTraceL μs).map primToGlobal := by
  induction μs with
  | nil => rfl
  | cons l μs ih =>
      simp only [List.map_cons, globalObsTrace_cons, obsTraceL_cons,
        List.map_append, ih, obs_glabel_hideLabel]
      cases l.obsC <;> simp

-- ───────────────────────────────────────────────────────────────────
-- Direction 1: concrete ⊆ abstract, same labels
-- ───────────────────────────────────────────────────────────────────

section ConcreteToAbstract
variable {prog : Program} {env : FnEnv}

/-- Every concrete global step is an abstract global step **with the same
    label** — a single llts step is an alts big-step at exactly `hideLabel l`. -/
theorem globalTrL_to_globalTr {gs : GlobalState} {α : GlobalLabel}
    {gs' : GlobalState} (h : GlobalTrL prog env gs α gs') :
    GlobalTr prog env gs α gs' := by
  cases h with
  | gTauL hsil hloc => exact .gTau hsil (altsTr_of_localTr hloc)
  | gIleaveL hchan hloc => exact .gIleave hchan (altsTr_of_localTr hloc)
  | gSyncL hch hkind hΓ hne hs hr => exact .gSync hch hkind hΓ hne hs hr

/-- Multi-step lift of `globalTrL_to_globalTr`: every concrete global run is
    an abstract global run over the identical label sequence. -/
theorem globalMTrL_to_globalMTr {gs : GlobalState} {αs : List GlobalLabel}
    {gs' : GlobalState} (h : (globalLTSL prog env).MTr gs αs gs') :
    (globalLTS prog env).MTr gs αs gs' := by
  induction h with
  | refl => exact .refl
  | stepL hstep _ ih => exact .stepL (globalTrL_to_globalTr hstep) ih

end ConcreteToAbstract

-- ───────────────────────────────────────────────────────────────────
-- Direction 2: abstract ⊆ concrete, same observable trace
-- ───────────────────────────────────────────────────────────────────

section AbstractToConcrete
variable {prog : Program} {env : FnEnv}

/-- A single llts step of PD `p`, read against the current `Γ`, is a concrete
    global step at label `glabel (hideLabel l)` (silent steps emit `τ`). -/
theorem globalTrL_of_localTr {p : PDId} {l : LocalLabel} {sp' : LocalState}
    {gs : GlobalState}
    (h : LocalTr env prog.capacity (gs.localStateOf p) l sp') :
    GlobalTrL prog env gs (glabel (hideLabel l)) (gs.setLocalFrom p sp') := by
  rcases hideLabel_silent_or_chan l with hsil | hchan
  · rw [glabel_eq_tau_of_silent hsil]
    exact .gTauL hsil h
  · exact .gIleaveL hchan h

/-- **Lift kernel.** An llts run of one PD lifts to a concrete global run: the
    global state threads through `setLocalFrom` (each step reads the current
    `Γ` as its view and writes its result view back), and the run ends at a
    single write-back of the run's final local state. -/
theorem localMTr_lift_globalMTrL {s s' : LocalState} {μs : List LocalLabel}
    (h : (localLTS env prog.capacity).MTr s μs s') :
    ∀ {p : PDId} {gs : GlobalState}, gs.localStateOf p = s →
      (globalLTSL prog env).MTr gs (μs.map fun l => glabel (hideLabel l))
        (gs.setLocalFrom p s') := by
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
      exact .stepL (globalTrL_of_localTr hstep) h₂

/-- **Unfold kernel.** A single abstract global step unfolds to a concrete
    global run with the same observable content: the alts big-step is realised
    by an llts run (`altsTr_to_localMTr`), which lifts under the same PD. -/
theorem globalTr_to_globalMTrL {gs : GlobalState} {α : GlobalLabel}
    {gs' : GlobalState} (h : GlobalTr prog env gs α gs') :
    ∃ αs, (globalLTSL prog env).MTr gs αs gs' ∧
      globalObsTrace αs = globalObsTrace [α] := by
  cases h with
  | gTau hsil halts =>
      obtain ⟨μs, hmtr, hobs⟩ := altsTr_to_localMTr halts
      refine ⟨μs.map fun l => glabel (hideLabel l),
        localMTr_lift_globalMTrL hmtr rfl, ?_⟩
      rw [globalObsTrace_map_glabel_hide, hobs, ← glabel_eq_tau_of_silent hsil]
      exact obsC_singleton_glabel _ (Or.inl hsil)
  | gIleave hchan halts =>
      obtain ⟨μs, hmtr, hobs⟩ := altsTr_to_localMTr halts
      refine ⟨μs.map fun l => glabel (hideLabel l),
        localMTr_lift_globalMTrL hmtr rfl, ?_⟩
      rw [globalObsTrace_map_glabel_hide, hobs]
      exact obsC_singleton_glabel _ (Or.inr hchan)
  | gSync hch hkind hΓ hne hs hr =>
      exact ⟨[.sync _ _], .stepL (.gSyncL hch hkind hΓ hne hs hr) .refl, rfl⟩

/-- Multi-step unfold: every abstract global run is realised by a concrete
    global run with the same observable global trace. -/
theorem globalMTr_to_globalMTrL {gs : GlobalState} {αs : List GlobalLabel}
    {gs' : GlobalState} (h : (globalLTS prog env).MTr gs αs gs') :
    ∃ βs, (globalLTSL prog env).MTr gs βs gs' ∧
      globalObsTrace βs = globalObsTrace αs := by
  induction h with
  | refl => exact ⟨[], .refl, rfl⟩
  | stepL hstep _ ih =>
      obtain ⟨βs₁, hm₁, ho₁⟩ := globalTr_to_globalMTrL hstep
      obtain ⟨βs₂, hm₂, ho₂⟩ := ih
      refine ⟨βs₁ ++ βs₂, LTS.MTr.comp _ hm₁ hm₂, ?_⟩
      simp only [globalObsTrace_append, globalObsTrace_cons, ho₁, ho₂]
      simp

end AbstractToConcrete

-- ───────────────────────────────────────────────────────────────────
-- Trace sets and cor:composition-refinement
-- ───────────────────────────────────────────────────────────────────

/-- Observable global traces of a composed system from state `gs`. -/
def globalObsTraces (lts : LTS GlobalState GlobalLabel) (gs : GlobalState) :
    Set (List GlobalLabel) :=
  { t | ∃ αs gs', lts.MTr gs αs gs' ∧ globalObsTrace αs = t }

/-- The alts-composition and the concrete composition have the **same**
    observable-trace set. The paper proves `⊑_T` via monotonicity of
    interleaving; the mechanisation gets the stronger trace equality directly
    by unfolding each big-step in place. -/
theorem composition_traces_eq (prog : Program) (env : FnEnv) (gs : GlobalState) :
    globalObsTraces (globalLTS prog env) gs =
      globalObsTraces (globalLTSL prog env) gs := by
  apply Set.Subset.antisymm
  · rintro t ⟨αs, gs', hmtr, rfl⟩
    obtain ⟨βs, hmtr', hobs⟩ := globalMTr_to_globalMTrL hmtr
    exact ⟨βs, gs', hmtr', hobs⟩
  · rintro t ⟨αs, gs', hmtr, rfl⟩
    exact ⟨αs, gs', globalMTrL_to_globalMTr hmtr, rfl⟩

/-- **cor:composition-refinement** — `|||_p A_p ⊒_T |||_p p`: every observable
    trace of the alts-composition is an observable trace of the concrete
    composition (the abstraction adds no observable global behaviour). -/
theorem composition_refinement (prog : Program) (env : FnEnv) (gs : GlobalState) :
    globalObsTraces (globalLTS prog env) gs ⊆
      globalObsTraces (globalLTSL prog env) gs :=
  (composition_traces_eq prog env gs).subset

/-- Converse of cor:composition-refinement: every observable trace of the
    concrete composition is an observable trace of the alts-composition (the
    abstraction loses no observable global behaviour). -/
theorem composition_completeness (prog : Program) (env : FnEnv) (gs : GlobalState) :
    globalObsTraces (globalLTSL prog env) gs ⊆
      globalObsTraces (globalLTS prog env) gs :=
  (composition_traces_eq prog env gs).symm.subset

end CoreFi
