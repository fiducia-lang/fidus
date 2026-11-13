module

public import CoreFi.Ccfg.Correct
public import CoreFi.Metatheory.Preservation

/-!
# The system of graphs is the glts

**The graphs fic prints, composed as MicroKit runs them, behave as the
program.** For a well-formed program the system of graphs (`GraphTr`) and the
glts on MicroKit are bisimilar, labels and all (`graphs_isBisimulation`),
from the boot (`boot_graphs_correct`): asynchronous and synchronous channels
alike, every run of `notified` or of `protected`.

The relation (`SysRel`): the same stores and channels, the buffer invariant,
and for every PD either both sides in its event loop (`Skip`, `idle`), or a
run of the same entry point whose residual is related to its location
(`IRel`). A step of the glts is a step of the graph the PD runs (`IRel.fwd`),
a rendezvous the graphs' two offers (`IRel.fwd_offer`), and conversely
(`IRel.bwd`, `IRel.bwd_offer`); the other PDs keep their relation across the
change of the channels (`IRel.env_change`). Both sides then send the same
runs back to the event loop, since a residual terminates or waits on a
receive exactly where its location does (`IRel.returned_iff`), and a receiver
is ready on both sides alike (`IRel.canStep_iff`).
-/

@[expose] public section

namespace CoreFi

open Cslib

variable {prog : Program} {env : FnEnv}

-- ───────────────────────────────────────────────────────────────────
-- The bodies' bundles; a run's end on both sides
-- ───────────────────────────────────────────────────────────────────

theorem flattenWf_skip : FlattenWf .skip := ⟨⟨trivial, trivial, trivial, trivial⟩, trivial⟩

/-- The bundle of every entry point's body of a well-formed program. -/
theorem flattenWf_entryBody (hwf : WellFormed prog) (p : PDId) :
    ∀ e, FlattenWf (entryBody prog p e)
  | .notified => by
      cases hd : prog.orchestrations.lookup p with
      | none =>
        simp only [entryBody, bodyOf, hd, Option.map_none, Option.getD_none]
        exact flattenWf_skip
      | some pd => rw [entryBody, bodyOf_eq hd]; exact flattenWf_of_wellFormed hwf hd
  | .ppcall => by
      cases hd : prog.orchestrations.lookup p with
      | none =>
        simp only [entryBody, protectedOf, hd, Option.map_none, Option.getD_none]
        exact flattenWf_skip
      | some pd =>
        rw [entryBody, protectedOf_eq hd]
        exact ⟨hwf.protectedWf.grammatical p pd hd, (hwf.protectedWf.wf3 p pd hd).2⟩

/-- A residual's run is over exactly when its location's is. -/
theorem IRel.returned_iff {body : Proc} {N : ChanId → ℕ} {ρ : Proc} {σ : LocalStore}
    {γ : ChanView} {ℓ : ℕ} (hR : IRel body N ⟨ρ, σ, γ⟩ ⟨ℓ, σ, γ⟩) :
    returned N σ γ ρ ↔ Ccfg.Returned body.toCcfg ℓ σ γ :=
  or_congr hR.terminated_iff (exists_congr fun _ => hR.waitsOn_iff)

theorem liftLabel_congr {p : PDId} {l l' : LocalLabel} (h : l.base = l'.base) :
    liftLabel p l = liftLabel p l' := by
  simp [liftLabel, h]

-- ───────────────────────────────────────────────────────────────────
-- The relation
-- ───────────────────────────────────────────────────────────────────

/-- PD `p` before settling: in its event loop on both sides, or in a run of the
    same entry point, its residual related to its location. -/
def PreRel (prog : Program) (gs : GlobalState) (gg : GraphState) (p : PDId) : Prop :=
  (gs.proc p = .skip ∧ gg.mode p = .idle) ∨
    ∃ e ℓ, gg.mode p = .run e ℓ ∧
      IRel (entryBody prog p e) prog.capacity ⟨gs.proc p, gs.store p, gs.chan⟩
        ⟨ℓ, gs.store p, gs.chan⟩

/-- The relation before settling. -/
structure PreSys (prog : Program) (gs : GlobalState) (gg : GraphState) : Prop where
  store : gs.store = gg.store
  chan  : gs.chan = gg.chan
  pds   : ∀ p, PreRel prog gs gg p

/-- **The relation** between the glts on MicroKit and the system of graphs:
    the same stores and channels, the buffer invariant, and every PD in its
    event loop on both sides, or in a run (not at `Skip`) of the same entry
    point, its residual related to its location. -/
structure SysRel (prog : Program) (gs : GlobalState) (gg : GraphState) : Prop where
  store : gs.store = gg.store
  chan  : gs.chan = gg.chan
  inv   : Invariants prog prog.capacity gs
  pds   : ∀ p, (gs.proc p = .skip ∧ gg.mode p = .idle) ∨
    ∃ e ℓ, gg.mode p = .run e ℓ ∧ gs.proc p ≠ .skip ∧
      IRel (entryBody prog p e) prog.capacity ⟨gs.proc p, gs.store p, gs.chan⟩
        ⟨ℓ, gs.store p, gs.chan⟩

theorem SysRel.pre {gs : GlobalState} {gg : GraphState} (h : SysRel prog gs gg) :
    PreSys prog gs gg :=
  ⟨h.store, h.chan, fun p => (h.pds p).imp id (fun ⟨e, ℓ, hm, _, hR⟩ => ⟨e, ℓ, hm, hR⟩)⟩

/-- What PD `p` runs, on both sides: the invocation and the graph's state. -/
theorem SysRel.runState (hwf : WellFormed prog) {gs : GlobalState} {gg : GraphState}
    (h : SysRel prog gs gg) (p : PDId) :
    IRel (entryBody prog p (gg.entry p)) prog.capacity (gs.runState MicroKit prog p)
      (gg.cstate p) := by
  have hcap := hcap_of_gammaBufWf h.inv.gamWf
  rcases h.pds p with ⟨hs, hi⟩ | ⟨e, ℓ, hm, hne, hR⟩
  · have he : gg.entry p = .notified := by simp [GraphState.entry, hi]
    have hc : gg.cstate p = ⟨0, gs.store p, gs.chan⟩ := by
      simp [GraphState.cstate, GraphState.loc, hi, h.store, h.chan]
    rw [he, hc, GlobalState.runState_microkit, GlobalState.invocationState,
      GlobalState.invocation_of_skip hs]
    exact IRel.init (flattenWf_entryBody hwf p .notified) hcap
  · have he : gg.entry p = e := by simp [GraphState.entry, hm]
    have hc : gg.cstate p = ⟨ℓ, gs.store p, gs.chan⟩ := by
      simp [GraphState.cstate, GraphState.loc, hm, h.store, h.chan]
    rw [he, hc, GlobalState.runState_microkit, GlobalState.invocationState,
      GlobalState.invocation_of_ne_skip hne]
    exact hR

/-- Updating one PD on both sides, to related states, keeps the relation; the
    others follow the change of the channels. -/
theorem PreSys.update {gs : GlobalState} {gg : GraphState} (h : PreSys prog gs gg)
    {p : PDId} {e : EntryPoint} {sp' : LocalState} {c' : CcfgState}
    (hR : IRel (entryBody prog p e) prog.capacity sp' c')
    (hΓ : GammaBufWf prog prog.capacity sp'.view) :
    PreSys prog (gs.setLocalFrom p sp') (gg.setRun p e c') := by
  obtain ⟨ρ', σ', γ'⟩ := sp'
  obtain ⟨ℓ', σc, γc⟩ := c'
  have hσ : σ' = σc := hR.1
  have hγ : γ' = γc := hR.2.1
  subst hσ hγ
  refine ⟨?_, rfl, fun q => ?_⟩
  · funext q
    simp only [GlobalState.setLocalFrom, GraphState.setRun]
    split
    · rfl
    · exact congrFun h.store q
  · by_cases hq : q = p
    · subst hq
      refine Or.inr ⟨e, ℓ', by simp [GraphState.setRun], ?_⟩
      simpa [GlobalState.setLocalFrom] using hR
    · rcases h.pds q with ⟨hs, hi⟩ | ⟨e', ℓ, hm, hRq⟩
      · exact Or.inl ⟨by simp [GlobalState.setLocalFrom, hq, hs], by simp [GraphState.setRun, hq, hi]⟩
      · refine Or.inr ⟨e', ℓ, by simp [GraphState.setRun, hq, hm], ?_⟩
        simpa [GlobalState.setLocalFrom, hq] using hRq.env_change (Γ' := γ') hΓ

/-- **Settling on both sides**: the same runs are over. -/
theorem PreSys.settle {gs : GlobalState} {gg : GraphState} (h : PreSys prog gs gg)
    (hinv : Invariants prog prog.capacity (gs.settle prog)) :
    SysRel prog (gs.settle prog) (gg.settle prog) := by
  refine ⟨h.store, h.chan, hinv, fun p => ?_⟩
  rcases h.pds p with ⟨hs, hi⟩ | ⟨e, ℓ, hm, hR⟩
  · exact Or.inl ⟨GlobalState.settle_proc_of_skip hs, by simp [GraphState.settle, hi]⟩
  · have hiff := hR.returned_iff
    by_cases hret : returned prog.capacity (gs.store p) gs.chan (gs.proc p)
    · have hg : Ccfg.Returned (entryBody prog p e).toCcfg ℓ (gg.store p) gg.chan := by
        rw [← h.store, ← h.chan]; exact hiff.mp hret
      exact Or.inl ⟨by simp [GlobalState.settle, hret], by simp [GraphState.settle, hm, hg]⟩
    · have hg : ¬ Ccfg.Returned (entryBody prog p e).toCcfg ℓ (gg.store p) gg.chan := by
        rw [← h.store, ← h.chan]; exact fun h' => hret (hiff.mpr h')
      refine Or.inr ⟨e, ℓ, by simp [GraphState.settle, hm, hg], ?_, ?_⟩
      · simp only [GlobalState.settle, hret, ite_false]
        intro hsk
        exact hret (Or.inl (by rw [hsk]; exact trivial))
      · simpa [GlobalState.settle, hret] using hR

-- ───────────────────────────────────────────────────────────────────
-- Readiness on both sides
-- ───────────────────────────────────────────────────────────────────

/-- A receiver ready in the glts is ready on the graphs, and conversely. -/
theorem SysRel.ready_iff (hwf : WellFormed prog) {gs : GlobalState} {gg : GraphState}
    (h : SysRel prog gs gg) (r : PDId) : gs.ready prog r ↔ gg.ready prog env r := by
  have hR : IRel (bodyOf prog r) prog.capacity ⟨bodyOf prog r, gs.store r, gs.chan⟩
      ⟨0, gs.store r, gs.chan⟩ :=
    IRel.init (flattenWf_entryBody hwf r .notified) (hcap_of_gammaBufWf h.inv.gamWf)
  have hcan := hR.canStep_iff env
  have hmode : gs.proc r = .skip ↔ gg.mode r = .idle := by
    rcases h.pds r with ⟨hs, hi⟩ | ⟨e, ℓ, hm, hne, -⟩
    · exact ⟨fun _ => hi, fun _ => hs⟩
    · exact ⟨fun hs => (hne hs).elim, fun hi => by rw [hm] at hi; cases hi⟩
  unfold GlobalState.ready GraphState.ready
  rw [hmode, hcan, ← h.store, ← h.chan]

-- ───────────────────────────────────────────────────────────────────
-- Forward and backward
-- ───────────────────────────────────────────────────────────────────

/-- **Forward.** A step of the glts on MicroKit is a step of the graphs, with
    the same label, to related configurations. -/
theorem SysRel.fwd (hwf : WellFormed prog) {gs gs' : GlobalState} {gg : GraphState}
    {α : GlobalLabel} (h : SysRel prog gs gg) (htr : GlobalTr MicroKit prog env gs α gs') :
    ∃ gg', GraphTr prog env gg α gg' ∧ SysRel prog gs' gg' := by
  have hinv' := preservation h.inv htr
  cases htr with
  | @ileave p l sp' _ hloc =>
    obtain ⟨c', l', hst, hb, hR'⟩ := (h.runState hwf p).fwd hloc
    refine ⟨_, (liftLabel_congr hb) ▸ GraphTr.ileave hst, ?_⟩
    have hΓ : GammaBufWf prog prog.capacity sp'.view := by
      simpa [GlobalState.settle, GlobalState.setLocalFrom] using hinv'.gamWf
    exact (h.pre.update hR' hΓ).settle hinv'
  | @gSync c ch v ss' sr' _ hch hkind hΓ hne hready hs hr =>
    obtain ⟨cs', hofs, hRs⟩ := (h.runState hwf ch.sender).fwd_offer hs.toEvtOffer
    have hRr₀ : IRel (protectedOf prog ch.receiver) prog.capacity
        ⟨protectedOf prog ch.receiver, gs.store ch.receiver, gs.chan⟩
        ⟨0, gs.store ch.receiver, gs.chan⟩ :=
      IRel.init (flattenWf_entryBody hwf ch.receiver .ppcall) (hcap_of_gammaBufWf h.inv.gamWf)
    obtain ⟨cr', hofr, hRr⟩ := hRr₀.fwd_offer hr.toEvtOffer
    have hvs : ss'.view = gs.chan := hs.toEvtOffer.view_eq
    have hvr : sr'.view = gs.chan := hr.toEvtOffer.view_eq
    refine ⟨_, GraphTr.gSync hch hkind (h.chan ▸ hΓ) hne ((h.ready_iff hwf _).mp hready) hofs
      (by rw [← h.store, ← h.chan]; exact hofr), ?_⟩
    have hΓs : GammaBufWf prog prog.capacity ss'.view := hvs ▸ h.inv.gamWf
    have hΓr : GammaBufWf prog prog.capacity sr'.view := hvr ▸ h.inv.gamWf
    exact ((h.pre.update hRs hΓs).update (e := .ppcall) hRr hΓr).settle hinv'

/-- **Backward.** A step of the graphs is a step of the glts on MicroKit, with
    the same label, to related configurations. -/
theorem SysRel.bwd (hwf : WellFormed prog) {gs : GlobalState} {gg gg' : GraphState}
    {α : GlobalLabel} (h : SysRel prog gs gg) (htr : GraphTr prog env gg α gg') :
    ∃ gs', GlobalTr MicroKit prog env gs α gs' ∧ SysRel prog gs' gg' := by
  cases htr with
  | @ileave p l c' _ hst =>
    obtain ⟨sp', l₀, hloc, hb, hR'⟩ := (h.runState hwf p).bwd hst
    have htr' : GlobalTr MicroKit prog env gs (liftLabel p l₀)
        (HandlerLoop.settle (π := MicroKit) prog (gs.setLocalFrom p sp')) := .ileave hloc
    refine ⟨_, (liftLabel_congr hb) ▸ htr', ?_⟩
    have hinv' := preservation h.inv htr'
    have hΓ : GammaBufWf prog prog.capacity sp'.view := by
      simpa [GlobalState.settle, GlobalState.setLocalFrom] using hinv'.gamWf
    exact (h.pre.update hR' hΓ).settle hinv'
  | @gSync c ch v cs' cr' _ hch hkind hΓ hne hready hs hr =>
    obtain ⟨ss', hoffs, hRs⟩ := (h.runState hwf ch.sender).bwd_offer sendFire_not_comp hs
    have hRr₀ : IRel (protectedOf prog ch.receiver) prog.capacity
        ⟨protectedOf prog ch.receiver, gs.store ch.receiver, gs.chan⟩
        ⟨0, gs.store ch.receiver, gs.chan⟩ :=
      IRel.init (flattenWf_entryBody hwf ch.receiver .ppcall) (hcap_of_gammaBufWf h.inv.gamWf)
    obtain ⟨sr', hoffr, hRr⟩ := hRr₀.bwd_offer recvFire_not_comp
      (by rw [h.store, h.chan]; exact hr)
    have htr' : GlobalTr MicroKit prog env gs (.sync c v)
        (HandlerLoop.settle (π := MicroKit) prog
          ((gs.setLocalFrom ch.sender ss').setLocalFrom ch.receiver sr')) :=
      .gSync hch hkind (h.chan ▸ hΓ) hne ((h.ready_iff hwf _).mpr hready) hoffs.toSendOffer
        hoffr.toRecvOffer
    refine ⟨_, htr', ?_⟩
    have hinv' := preservation h.inv htr'
    have hvs : ss'.view = gs.chan := hoffs.view_eq
    have hvr : sr'.view = gs.chan := hoffr.view_eq
    have hΓs : GammaBufWf prog prog.capacity ss'.view := hvs ▸ h.inv.gamWf
    have hΓr : GammaBufWf prog prog.capacity sr'.view := hvr ▸ h.inv.gamWf
    exact ((h.pre.update hRs hΓs).update (e := .ppcall) hRr hΓr).settle hinv'

-- ───────────────────────────────────────────────────────────────────
-- The theorem
-- ───────────────────────────────────────────────────────────────────

/-- **The system of graphs is the glts.** For a well-formed program, `SysRel`
    is a bisimulation between the glts on MicroKit and the system of the
    entry points' graphs, labels compared as they are. -/
theorem graphs_isBisimulation (hwf : WellFormed prog) :
    LTS.IsBisimulation (globalLTS MicroKit prog env) (graphLTS prog env) (SysRel prog) := by
  intro gs gg h α
  exact ⟨fun _ htr => h.fwd hwf htr, fun _ htr => h.bwd hwf htr⟩

/-- At the boot every PD is in its event loop, on both sides. -/
theorem SysRel.boot {gs₀ : GlobalState} (hboot : Boot prog env gs₀) :
    SysRel prog gs₀ (GraphState.boot gs₀) := by
  obtain ⟨store, Γ₀, rfl⟩ := hboot.exists_init
  exact ⟨rfl, rfl, hboot.invariants, fun _ => Or.inl ⟨rfl, rfl⟩⟩

/-- **From the boot**, the glts on MicroKit and the system of graphs are
    related by a bisimulation: every run of the program, of `notified` and of
    `protected`, asynchronous and synchronous channels alike, is a run of the
    graphs fic prints, and conversely. -/
theorem boot_graphs_correct (hwf : WellFormed prog) {gs₀ : GlobalState}
    (hboot : Boot prog env gs₀) :
    LTS.IsBisimulation (globalLTS MicroKit prog env) (graphLTS prog env) (SysRel prog) ∧
      SysRel prog gs₀ (GraphState.boot gs₀) :=
  ⟨graphs_isBisimulation hwf, SysRel.boot hboot⟩

end CoreFi
