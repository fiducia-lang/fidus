module

public import CoreFi.Ring.Machine
public import CoreFi.Microkit.ParkRefines
public import CoreFi.Metatheory.Preservation

/-!
# The machine with rings refines the glts

**Every run of the machine with rings is a run of the glts**, internal steps
apart (`machine_refines`). A visible step — a computation event, or a ring's
Send, Loss or Recv — is a step of the glts on MicroKit (`MachineTr.forget`).
Every other access to a ring, and every park and wake, changes nothing the
glts sees.

What the refinement carries (`MInv`):
* the buffer invariant;
* each buffer of the configuration is its ring's queue (`Ring.contents`),
  with the ring's indices on its counters and its values in flight in their
  slots (`Linked`; `Machine.Coupled`);
* a ring sleeps exactly when its receiver does (`Machine.Coherent`).

A ring's internal step changes nothing of its queue (`EndsTr.refines`). Its
Send, Loss and Recv act on the queue as the llts's step acts on the buffer
(`localTr_send_queue`, `localTr_recv_queue`), so the two stay equal.
-/

@[expose] public section

namespace CoreFi.Ring

open Cslib

variable {prog : Program} {env : FnEnv}

-- ───────────────────────────────────────────────────────────────────
-- What the refinement carries
-- ───────────────────────────────────────────────────────────────────

/-- Each asynchronous channel's buffer is its ring's queue, the ring linked. -/
def Machine.Coupled (prog : Program) (m : Machine) : Prop :=
  ∀ c ∈ prog.asyncChans,
    m.gs.chan.lookup c = some (contents (prog.capacity c) (m.rings c)) ∧
      Linked (prog.capacity c) (m.rings c)

/-- **The machine's invariant.** -/
structure MInv (prog : Program) (m : Machine) : Prop where
  inv      : Invariants prog prog.capacity m.gs
  coupled  : m.Coupled prog
  coherent : m.Coherent prog

/-- A computation event leaves the buffers. -/
theorem localTr_view_of_comp {N : ChanId → ℕ} {s s' : LocalState} {l : LocalLabel}
    (h : LocalTr env N s l s') {a : Var} (hl : l.base = .comp a) : s'.view = s.view := by
  induction h with
  | divStep | evtComp => rfl
  | evtSend _ _ | evtLoss _ _ | evtRecv _ => simp [LocalLabel.base] at hl
  | guardT _ _ ih => exact ih (by rwa [gmerge_base] at hl)
  | extL _ ih | extR _ ih | seqStep _ ih | seqTerm _ _ ih | muUnfold _ ih => exact ih hl

theorem Program.ringSender.async {c : ChanId} {p : PDId} (h : prog.ringSender c p) :
    c ∈ prog.asyncChans :=
  let ⟨_, hch, hk, _⟩ := h; Program.mem_asyncChans_of_lookup hch hk

theorem Program.ringReceiver.async {c : ChanId} {p : PDId} (h : prog.ringReceiver c p) :
    c ∈ prog.asyncChans :=
  let ⟨_, hch, hk, _⟩ := h; Program.mem_asyncChans_of_lookup hch hk

/-- An asynchronous channel of a well-formed program has room for a value. -/
theorem capacity_pos (hwf : WellFormed prog) {c : ChanId} (hc : c ∈ prog.asyncChans) :
    0 < prog.capacity c := by
  simp only [Program.asyncChans, Finset.mem_filter] at hc
  obtain ⟨ch, hch⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hc.1)
  have := (hwf.wf1 c ch hch).2.2.2
  simp only [Program.asyncChans, Finset.mem_filter] at this
  exact this hc

private theorem queueTr_not_τ {N : ℕ} {q q' : List Val} : ¬ QueueTr N q .τ q' :=
  fun h => by cases h

-- ───────────────────────────────────────────────────────────────────
-- A step keeps the invariant
-- ───────────────────────────────────────────────────────────────────

/-- A step that leaves the buffers, and moves each ring by an internal step,
    a receive that finds nothing, or not at all, keeps the coupling. -/
private theorem coupled_of_rings (hwf : WellFormed prog) {m m' : Machine}
    (hm : m.Coupled prog) (hchan : m'.gs.chan = m.gs.chan)
    (h : ∀ c ∈ prog.asyncChans, m'.rings c = m.rings c ∨
      ∃ μ, (μ = .τ ∨ μ = .empty) ∧ EndsTr (prog.capacity c) (m.rings c) μ (m'.rings c)) :
    m'.Coupled prog := by
  intro c hc
  rw [hchan]
  rcases h c hc with heq | ⟨μ, hμ, hstep⟩
  · rw [heq]; exact hm c hc
  obtain ⟨hlink', hcase⟩ := EndsTr.refines (capacity_pos hwf hc) hstep (hm c hc).2
  refine ⟨?_, hlink'⟩
  rw [(hm c hc).1]
  congr 1
  rcases hcase with ⟨-, heq⟩ | hq
  · exact heq.symm
  · rcases hμ with rfl | rfl
    · exact absurd hq queueTr_not_τ
    · exact (empty_iff.mp hq).1.trans (empty_iff.mp hq).2.symm

/-- An internal step of one ring, or a receive that finds nothing, keeps the
    coupling. -/
private theorem coupled_ring_τ (hwf : WellFormed prog) {m : Machine} {c : ChanId}
    {r : Ends Val} {μ : Op Val} (hm : m.Coupled prog)
    (h : EndsTr (prog.capacity c) (m.rings c) μ r) (hμ : μ = .τ ∨ μ = .empty) :
    (m.setRing c r).Coupled prog :=
  coupled_of_rings hwf hm rfl fun c' _ => by
    by_cases hcc : c' = c
    · subst hcc; exact .inr ⟨μ, hμ, by simpa [Machine.setRing] using h⟩
    · exact .inl (by simp [Machine.setRing, hcc])

/-- A visible step of one ring, matched by the llts's step that changes the
    buffer as the ring's queue changes, keeps the coupling. -/
private theorem coupled_ring_vis {m : Machine} {c : ChanId} {r : Ends Val} {sp' : LocalState}
    {p : PDId} (hm : m.Coupled prog) (hlink : Linked (prog.capacity c) r)
    (hview : sp'.view = m.gs.chan.insert c (contents (prog.capacity c) r)) :
    ({ m.setRing c r with gs := (m.gs.setLocalFrom p sp').settle prog } : Machine).Coupled
      prog := by
  intro c' hc'
  by_cases hcc : c' = c
  · subst hcc
    simp only [Machine.setRing, Function.update_self, GlobalState.settle_chan]
    refine ⟨?_, hlink⟩
    simp [GlobalState.setLocalFrom, hview]
  · simp only [Machine.setRing, Function.update_of_ne hcc, GlobalState.settle_chan]
    refine ⟨?_, (hm c' hc').2⟩
    simp [GlobalState.setLocalFrom, hview, Finmap.lookup_insert_of_ne _ hcc, (hm c' hc').1]

/-- **The invariant is kept by every step of the machine.** -/
theorem MachineTr.minv (hwf : WellFormed prog) {m m' : Machine} {μ : ParkLabel}
    (h : MachineTr prog env m μ m') (hm : MInv prog m) : MInv prog m' := by
  have hcoh := h.coherent hm.coherent
  cases h with
  | @comp p l sp' hawake hidle hcomp hstep =>
    obtain ⟨a, ha⟩ := hcomp
    have hview : sp'.view = m.gs.chan := localTr_view_of_comp hstep ha
    refine ⟨preservation hm.inv (.ileave hstep), fun c hc => ?_, hcoh⟩
    simp only [GlobalState.settle_chan, GlobalState.setLocalFrom, hview]
    exact hm.coupled c hc
  | @send p c r hs _ _ hstep _ _ _ =>
    exact ⟨hm.inv, coupled_ring_τ hwf hm.coupled hstep (.inl rfl), hcoh⟩
  | @recv p c μ r hr _ _ hstep hμ _ _ _ =>
    exact ⟨hm.inv, coupled_ring_τ hwf hm.coupled hstep hμ, hcoh⟩
  | @loss p c v r l sp' hs _ _ hstep hl hlt =>
    have hc := Program.ringSender.async hs
    have hcq := hm.coupled c hc
    obtain ⟨hlink, hcase⟩ := EndsTr.refines (capacity_pos hwf hc) hstep hcq.2
    have hq : QueueTr (prog.capacity c) (contents (prog.capacity c) (m.rings c)) (.loss v)
        (contents (prog.capacity c) r) := hcase.resolve_left (fun ⟨h, _⟩ => by cases h)
    obtain ⟨hfull, hsame⟩ := loss_iff.mp hq
    obtain ⟨q', hlq⟩ := localTr_send_queue hlt hl hcq.1
    simp only [GlobalState.invocationState_view] at hlq
    have hview : sp'.view = m.gs.chan.insert c (contents (prog.capacity c) r) := by
      rcases hlq with ⟨hsq, -⟩ | ⟨-, hv⟩
      · exact absurd ((send_iff.mp hsq).1) (by omega)
      · rw [hv]
        refine Finmap.ext_lookup fun x => ?_
        by_cases hx : x = c
        · subst hx; rw [Finmap.lookup_insert, hcq.1, hsame]
        · rw [Finmap.lookup_insert_of_ne _ hx]
    exact ⟨preservation hm.inv (.ileave hlt), coupled_ring_vis hm.coupled hlink hview, hcoh⟩
  | @publish p c v r l sp' hs _ _ hstep hl hlt =>
    have hc := Program.ringSender.async hs
    have hcq := hm.coupled c hc
    obtain ⟨hlink, hcase⟩ := EndsTr.refines (capacity_pos hwf hc) hstep hcq.2
    have hq : QueueTr (prog.capacity c) (contents (prog.capacity c) (m.rings c)) (.send v)
        (contents (prog.capacity c) r) := hcase.resolve_left (fun ⟨h, _⟩ => by cases h)
    obtain ⟨q', hlq⟩ := localTr_send_queue hlt hl hcq.1
    simp only [GlobalState.invocationState_view] at hlq
    have hview : sp'.view = m.gs.chan.insert c (contents (prog.capacity c) r) := by
      rcases hlq with ⟨hsq, hv⟩ | ⟨hlq, -⟩
      · rw [hv, QueueTr.det hsq hq]
      · exact (not_send_and_loss hq hlq).elim
    exact ⟨preservation hm.inv (.ileave hlt), coupled_ring_vis hm.coupled hlink hview, hcoh⟩
  | @take p c v r l sp' hr _ _ hstep hl hlt =>
    have hc := Program.ringReceiver.async hr
    have hcq := hm.coupled c hc
    obtain ⟨hlink, hcase⟩ := EndsTr.refines (capacity_pos hwf hc) hstep hcq.2
    have hq : QueueTr (prog.capacity c) (contents (prog.capacity c) (m.rings c)) (.recv v)
        (contents (prog.capacity c) r) := hcase.resolve_left (fun ⟨h, _⟩ => by cases h)
    obtain ⟨q', hrq, hv⟩ := localTr_recv_queue hlt hl hcq.1
    simp only [GlobalState.invocationState_view] at hv
    have hview : sp'.view = m.gs.chan.insert c (contents (prog.capacity c) r) := by
      rw [hv, QueueTr.det hrq hq]
    exact ⟨preservation hm.inv (.ileave hlt), coupled_ring_vis hm.coupled hlink hview, hcoh⟩
  | @park p hawake hidle _ _ =>
    refine ⟨hm.inv, coupled_of_rings hwf hm.coupled rfl fun c _ => ?_, hcoh⟩
    exact (Machine.parkPD_ring hm.coherent hawake hidle c).imp_right
      fun h => ⟨.τ, .inl rfl, h⟩
  | @wake p c₀ hawake hr hpend =>
    refine ⟨hm.inv, coupled_of_rings hwf hm.coupled rfl fun c _ => ?_, hcoh⟩
    exact (Machine.wakePD_ring hm.coherent hawake hr hpend c).imp_right
      fun h => ⟨.τ, .inl rfl, h⟩

-- ───────────────────────────────────────────────────────────────────
-- The refinement
-- ───────────────────────────────────────────────────────────────────

/-- **Forgetting the rings and the sleep.** A visible step of the machine is a
    step of the glts on MicroKit, and an internal one changes nothing of the
    glts's configuration. -/
theorem MachineTr.forget {m m' : Machine} {μ : ParkLabel} (h : MachineTr prog env m μ m') :
    (∃ α, μ = .vis α ∧ GlobalTr MicroKit prog env m.gs α m'.gs) ∨ (μ = .τ ∧ m'.gs = m.gs) := by
  cases h with
  | comp _ _ _ hstep => exact .inl ⟨_, rfl, .ileave hstep⟩
  | loss _ _ _ _ _ hstep => exact .inl ⟨_, rfl, .ileave hstep⟩
  | publish _ _ _ _ _ hstep => exact .inl ⟨_, rfl, .ileave hstep⟩
  | take _ _ _ _ _ hstep => exact .inl ⟨_, rfl, .ileave hstep⟩
  | send | recv | park | wake => exact .inr ⟨rfl, rfl⟩

/-- **The machine with rings refines the glts.** The glts simulates the
    machine, internal steps apart: the relation is that the machine's
    configuration is the glts's, the invariant holding. -/
theorem machine_refines (hwf : WellFormed prog) :
    LTS.IsSimulation (machineLTS prog env) (globalVisLTS prog env).saturate
      (fun m gs => m.gs = gs ∧ MInv prog m) := by
  rintro m _ ⟨rfl, hm⟩ μ m' htr
  have htr' : MachineTr prog env m μ m' := htr
  have hm' := htr'.minv hwf hm
  rcases htr'.forget with ⟨α, rfl, hglobal⟩ | ⟨rfl, hgs⟩
  · exact ⟨m'.gs, LTS.STr.single hglobal, rfl, hm'⟩
  · exact ⟨m.gs, LTS.STr.refl, hgs, hm'⟩

end CoreFi.Ring
