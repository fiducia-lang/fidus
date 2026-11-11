import CoreFi.Microkit.ParkStable
import CoreFi.Microkit.ParkSound
import CoreFi.Microkit.BootSound

/-!
# The park's invariant

`ParkInv prog gs` is what the machine keeps of a configuration, for a
well-formed program in the async fragment (`Program.asyncOnly`) whose guards
read no buffer (`GuardsBufFree`):

* the buffer invariant and the deadlock-freedom invariant (`DFInv`);
* an undeclared PD stays at `Skip`;
* every residual keeps Wf3's default clause, and its guards read no buffer;
* no call is in progress (the machine has no G-Sync yet).

It holds after the boot (`Boot.parkInv`) and every step of the machine keeps
it (`ParkTr.parkInv`). It gives what the park asks (`ParkInv.parkWf`): every
PD is park-stable (`ParkStable.lean`) and waits only on channels it is the
receiver of. With `Boot.noLostWakeup`, no wake-up is lost along any run from
the boot (`park_run`).
-/

namespace CoreFi

open Cslib

/-- The async fragment: no sync channel is declared. -/
def Program.asyncOnly (prog : Program) : Prop :=
  ∀ c ch, prog.channels.lookup c = some ch → ch.kind = .async

/-- **The park's invariant.** -/
structure ParkInv (prog : Program) (gs : GlobalState) : Prop where
  inv : Invariants prog prog.capacity gs
  df : DFInv prog gs
  undeclared : ∀ p, p ∉ prog.pds → gs.proc p = .skip
  defaults : ∀ p ∈ prog.pds, defaultHeads (localHead (· ∈ prog.syncChans)) (gs.proc p)
  guards : ∀ p ∈ prog.pds, (gs.proc p).guardsBufFree
  /-- No call is in progress: the machine has no G-Sync. -/
  nocalls : ∀ p, gs.calls p = []

/-- An undeclared PD has the body `Skip`. -/
theorem bodyOf_undeclared {prog : Program} {p : PDId} (hp : p ∉ prog.pds) :
    bodyOf prog p = .skip := by
  simp [bodyOf, Finmap.lookup_eq_none.mpr (fun h => hp (Finmap.mem_keys.mpr h))]

/-- What holds of the body and of the residual holds of the invocation. -/
theorem GlobalState.invocation_of {prog : Program} {gs : GlobalState} {p : PDId}
    {Q : Proc → Prop} (hbody : Q (bodyOf prog p)) (hres : Q (gs.proc p)) :
    Q (gs.invocation prog p) := by
  rcases gs.invocation_cases prog p with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption

/-- In the async fragment every send of a body has room: its channel is
    declared async, so it has a buffer within capacity. -/
theorem sends_have_room {prog : Program} {gs : GlobalState} (hwf : WellFormed prog)
    (hasync : prog.asyncOnly) (hinv : Invariants prog prog.capacity gs) {p : PDId}
    {pd : Orchestration} (hpd : prog.orchestrations.lookup p = some pd) {c : ChanId}
    (hc : mentionsSend c pd.notifiedBody) :
    ∃ q, gs.chan.lookup c = some q ∧ q.length ≤ prog.capacity c := by
  obtain ⟨ch, hch, -⟩ := (hwf.chanUsage p pd hpd).1 c hc
  have hmem : c ∈ prog.asyncChans := Program.mem_asyncChans_of_lookup hch (hasync c ch hch)
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp ((hinv.gamWf.1 c).mpr hmem)
  refine ⟨q, hq, ?_⟩
  have := hinv.gamWf.2 c hmem
  rwa [ChanState.qlen, hq, Option.getD_some] at this

namespace ParkInv

variable {prog : Program} {gs : GlobalState}

/-- An undeclared PD is at `Skip`, and so is its invocation. -/
theorem invocation_undeclared (h : ParkInv prog gs) {p : PDId} (hp : p ∉ prog.pds) :
    gs.invocation prog p = .skip := by
  rw [GlobalState.invocation_of_skip (h.undeclared p hp), bodyOf_undeclared hp]

/-- The residual and the body of every PD meet what `quiet_stable` asks. -/
theorem settled (hwf : WellFormed prog) (hasync : prog.asyncOnly) (hg : GuardsBufFree prog)
    (h : ParkInv prog gs) (p : PDId) :
    Settled prog gs (gs.proc p) ∧ Settled prog gs (bodyOf prog p) := by
  by_cases hp : p ∈ prog.pds
  · obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
    have hbody : Settled prog gs (bodyOf prog p) := by
      rw [bodyOf_eq hpd]
      exact ⟨hg p pd hpd, hwf.defaultsLocal p pd hpd,
        fun c hc => sends_have_room hwf hasync h.inv hpd hc⟩
    exact ⟨⟨h.guards p hp, h.defaults p hp, fun c hc => hbody.2.2 c ((h.df p hp).2.1 c hc)⟩,
      hbody⟩
  · rw [h.undeclared p hp, bodyOf_undeclared hp]
    exact ⟨⟨trivial, trivial, fun _ hc => hc.elim⟩, ⟨trivial, trivial, fun _ hc => hc.elim⟩⟩

/-- A PD waits only on channels it is the receiver of. -/
theorem receives (hwf : WellFormed prog) (h : ParkInv prog gs) {p : PDId} {c : ChanId}
    (hw : gs.waits prog p c) : ∃ ch, prog.channels.lookup c = some ch ∧ ch.receiver = p := by
  by_cases hp : p ∈ prog.pds
  · exact waits_receiver hwf h.df hp hw
  · unfold GlobalState.waits at hw
    rw [h.invocation_undeclared hp] at hw
    exact hw.elim

/-- **The invariant gives what the park asks.** -/
theorem parkWf (hwf : WellFormed prog) (hasync : prog.asyncOnly) (hg : GuardsBufFree prog)
    {m : ParkState} (h : ParkInv prog m.gs) : ParkWf prog m where
  stable p _ := parkStable_of_settled (h.settled hwf hasync hg p).1 (h.settled hwf hasync hg p).2
  receives _ _ _ hw := h.receives hwf hw

/-- Every invocation has guarded recursion. -/
theorem guarded (hwf : WellFormed prog) (h : ParkInv prog gs) (p : PDId) :
    (gs.invocation prog p).recGuarded := by
  by_cases hp : p ∈ prog.pds
  · have hk := h.df.invocation_localWf hwf hp
    exact recGuarded_of_closed_allMuGuarded _ hk.1 hk.2.1
  · rw [h.invocation_undeclared hp]
    trivial

/-- **A local step keeps the invariant.** -/
theorem ileave {env : FnEnv} (hwf : WellFormed prog) (hg : GuardsBufFree prog) {p : PDId}
    {l : LocalLabel} {sp' : LocalState}
    (hstep : LocalTr env prog.capacity (gs.invocationState prog p) l sp')
    (h : ParkInv prog gs) : ParkInv prog (gs.setLocalFrom p sp') := by
  -- Only a declared PD steps: an undeclared one is at `Skip`.
  have hp : p ∈ prog.pds := by
    by_contra hp
    unfold GlobalState.invocationState at hstep
    rw [h.invocation_undeclared hp] at hstep
    cases hstep
  obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
  have hk := h.df.invocation_localWf hwf hp
  have hglobal : GlobalTr prog env gs (liftLabel p l) (gs.setLocalFrom p sp') :=
    .of_invocation h.nocalls hstep
  refine ⟨preservation h.inv hglobal, dfInv_step hwf hglobal h.df, fun q hq => ?_,
    fun q hq => ?_, fun q hq => ?_, h.nocalls⟩
  · have hqp : q ≠ p := by rintro rfl; exact hq hp
    rw [gs.setLocalFrom_proc_ne sp' hqp]
    exact h.undeclared q hq
  · by_cases hqp : q = p
    · subst hqp
      rw [GlobalState.setLocalFrom_proc_self]
      exact defaultHeads_localTr hstep hk.1 hk.2.1 hk.2.2.1 (Or.inl hk.2.2.2)
        (GlobalState.invocation_of (by rw [bodyOf_eq hpd]; exact hwf.defaultsLocal q pd hpd)
          (h.defaults q hq))
    · rw [gs.setLocalFrom_proc_ne sp' hqp]
      exact h.defaults q hq
  · by_cases hqp : q = p
    · subst hqp
      rw [GlobalState.setLocalFrom_proc_self]
      exact guardsBufFree_localTr hstep
        (GlobalState.invocation_of (by rw [bodyOf_eq hpd]; exact hg q pd hpd) (h.guards q hq))
    · rw [gs.setLocalFrom_proc_ne sp' hqp]
      exact h.guards q hq

end ParkInv

/-- **Every step of the machine keeps the invariant.** -/
theorem ParkTr.parkInv {prog : Program} {env : FnEnv} {m m' : ParkState} {μ : ParkLabel}
    (hwf : WellFormed prog) (hg : GuardsBufFree prog) (h : ParkTr prog env m μ m')
    (hinv : ParkInv prog m.gs) : ParkInv prog m'.gs := by
  cases h with
  | ileave _ hstep => exact hinv.ileave hwf hg hstep
  | park => exact hinv
  | wake => exact hinv

/-- **The invariant holds after the boot.** -/
theorem Boot.parkInv {prog : Program} {env : FnEnv} {gs₀ : GlobalState}
    (hboot : Boot prog env gs₀) : ParkInv prog gs₀ := by
  have hinv := hboot.invariants
  obtain ⟨store, Γ₀, rfl⟩ := hboot.exists_init
  exact ⟨hinv, dfInv_init prog store Γ₀, fun _ _ => rfl, fun _ _ => trivial, fun _ _ => trivial,
    fun _ => rfl⟩

/-- **No wake-up is lost at the boot**: every PD is at its head, which is
    receive-headed. -/
theorem Boot.noLostWakeup {prog : Program} {env : FnEnv} {gs₀ : GlobalState}
    (hwf : WellFormed prog) (hboot : Boot prog env gs₀) :
    NoLostWakeup prog (ParkState.boot gs₀) := by
  have hinv := hboot.parkInv
  have hskip : ∀ p, gs₀.proc p = .skip := by
    obtain ⟨store, Γ₀, rfl⟩ := hboot.exists_init
    exact fun _ => rfl
  refine NoLostWakeup.boot (fun p hq => ?_) (fun p c hw => hinv.receives hwf hw)
  by_cases hp : p ∈ prog.pds
  · obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
    exact value_of_skip (hskip p)
      (by rw [bodyOf_eq hpd]; exact hwf.recvHeadedBodies p pd hpd) hq
  · exfalso
    apply hq
    unfold GlobalState.quiet
    rw [hinv.invocation_undeclared hp]
    exact id

/-- **Along a run of the machine** the invariant holds and no wake-up is
    lost. -/
theorem park_run {prog : Program} {env : FnEnv} (hwf : WellFormed prog)
    (hasync : prog.asyncOnly) (hg : GuardsBufFree prog) {m₀ m : ParkState}
    {μs : List ParkLabel} (hrun : (parkLTS prog env).MTr m₀ μs m)
    (h₀ : ParkInv prog m₀.gs) (inv₀ : NoLostWakeup prog m₀) :
    ParkInv prog m.gs ∧ NoLostWakeup prog m := by
  induction hrun with
  | refl => exact ⟨h₀, inv₀⟩
  | stepL htr _ ih =>
    exact ih (htr.parkInv hwf hg h₀) (htr.noLostWakeup (h₀.parkWf hwf hasync hg) inv₀)

end CoreFi
