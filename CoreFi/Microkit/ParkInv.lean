module

public import CoreFi.Microkit.ParkSound
public import CoreFi.Microkit.BootSound

/-!
# The park's invariant

`ParkInv prog m` is what the machine keeps of a state, for a well-formed
program in the async fragment (`Program.asyncOnly`):

* the buffer invariant and the deadlock-freedom invariant (`DFInv`);
* no run that is over is left: a residual is `Skip` or its run is on;
* an undeclared PD stays at `Skip`, and no call is in progress (the machine
  has no G-Sync yet);
* a parked PD is in its event loop.

The last is why the park is sound. A PD parks when it is quiet, and a quiet
PD is in its event loop (`ParkInv.quiet_skip`): a run that is on can step,
as it waits at no receive and its sends have room. There it is enabled only
by a message at its head (`parkStable_of_skip`).

The invariant holds after the boot (`Boot.parkInv`) and every step of the
machine keeps it (`ParkTr.parkInv`). It gives what the park asks
(`ParkInv.parkWf`). With `Boot.noLostWakeup`, no wake-up is lost along any
run from the boot (`park_run`).
-/

@[expose] public section

namespace CoreFi

open Cslib

/-- The async fragment: no sync channel is declared. -/
def Program.asyncOnly (prog : Program) : Prop :=
  ∀ c ch, prog.channels.lookup c = some ch → ch.kind = .async

/-- **The park's invariant.** -/
structure ParkInv (prog : Program) (m : ParkState) : Prop where
  inv : Invariants prog prog.capacity m.gs
  df : DFInv prog m.gs
  settled : ∀ p, m.gs.proc p = .skip ∨
    ¬ returned prog.capacity (m.gs.store p) m.gs.chan (m.gs.proc p)
  undeclared : ∀ p, p ∉ prog.pds → m.gs.proc p = .skip
  /-- No call is in progress: the machine has no G-Sync. -/
  nocalls : ∀ p, m.gs.calls p = []
  /-- A parked PD is in its event loop. -/
  ended : ∀ p, m.awake p = false → m.gs.proc p = .skip

/-- An undeclared PD has the body `Skip`. -/
theorem bodyOf_undeclared {prog : Program} {p : PDId} (hp : p ∉ prog.pds) :
    bodyOf prog p = .skip := by
  simp [bodyOf, Finmap.lookup_eq_none.mpr (fun h => hp (Finmap.mem_keys.mpr h))]

namespace ParkInv

variable {prog : Program} {m : ParkState}

/-- The invariant of the runs, of a state with no call in progress. -/
theorem callInv (h : ParkInv prog m) : CallInv prog m.gs :=
  callInv_of_no_calls h.nocalls h.settled

/-- An undeclared PD's invocation is `Skip`. -/
theorem invocation_undeclared (h : ParkInv prog m) {p : PDId} (hp : p ∉ prog.pds) :
    m.gs.invocation prog p = .skip := by
  rw [GlobalState.invocation_of_skip (h.undeclared p hp), bodyOf_undeclared hp]

/-- **A quiet PD is in its event loop.** A run that is on waits at no
    receive, and in the async fragment its sends have room, so it can step. -/
theorem quiet_skip (hwf : WellFormed prog) (hasync : prog.asyncOnly) (h : ParkInv prog m)
    {p : PDId} (hq : m.gs.quiet prog p) : m.gs.proc p = .skip := by
  by_cases hp : p ∈ prog.pds
  · by_contra hne
    have hrun : ¬ returned prog.capacity (m.gs.store p) m.gs.chan (m.gs.proc p) :=
      (h.settled p).resolve_left hne
    have hinv : m.gs.invocation prog p = m.gs.proc p := GlobalState.invocation_of_ne_skip hne
    rcases h.df.invocation_waits hwf hp (h.settled p) hq
        (send_bound h.inv (h.df.invocation_sends hwf hp)) with ⟨c, hw⟩ | ⟨c, hw, hn⟩
    · rw [hinv] at hw
      exact hrun (Or.inr ⟨c, hw⟩)
    · -- A send with no buffer entry is on a sync channel: there is none.
      obtain ⟨ch, hch, -⟩ := h.df.invocation_sends hwf hp c (waitsOnSend_mentionsSend _ c hw)
      have := h.inv.gamWf.sync_of_lookup_none hch hn
      rw [hasync c ch hch] at this
      cases this
  · exact h.undeclared p hp

/-- A PD waits only on channels it is the receiver of. -/
theorem receives (hwf : WellFormed prog) (h : ParkInv prog m) {p : PDId} {c : ChanId}
    (hw : m.gs.waits prog p c) : ∃ ch, prog.channels.lookup c = some ch ∧ ch.receiver = p := by
  by_cases hp : p ∈ prog.pds
  · exact waits_receiver hwf h.df hp hw
  · unfold GlobalState.waits at hw
    rw [h.invocation_undeclared hp] at hw
    exact hw.elim

/-- **The invariant gives what the park asks.** -/
theorem parkWf (hwf : WellFormed prog) (h : ParkInv prog m) : ParkWf prog m where
  ended := h.ended
  stable p hpark := by
    by_cases hp : p ∈ prog.pds
    · obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
      exact parkStable_of_skip (h.ended p hpark)
        (by rw [bodyOf_eq hpd]; exact hwf.recvHeadedBodies p pd hpd)
    · exact parkStable_of_skip_body (h.ended p hpark) (bodyOf_undeclared hp)
  receives _ _ _ hw := h.receives hwf hw

/-- Every invocation has guarded recursion. -/
theorem guarded (hwf : WellFormed prog) (h : ParkInv prog m) (p : PDId) :
    (m.gs.invocation prog p).recGuarded := by
  by_cases hp : p ∈ prog.pds
  · have hk := h.df.invocation_localWf hwf hp
    exact recGuarded_of_closed_allMuGuarded _ hk.1 hk.2.1
  · rw [h.invocation_undeclared hp]
    trivial

end ParkInv

/-- **Every step of the machine keeps the invariant.** -/
theorem ParkTr.parkInv {prog : Program} {env : FnEnv} {m m' : ParkState} {μ : ParkLabel}
    (hwf : WellFormed prog) (hasync : prog.asyncOnly) (h : ParkTr prog env m μ m')
    (hinv : ParkInv prog m) : ParkInv prog m' := by
  cases h with
  | @ileave p l sp' hawake hstep =>
    -- Only a declared PD steps: an undeclared one is at `Skip`.
    have hp : p ∈ prog.pds := by
      by_contra hp
      unfold GlobalState.invocationState at hstep
      rw [hinv.invocation_undeclared hp] at hstep
      cases hstep
    have hglobal := GlobalTr.of_invocation hinv.nocalls hstep
    -- A PD in its event loop that is not the one that stepped stays there.
    have hstay : ∀ q, q ≠ p → m.gs.proc q = .skip →
        ((m.gs.setLocalFrom p sp').settle prog).proc q = .skip := fun q hqp hq =>
      GlobalState.settle_proc_of_skip (by rw [m.gs.setLocalFrom_proc_ne sp' hqp]; exact hq)
    exact ⟨preservation hinv.inv hglobal, dfInv_step hwf hglobal hinv.df,
      GlobalState.settle_proc_settled prog _,
      fun q hq => hstay q (by rintro rfl; exact hq hp) (hinv.undeclared q hq),
      fun q => GlobalState.settle_calls_nil (hinv.nocalls q),
      fun q hq => hstay q (by rintro rfl; rw [hawake] at hq; cases hq) (hinv.ended q hq)⟩
  | @park p signalled' hawake hquiet hreq hkeep =>
    refine ⟨hinv.inv, hinv.df, hinv.settled, hinv.undeclared, hinv.nocalls, fun q hq => ?_⟩
    by_cases hqp : q = p
    · subst hqp
      exact hinv.quiet_skip hwf hasync hquiet
    · exact hinv.ended q (by simpa [Function.update_of_ne hqp] using hq)
  | @wake p c ch hawake hpend hch hrecv =>
    refine ⟨hinv.inv, hinv.df, hinv.settled, hinv.undeclared, hinv.nocalls, fun q hq => ?_⟩
    have hqp : q ≠ p := by rintro rfl; simp at hq
    exact hinv.ended q (by simpa [Function.update_of_ne hqp] using hq)

/-- **The invariant holds after the boot.** -/
theorem Boot.parkInv {prog : Program} {env : FnEnv} {gs₀ : GlobalState}
    (hboot : Boot prog env gs₀) : ParkInv prog (ParkState.boot gs₀) := by
  have hinv := hboot.invariants
  obtain ⟨store, Γ₀, rfl⟩ := hboot.exists_init
  exact ⟨hinv, dfInv_init prog store Γ₀, fun _ => .inl rfl, fun _ _ => rfl, fun _ => rfl,
    fun _ _ => rfl⟩

/-- **No wake-up is lost at the boot**: every PD is in its event loop, at a
    receive-headed body. -/
theorem Boot.noLostWakeup {prog : Program} {env : FnEnv} {gs₀ : GlobalState}
    (hwf : WellFormed prog) (hboot : Boot prog env gs₀) :
    NoLostWakeup prog (ParkState.boot gs₀) := by
  have hinv := hboot.parkInv
  have hskip : ∀ p, gs₀.proc p = .skip := fun p => hinv.ended p rfl
  refine NoLostWakeup.boot (fun p hq => ?_) (fun p c hw => hinv.receives hwf hw)
  by_cases hp : p ∈ prog.pds
  · obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
    exact value_of_skip (hskip p)
      (by rw [bodyOf_eq hpd]; exact hwf.recvHeadedBodies p pd hpd) hq
  · exfalso
    apply hq
    show ¬ canStep _ _ _ (gs₀.invocation prog p)
    rw [GlobalState.invocation_of_skip (hskip p), bodyOf_undeclared hp]
    exact id

/-- **Along a run of the machine** the invariant holds and no wake-up is
    lost. -/
theorem park_run {prog : Program} {env : FnEnv} (hwf : WellFormed prog)
    (hasync : prog.asyncOnly) {m₀ m : ParkState} {μs : List ParkLabel}
    (hrun : (parkLTS prog env).MTr m₀ μs m)
    (h₀ : ParkInv prog m₀) (inv₀ : NoLostWakeup prog m₀) :
    ParkInv prog m ∧ NoLostWakeup prog m := by
  induction hrun with
  | refl => exact ⟨h₀, inv₀⟩
  | stepL htr _ ih =>
    exact ih (htr.parkInv hwf hasync h₀) (htr.noLostWakeup (h₀.parkWf hwf) inv₀)

end CoreFi
