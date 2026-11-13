module

public import CoreFi.Microkit.ParkSound
public import CoreFi.Microkit.BootSound

/-!
# The park's invariant

`ParkInv prog m` is what the machine keeps of a state, for a well-formed
program:

* the buffer invariant and the deadlock-freedom invariant (`DFInv`);
* no run that is over is left: a residual is `Skip` or its run is on;
* an undeclared PD stays at `Skip`;
* a parked PD is in its event loop;
* a caller waits on the receiver of a sync channel it sends on (`calls`).

A parked PD is in its event loop because a PD parks only there; there it is
enabled only by a message at its head (`parkStable_of_skip`). That is why the
park is sound. The waits are what deadlock freedom follows
(`ParkRefines.lean`): a caller depends on its callee.

The invariant holds after the boot (`Boot.parkInv`) and every step of the
machine keeps it (`ParkTr.parkInv`). It gives what the park asks
(`ParkInv.parkWf`). With `Boot.noLostWakeup`, no wake-up is lost along any
run from the boot (`park_run`).

`Program.asyncOnly` (no sync channel is declared) is the fragment where the
machine is also weakly bisimilar to the glts (`ParkBisim.lean`).
-/

@[expose] public section

namespace CoreFi

open Cslib

/-- **The park's invariant.** -/
structure ParkInv (prog : Program) (m : ParkState) : Prop where
  inv : Invariants prog prog.capacity m.gs
  df : DFInv prog m.gs
  settled : ∀ p, m.gs.proc p = .skip ∨
    ¬ returned prog.capacity (m.gs.store p) m.gs.chan (m.gs.proc p)
  undeclared : ∀ p, p ∉ prog.pds → m.gs.proc p = .skip
  /-- A parked PD is in its event loop. -/
  ended : ∀ p, m.awake p = false → m.gs.proc p = .skip
  /-- A caller waits on the receiver of a sync channel it sends on. -/
  calls : ∀ p r, m.waiting p = some r → SyncEdge prog p r

namespace ParkInv

variable {prog : Program} {m : ParkState}

/-- An undeclared PD's invocation is `Skip`. -/
theorem invocation_undeclared (h : ParkInv prog m) {p : PDId} (hp : p ∉ prog.pds) :
    m.gs.invocation prog p = .skip := by
  rw [GlobalState.invocation_of_skip (h.undeclared p hp), bodyOf_undeclared hp]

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
    (hwf : WellFormed prog) (h : ParkTr prog env m μ m') (hinv : ParkInv prog m) :
    ParkInv prog m' := by
  cases h with
  | @ileave p l sp' hawake hfree hstep =>
    -- Only a declared PD steps: an undeclared one is at `Skip`.
    have hp : p ∈ prog.pds := by
      by_contra hp
      unfold GlobalState.invocationState at hstep
      rw [hinv.invocation_undeclared hp] at hstep
      cases hstep
    have hglobal : GlobalTr MicroKit prog env m.gs (liftLabel p l)
        ((m.gs.setLocalFrom p sp').settle prog) := .ileave hstep
    -- A PD in its event loop that is not the one that stepped stays there.
    have hstay : ∀ q, q ≠ p → m.gs.proc q = .skip →
        ((m.gs.setLocalFrom p sp').settle prog).proc q = .skip := fun q hqp hq =>
      GlobalState.settle_proc_of_skip (by rw [m.gs.setLocalFrom_proc_ne sp' hqp]; exact hq)
    exact ⟨preservation hinv.inv hglobal, dfInv_step hwf hglobal hinv.df,
      GlobalState.settle_proc_settled prog _,
      fun q hq => hstay q (by rintro rfl; exact hq hp) (hinv.undeclared q hq),
      fun q hq => hstay q (by rintro rfl; rw [hawake] at hq; cases hq) (hinv.ended q hq),
      hinv.calls⟩
  | @gSync c ch v ss' sr' hch hkind hΓ hne hready hawake hfree hidle hs hr =>
    have hglobal : GlobalTr MicroKit prog env m.gs (.sync c v)
        (((m.gs.setLocalFrom ch.sender ss').setLocalFrom ch.receiver sr').settle prog) :=
      .gSync hch hkind hΓ hne hready hs hr
    refine ⟨preservation hinv.inv hglobal, dfInv_step hwf hglobal hinv.df,
      GlobalState.settle_proc_settled prog _,
      undeclaredSkip_step hwf hglobal hinv.undeclared, fun q hq => ?_, fun p r hw => ?_⟩
    · -- The receiver is woken and the sender is awake; any other parked PD
      -- keeps its residual.
      have hqr : q ≠ ch.receiver := by rintro rfl; simp at hq
      have hq' : m.awake q = false := by simpa [Function.update_of_ne hqr] using hq
      have hqs : q ≠ ch.sender := by rintro rfl; rw [hawake] at hq'; cases hq'
      refine GlobalState.settle_proc_of_skip ?_
      rw [GlobalState.setLocalFrom_proc_ne _ sr' hqr, m.gs.setLocalFrom_proc_ne ss' hqs]
      exact hinv.ended q hq'
    · -- The caller waits on the receiver of the channel it called on.
      by_cases hps : p = ch.sender
      · subst hps
        have : r = ch.receiver := by simpa using hw.symm
        subst this
        exact ⟨c, ch, hch, hkind, rfl, rfl⟩
      · exact hinv.calls p r (by simpa [Function.update_of_ne hps] using hw)
  | @park p signalled' hawake hfree hskip hquiet hreq hkeep =>
    refine ⟨hinv.inv, hinv.df, hinv.settled, hinv.undeclared, fun q hq => ?_, hinv.calls⟩
    by_cases hqp : q = p
    · subst hqp
      exact hskip
    · exact hinv.ended q (by simpa [Function.update_of_ne hqp] using hq)
  | @wake p c ch hawake hpend hch hrecv =>
    refine ⟨hinv.inv, hinv.df, hinv.settled, hinv.undeclared, fun q hq => ?_, hinv.calls⟩
    have hqp : q ≠ p := by rintro rfl; simp at hq
    exact hinv.ended q (by simpa [Function.update_of_ne hqp] using hq)
  | @reply p r hw hskip hr =>
    refine ⟨hinv.inv, hinv.df, hinv.settled, hinv.undeclared, hinv.ended, fun q r' hq => ?_⟩
    have hqp : q ≠ p := by rintro rfl; simp at hq
    exact hinv.calls q r' (by simpa [Function.update_of_ne hqp] using hq)

/-- **The invariant holds after the boot.** -/
theorem Boot.parkInv {prog : Program} {env : FnEnv} {gs₀ : GlobalState}
    (hboot : Boot prog env gs₀) : ParkInv prog (ParkState.boot gs₀) := by
  have hinv := hboot.invariants
  obtain ⟨store, Γ₀, rfl⟩ := hboot.exists_init
  exact ⟨hinv, dfInv_init prog store Γ₀, fun _ => .inl rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ h => by simp [ParkState.boot] at h⟩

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
    {m₀ m : ParkState} {μs : List ParkLabel}
    (hrun : (parkLTS prog env).MTr m₀ μs m)
    (h₀ : ParkInv prog m₀) (inv₀ : NoLostWakeup prog m₀) :
    ParkInv prog m ∧ NoLostWakeup prog m := by
  induction hrun with
  | refl => exact ⟨h₀, inv₀⟩
  | stepL htr _ ih =>
    exact ih (htr.parkInv hwf h₀) (htr.noLostWakeup (h₀.parkWf hwf) inv₀)

/-- A PD that waits on a channel is in its event loop: a run that waits is
    over. -/
theorem ParkInv.skip_of_waits {prog : Program} {m : ParkState} (h : ParkInv prog m) {p : PDId}
    {c : ChanId} (hwait : m.gs.waits prog p c) : m.gs.proc p = .skip := by
  rcases h.settled p with hs | hs
  · exact hs
  · by_contra hne
    exact hs (.inr ⟨c, by
      have := hwait
      unfold GlobalState.waits at this
      rwa [GlobalState.invocation_of_ne_skip hne] at this⟩)

/-- The park's invariant reads only the configuration, the sleep and the
    waits. -/
theorem ParkInv.of_eq {prog : Program} {m₁ m₂ : ParkState} (h : ParkInv prog m₁)
    (hgs : m₂.gs = m₁.gs) (ha : m₂.awake = m₁.awake) (hw : m₂.waiting = m₁.waiting) :
    ParkInv prog m₂ := by
  obtain ⟨gs₁, a₁, s₁, p₁, w₁⟩ := m₁
  obtain ⟨gs₂, a₂, s₂, p₂, w₂⟩ := m₂
  simp only at hgs ha hw
  subst hgs ha hw
  exact ⟨h.inv, h.df, h.settled, h.undeclared, h.ended, h.calls⟩

/-- In its event loop, a PD waits on the same channels, whatever the store
    and the buffers: its body's head receives are unguarded. -/
theorem waits_skip_iff {prog : Program} (hwf : WellFormed prog) {gs gs' : GlobalState} {p : PDId} {c : ChanId}
    (h : gs.proc p = .skip) (h' : gs'.proc p = .skip) :
    gs'.waits prog p c ↔ gs.waits prog p c := by
  unfold GlobalState.waits
  rw [GlobalState.invocation_of_skip h, GlobalState.invocation_of_skip h']
  by_cases hp : p ∈ prog.pds
  · obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
    exact recvHeaded_waitsOn_iff _ (by rw [bodyOf_eq hpd]; exact hwf.recvHeadedBodies p pd hpd) c
  · rw [bodyOf_undeclared hp]
    exact Iff.rfl

end CoreFi
