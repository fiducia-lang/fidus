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
enabled only by a message at its head (`value_of_skip`). That is why the
park is sound. The waits are what deadlock freedom follows
(`ParkRefines.lean`): a caller depends on its callee.

The invariant holds after the boot (`Boot.parkInv`) and every step of the
machine keeps it (`ParkTr.parkInv`). In a state that has it, no step loses a
wake-up (`ParkTr.noLostWakeup`). With `Boot.noLostWakeup`, no wake-up is lost
along any run from the boot (`park_run`).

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

/-- Every invocation has guarded recursion. -/
theorem guarded (hwf : WellFormed prog) (h : ParkInv prog m) (p : PDId) :
    (m.gs.invocation prog p).recGuarded := by
  by_cases hp : p ∈ prog.pds
  · have hk := h.df.invocation_localWf hwf hp
    exact hk.recGuarded
  · rw [h.invocation_undeclared hp]
    trivial

end ParkInv

/-- The invariant reads the configuration, which PDs are parked, and the
    waits. A state with the same configuration keeps it if its parked PDs
    were parked or are in their event loop, and its waits were waits. -/
theorem ParkInv.of_parked {prog : Program} {m m' : ParkState} (h : ParkInv prog m)
    (hgs : m'.gs = m.gs)
    (hpark : ∀ p, m'.awake p = false → m.awake p = false ∨ m.gs.proc p = .skip)
    (hwait : ∀ p r, m'.waiting p = some r → m.waiting p = some r) : ParkInv prog m' := by
  obtain ⟨gs', a', s', p', w'⟩ := m'
  subst hgs
  exact ⟨h.inv, h.df, h.settled, h.undeclared, fun p hp => (hpark p hp).elim (h.ended p) id,
    fun p r hw => h.calls p r (hwait p r hw)⟩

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
    refine hinv.of_parked rfl (fun q hq => ?_) (fun _ _ h => h)
    by_cases hqp : q = p
    · exact .inr (hqp ▸ hskip)
    · exact .inl (by simpa [Function.update_of_ne hqp] using hq)
  | @wake p c ch hawake hpend hch hrecv =>
    refine hinv.of_parked rfl (fun q hq => .inl ?_) (fun _ _ h => h)
    have hqp : q ≠ p := by rintro rfl; simp at hq
    simpa [Function.update_of_ne hqp] using hq
  | @reply p r hw hskip hr =>
    refine hinv.of_parked rfl (fun _ hq => .inl hq) (fun q r' hq => ?_)
    have hqp : q ≠ p := by rintro rfl; simp at hq
    simpa [Function.update_of_ne hqp] using hq

/-- **The invariant holds after the boot.** -/
theorem Boot.parkInv {prog : Program} {env : FnEnv} {gs₀ : GlobalState}
    (hboot : Boot prog env gs₀) : ParkInv prog (ParkState.boot gs₀) := by
  have hinv := hboot.invariants
  obtain ⟨store, Γ₀, rfl⟩ := hboot.exists_init
  exact ⟨hinv, dfInv_init prog store Γ₀, fun _ => .inl rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ h => by simp [ParkState.boot] at h⟩

/-- **Every step keeps it**: no wake-up is lost by a step of the machine, in
    a state that has the park's invariant. A parked PD is in its event loop,
    so only a value on a channel it waits on enables it, and that send
    notifies it. -/
theorem ParkTr.noLostWakeup {prog : Program} {env : FnEnv} {m m' : ParkState} {μ : ParkLabel}
    (hwf : WellFormed prog) (h : ParkTr prog env m μ m') (hinv : ParkInv prog m)
    (inv : NoLostWakeup prog m) : NoLostWakeup prog m' := by
  have hinv' := h.parkInv hwf hinv
  cases h with
  | @ileave p₀ l sp' hawake _ hstep =>
    intro p hp
    have hp' : m.awake p = false := hp
    rcases inv p hp' with ⟨c, ch, hpend, hch, hrecv⟩ | ⟨hquiet, hsig⟩
    · exact .inl ⟨c, ch, by simp [pendAfter, hpend], hch, hrecv⟩
    · have hskip := hinv.ended p hp'
      have hskip' := hinv'.ended p hp
      have hwaits := fun c => waits_skip_iff (c := c) hwf hskip hskip'
      by_cases hq' : ((m.gs.setLocalFrom p₀ sp').settle prog).quiet prog p
      · -- Still quiet: it waits on what it waited on, and no request of its was taken.
        refine .inr ⟨hq', fun c hc => ?_⟩
        have hin : sendsIn prog.capacity m.gs.chan l.base ≠ some c := fun hin =>
          hq' (canStep_of_waitsOn _ c hc (localTr_sendsIn_hasValue hstep hin))
        simp [signalledAfter, hsig c ((hwaits c).mp hc), hin]
      · -- Enabled: by a value on a channel it waits on, and that send notified.
        obtain ⟨c, hc, hyes⟩ := value_of_skip_wf hwf hskip' hq'
        have hc₀ := (hwaits c).mp hc
        have hno : ¬ hasValue m.gs.chan c := fun hv => hquiet (canStep_of_waitsOn _ c hc₀ hv)
        obtain ⟨ch, hch, hrecv⟩ := hinv.receives hwf hc₀
        have hin : sendsIn prog.capacity m.gs.chan l.base = some c := localTr_fills hstep hno hyes
        exact .inl ⟨c, ch, by simp [pendAfter, hin, hsig c hc₀], hch, hrecv⟩
  | @gSync c₀ ch₀ v ss' sr' hch hkind hΓ hne hready hawake hfree hidle hs hr =>
    intro p hp
    have hpr : p ≠ ch₀.receiver := by rintro rfl; simp at hp
    have hp' : m.awake p = false := by simpa [Function.update_of_ne hpr] using hp
    have hps : p ≠ ch₀.sender := by rintro rfl; rw [hawake] at hp'; cases hp'
    have hcongr := GlobalState.quiet_waits_congr (prog := prog)
      (gs' := ((m.gs.setLocalFrom ch₀.sender ss').setLocalFrom ch₀.receiver sr').settle prog)
      (hinv.ended p hp') (hinv'.ended p hp)
      (by simp [GlobalState.setLocalFrom, hpr, hps])
      (show sr'.view = m.gs.chan from hr.view_eq)
    rcases inv p hp' with hpend | ⟨hq, hsig⟩
    · exact .inl hpend
    · exact .inr ⟨hcongr.1.mpr hq, fun c hc => hsig c ((hcongr.2 c).mp hc)⟩
  | @park p₀ signalled' hawake _ _ hquiet hreq hkeep =>
    intro p hp
    by_cases hpp : p = p₀
    · subst hpp
      exact .inr ⟨hquiet, hreq⟩
    · have hp' : m.awake p = false := by simpa [Function.update_of_ne hpp] using hp
      rcases inv p hp' with hpend | ⟨hq, hsig⟩
      · exact .inl hpend
      · refine .inr ⟨hq, fun c hc => ?_⟩
        by_cases hc₀ : m.gs.waits prog p₀ c
        · exact hreq c hc₀
        · exact (hkeep c hc₀).trans (hsig c hc)
  | @wake p₀ c₀ ch₀ hawake hpend hch hrecv =>
    intro p hp
    have hpp : p ≠ p₀ := by rintro rfl; simp at hp
    have hp' : m.awake p = false := by simpa [Function.update_of_ne hpp] using hp
    rcases inv p hp' with ⟨c, ch, hpc, hchc, hrc⟩ | hright
    · have hcc : c ≠ c₀ := by
        rintro rfl
        obtain rfl := Option.some.inj (hch.symm.trans hchc)
        exact hpp (hrc.symm.trans hrecv)
      exact .inl ⟨c, ch, by simpa [Function.update_of_ne hcc] using hpc, hchc, hrc⟩
    · exact .inr hright
  | reply => exact inv

/-- **No wake-up is lost at the boot**: every PD is in its event loop, at a
    receive-headed body. -/
theorem Boot.noLostWakeup {prog : Program} {env : FnEnv} {gs₀ : GlobalState}
    (hwf : WellFormed prog) (hboot : Boot prog env gs₀) :
    NoLostWakeup prog (ParkState.boot gs₀) :=
  NoLostWakeup.boot (fun p hq => value_of_skip_wf hwf (hboot.parkInv.ended p rfl) hq)
    (fun _ _ hw => hboot.parkInv.receives hwf hw)

/-- **Along a run of the machine** the invariant holds and no wake-up is
    lost. -/
theorem park_run {prog : Program} {env : FnEnv} (hwf : WellFormed prog)
    {m₀ m : ParkState} {μs : List ParkLabel}
    (hrun : (parkLTS prog env).MTr m₀ μs m)
    (h₀ : ParkInv prog m₀) (inv₀ : NoLostWakeup prog m₀) :
    ParkInv prog m ∧ NoLostWakeup prog m :=
  LTS.mtrInv_of_trInv (lts := parkLTS prog env)
    (p := fun m => ParkInv prog m ∧ NoLostWakeup prog m)
    (fun _ _ _ htr h => ⟨htr.parkInv hwf h.1, htr.noLostWakeup hwf h.1 h.2⟩)
    _ _ _ hrun ⟨h₀, inv₀⟩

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
    ParkInv prog m₂ :=
  h.of_parked hgs (fun _ hp => .inl (ha ▸ hp)) (fun _ _ h' => hw ▸ h')

end CoreFi
