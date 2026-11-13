module

public import CoreFi.Microkit.ParkInv
public import Cslib.Foundations.Semantics.LTS.Bisimulation

/-!
# The machine refines the glts, and is deadlock-free

MicroKit's machine (`Scheduler.lean`) is the glts on MicroKit with
notifications, and with the caller's wait for its reply. Both only remove
behaviours of the glts.

* `park_refines`: the glts simulates the machine, internal steps apart
  (`ParkTr.forget`). A visible step of the machine is a step of the glts, and
  a `τ` step (a park, a wake, a reply) changes nothing. In particular
  MicroKit's protected procedure call, where the caller waits for the reply,
  refines the glts's rendezvous (G-Sync).
* `park_deadlock_freedom`: removing behaviours could remove every step, so
  the machine's deadlock freedom has a proof of its own, for every
  well-formed program. In a state the machine reaches from the boot with no
  step, every declared PD depends on another. A caller depends on its callee
  (`ParkInv.calls`). Any other PD is free, as a callee in its event loop
  could reply; and quiet, as it could step if awake and be woken if parked
  (no lost wake-up). A quiet PD waits on a receive with no message, or on a
  sync send, as in the glts (`waitsEnv_of_stuck`). If no receive faces the
  environment, a finite edge-total set has a cycle, against Wf2.
-/

@[expose] public section

namespace CoreFi

open Cslib

variable {prog : Program} {env : FnEnv}

/-- The glts on MicroKit, its labels read as the machine's visible ones. -/
def globalVisLTS (prog : Program) (env : FnEnv) : LTS GlobalState ParkLabel where
  Tr
    | gs, .vis α, gs' => GlobalTr MicroKit prog env gs α gs'
    | _, .τ, _ => False

/-- **The machine refines the glts.** The glts simulates the machine, internal
    steps apart: the relation is that the machine's configuration is the
    glts's. -/
theorem park_refines :
    LTS.IsSimulation (parkLTS prog env) (globalVisLTS prog env).saturate
      (fun m gs => m.gs = gs) := by
  rintro m _ rfl μ m' htr
  rcases (show ParkTr prog env m μ m' from htr).forget with ⟨α, rfl, hglobal⟩ | ⟨rfl, hgs⟩
  · exact ⟨m'.gs, LTS.STr.single hglobal, rfl⟩
  · exact ⟨m.gs, LTS.STr.refl, hgs⟩

/-- **The machine is deadlock-free.** In every state the machine reaches from
    the boot it has a step, or a PD waits on the environment. -/
theorem park_deadlock_freedom (hwf : WellFormed prog) (hne : prog.pds.Nonempty)
    {gs₀ : GlobalState} (hboot : Boot prog env gs₀) {m : ParkState} {μs : List ParkLabel}
    (hrun : (parkLTS prog env).MTr (ParkState.boot gs₀) μs m) :
    (∃ μ m', ParkTr prog env m μ m') ∨ (∃ p ∈ prog.pds, ∃ c, WaitsOnEnv prog m.gs p c) := by
  classical
  obtain ⟨hinv, inv⟩ := park_run hwf hrun hboot.parkInv (hboot.noLostWakeup hwf)
  by_contra hno
  have hstuck : ¬ ∃ μ m', ParkTr prog env m μ m' := fun h => hno (.inl h)
  have henv : ¬ ∃ p ∈ prog.pds, ∃ c, WaitsOnEnv prog m.gs p c := fun h => hno (.inr h)
  have hedge : ∀ p ∈ prog.pds, ∃ q ∈ prog.pds, dependsOn prog p q := by
    intro p hp
    cases hw : m.waiting p with
    | some r =>
      -- A caller depends on its callee.
      obtain ⟨c, ch, hch, hkind, hs, hr⟩ := hinv.calls p r hw
      exact ⟨r, hr ▸ hwf.chanEp c ch hch, dependsOn_of_syncEdge ⟨c, ch, hch, hkind, hs, hr⟩⟩
    | none =>
      -- Free: in its event loop it owes no reply, or the reply could be taken.
      have hfree : m.free p := ⟨hw, fun hskip ⟨q, hq⟩ => hstuck ⟨_, _, .reply hq hskip hw⟩⟩
      -- Quiet: awake it would step, parked it would be woken.
      have hq : m.gs.quiet prog p := by
        intro hcan
        cases hawake : m.awake p with
        | true =>
          obtain ⟨l, sp', hstep⟩ := hinv.df.invocation_localTr_of_canStep (env := env) hwf hp hcan
          exact hstuck ⟨_, _, .ileave hawake hfree hstep⟩
        | false =>
          obtain ⟨m', hwake, -⟩ := inv.wake (env := env) hawake (fun hq => hq hcan)
          exact hstuck ⟨_, _, hwake⟩
      -- A quiet PD waits on a receive with no message, or on a sync send.
      rcases hinv.df.invocation_waits hwf hp (hinv.settled p) hq
          (send_bound hinv.inv (hinv.df.invocation_sends hwf hp)) with ⟨c, hwc⟩ | ⟨c, hwc, hn⟩
      · obtain ⟨ch, hch, hrecv⟩ :=
          (hinv.df.invocation_mentionsBounded hwf hp).2 c (waitsOn_mentionsRecv _ c hwc)
        by_cases hs : ch.sender ∈ prog.pds
        · refine ⟨ch.sender, hs, c, ?_, ?_⟩
          · simp only [Program.chans]
            exact Finmap.mem_keys.mpr (Finmap.mem_iff.mpr ⟨_, hch⟩)
          · simp only [hch]
            exact Or.inl ⟨waitsOn_async hwf hp (hinv.settled p) hwc hch, hrecv.symm, trivial⟩
        · exact absurd ⟨p, hp, c, hwc, ⟨ch, hch, hs⟩, fun v q' hlk =>
            hq (canStep_of_waitsOn _ c hwc ⟨v, q', hlk⟩)⟩ henv
      · exact dependsOn_of_waitsOnSend hwf hinv.inv (hinv.df.invocation_sends hwf hp) hwc hn
  obtain ⟨pstar, hpstar, hsink⟩ := dag_has_sink prog.pds hne hwf.wf2
  obtain ⟨q, hq, hdep⟩ := hedge pstar hpstar
  exact hsink q hq hdep

end CoreFi
