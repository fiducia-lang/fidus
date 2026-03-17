import CoreFi.Syntax
import CoreFi.LocalSem
import CoreFi.GlobalSem
import CoreFi.WellTyped
import CoreFi.Invariants

/-!
# §6 Preservation (thm:preservation)

**Theorem:** Invariants are preserved by every global transition.
-/

namespace CoreFi

/-- **thm:preservation**: GammaBufWf is preserved by every global transition. -/
theorem preservation
    (prog : Program) (N : CapacityFn)
    (gs gs' : GlobalState) (α : GlobalLabel)
    (hwt  : WellTyped prog N)
    (hinv : Invariants prog N gs)
    (htr  : GlobalTr prog N gs α gs') :
    Invariants prog N gs' := by
  cases htr with
  | gTau _ => exact ⟨hinv.gamWf⟩
  | ileaveAsyncLoss _ _ _ => exact ⟨hinv.gamWf⟩
  | gSync _ _ _ _ => exact ⟨hinv.gamWf⟩
  | ileaveAsyncSend hchan hroom _ =>
    exact ⟨gammaBufWf_enqueue hinv.gamWf
      (Program.mem_asyncChans_of_lookup hchan rfl) hroom⟩
  | ileaveAsyncRecv hchan hbuf _ =>
    exact ⟨gammaBufWf_dequeue hinv.gamWf
      (Program.mem_asyncChans_of_lookup hchan rfl) hbuf⟩

/-- Corollary: all reachable states satisfy the invariants. -/
theorem invariants_reachable
    (prog : Program) (N : CapacityFn)
    (gs₀ gs : GlobalState)
    (hwt    : WellTyped prog N)
    (hinv₀  : Invariants prog N gs₀)
    (hreach : Reachable prog N gs₀ gs) :
    Invariants prog N gs := by
  obtain ⟨αs, hsteps⟩ := hreach
  induction hsteps with
  | refl => exact hinv₀
  | step hone _ ih => exact ih (preservation prog N _ _ _ hwt hinv₀ hone)

end CoreFi
