import CoreFi.Xta.Syntax
import CoreFi.Xta.Semantics
import Mathlib.Tactic.FinCases
open Cslib.TimedAutomata

/-!
# XTA Smoke Test: Two PDs + One Async Channel Buffer

Minimal manually-constructed network exercising the XTA syntax and semantics.

```
Template 0 (PD sender):   Idle → [c_in!]  → Done
Template 1 (Buffer):      Empty → [c_in?]  → Full → [c_out!] → Empty
Template 2 (PD receiver): Idle → [c_out?] → Done
```

Network state space: `SenderLoc × BufferLoc × ReceiverLoc × ClockVals × DataState`.

The smoke test exercises:
- `XtaNetwork` construction compiles (§4).
- `XtaState.init` produces a well-typed initial state (§5).
- The sync transition `Sender[c_in!] ∥ Buffer[c_in?]` from `s₀` is provably enabled (§6).
-/

namespace CoreFi.Xta.Examples

open CoreFi.Xta

-- ─────────────────────────────────────────────────────────────────────────────
-- §1  Location types
-- ─────────────────────────────────────────────────────────────────────────────

inductive SenderLoc   | Idle | Done deriving DecidableEq, Repr
inductive BufferLoc   | Empty | Full deriving DecidableEq, Repr
inductive ReceiverLoc | Idle | Done deriving DecidableEq, Repr

-- ─────────────────────────────────────────────────────────────────────────────
-- §2  Channel identifiers
-- ─────────────────────────────────────────────────────────────────────────────

def c_in  : XtaChanId := ⟨0⟩   -- PD → Buffer
def c_out : XtaChanId := ⟨1⟩   -- Buffer → PD

-- ─────────────────────────────────────────────────────────────────────────────
-- §3  Template definitions (each with 1 clock, all invariants trivially ⊤)
-- ─────────────────────────────────────────────────────────────────────────────

/-- Sender: Idle →[c_in!]→ Done. No clock constraints. -/
def senderTemplate : XtaTemplate 1 SenderLoc where
  locKind   := fun _ => .normal
  invariant := fun _ => ClockConstraint.top
  init      := .Idle
  edges     := [{
    source     := .Idle
    clockGuard := ClockConstraint.top
    dataGuard  := fun _ => true
    sync       := some (c_in, .send)
    updates    := []
    target     := .Done }]

/-- Buffer: Empty →[c_in?]→ Full →[c_out!]→ Empty. -/
def bufferTemplate : XtaTemplate 1 BufferLoc where
  locKind   := fun _ => .normal
  invariant := fun _ => ClockConstraint.top
  init      := .Empty
  edges     := [
    { source     := .Empty
      clockGuard := ClockConstraint.top
      dataGuard  := fun _ => true
      sync       := some (c_in, .recv)
      updates    := []
      target     := .Full },
    { source     := .Full
      clockGuard := ClockConstraint.top
      dataGuard  := fun _ => true
      sync       := some (c_out, .send)
      updates    := []
      target     := .Empty }]

/-- Receiver: Idle →[c_out?]→ Done. -/
def receiverTemplate : XtaTemplate 1 ReceiverLoc where
  locKind   := fun _ => .normal
  invariant := fun _ => ClockConstraint.top
  init      := .Idle
  edges     := [{
    source     := .Idle
    clockGuard := ClockConstraint.top
    dataGuard  := fun _ => true
    sync       := some (c_out, .recv)
    updates    := []
    target     := .Done }]

-- ─────────────────────────────────────────────────────────────────────────────
-- §4  Network assembly
-- ─────────────────────────────────────────────────────────────────────────────

def pingPongNet : XtaNetwork where
  instances := [
    { n := 1, Loc := SenderLoc,   param := 0, template := senderTemplate },
    { n := 1, Loc := BufferLoc,   param := 0, template := bufferTemplate  },
    { n := 1, Loc := ReceiverLoc, param := 1, template := receiverTemplate }]
  dataDecls := []
  chanDecls := [c_in, c_out]
  dataInit  := fun _ => 0

-- Named instance indices.
def iSender   : Fin pingPongNet.instances.length := ⟨0, by decide⟩
def iBuffer   : Fin pingPongNet.instances.length := ⟨1, by decide⟩
def iReceiver : Fin pingPongNet.instances.length := ⟨2, by decide⟩

-- ─────────────────────────────────────────────────────────────────────────────
-- §5  Initial state
-- ─────────────────────────────────────────────────────────────────────────────

def s₀ : XtaState pingPongNet := XtaState.init pingPongNet

-- Type-level sanity checks.
#check (s₀.locs iSender   : SenderLoc)
#check (s₀.locs iBuffer   : BufferLoc)
#check (s₀.locs iReceiver : ReceiverLoc)

-- ─────────────────────────────────────────────────────────────────────────────
-- §6  Smoke test: Sender × Buffer sync on c_in
-- ─────────────────────────────────────────────────────────────────────────────

-- Edge indices for the first step.
def eSend    : Fin (pingPongNet.instances.get iSender).template.edges.length := ⟨0, by decide⟩
def eRecv    : Fin (pingPongNet.instances.get iBuffer).template.edges.length  := ⟨0, by decide⟩

/-- The `SyncEnabled` witness for the c_in sync at `s₀`. -/
def sync_enabled_s₀ : SyncEnabled s₀ iSender iBuffer eSend eRecv where
  hNeq    := by decide
  hSrcI   := by rfl
  hSrcJ   := by rfl
  hSync   := by decide
  hClkGI  := ClockConstraint.sat_top _  -- ClockConstraint.top always satisfied
  hClkGJ  := ClockConstraint.sat_top _
  hDatGI  := by decide
  hDatGJ  := by decide
  hComm   := by
    intro ⟨k, hk⟩
    -- s₀ has all normal locations; no template is committed → hk is False by simp.
    fin_cases k <;> simp [XtaTemplate.isCommitted, pingPongNet, senderTemplate, bufferTemplate,
                          receiverTemplate, XtaState.init, s₀] at hk

/-- Target invariants both hold after the c_in sync (all invariants are ⊤). -/
def sync_tgt_inv_s₀ : tgtInvSatSynced pingPongNet s₀ iSender iBuffer eSend eRecv := by
  unfold tgtInvSatSynced
  simp only [pingPongNet, iSender, iBuffer, eSend, eRecv, s₀, XtaState.init,
             applyUpdates, senderTemplate, bufferTemplate]
  exact ⟨ClockConstraint.sat_top _, ClockConstraint.sat_top _⟩

/-- From `s₀`, the Sender and Buffer can synchronise on `c_in`. -/
theorem sync_sender_buffer :
    Tr pingPongNet s₀ (.synced iSender iBuffer eSend eRecv)
      (afterSynced pingPongNet s₀ iSender iBuffer eSend eRecv) :=
  Tr.synced sync_enabled_s₀ sync_tgt_inv_s₀

/-- After the c_in sync, the Sender is at `Done` and the Buffer is at `Full`. -/
theorem after_sync_locs :
    let s₁ := afterSynced pingPongNet s₀ iSender iBuffer eSend eRecv
    s₁.locs iSender = SenderLoc.Done ∧ s₁.locs iBuffer = BufferLoc.Full := by
  constructor <;>
    simp [afterSynced, XtaState.updateTwoInstances, applyUpdates,
          pingPongNet, senderTemplate, bufferTemplate, iSender, iBuffer, eSend, eRecv,
          XtaState.init, s₀]

end CoreFi.Xta.Examples
