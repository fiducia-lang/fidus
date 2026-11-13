module

public import CoreFi.Ring.MachineRefines
public import CoreFi.Microkit.BootSound

/-!
# The machine with rings at the boot

MicroKit boots the system by running the constructors in priority order
(`Boot`). What they send into an asynchronous channel is in its ring when the
PDs first run.

* **The ring at the boot** (`bootRing`) is what the sender's `fi_send`, run
  once for each value of the channel's buffer, leaves in a zeroed ring
  (`ringAfter_reachable`). The first send finds the receiver's request and
  notifies; the later ones find the signal word set. Every ring at the boot is
  reached from `Ends.init`, so what `Ring/` proves of a zeroed ring's runs
  holds of it.
* **The machine at the boot** (`Machine.boot`) is the booted configuration,
  every PD parked as in `ParkState.boot`, each async channel's ring holding
  its buffer.
* **The invariant** holds there (`Boot.minv`), so the booted glts simulates
  the booted machine (`boot_machine_refines`).
-/

@[expose] public section

namespace CoreFi.Ring

open Cslib

variable {α : Type}

-- ───────────────────────────────────────────────────────────────────
-- A ring the sender has filled
-- ───────────────────────────────────────────────────────────────────

/-- A zeroed ring after `k` sends went in, the receiver not yet run, the
    slots already holding the values: the signal word and the notification
    are set once a value is in. -/
def ringAfter (S : ℕ → α) (k : ℕ) : Ends α :=
  { Ends.init S with
    tail := k
    signalled := decide (0 < k)
    pend := decide (0 < k)
    ghost := { deqs := 0, enqs := k, requested := true } }

theorem ringAfter_zero (S : ℕ → α) : ringAfter S 0 = Ends.init S := rfl

/-- **One send goes in**: `fi_send` of the next value, writing the slot that
    already holds it. -/
theorem ringAfter_send {N : ℕ} (S : ℕ → α) {k : ℕ} (hk : k < N) :
    ∃ μs, (endsLTS α N).MTr (ringAfter S k) μs (ringAfter S (k + 1)) := by
  have hroom : len N (ringAfter S k).tail (ringAfter S k).head < N := by
    show len N k 0 < N
    simp [len]
    omega
  have hslot : Function.update S (slotIdx N k) (S k) = S := by
    rw [slotIdx, Nat.mod_eq_of_lt hk, Function.update_eq_self]
  have hadv : advance N k = k + 1 := by
    simp only [advance]
    split <;> omega
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · refine ⟨[.τ, .τ, .send (S 0), .τ, .τ], .stepL (EndsTr.room (v := S 0) rfl hroom)
      (.stepL (EndsTr.write rfl) (.stepL (EndsTr.publish rfl)
        (.stepL (EndsTr.required rfl (by simp [ringAfter])) (.stepL (EndsTr.notify rfl) ?_))))⟩
    rw [LTS.MTr.nil_iff]
    simp only [ringAfter, Ends.init] at hslot hadv ⊢
    simp [hslot, hadv]
  · refine ⟨[.τ, .τ, .send (S k), .τ], .stepL (EndsTr.room (v := S k) rfl hroom)
      (.stepL (EndsTr.write rfl) (.stepL (EndsTr.publish rfl)
        (.stepL (EndsTr.notRequired rfl (by simp [ringAfter, hpos])) ?_)))⟩
    rw [LTS.MTr.nil_iff]
    simp only [ringAfter, Ends.init] at hslot hadv ⊢
    simp [hslot, hadv, hpos]

/-- **A filled ring is reached from a zeroed one**, by the sender's steps. -/
theorem ringAfter_reachable {N : ℕ} (S : ℕ → α) {k : ℕ} (hk : k ≤ N) :
    ∃ μs, (endsLTS α N).MTr (Ends.init S) μs (ringAfter S k) := by
  induction k with
  | zero => exact ⟨[], .refl⟩
  | succ k ih =>
    obtain ⟨μs, h⟩ := ih (by omega)
    obtain ⟨μs', h'⟩ := ringAfter_send (N := N) S (by omega : k < N)
    exact ⟨μs ++ μs', LTS.MTr.comp _ h h'⟩

/-- A filled ring stands for its first `k` slots. -/
theorem contents_ringAfter {N : ℕ} (S : ℕ → α) {k : ℕ} (hk : k ≤ N) :
    contents N (ringAfter S k) = (List.range k).map S := by
  simp only [contents, window, ringAfter, Ends.init, Nat.sub_zero, Nat.zero_add]
  refine List.map_congr_left fun i hi => ?_
  rw [Nat.mod_eq_of_lt (by simp at hi; omega)]

/-- The ring of a buffer `q` at the boot. -/
def bootRing (q : List Val) : Ends Val :=
  ringAfter (fun i => q.getD i "") q.length

theorem contents_bootRing {N : ℕ} {q : List Val} (hq : q.length ≤ N) :
    contents N (bootRing q) = q := by
  rw [bootRing, contents_ringAfter _ hq]
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp [List.getElem?_eq_getElem h₂]

theorem bootRing_reachable {N : ℕ} {q : List Val} (hq : q.length ≤ N) :
    ∃ μs, (endsLTS Val N).MTr (Ends.init (bootRing q).slots) μs (bootRing q) :=
  ringAfter_reachable _ hq

-- ───────────────────────────────────────────────────────────────────
-- The machine at the boot
-- ───────────────────────────────────────────────────────────────────

/-- **The machine after the boot.** The booted configuration; every PD is
    parked, and each async channel's ring holds its buffer. -/
def Machine.boot (gs₀ : GlobalState) : Machine where
  gs := gs₀
  rings := fun c => bootRing ((gs₀.chan.lookup c).getD [])
  awake := fun _ => false

variable {prog : Program} {env : FnEnv} {gs₀ : GlobalState}

/-- An async channel's buffer at the boot, within its capacity. -/
theorem _root_.CoreFi.Boot.buffer (hboot : Boot prog env gs₀) {c : ChanId}
    (hc : c ∈ prog.asyncChans) :
    ∃ q, gs₀.chan.lookup c = some q ∧ q.length ≤ prog.capacity c := by
  have hwf := hboot.invariants.gamWf
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp ((hwf.1 c).mpr hc)
  refine ⟨q, hq, ?_⟩
  simpa [ChanState.qlen, hq] using hwf.2 c hc

/-- Each async channel's ring at the boot is reached from a zeroed ring. -/
theorem _root_.CoreFi.Boot.ring_reachable (hboot : Boot prog env gs₀) {c : ChanId}
    (hc : c ∈ prog.asyncChans) :
    ∃ S μs, (endsLTS Val (prog.capacity c)).MTr (Ends.init S) μs
      ((Machine.boot gs₀).rings c) := by
  obtain ⟨q, hq, hlen⟩ := hboot.buffer hc
  obtain ⟨μs, h⟩ := bootRing_reachable hlen
  exact ⟨_, μs, by simpa [Machine.boot, hq] using h⟩

/-- **The machine's invariant holds after the boot.** -/
theorem _root_.CoreFi.Boot.minv (hwf : WellFormed prog) (hboot : Boot prog env gs₀) :
    MInv prog (Machine.boot gs₀) where
  inv := hboot.invariants
  coupled c hc := by
    obtain ⟨q, hq, hlen⟩ := hboot.buffer hc
    obtain ⟨S, μs, h⟩ := hboot.ring_reachable hc
    refine ⟨?_, (run_refines (capacity_pos hwf hc) h (Linked.init S)).1⟩
    simp [Machine.boot, hq, contents_bootRing hlen]
  coherent _ _ _ := by simp [Machine.boot, bootRing, ringAfter, Ends.init]

/-- **The booted glts simulates the booted machine**, internal steps apart. -/
theorem boot_machine_refines (hwf : WellFormed prog) (hboot : Boot prog env gs₀) :
    LTS.Similarity (machineLTS prog env) (globalVisLTS prog env).saturate
      (Machine.boot gs₀) gs₀ :=
  ⟨_, ⟨rfl, hboot.minv hwf⟩, machine_refines hwf⟩

end CoreFi.Ring
