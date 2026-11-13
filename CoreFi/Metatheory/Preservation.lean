module

public import CoreFi.Microkit.Scheduler
public import CoreFi.Invariants

/-!
# Preservation (thm:preservation)

Every global transition preserves the channel-buffer invariant `GammaBufWf`.

The proof rests on **view-change inversion** (`localTr_view_cases`):
characterising how a local step transforms the channel-buffer view. A
computation step leaves the view unchanged; a channel step is a send
(`insert (q ++ [v])` with room), a loss (unchanged), or a recv (`insert q'`).
`Ileave` writes the resulting view back as `Γ`, so the `Invariants` buffer
lemmas apply directly; `G-Sync` is bufferless and leaves `Γ` untouched.
-/

@[expose] public section

namespace CoreFi

open Cslib

-- ── LocalTr view-change inversion ────────────────────────────────────

variable {env : FnEnv} {N : ChanId → ℕ}

/-- A computation-labelled local step leaves the channel view unchanged. -/
theorem localTr_comp_view {s l s'} (h : LocalTr env N s l s') :
    (∃ a, l.base = .comp a) → s'.view = s.view := by
  induction h with
  | divStep => intro _; rfl
  | evtComp => intro _; rfl
  | evtSend => intro hc; obtain ⟨a, ha⟩ := hc; simp [LocalLabel.base] at ha
  | evtLoss => intro hc; obtain ⟨a, ha⟩ := hc; simp [LocalLabel.base] at ha
  | evtRecv => intro hc; obtain ⟨a, ha⟩ := hc; simp [LocalLabel.base] at ha
  | guardT _ _ ih => intro hc; exact ih (by rw [gmerge_base] at hc; exact hc)
  | extL _ ih => intro hc; exact ih hc
  | extR _ ih => intro hc; exact ih hc
  | extDefaultL _ ih => intro hc; exact ih hc
  | extDefaultR _ ih => intro hc; exact ih hc
  | extDefault _ _ _ ih => intro hc; exact ih hc
  | seqStep _ ih => intro hc; exact ih hc
  | seqTerm _ _ ih => intro hc; exact ih hc
  | muUnfold _ ih => intro hc; exact ih hc

/-- The three ways a local step changes the channel view: unchanged (computation
    or loss), a bounded send-`insert`, or a recv-`insert` of the tail. -/
theorem localTr_view_cases {s l s'} (h : LocalTr env N s l s') :
    s'.view = s.view
    ∨ (∃ c v q, s.view.lookup c = some q ∧ q.length < N c ∧
        s'.view = s.view.insert c (q ++ [v]))
    ∨ (∃ c v q', s.view.lookup c = some (v :: q') ∧ s'.view = s.view.insert c q') := by
  induction h with
  | divStep => exact Or.inl rfl
  | evtComp => exact Or.inl rfl
  | @evtSend c e k σ γ q hq hlt => exact Or.inr (Or.inl ⟨c, e.eval σ γ, q, hq, hlt, rfl⟩)
  | evtLoss => exact Or.inl rfl
  | @evtRecv c x k σ γ v q' hq => exact Or.inr (Or.inr ⟨c, v, q', hq, rfl⟩)
  | guardT _ _ ih => exact ih
  | extL _ ih => exact ih
  | extR _ ih => exact ih
  | extDefaultL _ ih => exact ih
  | extDefaultR _ ih => exact ih
  | extDefault _ _ _ ih => exact ih
  | seqStep _ ih => exact ih
  | seqTerm _ _ ih => exact ih
  | muUnfold _ ih => exact ih

-- ── Preservation over the direct composition ─────────────────────────

/-- **thm:preservation**: `GammaBufWf` is preserved by every step of the glts
    on MicroKit. `Ileave` writes back the result view of the step, which
    differs from `Γ` by at most one bounded send or one recv on a buffered
    channel; `G-Sync` leaves `Γ` unchanged; settling does not touch `Γ`. -/
theorem preservation {prog : Program} {env : FnEnv} {gs gs' : GlobalState} {α : GlobalLabel}
    (hinv : Invariants prog prog.capacity gs)
    (htr  : GlobalTr MicroKit prog env gs α gs') :
    Invariants prog prog.capacity gs' := by
  cases htr with
  | @ileave p l sp' gs h =>
      refine ⟨?_⟩
      show GammaBufWf prog prog.capacity sp'.view
      have hview : (gs.runState MicroKit prog p).view = gs.chan := rfl
      rcases localTr_view_cases h with heq | ⟨c, v, q, hlk, hroom, hins⟩ | ⟨c, v, q', hlk, hins⟩
      · rw [heq, hview]; exact hinv.gamWf
      · rw [hview] at hlk hins
        rw [hins]; exact gammaBufWf_send hinv.gamWf hlk hroom
      · rw [hview] at hlk hins
        rw [hins]; exact gammaBufWf_recv hinv.gamWf hlk
  | @gSync c ch v ss' sr' gs hch hkind hΓ hne hready hs hr =>
      refine ⟨?_⟩
      show GammaBufWf prog prog.capacity sr'.view
      rw [hr.view_eq]
      exact hinv.gamWf

/-- All reachable configurations satisfy the invariant. -/
theorem invariants_reachable {prog : Program} {env : FnEnv} {gs₀ gs : GlobalState}
    (hinv₀  : Invariants prog prog.capacity gs₀)
    (hreach : Reachable MicroKit prog env gs₀ gs) :
    Invariants prog prog.capacity gs := by
  obtain ⟨μs, hsteps⟩ := hreach
  revert hinv₀
  induction hsteps with
  | refl => exact id
  | stepL hstep _ ih => exact fun h => ih (preservation h hstep)

end CoreFi
