module

public import CoreFi.Glts
public import CoreFi.Microkit.HandlerLoop
public import CoreFi.Microkit.PPCall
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
  rintro ⟨a, hl⟩
  rcases localTr_view h with ⟨_, _, h⟩ | ⟨_, _, _, hl', _⟩ | ⟨_, _, _, hl', _⟩
  · exact h
  all_goals rw [hl] at hl'; cases hl'

/-- The three ways a local step changes the channel view: unchanged (computation
    or loss), a bounded send-`insert`, or a recv-`insert` of the tail. -/
theorem localTr_view_cases {s l s'} (h : LocalTr env N s l s') :
    s'.view = s.view
    ∨ (∃ c v q, s.view.lookup c = some q ∧ q.length < N c ∧
        s'.view = s.view.insert c (q ++ [v]))
    ∨ (∃ c v q', s.view.lookup c = some (v :: q') ∧ s'.view = s.view.insert c q') := by
  rcases localTr_view h with ⟨_, _, h⟩ | ⟨c, v, q, _, hq, ⟨hlt, h⟩ | ⟨_, h⟩⟩ | ⟨c, v, q', _, hq, h⟩
  · exact .inl h
  · exact .inr (.inl ⟨c, v, q, hq, hlt, h⟩)
  · exact .inl h
  · exact .inr (.inr ⟨c, v, q', hq, h⟩)

-- ── Preservation over the direct composition ─────────────────────────

/-- The local half of `preservation`: a local step changes the view by at
    most one bounded send or one receive, so it keeps the buffer invariant. -/
theorem localTr_gammaBufWf {prog : Program} {env : FnEnv} {s : LocalState} {l : LocalLabel}
    {s' : LocalState} (h : LocalTr env prog.capacity s l s')
    (hΓ : GammaBufWf prog prog.capacity s.view) : GammaBufWf prog prog.capacity s'.view := by
  rcases localTr_view_cases h with heq | ⟨c, v, q, hlk, hroom, hins⟩ | ⟨c, v, q', hlk, hins⟩
  · rw [heq]; exact hΓ
  · rw [hins]; exact gammaBufWf_send hΓ hlk hroom
  · rw [hins]; exact gammaBufWf_recv hΓ hlk

/-- So does a run of the llts. -/
theorem mtr_gammaBufWf {prog : Program} {env : FnEnv} {s s' : LocalState}
    {μs : List LocalLabel} (h : (localLTS env prog.capacity).MTr s μs s')
    (hΓ : GammaBufWf prog prog.capacity s.view) : GammaBufWf prog prog.capacity s'.view :=
  LTS.mtrInv_of_trInv (lts := localLTS env prog.capacity)
    (p := fun s => GammaBufWf prog prog.capacity s.view)
    (fun _ _ _ htr h => localTr_gammaBufWf htr h) _ _ _ h hΓ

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
      exact localTr_gammaBufWf h hinv.gamWf
  | @gSync c ch v ss' sr' gs hch hkind hΓ hne hready hs hr =>
      refine ⟨?_⟩
      show GammaBufWf prog prog.capacity sr'.view
      rw [hr.view_eq]
      exact hinv.gamWf

/-- All reachable configurations satisfy the invariant. -/
theorem invariants_reachable {prog : Program} {env : FnEnv} {gs₀ gs : GlobalState}
    (hinv₀  : Invariants prog prog.capacity gs₀)
    (hreach : Reachable MicroKit prog env gs₀ gs) :
    Invariants prog prog.capacity gs :=
  Reachable.invariant (fun _ _ _ h hi => preservation hi h) hreach hinv₀

end CoreFi
