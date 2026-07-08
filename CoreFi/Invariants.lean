import CoreFi.Glts

/-!
# Invariants

| Invariant   | Statement |
|-------------|-----------|
| (ΓBufWf)    | `|Γ(c)| ≤ N_c` for async channels; sync channels absent from `dom(Γ)` |

The buffer-capacity invariant, re-expressed over `Finmap.insert` — the operation
the reconstructed local rules use to update the view (`evtSend`: `γ.insert c
(q ++ [v])`; `evtRecv`: `γ.insert c q'`). Capacities come from the channel
declarations (`prog.capacity`); the lemmas are generic over `N : ChanId → ℕ`.

(G-Coh) holds by construction (γ_p is the projection of Γ, never stored — see
`Glts`).
-/

namespace CoreFi

/-- Queue length of channel `c` in `Γ`. -/
def ChanState.qlen (Γ : ChanState) (c : ChanId) : ℕ :=
  ((Γ.lookup c).getD []).length

/-- (ΓBufWf): every async buffer respects its capacity, and sync channels carry
    no buffer. -/
def GammaBufWf (prog : Program) (N : ChanId → ℕ) (Γ : ChanState) : Prop :=
  (∀ c ∈ prog.asyncChans, Γ.qlen c ≤ N c) ∧
  (∀ c ∈ prog.syncChans,  Γ.lookup c = none)

/-- The structural invariant of a global configuration. -/
structure Invariants (prog : Program) (N : ChanId → ℕ) (gs : GlobalState) : Prop where
  gamWf : GammaBufWf prog N gs.chan

-- ── Finmap helpers ───────────────────────────────────────────────────

private lemma qlen_insert_eq (Γ : ChanState) (c : ChanId) (q : List Val) :
    ChanState.qlen (Γ.insert c q) c = q.length := by
  simp [ChanState.qlen, Finmap.lookup_insert]

private lemma qlen_insert_ne (Γ : ChanState) (c c' : ChanId) (q : List Val) (h : c' ≠ c) :
    ChanState.qlen (Γ.insert c q) c' = Γ.qlen c' := by
  simp [ChanState.qlen, Finmap.lookup_insert_of_ne _ h]

-- ── Preservation lemmas (the three buffer updates) ───────────────────

/-- **Send**: inserting `q ++ [v]` when `c` has room preserves ΓBufWf. -/
theorem gammaBufWf_send
    {prog : Program} {N : ChanId → ℕ} {Γ : ChanState} {c : ChanId} {v : Val} {q : List Val}
    (hwf    : GammaBufWf prog N Γ)
    (hasync : c ∈ prog.asyncChans)
    (hlook  : Γ.lookup c = some q)
    (hroom  : q.length < N c) :
    GammaBufWf prog N (Γ.insert c (q ++ [v])) := by
  obtain ⟨hAsync, hSync⟩ := hwf
  refine ⟨?_, ?_⟩
  · intro c' hc'
    by_cases hcc : c' = c
    · subst hcc; rw [qlen_insert_eq]; simp only [List.length_append, List.length_cons,
        List.length_nil]; omega
    · rw [qlen_insert_ne _ _ _ _ hcc]; exact hAsync c' hc'
  · intro c' hc'
    have hne : c' ≠ c := fun h => by subst h; exact Program.not_async_and_sync hasync hc'
    rw [Finmap.lookup_insert_of_ne _ hne]; exact hSync c' hc'

/-- **Loss**: `Γ` unchanged trivially preserves ΓBufWf. -/
theorem gammaBufWf_loss
    {prog : Program} {N : ChanId → ℕ} {Γ : ChanState}
    (hwf : GammaBufWf prog N Γ) :
    GammaBufWf prog N Γ := hwf

/-- **Recv**: inserting the tail `q'` (after dequeuing the head) preserves ΓBufWf. -/
theorem gammaBufWf_recv
    {prog : Program} {N : ChanId → ℕ} {Γ : ChanState} {c : ChanId} {v : Val} {q' : List Val}
    (hwf    : GammaBufWf prog N Γ)
    (hasync : c ∈ prog.asyncChans)
    (hbuf   : Γ.lookup c = some (v :: q')) :
    GammaBufWf prog N (Γ.insert c q') := by
  obtain ⟨hAsync, hSync⟩ := hwf
  refine ⟨?_, ?_⟩
  · intro c' hc'
    by_cases hcc : c' = c
    · subst hcc
      rw [qlen_insert_eq]
      have hlen := hAsync c' hc'
      simp only [ChanState.qlen, hbuf, Option.getD_some, List.length_cons] at hlen
      omega
    · rw [qlen_insert_ne _ _ _ _ hcc]; exact hAsync c' hc'
  · intro c' hc'
    have hne : c' ≠ c := fun h => by subst h; exact Program.not_async_and_sync hasync hc'
    rw [Finmap.lookup_insert_of_ne _ hne]; exact hSync c' hc'

end CoreFi
