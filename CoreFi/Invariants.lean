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

/-- (ΓBufWf): the buffer domain is exactly the async channels (so a buffered
    channel is async, and sync channels carry no buffer), and every async buffer
    respects its capacity. -/
def GammaBufWf (prog : Program) (N : ChanId → ℕ) (Γ : ChanState) : Prop :=
  (∀ c, (Γ.lookup c).isSome ↔ c ∈ prog.asyncChans) ∧
  (∀ c ∈ prog.asyncChans, Γ.qlen c ≤ N c)

/-- From the domain clause: a buffered channel is asynchronous. -/
theorem GammaBufWf.async_of_lookup {prog : Program} {N : ChanId → ℕ} {Γ : ChanState}
    {c : ChanId} {q : List Val} (hwf : GammaBufWf prog N Γ) (h : Γ.lookup c = some q) :
    c ∈ prog.asyncChans :=
  (hwf.1 c).mp (by rw [h]; rfl)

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

/-- Helper: domain (`isSome ↔ async`) is preserved by inserting at an async key. -/
private lemma dom_insert
    {prog : Program} {Γ : ChanState} {c : ChanId} {x : List Val}
    (hdom : ∀ c', (Γ.lookup c').isSome ↔ c' ∈ prog.asyncChans)
    (hasync : c ∈ prog.asyncChans) :
    ∀ c', ((Γ.insert c x).lookup c').isSome ↔ c' ∈ prog.asyncChans := by
  intro c'
  by_cases hcc : c' = c
  · subst hcc; rw [Finmap.lookup_insert]; simp [hasync]
  · rw [Finmap.lookup_insert_of_ne _ hcc]; exact hdom c'

/-- **Send**: inserting `q ++ [v]` when `c` has room preserves ΓBufWf. -/
theorem gammaBufWf_send
    {prog : Program} {N : ChanId → ℕ} {Γ : ChanState} {c : ChanId} {v : Val} {q : List Val}
    (hwf    : GammaBufWf prog N Γ)
    (hlook  : Γ.lookup c = some q)
    (hroom  : q.length < N c) :
    GammaBufWf prog N (Γ.insert c (q ++ [v])) := by
  obtain ⟨hDom, hCap⟩ := hwf
  have hasync : c ∈ prog.asyncChans := (hDom c).mp (by rw [hlook]; rfl)
  refine ⟨dom_insert hDom hasync, ?_⟩
  intro c' hc'
  by_cases hcc : c' = c
  · subst hcc; rw [qlen_insert_eq]
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · rw [qlen_insert_ne _ _ _ _ hcc]; exact hCap c' hc'

/-- **Loss**: `Γ` unchanged trivially preserves ΓBufWf. -/
theorem gammaBufWf_loss
    {prog : Program} {N : ChanId → ℕ} {Γ : ChanState}
    (hwf : GammaBufWf prog N Γ) :
    GammaBufWf prog N Γ := hwf

/-- **Recv**: inserting the tail `q'` (after dequeuing the head) preserves ΓBufWf. -/
theorem gammaBufWf_recv
    {prog : Program} {N : ChanId → ℕ} {Γ : ChanState} {c : ChanId} {v : Val} {q' : List Val}
    (hwf    : GammaBufWf prog N Γ)
    (hbuf   : Γ.lookup c = some (v :: q')) :
    GammaBufWf prog N (Γ.insert c q') := by
  obtain ⟨hDom, hCap⟩ := hwf
  have hasync : c ∈ prog.asyncChans := (hDom c).mp (by rw [hbuf]; rfl)
  refine ⟨dom_insert hDom hasync, ?_⟩
  intro c' hc'
  by_cases hcc : c' = c
  · subst hcc; rw [qlen_insert_eq]
    have hlen := hCap c' hasync
    simp only [ChanState.qlen, hbuf, Option.getD_some, List.length_cons] at hlen
    omega
  · rw [qlen_insert_ne _ _ _ _ hcc]; exact hCap c' hc'

end CoreFi
