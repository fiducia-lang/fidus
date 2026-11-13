module

public import CoreFi.Glts

/-!
# Invariants

| Invariant   | Statement |
|-------------|-----------|
| (ΓBufWf)    | `|Γ(c)| ≤ N_c` for async channels; sync channels absent from `dom(Γ)` |

The buffer-capacity invariant, over `Finmap.insert` — the operation the
local rules use to update the view (`evtSend`: `γ.insert c (q ++ [v])`;
`evtRecv`: `γ.insert c q'`). Capacities come from the channel
declarations (`prog.capacity`); the lemmas are generic over `N : ChanId → ℕ`.

(G-Coh) holds by construction (γ_p is the projection of Γ, never stored — see
`Glts`).
-/

@[expose] public section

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

/-- A declared **sync** channel has no buffer entry: the domain clause says
    buffered ↔ async, and the declaration kind is unique. -/
theorem GammaBufWf.lookup_none_of_sync {prog : Program} {N : ChanId → ℕ}
    {Γ : ChanState} {c : ChanId} {ch : Chan} (hwf : GammaBufWf prog N Γ)
    (hch : prog.channels.lookup c = some ch) (hkind : ch.kind = .sync) :
    Γ.lookup c = none := by
  cases hlk : Γ.lookup c with
  | none => rfl
  | some q =>
      exact absurd (hwf.async_of_lookup hlk)
        (Program.not_mem_asyncChans_of_sync hch hkind)

/-- Kind from absence: a **declared** channel with no buffer entry is sync
    (the domain clause forces async channels to be buffered). -/
theorem GammaBufWf.sync_of_lookup_none {prog : Program} {N : ChanId → ℕ}
    {Γ : ChanState} {c : ChanId} {ch : Chan} (hwf : GammaBufWf prog N Γ)
    (hch : prog.channels.lookup c = some ch) (hnone : Γ.lookup c = none) :
    ch.kind = .sync := by
  cases hkind : ch.kind with
  | sync => rfl
  | async =>
      have hsome := (hwf.1 c).mpr (Program.mem_asyncChans_of_lookup hch hkind)
      rw [hnone] at hsome
      exact absurd hsome (by simp)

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

-- ── Preservation lemmas (the two buffer updates; Loss leaves Γ as is) ─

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
