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

-- ── Preservation lemmas (the two buffer updates; Loss leaves Γ as is) ─

/-- An async channel has a buffer, within its capacity. -/
theorem GammaBufWf.buffer {prog : Program} {N : ChanId → ℕ} {Γ : ChanState} {c : ChanId}
    (hwf : GammaBufWf prog N Γ) (hc : c ∈ prog.asyncChans) :
    ∃ q, Γ.lookup c = some q ∧ q.length ≤ N c := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp ((hwf.1 c).mpr hc)
  exact ⟨q, hq, by simpa [ChanState.qlen, hq] using hwf.2 c hc⟩

/-- A queue within capacity put at an async channel keeps the invariant: both
    buffer updates at once. -/
theorem GammaBufWf.insert {prog : Program} {N : ChanId → ℕ} {Γ : ChanState} {c : ChanId}
    {q : List Val} (hwf : GammaBufWf prog N Γ) (hc : c ∈ prog.asyncChans) (hq : q.length ≤ N c) :
    GammaBufWf prog N (Γ.insert c q) := by
  refine ⟨fun c' => ?_, fun c' hc' => ?_⟩ <;> by_cases h : c' = c
  · subst h; simp [hc]
  · rw [Finmap.lookup_insert_of_ne _ h]; exact hwf.1 c'
  · subst h; simpa [ChanState.qlen] using hq
  · simpa [ChanState.qlen, Finmap.lookup_insert_of_ne _ h] using hwf.2 c' hc'

/-- **Send**: inserting `q ++ [v]` when `c` has room preserves ΓBufWf. -/
theorem gammaBufWf_send
    {prog : Program} {N : ChanId → ℕ} {Γ : ChanState} {c : ChanId} {v : Val} {q : List Val}
    (hwf    : GammaBufWf prog N Γ)
    (hlook  : Γ.lookup c = some q)
    (hroom  : q.length < N c) :
    GammaBufWf prog N (Γ.insert c (q ++ [v])) :=
  hwf.insert (hwf.async_of_lookup hlook) (by simp; omega)

/-- **Recv**: inserting the tail `q'` (after dequeuing the head) preserves ΓBufWf. -/
theorem gammaBufWf_recv
    {prog : Program} {N : ChanId → ℕ} {Γ : ChanState} {c : ChanId} {v : Val} {q' : List Val}
    (hwf    : GammaBufWf prog N Γ)
    (hbuf   : Γ.lookup c = some (v :: q')) :
    GammaBufWf prog N (Γ.insert c q') :=
  hwf.insert (hwf.async_of_lookup hbuf) (by
    have := hwf.2 c (hwf.async_of_lookup hbuf)
    simp only [ChanState.qlen, hbuf, Option.getD_some, List.length_cons] at this
    omega)

end CoreFi
