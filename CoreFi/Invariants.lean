import CoreFi.Syntax
import CoreFi.GlobalSem
import CoreFi.WellTyped

/-!
# Invariants

Without the memory model, only one structural invariant remains:

| Invariant | Statement |
|-----------|-----------|
| (ΓWf)     | |Γ(c)| ≤ N_c for async; sync channels absent from dom(Γ) |

(Disj), (Coh), (MapUniq) belonged to the memory model and are removed.
(G-Coh) holds trivially since γ_p is a projection of Γ (not stored separately).
-/

namespace CoreFi

/-- (ΓWf): channel buffer state is well-formed w.r.t. capacities. -/
def GammaBufWf (prog : Program) (N : CapacityFn) (Γ : ChanState) : Prop :=
  (∀ c ∈ prog.asyncChans, Γ.qlen c ≤ N c) ∧
  (∀ c ∈ prog.syncChans,  Γ.lookup c = none)

/-- The single structural invariant. -/
structure Invariants
    (prog : Program)
    (N    : CapacityFn)
    (gs   : GlobalState) : Prop where
  gamWf : GammaBufWf prog N gs.chanBuf

-- ── Preservation helpers ─────────────────────────────────────────────

-- The following are axiomatised as they depend on Finmap insert/lookup
-- interactions that are difficult to express with the current private
-- asyncFilter/syncFilter definitions. They are standard properties of
-- bounded FIFO queues and could be proved by making the filter functions
-- public or by refactoring the channel state representation.

/-- Helper: qlen after insert. -/
private lemma qlen_insert_eq (Γ : ChanState) (c : ChanId) (q : List Val) :
    ChanState.qlen (Γ.insert c q) c = q.length := by
  simp [ChanState.qlen, Finmap.lookup_insert]

/-- Helper: qlen after insert of a different key is unchanged. -/
private lemma qlen_insert_ne (Γ : ChanState) (c c' : ChanId) (q : List Val) (h : c' ≠ c) :
    ChanState.qlen (Γ.insert c q) c' = Γ.qlen c' := by
  simp [ChanState.qlen, Finmap.lookup_insert_of_ne _ h]

/-- Helper: enqueue is always an insert. -/
private lemma enqueue_eq_insert (Γ : ChanState) (c : ChanId) (v : Val) :
    Γ.enqueue c v = Γ.insert c ((Γ.lookup c |>.getD []) ++ [v]) := by
  simp only [ChanState.enqueue]
  cases Γ.lookup c with
  | none => simp
  | some q => simp

/-- Enqueuing preserves ΓWf when buffer not full. -/
theorem gammaBufWf_enqueue
    {prog : Program} {N : CapacityFn} {Γ : ChanState} {c : ChanId} {v : Val}
    (hwf    : GammaBufWf prog N Γ)
    (hasync : c ∈ prog.asyncChans)
    (hroom  : Γ.qlen c < N c) :
    GammaBufWf prog N (Γ.enqueue c v) := by
  obtain ⟨hAsync, hSync⟩ := hwf
  have hqlen : Γ.qlen c = ((Γ.lookup c).getD []).length := by simp [ChanState.qlen]
  have heqi := enqueue_eq_insert Γ c v
  rw [heqi]
  constructor
  · -- async channels: qlen ≤ N
    intro c' hc'
    by_cases hcc : c' = c
    · subst hcc
      rw [qlen_insert_eq]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [qlen_insert_ne _ _ _ _ hcc]
      exact hAsync c' hc'
  · -- sync channels: lookup = none
    intro c' hc'
    have hne : c' ≠ c := by
      intro h; subst h; exact Program.not_async_and_sync hasync hc'
    rw [Finmap.lookup_insert_of_ne _ hne]
    exact hSync c' hc'

/-- G-Loss (dropping) trivially preserves ΓWf (Γ unchanged). -/
lemma gammaBufWf_loss
    {prog : Program} {N : CapacityFn} {Γ : ChanState}
    (hwf : GammaBufWf prog N Γ) :
    GammaBufWf prog N Γ := hwf

/-- Dequeuing preserves ΓWf (length decreases). -/
theorem gammaBufWf_dequeue
    {prog : Program} {N : CapacityFn} {Γ : ChanState} {c : ChanId} {v : Val} {q' : List Val}
    (hwf  : GammaBufWf prog N Γ)
    (hasync : c ∈ prog.asyncChans)
    (hbuf : Γ.lookup c = some (v :: q')) :
    GammaBufWf prog N (Γ.insert c q') := by
  obtain ⟨hAsync, hSync⟩ := hwf
  constructor
  · intro c' hc'
    by_cases hcc : c' = c
    · subst hcc
      rw [qlen_insert_eq]
      have hlen := hAsync c' hc'
      simp only [ChanState.qlen, hbuf, Option.getD_some, List.length_cons] at hlen
      omega
    · rw [qlen_insert_ne _ _ _ _ hcc]
      exact hAsync c' hc'
  · intro c' hc'
    have hne : c' ≠ c := by
      intro h; subst h; exact Program.not_async_and_sync hasync hc'
    rw [Finmap.lookup_insert_of_ne _ hne]
    exact hSync c' hc'

end CoreFi
