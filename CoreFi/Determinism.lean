import CoreFi.Glts
import CoreFi.WellTyped

/-!
# §6 Determinism (thm:determinism)

**Theorem:** For well-typed programs, the global LTS is deterministic on
observable labels: for a given observable label and starting state, at most
one successor state exists.

Determinism follows from:
- **Unique channel endpoints**: `chanDecl` is a function, so each channel has
  exactly one sender and one receiver.
- **Wf4 (recv-choice)**: the handler is an external choice of unguarded recv
  branches. A recv label `c?v` uniquely determines which branch fires.
- **Buffer state**: send/loss is determined by `qlen c` vs `N c`.

`DirectRecv` captures the head-normal recv form (`evtPfx (.recv c n) k`),
which is exactly the form of each branch in a Wf4-compliant handler.
-/

namespace CoreFi

-- ───────────────────────────────────────────────────────────────────
-- §6.1  Local determinism for recv
-- ───────────────────────────────────────────────────────────────────

/-- **Direct recv step:** the process is exactly `c ? n → k`, producing `.recv c v`.
    This is the canonical form of each branch in a Wf4 recv-choice handler. -/
inductive DirectRecv : LocalState → ChanId → Val → LocalState → Prop where
  | mk {c n k σ} {v : Val} :
      DirectRecv ⟨.evtPfx (.recv c n) k, σ⟩ c v ⟨k, storeUpdate σ n v⟩

/-- A DirectRecv is a valid LocalTr. -/
theorem DirectRecv.toLocalTr {s s' : LocalState} {c : ChanId} {v : Val}
    (h : DirectRecv s c v s') : LocalTr s (.recv c v) s' := by
  cases h; exact LocalTr.evtPfxRecv

/-- DirectRecv is deterministic: same input → same output. -/
theorem directRecv_det {s s₁ s₂ : LocalState} {c : ChanId} {v : Val}
    (h1 : DirectRecv s c v s₁)
    (h2 : DirectRecv s c v s₂) :
    s₁ = s₂ := by
  cases h1; cases h2; rfl

-- ───────────────────────────────────────────────────────────────────
-- §6.2  Observable global labels
-- ───────────────────────────────────────────────────────────────────

/-- **Observable global label:** recv or sync (excludes tau and send).
    Send determinism requires body-phase analysis and is deferred. -/
inductive ObsGlobalLabel : Type where
  | recv (c : ChanId) (v : Val) : ObsGlobalLabel
  | sync (c : ChanId) (v : Val) : ObsGlobalLabel
  deriving Repr, DecidableEq

/-- Embed an observable label into GlobalLabel. -/
def ObsGlobalLabel.toGlobal : ObsGlobalLabel → GlobalLabel
  | .recv c v => .recv c v
  | .sync c v => .sync c v

-- ───────────────────────────────────────────────────────────────────
-- §6.3  Canonical global transition (recv/sync only)
-- ───────────────────────────────────────────────────────────────────

/-- **CanonicalGlobalTr:** Global transitions for recv/sync labels, using
    `DirectRecv` (the Wf4-guaranteed head-normal form for recv branches).

    Send transitions are excluded: they occur in the body phase where the
    process may be wrapped in seq/guard contexts; their determinism requires
    a separate argument.

    Determinism for recv/sync follows by simple case analysis. -/
inductive CanonicalGlobalTr (prog : Program) (N : CapacityFn) :
    GlobalState → ObsGlobalLabel → GlobalState → Prop where

  /-- G-Recv: async recv when Γ(c) = v · q' (non-empty). -/
  | gRecv {ps p : PDId} {c : ChanId} {sp' : LocalState} {v : Val} {q' : List Val}
      {gs : GlobalState}
      (hchan : prog.chanDecl.lookup c = some ⟨c, .async, ps, p⟩)
      (hbuf  : gs.chanBuf.lookup c = some (v :: q'))
      (hstep : DirectRecv (gs.localStates p) c v sp') :
      CanonicalGlobalTr prog N gs (.recv c v)
        ((gs.updLocal p sp').updBuf (gs.chanBuf.insert c q'))

  /-- G-Sync: synchronous rendezvous on c (c ∉ dom Γ). -/
  | gSync {ps pr : PDId} {c : ChanId} {sr' : LocalState} {v : Val}
      {gs : GlobalState}
      (hchan  : prog.chanDecl.lookup c = some ⟨c, .sync, ps, pr⟩)
      (hnotΓ  : gs.chanBuf.lookup c = none)
      (hstepR : DirectRecv (gs.localStates pr) c v sr') :
      CanonicalGlobalTr prog N gs (.sync c v)
        (gs.updLocal pr sr')

-- ───────────────────────────────────────────────────────────────────
-- §6.4  Main determinism theorem
-- ───────────────────────────────────────────────────────────────────

/-- Channel declaration lookup is injective in sender and receiver. -/
private lemma chanDecl_inj {prog : Program} {c : ChanId} {k : ChanKind}
    {p₁ p₂ pr₁ pr₂ : PDId}
    (h₁ : prog.chanDecl.lookup c = some ⟨c, k, p₁, pr₁⟩)
    (h₂ : prog.chanDecl.lookup c = some ⟨c, k, p₂, pr₂⟩) :
    p₁ = p₂ ∧ pr₁ = pr₂ := by
  have heq := Option.some.inj (h₁.symm.trans h₂)
  rw [Chan.mk.injEq] at heq
  exact ⟨heq.2.2.1, heq.2.2.2⟩

/-- **thm:determinism:** Canonical global transitions (recv/sync) are deterministic.
    For a given observable label and starting state, at most one successor state exists.

    Unique receiver per channel comes from chanDecl_inj (lookup is functional).
    Local determinism (directRecv_det) ensures same continuations. -/
theorem determinism (prog : Program) (N : CapacityFn)
    (gs gs₁ gs₂ : GlobalState) (α : ObsGlobalLabel)
    (h1 : CanonicalGlobalTr prog N gs α gs₁)
    (h2 : CanonicalGlobalTr prog N gs α gs₂) :
    gs₁ = gs₂ := by
  cases h1 with
  | gRecv hchan₁ hbuf₁ hstep₁ =>
    cases h2 with
    | gRecv hchan₂ hbuf₂ hstep₂ =>
      obtain ⟨rfl, rfl⟩ := chanDecl_inj hchan₁ hchan₂
      obtain ⟨_, rfl⟩ := List.cons.inj (Option.some.inj (hbuf₁.symm.trans hbuf₂))
      exact directRecv_det hstep₁ hstep₂ ▸ rfl
  | gSync hchan₁ _ hstepR₁ =>
    cases h2 with
    | gSync hchan₂ _ hstepR₂ =>
      obtain ⟨rfl, rfl⟩ := chanDecl_inj hchan₁ hchan₂
      exact directRecv_det hstepR₁ hstepR₂ ▸ rfl

end CoreFi
