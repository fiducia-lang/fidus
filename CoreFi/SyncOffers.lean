module

public import CoreFi.Llts

/-!
# G-Sync readiness offers — the low layer

**Layering.** This file holds the *bare* sync-readiness relations `SendOffer`
and `RecvOffer` together with their view-preservation lemmas (`view_eq`) and
the trivial `Skip` inversions — nothing else. It imports only `CoreFi.Llts`
so that `CoreFi/Glts.lean` (which sits *below* the metatheory modules in the
import graph) can consume the offers in its `GlobalTr.gSync` rule. Everything
that needs the metatheory — offer determinism from well-formedness and the
global sync determinism theorem — lives in `CoreFi/Metatheory/SyncDeterminismWf.lean`
and `CoreFi/Metatheory/DeterminismGlobal.lean`, which sit *above* `DeadlockFree`/`Glts`.

The paper's G-Sync rule fires the sync event `c.v` when the sender's term
offers `c!e` at its enabled frontier and the receiver's `protected` body
offers `c?x` (on MicroKit, its `protected` body, `Microkit/PPCall.lean`).
Sync channels have **no buffer entry** — they are `∉ dom(γ)` locally and
`∉ dom(Γ)` globally — so the llts rules `Send`/`Loss`/`Recv` (whose premises
demand `γ.lookup c = some q`) can never fire for them: sync events are locally
blocked by construction (`Llts.lean` header). Readiness is therefore a
*separate pair of structural relations* that mirror the llts's structural
descent (Guard-T, Ext*, Seq, Seq-Term, Rec) minus the buffer premises.
-/

@[expose] public section

namespace CoreFi

variable {env : FnEnv} {N : ChanId → ℕ}

-- ───────────────────────────────────────────────────────────────────
-- §1  The offer relations
-- ───────────────────────────────────────────────────────────────────

/-- Sender readiness: the term offers `c!e` at its enabled frontier; firing
    yields the continuation. `v = ⟦e⟧(σ,γ)`; the view is untouched (sync
    channels have no buffer). Constructors mirror `LocalTr`'s structural rules
    (Guard-T, Ext*, Seq, Seq-Term, Rec) minus the buffer premises. -/
inductive SendOffer (env : FnEnv) (N : ChanId → ℕ) :
    LocalState → ChanId → Val → LocalState → Prop where
  /-- The frontier itself: `c!e → k` offers `⟦e⟧(σ,γ)` on `c`; firing enters
      `k` with σ and γ untouched (the value travels in the rendezvous). -/
  | here {c : ChanId} {e : Expr} {k : Proc} {σ : LocalStore} {γ : ChanView} :
      SendOffer env N ⟨.evtPfx (.send c e) k, σ, γ⟩ c (e.eval σ γ) ⟨k, σ, γ⟩
  /-- Guard-T: a true guard exposes the body's offer. No label machinery —
      the guard is re-evaluated by the global rule's premise, not carried. -/
  | guardT {b : BExpr} {ρ : Proc} {σ : LocalStore} {γ : ChanView} {c v s'}
      (hb : b.eval σ γ = true) (h : SendOffer env N ⟨ρ, σ, γ⟩ c v s') :
      SendOffer env N ⟨.guard b ρ, σ, γ⟩ c v s'
  /-- ExtL: the left branch's offer resolves the choice. -/
  | extL {ρ₁ ρ₂ : Proc} {σ : LocalStore} {γ : ChanView} {c v s'}
      (h : SendOffer env N ⟨ρ₁, σ, γ⟩ c v s') :
      SendOffer env N ⟨.extChoice ρ₁ ρ₂, σ, γ⟩ c v s'
  /-- ExtR. -/
  | extR {ρ₁ ρ₂ : Proc} {σ : LocalStore} {γ : ChanView} {c v s'}
      (h : SendOffer env N ⟨ρ₂, σ, γ⟩ c v s') :
      SendOffer env N ⟨.extChoice ρ₁ ρ₂, σ, γ⟩ c v s'
  /-- Seq: an offer of the left component, continuation re-wrapped
      (mirrors `LocalTr.seqStep`'s target shape). -/
  | seqStep {ρ₁ ρ₁' ρ₂ : Proc} {σ σ' : LocalStore} {γ γ' : ChanView} {c v}
      (h : SendOffer env N ⟨ρ₁, σ, γ⟩ c v ⟨ρ₁', σ', γ'⟩) :
      SendOffer env N ⟨.seq ρ₁ ρ₂, σ, γ⟩ c v ⟨.seq ρ₁' ρ₂, σ', γ'⟩
  /-- Seq-Term: the left component has successfully finished; the right
      component's offer is exposed. -/
  | seqTerm {ρ₁ ρ₂ : Proc} {σ : LocalStore} {γ : ChanView} {c v s'}
      (hterm : terminated N σ γ ρ₁) (h : SendOffer env N ⟨ρ₂, σ, γ⟩ c v s') :
      SendOffer env N ⟨.seq ρ₁ ρ₂, σ, γ⟩ c v s'
  /-- Rec: the unfolded body's offer. -/
  | muUnfold {x : Var} {ρ : Proc} {σ : LocalStore} {γ : ChanView} {c v s'}
      (h : SendOffer env N ⟨substProc x (.mu x ρ) ρ, σ, γ⟩ c v s') :
      SendOffer env N ⟨.mu x ρ, σ, γ⟩ c v s'

/-- Receiver readiness: the term offers `c?x` at its enabled frontier. The
    value `v` is EXTERNAL — supplied by the rendezvous partner — so `here`
    accepts *any* `v`, binding it into the store; the view is untouched.
    Constructors are identical in shape to `SendOffer`'s. -/
inductive RecvOffer (env : FnEnv) (N : ChanId → ℕ) :
    LocalState → ChanId → Val → LocalState → Prop where
  /-- The frontier itself: `c?x → k` accepts any `v`, binding slot `x`. -/
  | here {c : ChanId} {x : ℕ} {k : Proc} {σ : LocalStore} {γ : ChanView}
      {v : Val} :
      RecvOffer env N ⟨.evtPfx (.recv c x) k, σ, γ⟩ c v
        ⟨k, storeUpdate σ x v, γ⟩
  /-- Guard-T. -/
  | guardT {b : BExpr} {ρ : Proc} {σ : LocalStore} {γ : ChanView} {c v s'}
      (hb : b.eval σ γ = true) (h : RecvOffer env N ⟨ρ, σ, γ⟩ c v s') :
      RecvOffer env N ⟨.guard b ρ, σ, γ⟩ c v s'
  /-- ExtL. -/
  | extL {ρ₁ ρ₂ : Proc} {σ : LocalStore} {γ : ChanView} {c v s'}
      (h : RecvOffer env N ⟨ρ₁, σ, γ⟩ c v s') :
      RecvOffer env N ⟨.extChoice ρ₁ ρ₂, σ, γ⟩ c v s'
  /-- ExtR. -/
  | extR {ρ₁ ρ₂ : Proc} {σ : LocalStore} {γ : ChanView} {c v s'}
      (h : RecvOffer env N ⟨ρ₂, σ, γ⟩ c v s') :
      RecvOffer env N ⟨.extChoice ρ₁ ρ₂, σ, γ⟩ c v s'
  /-- Seq. -/
  | seqStep {ρ₁ ρ₁' ρ₂ : Proc} {σ σ' : LocalStore} {γ γ' : ChanView} {c v}
      (h : RecvOffer env N ⟨ρ₁, σ, γ⟩ c v ⟨ρ₁', σ', γ'⟩) :
      RecvOffer env N ⟨.seq ρ₁ ρ₂, σ, γ⟩ c v ⟨.seq ρ₁' ρ₂, σ', γ'⟩
  /-- Seq-Term. -/
  | seqTerm {ρ₁ ρ₂ : Proc} {σ : LocalStore} {γ : ChanView} {c v s'}
      (hterm : terminated N σ γ ρ₁) (h : RecvOffer env N ⟨ρ₂, σ, γ⟩ c v s') :
      RecvOffer env N ⟨.seq ρ₁ ρ₂, σ, γ⟩ c v s'
  /-- Rec. -/
  | muUnfold {x : Var} {ρ : Proc} {σ : LocalStore} {γ : ChanView} {c v s'}
      (h : RecvOffer env N ⟨substProc x (.mu x ρ) ρ, σ, γ⟩ c v s') :
      RecvOffer env N ⟨.mu x ρ, σ, γ⟩ c v s'

-- ───────────────────────────────────────────────────────────────────
-- §2  View preservation and Skip inversion
-- ───────────────────────────────────────────────────────────────────

/-- Offers never touch the channel-buffer view: sync rendezvous is bufferless,
    so the fired continuation's γ is the source's. (With Γ unchanged by
    G-Sync, this makes preservation's `gSync` case trivial.) -/
theorem SendOffer.view_eq {s : LocalState} {c : ChanId} {v : Val}
    {s' : LocalState} (h : SendOffer env N s c v s') : s'.view = s.view := by
  induction h with
  | here => rfl
  | guardT _ _ ih => exact ih
  | extL _ ih => exact ih
  | extR _ ih => exact ih
  | seqStep _ ih => exact ih
  | seqTerm _ _ ih => exact ih
  | muUnfold _ ih => exact ih

/-- `RecvOffer` analogue of `SendOffer.view_eq`: the received value goes to
    the store, never the view. -/
theorem RecvOffer.view_eq {s : LocalState} {c : ChanId} {v : Val}
    {s' : LocalState} (h : RecvOffer env N s c v s') : s'.view = s.view := by
  induction h with
  | here => rfl
  | guardT _ _ ih => exact ih
  | extL _ ih => exact ih
  | extR _ ih => exact ih
  | seqStep _ ih => exact ih
  | seqTerm _ _ ih => exact ih
  | muUnfold _ ih => exact ih

/-- `Skip` makes no send offer (no constructor applies) — the offer analogue
    of `skip_no_localTr`, feeding the `UndeclaredSkip` routing argument. -/
theorem skip_no_sendOffer {σ : LocalStore} {γ : ChanView} {c : ChanId}
    {v : Val} {s' : LocalState}
    (h : SendOffer env N ⟨.skip, σ, γ⟩ c v s') : False := by
  cases h

/-- `Skip` makes no recv offer. -/
theorem skip_no_recvOffer {σ : LocalStore} {γ : ChanView} {c : ChanId}
    {v : Val} {s' : LocalState}
    (h : RecvOffer env N ⟨.skip, σ, γ⟩ c v s') : False := by
  cases h


-- ───────────────────────────────────────────────────────────────────
-- §3  Offers, generically
-- ───────────────────────────────────────────────────────────────────

/-- An offer of an event the global level takes, generically: `fire evt σ γ σ'`
    says the prefix `evt` is offered from `(σ, γ)` and leaves the store `σ'`.
    The rules are `SendOffer`'s and `RecvOffer`'s, which are its instances
    (`SendOffer.toEvtOffer`, `RecvOffer.toEvtOffer`); results about the graph's
    offers are proved once, for every `fire`. -/
inductive EvtOffer (N : ChanId → ℕ) (fire : Evt → LocalStore → ChanView → LocalStore → Prop) :
    LocalState → LocalState → Prop where
  | here {evt : Evt} {k : Proc} {σ σ' : LocalStore} {γ : ChanView} (hf : fire evt σ γ σ') :
      EvtOffer N fire ⟨.evtPfx evt k, σ, γ⟩ ⟨k, σ', γ⟩
  | guardT {b : BExpr} {ρ : Proc} {σ : LocalStore} {γ : ChanView} {s'}
      (hb : b.eval σ γ = true) (h : EvtOffer N fire ⟨ρ, σ, γ⟩ s') :
      EvtOffer N fire ⟨.guard b ρ, σ, γ⟩ s'
  | extL {ρ₁ ρ₂ : Proc} {σ : LocalStore} {γ : ChanView} {s'}
      (h : EvtOffer N fire ⟨ρ₁, σ, γ⟩ s') : EvtOffer N fire ⟨.extChoice ρ₁ ρ₂, σ, γ⟩ s'
  | extR {ρ₁ ρ₂ : Proc} {σ : LocalStore} {γ : ChanView} {s'}
      (h : EvtOffer N fire ⟨ρ₂, σ, γ⟩ s') : EvtOffer N fire ⟨.extChoice ρ₁ ρ₂, σ, γ⟩ s'
  | seqStep {ρ₁ ρ₁' ρ₂ : Proc} {σ σ' : LocalStore} {γ γ' : ChanView}
      (h : EvtOffer N fire ⟨ρ₁, σ, γ⟩ ⟨ρ₁', σ', γ'⟩) :
      EvtOffer N fire ⟨.seq ρ₁ ρ₂, σ, γ⟩ ⟨.seq ρ₁' ρ₂, σ', γ'⟩
  | seqTerm {ρ₁ ρ₂ : Proc} {σ : LocalStore} {γ : ChanView} {s'}
      (hterm : terminated N σ γ ρ₁) (h : EvtOffer N fire ⟨ρ₂, σ, γ⟩ s') :
      EvtOffer N fire ⟨.seq ρ₁ ρ₂, σ, γ⟩ s'
  | muUnfold {x : Var} {ρ : Proc} {σ : LocalStore} {γ : ChanView} {s'}
      (h : EvtOffer N fire ⟨substProc x (.mu x ρ) ρ, σ, γ⟩ s') :
      EvtOffer N fire ⟨.mu x ρ, σ, γ⟩ s'

/-- Offering `c!e` sends `⟦e⟧`, store untouched. -/
def sendFire (c : ChanId) (v : Val) : Evt → LocalStore → ChanView → LocalStore → Prop :=
  fun evt σ γ σ' => ∃ ex, evt = .send c ex ∧ v = ex.eval σ γ ∧ σ' = σ

/-- Offering `c?x` takes `v` into slot `x`. -/
def recvFire (c : ChanId) (v : Val) : Evt → LocalStore → ChanView → LocalStore → Prop :=
  fun evt σ _ σ' => ∃ x, evt = .recv c x ∧ σ' = storeUpdate σ x v

theorem SendOffer.toEvtOffer {s s' : LocalState} {c : ChanId} {v : Val}
    (h : SendOffer env N s c v s') : EvtOffer N (sendFire c v) s s' := by
  induction h with
  | here => exact .here ⟨_, rfl, rfl, rfl⟩
  | guardT hb _ ih => exact .guardT hb ih
  | extL _ ih => exact .extL ih
  | extR _ ih => exact .extR ih
  | seqStep _ ih => exact .seqStep ih
  | seqTerm hterm _ ih => exact .seqTerm hterm ih
  | muUnfold _ ih => exact .muUnfold ih

theorem EvtOffer.toSendOffer {s s' : LocalState} {c : ChanId} {v : Val}
    (h : EvtOffer N (sendFire c v) s s') : SendOffer env N s c v s' := by
  induction h with
  | here hf => obtain ⟨ex, rfl, rfl, rfl⟩ := hf; exact .here
  | guardT hb _ ih => exact .guardT hb ih
  | extL _ ih => exact .extL ih
  | extR _ ih => exact .extR ih
  | seqStep _ ih => exact .seqStep ih
  | seqTerm hterm _ ih => exact .seqTerm hterm ih
  | muUnfold _ ih => exact .muUnfold ih

theorem RecvOffer.toEvtOffer {s s' : LocalState} {c : ChanId} {v : Val}
    (h : RecvOffer env N s c v s') : EvtOffer N (recvFire c v) s s' := by
  induction h with
  | here => exact .here ⟨_, rfl, rfl⟩
  | guardT hb _ ih => exact .guardT hb ih
  | extL _ ih => exact .extL ih
  | extR _ ih => exact .extR ih
  | seqStep _ ih => exact .seqStep ih
  | seqTerm hterm _ ih => exact .seqTerm hterm ih
  | muUnfold _ ih => exact .muUnfold ih

theorem EvtOffer.toRecvOffer {s s' : LocalState} {c : ChanId} {v : Val}
    (h : EvtOffer N (recvFire c v) s s') : RecvOffer env N s c v s' := by
  induction h with
  | here hf => obtain ⟨x, rfl, rfl⟩ := hf; exact .here
  | guardT hb _ ih => exact .guardT hb ih
  | extL _ ih => exact .extL ih
  | extR _ ih => exact .extR ih
  | seqStep _ ih => exact .seqStep ih
  | seqTerm hterm _ ih => exact .seqTerm hterm ih
  | muUnfold _ ih => exact .muUnfold ih

/-- An offer leaves the view untouched. -/
theorem EvtOffer.view_eq {fire} {s s' : LocalState} (h : EvtOffer N fire s s') :
    s'.view = s.view := by
  induction h with
  | here => rfl
  | guardT _ _ ih | extL _ ih | extR _ ih | seqTerm _ _ ih | muUnfold _ ih => exact ih
  | seqStep _ ih => exact ih

end CoreFi
