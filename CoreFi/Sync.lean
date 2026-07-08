import CoreFi.Determinism
import CoreFi.DeadlockFree

/-!
# G-Sync, local half: synchronous readiness offers (issue #18)

The paper's G-Sync rule fires a synchronous rendezvous `c.v` when the sender's
term offers `c!e` at its enabled frontier and the receiver's offers `c?x`.
Sync channels have **no buffer entry** — they are `∉ dom(γ)` locally and
`∉ dom(Γ)` globally — so the llts rules `Send`/`Loss`/`Recv` (whose premises
demand `γ.lookup c = some q`) can never fire for them: sync events are locally
blocked by construction (`Llts.lean` header). Readiness must therefore be a
*separate pair of structural relations*, `SendOffer` and `RecvOffer`, that
mirror the llts's structural descent (Guard-T, Ext*, Seq, Seq-Term, Rec)
minus the buffer premises. `RecvOffer` is the productive generalisation of
`waitsOn` (`DeadlockFree.lean`): where `waitsOn` merely records that a receive
on `c` sits at the enabled frontier, `RecvOffer` also produces the fired
continuation (and, being value-passing, binds the externally supplied value).

## Design notes (read me — decisions and open tensions)

### (a) The Ext-Default / sync tension — flagged, NOT resolved here

`Ext-Default`'s negative premises are `¬ canStep` — *local* enabledness. A
sync-send (or sync-recv) branch never `canStep`s locally, even when a
rendezvous partner **is** ready globally: `canStep` of an event prefix on `c`
requires `γ.lookup c = some …`, false for sync channels. Consequently a
default escape can fire while a partner stands ready — and, dually,
`terminated` (which stipulates `¬ canStep` of the branches) can hold of a
default choice one of whose branches is *offering* a sync event. Whether that
is the intended semantics (default = "nothing **locally** enabled", the
MicroKit reading) or wants a Wf restriction (no sync events under default
choices) is a **paper decision** — it is flagged here, not resolved. The
mechanised consequence: an offer does **not** imply `canStep`, so
`Determinism.lean`'s trick of killing branch-vs-default clashes via
`canStep_of_localTr` is unavailable, and `SyncBranchDisjoint` must carry
explicit clauses for them (see below). Likewise `terminated_no_localTr` has no
hypothesis-free offer analogue: `terminated_no_sendOffer`/`_no_recvOffer`
genuinely need the discipline.

### (b) The global G-Sync rule is deferred (integration step)

The full rule — both endpoints' offers + `c ∉ dom Γ` + sync-kind side
condition + label `GlobalLabel.sync c v` + the two-endpoint state update
leaving `Γ` unchanged — is the integration step, deferred until the concurrent
determinism branch (`DeterminismGlobal.lean` / `DeadlockFree.lean` edits)
lands. No `GlobalTr.gSync` constructor is added here.

### (c) What the integration will need from this file

* `SendOffer.view_eq` / `RecvOffer.view_eq` — offers leave γ untouched, so
  with Γ unchanged by G-Sync, preservation's `gSync` case is trivial
  (`ΓBufWf` and G-Coh carry over verbatim).
* `SendOffer.mentionsSend` / `RecvOffer.mentionsRecv` — routing: an offering
  endpoint syntactically mentions the channel, feeding `ChanUsageWf` /
  `MentionsBounded` exactly as `waitsOn_mentionsRecv` does today.
* `RecvOffer.waitsOn` — a recv offer is a `waitsOn` witness, connecting sync
  readiness to the deadlock-freedom vocabulary.
* `sendOffer_det` / `recvOffer_det` — per-channel offer determinism, the
  local ingredient of global sync determinism (the `.sync c v` case of the
  glts determinism theorem).

## `SyncBranchDisjoint` — clause-by-clause rationale

Shaped like `BranchDisjointProc` (`Determinism.lean`), but over offers, and
with **more** clauses at `extChoiceDefault` because offers do not imply
`canStep` (note (a)):

1. **extChoice, send/send and recv/recv cross-side**: the two sides never
   offer the *same channel* (any values, any state). Mirrors
   `BranchDisjointProc`'s same-label clause; without it `ExtL`/`ExtR` offer
   derivations from the two sides would clash.
2. **extChoiceDefault, branch-vs-branch**: same as 1 for `ρ₁` vs `ρ₂`
   (`ExtDefault-L` vs `ExtDefault-R`).
3. **extChoiceDefault, branch-vs-default offers**: a branch and the default
   never offer the same channel. In `Determinism.lean` this clause is
   *redundant* — an actual branch step witnesses `canStep`, contradicting
   `Ext-Default`'s negative premises. For offers there is no such witness
   (sync offers are locally blocked), so `ExtDefault-L/R`-vs-`Ext-Default`
   offer clashes must be excluded by fiat.
4. **extChoiceDefault, branch-offer-vs-terminated-default**: when the default
   is `terminated`, the branches offer nothing (on any channel). This is what
   makes a terminated term offer-free (`terminated_no_sendOffer`), which in
   turn kills the `Seq`-vs-`Seq-Term` offer clash — without it,
   `ρ₁ ; ρ₂` with `ρ₁ = (c!e→P □ …) default Skip` (terminated *and* offering,
   by note (a)) would offer `c` through both `Seq` and `Seq-Term`. Note the
   paper's ubiquitous `default Skip` idiom makes this clause read: *branches
   of a `default Skip` choice carry no sync events* — precisely the candidate
   Wf restriction of note (a).

`SyncBranchHeaded` mirrors `BranchHeaded` but additionally requires the
**default** branch to be `headed`: unlike `Determinism.lean` (where the
default never participates in disjointness comparisons), clauses 3–4 compare
offers *of the default*, so μ-unfolding must not change them — the `default X`
else-continue idiom is admissible only through clause 4's vacuity (a bare
`rvar` default is excluded from the headed discipline). `recGuarded` is
threaded separately, exactly as in `local_det`.
-/

namespace CoreFi

variable {env : FnEnv} {N : ChanId → ℕ}

-- ───────────────────────────────────────────────────────────────────
-- §1  The offer relations
-- ───────────────────────────────────────────────────────────────────

/-- Sender readiness: the term offers `c!e` at its enabled frontier; firing
    yields the continuation. `v = ⟦e⟧(σ,γ)`; the view is untouched (sync
    channels have no buffer). Constructors mirror `LocalTr`'s structural rules
    (Guard-T, Ext*, Ext-Default with the same stratified negative premises,
    Seq, Seq-Term, Rec) minus the buffer premises — see the module header. -/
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
  /-- ExtDefault-L: an offering left branch resolves a default choice. -/
  | extDefaultL {ρ₁ ρ₂ ρ_d : Proc} {σ : LocalStore} {γ : ChanView} {c v s'}
      (h : SendOffer env N ⟨ρ₁, σ, γ⟩ c v s') :
      SendOffer env N ⟨.extChoiceDefault ρ₁ ρ₂ ρ_d, σ, γ⟩ c v s'
  /-- ExtDefault-R. -/
  | extDefaultR {ρ₁ ρ₂ ρ_d : Proc} {σ : LocalStore} {γ : ChanView} {c v s'}
      (h : SendOffer env N ⟨ρ₂, σ, γ⟩ c v s') :
      SendOffer env N ⟨.extChoiceDefault ρ₁ ρ₂ ρ_d, σ, γ⟩ c v s'
  /-- Ext-Default: with both branches stuck (same stratified negative premises
      as `LocalTr.extDefault`), the default's offer is exposed. NB an offer
      does *not* witness `canStep` (module header, note (a)): a stuck branch
      may itself be offering — hence `SyncBranchDisjoint`'s clauses 3–4. -/
  | extDefault {ρ₁ ρ₂ ρ_d : Proc} {σ : LocalStore} {γ : ChanView} {c v s'}
      (h₁ : ¬ canStep N σ γ ρ₁) (h₂ : ¬ canStep N σ γ ρ₂)
      (hd : SendOffer env N ⟨ρ_d, σ, γ⟩ c v s') :
      SendOffer env N ⟨.extChoiceDefault ρ₁ ρ₂ ρ_d, σ, γ⟩ c v s'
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
  /-- ExtDefault-L. -/
  | extDefaultL {ρ₁ ρ₂ ρ_d : Proc} {σ : LocalStore} {γ : ChanView} {c v s'}
      (h : RecvOffer env N ⟨ρ₁, σ, γ⟩ c v s') :
      RecvOffer env N ⟨.extChoiceDefault ρ₁ ρ₂ ρ_d, σ, γ⟩ c v s'
  /-- ExtDefault-R. -/
  | extDefaultR {ρ₁ ρ₂ ρ_d : Proc} {σ : LocalStore} {γ : ChanView} {c v s'}
      (h : RecvOffer env N ⟨ρ₂, σ, γ⟩ c v s') :
      RecvOffer env N ⟨.extChoiceDefault ρ₁ ρ₂ ρ_d, σ, γ⟩ c v s'
  /-- Ext-Default (same stratified negative premises as `LocalTr.extDefault`). -/
  | extDefault {ρ₁ ρ₂ ρ_d : Proc} {σ : LocalStore} {γ : ChanView} {c v s'}
      (h₁ : ¬ canStep N σ γ ρ₁) (h₂ : ¬ canStep N σ γ ρ₂)
      (hd : RecvOffer env N ⟨ρ_d, σ, γ⟩ c v s') :
      RecvOffer env N ⟨.extChoiceDefault ρ₁ ρ₂ ρ_d, σ, γ⟩ c v s'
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
-- §2  Basic lemmas: view preservation, mentions, waitsOn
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
  | extDefaultL _ ih => exact ih
  | extDefaultR _ ih => exact ih
  | extDefault _ _ _ ih => exact ih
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
  | extDefaultL _ ih => exact ih
  | extDefaultR _ ih => exact ih
  | extDefault _ _ _ ih => exact ih
  | seqStep _ ih => exact ih
  | seqTerm _ _ ih => exact ih
  | muUnfold _ ih => exact ih

/-- An offering sender syntactically mentions a send on `c` — routing input
    for `ChanUsageWf`/`MentionsBounded` at the integration step. -/
theorem SendOffer.mentionsSend {s : LocalState} {c : ChanId} {v : Val}
    {s' : LocalState} (h : SendOffer env N s c v s') :
    CoreFi.mentionsSend c s.proc := by
  induction h with
  | here => exact Or.inl rfl
  | guardT _ _ ih => exact ih
  | extL _ ih => exact Or.inl ih
  | extR _ ih => exact Or.inr ih
  | extDefaultL _ ih => exact Or.inl ih
  | extDefaultR _ ih => exact Or.inr (Or.inl ih)
  | extDefault _ _ _ ih => exact Or.inr (Or.inr ih)
  | seqStep _ ih => exact Or.inl ih
  | seqTerm _ _ ih => exact Or.inr ih
  | muUnfold _ ih =>
      rcases mentions_substProc _ ih with h' | h'
      · exact h'
      · exact h'

/-- An offering receiver syntactically mentions a receive on `c`. -/
theorem RecvOffer.mentionsRecv {s : LocalState} {c : ChanId} {v : Val}
    {s' : LocalState} (h : RecvOffer env N s c v s') :
    CoreFi.mentionsRecv c s.proc := by
  induction h with
  | here => exact Or.inl rfl
  | guardT _ _ ih => exact ih
  | extL _ ih => exact Or.inl ih
  | extR _ ih => exact Or.inr ih
  | extDefaultL _ ih => exact Or.inl ih
  | extDefaultR _ ih => exact Or.inr (Or.inl ih)
  | extDefault _ _ _ ih => exact Or.inr (Or.inr ih)
  | seqStep _ ih => exact Or.inl ih
  | seqTerm _ _ ih => exact Or.inr ih
  | muUnfold _ ih =>
      rcases mentions_substProc _ ih with h' | h'
      · exact h'
      · exact h'

/-- Under `recGuarded`, substituting a recursion variable does not change
    `waitsOn`: like `canStep`/`terminated` (`canStep_terminated_subst`), it
    inspects only the shallow structure — stopping at event prefixes and never
    unfolding `mu` — and guardedness bans shallow `rvar`s. Needed to fold a
    recv offer of the unfolded body back onto the `mu`-term. -/
theorem waitsOn_subst {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView}
    {x : Var} {ρsub : Proc} {c : ChanId} :
    ∀ ρ : Proc, ρ.recGuarded →
      waitsOn N σ γ (substProc x ρsub ρ) c = waitsOn N σ γ ρ c
  | .skip, _ => rfl
  | .div, _ => rfl
  | .rvar _, hg => hg.elim
  | .evtPfx e _, _ => by cases e <;> rfl
  | .guard b ρ, hg => by
      show (b.eval σ γ = true ∧ waitsOn N σ γ (substProc x ρsub ρ) c)
        = (b.eval σ γ = true ∧ waitsOn N σ γ ρ c)
      rw [waitsOn_subst ρ hg]
  | .extChoice ρ₁ ρ₂, hg => by
      show (waitsOn N σ γ (substProc x ρsub ρ₁) c
          ∨ waitsOn N σ γ (substProc x ρsub ρ₂) c)
        = (waitsOn N σ γ ρ₁ c ∨ waitsOn N σ γ ρ₂ c)
      rw [waitsOn_subst ρ₁ hg.1, waitsOn_subst ρ₂ hg.2]
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, hg => by
      show (waitsOn N σ γ (substProc x ρsub ρ₁) c
          ∨ waitsOn N σ γ (substProc x ρsub ρ₂) c
          ∨ waitsOn N σ γ (substProc x ρsub ρ_d) c)
        = (waitsOn N σ γ ρ₁ c ∨ waitsOn N σ γ ρ₂ c ∨ waitsOn N σ γ ρ_d c)
      rw [waitsOn_subst ρ₁ hg.1, waitsOn_subst ρ₂ hg.2.1,
        waitsOn_subst ρ_d hg.2.2]
  | .seq ρ₁ ρ₂, hg => by
      show (waitsOn N σ γ (substProc x ρsub ρ₁) c
          ∨ (terminated N σ γ (substProc x ρsub ρ₁)
             ∧ waitsOn N σ γ (substProc x ρsub ρ₂) c))
        = (waitsOn N σ γ ρ₁ c ∨ (terminated N σ γ ρ₁ ∧ waitsOn N σ γ ρ₂ c))
      rw [waitsOn_subst ρ₁ hg.1, waitsOn_subst ρ₂ hg.2, terminated_subst hg.1]
  | .mu y ρ, hg => by
      by_cases hxy : x == y
      · simp only [substProc, if_pos hxy]
      · show waitsOn N σ γ (substProc x ρsub (.mu y ρ)) c
          = waitsOn N σ γ (.mu y ρ) c
        rw [substProc, if_neg hxy]
        show waitsOn N σ γ (substProc x ρsub ρ) c = waitsOn N σ γ ρ c
        exact waitsOn_subst ρ hg

/-- A recv offer is a `waitsOn` witness: `RecvOffer`'s descent matches
    `waitsOn`'s (guards true, seq-left terminated, mu). `recGuarded` funds the
    μ-unfold case (`waitsOn_subst`), exactly as in `canStep_of_localTr`. -/
theorem RecvOffer.waitsOn {s : LocalState} {c : ChanId} {v : Val}
    {s' : LocalState} (h : RecvOffer env N s c v s') :
    s.proc.recGuarded → CoreFi.waitsOn N s.store s.view s.proc c := by
  induction h with
  | here => intro _; rfl
  | guardT hb _ ih => intro hg; exact ⟨hb, ih hg⟩
  | extL _ ih => intro hg; exact Or.inl (ih hg.1)
  | extR _ ih => intro hg; exact Or.inr (ih hg.2)
  | extDefaultL _ ih => intro hg; exact Or.inl (ih hg.1)
  | extDefaultR _ ih => intro hg; exact Or.inr (Or.inl (ih hg.2.1))
  | extDefault _ _ _ ih => intro hg; exact Or.inr (Or.inr (ih hg.2.2))
  | seqStep _ ih => intro hg; exact Or.inl (ih hg.1)
  | seqTerm hterm _ ih => intro hg; exact Or.inr ⟨hterm, ih hg.2⟩
  | @muUnfold x ρ σ γ c v s' _ ih =>
      intro hg
      have hg' : ρ.recGuarded := hg
      have h' := ih (recGuarded_subst ρ hg')
      rwa [waitsOn_subst ρ hg'] at h'

-- ───────────────────────────────────────────────────────────────────
-- §3  The sync branch discipline
-- ───────────────────────────────────────────────────────────────────

/-- `SyncBranchDisjoint env N ρ`: at every choice node of `ρ`, no two "sides"
    offer the *same channel* from the same `(σ, γ)`. Shaped like
    `BranchDisjointProc` (Determinism.lean), but over offers, with the extra
    `extChoiceDefault` clauses forced by "offers do not imply `canStep`" —
    see the module header's clause-by-clause rationale (clauses 1–4). -/
def SyncBranchDisjoint (env : FnEnv) (N : ChanId → ℕ) : Proc → Prop
  | .skip | .div | .rvar _ => True
  | .seq ρ₁ ρ₂ => SyncBranchDisjoint env N ρ₁ ∧ SyncBranchDisjoint env N ρ₂
  | .evtPfx _ k => SyncBranchDisjoint env N k
  | .guard _ ρ => SyncBranchDisjoint env N ρ
  | .mu _ ρ => SyncBranchDisjoint env N ρ
  | .extChoice ρ₁ ρ₂ =>
      SyncBranchDisjoint env N ρ₁ ∧ SyncBranchDisjoint env N ρ₂ ∧
      -- Clause 1: the two sides never offer the same channel.
      (∀ σ γ c v₁ v₂ s₁ s₂, SendOffer env N ⟨ρ₁, σ, γ⟩ c v₁ s₁ →
        SendOffer env N ⟨ρ₂, σ, γ⟩ c v₂ s₂ → False) ∧
      (∀ σ γ c v₁ v₂ s₁ s₂, RecvOffer env N ⟨ρ₁, σ, γ⟩ c v₁ s₁ →
        RecvOffer env N ⟨ρ₂, σ, γ⟩ c v₂ s₂ → False)
  | .extChoiceDefault ρ₁ ρ₂ ρ_d =>
      SyncBranchDisjoint env N ρ₁ ∧ SyncBranchDisjoint env N ρ₂ ∧
      SyncBranchDisjoint env N ρ_d ∧
      -- Clause 2: branch-vs-branch (as in plain choice).
      (∀ σ γ c v₁ v₂ s₁ s₂, SendOffer env N ⟨ρ₁, σ, γ⟩ c v₁ s₁ →
        SendOffer env N ⟨ρ₂, σ, γ⟩ c v₂ s₂ → False) ∧
      (∀ σ γ c v₁ v₂ s₁ s₂, RecvOffer env N ⟨ρ₁, σ, γ⟩ c v₁ s₁ →
        RecvOffer env N ⟨ρ₂, σ, γ⟩ c v₂ s₂ → False) ∧
      -- Clause 3: branch-vs-default. NOT redundant for offers: a stuck branch
      -- can offer, so ExtDefault-L/R-vs-Ext-Default clashes are real.
      (∀ σ γ c v₁ v₂ s₁ s₂, SendOffer env N ⟨ρ₁, σ, γ⟩ c v₁ s₁ →
        SendOffer env N ⟨ρ_d, σ, γ⟩ c v₂ s₂ → False) ∧
      (∀ σ γ c v₁ v₂ s₁ s₂, SendOffer env N ⟨ρ₂, σ, γ⟩ c v₁ s₁ →
        SendOffer env N ⟨ρ_d, σ, γ⟩ c v₂ s₂ → False) ∧
      (∀ σ γ c v₁ v₂ s₁ s₂, RecvOffer env N ⟨ρ₁, σ, γ⟩ c v₁ s₁ →
        RecvOffer env N ⟨ρ_d, σ, γ⟩ c v₂ s₂ → False) ∧
      (∀ σ γ c v₁ v₂ s₁ s₂, RecvOffer env N ⟨ρ₂, σ, γ⟩ c v₁ s₁ →
        RecvOffer env N ⟨ρ_d, σ, γ⟩ c v₂ s₂ → False) ∧
      -- Clause 4: when the default is terminated (making the whole choice
      -- terminable), the branches offer nothing — a terminated term must be
      -- offer-free (`terminated_no_sendOffer`), else Seq-vs-Seq-Term clashes.
      (∀ σ γ, terminated N σ γ ρ_d →
        (∀ c v s', SendOffer env N ⟨ρ₁, σ, γ⟩ c v s' → False) ∧
        (∀ c v s', SendOffer env N ⟨ρ₂, σ, γ⟩ c v s' → False) ∧
        (∀ c v s', RecvOffer env N ⟨ρ₁, σ, γ⟩ c v s' → False) ∧
        (∀ c v s', RecvOffer env N ⟨ρ₂, σ, γ⟩ c v s' → False))

/-- Every choice node has `headed` sides — *including the default*, unlike
    `BranchHeaded` (Determinism.lean): clauses 3–4 of `SyncBranchDisjoint`
    compare the default's offers/termination, so μ-unfolding must leave them
    fixed too (see module header). -/
def SyncBranchHeaded : Proc → Prop
  | .skip | .div | .rvar _ => True
  | .seq ρ₁ ρ₂ => SyncBranchHeaded ρ₁ ∧ SyncBranchHeaded ρ₂
  | .evtPfx _ k => SyncBranchHeaded k
  | .guard _ ρ => SyncBranchHeaded ρ
  | .mu _ ρ => SyncBranchHeaded ρ
  | .extChoice ρ₁ ρ₂ =>
      headed ρ₁ ∧ headed ρ₂ ∧ SyncBranchHeaded ρ₁ ∧ SyncBranchHeaded ρ₂
  | .extChoiceDefault ρ₁ ρ₂ ρ_d =>
      headed ρ₁ ∧ headed ρ₂ ∧ headed ρ_d ∧
      SyncBranchHeaded ρ₁ ∧ SyncBranchHeaded ρ₂ ∧ SyncBranchHeaded ρ_d

/-- Substitution preserves `SyncBranchHeaded` (cf. `branchHeaded_subst`). -/
theorem syncBranchHeaded_subst {x : Var} {A : Proc} (hA : SyncBranchHeaded A) :
    ∀ ρ : Proc, SyncBranchHeaded ρ → SyncBranchHeaded (substProc x A ρ)
  | .skip, _ | .div, _ => trivial
  | .rvar y, _ => by
      by_cases hxy : x == y
      · simp only [substProc, if_pos hxy]; exact hA
      · simp only [substProc, if_neg hxy]; trivial
  | .seq ρ₁ ρ₂, h =>
      ⟨syncBranchHeaded_subst hA ρ₁ h.1, syncBranchHeaded_subst hA ρ₂ h.2⟩
  | .evtPfx _ k, h => syncBranchHeaded_subst hA k h
  | .guard _ ρ, h => syncBranchHeaded_subst hA ρ h
  | .extChoice ρ₁ ρ₂, h =>
      ⟨headed_subst ρ₁ h.1, headed_subst ρ₂ h.2.1,
       syncBranchHeaded_subst hA ρ₁ h.2.2.1, syncBranchHeaded_subst hA ρ₂ h.2.2.2⟩
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, h =>
      ⟨headed_subst ρ₁ h.1, headed_subst ρ₂ h.2.1, headed_subst ρ_d h.2.2.1,
       syncBranchHeaded_subst hA ρ₁ h.2.2.2.1,
       syncBranchHeaded_subst hA ρ₂ h.2.2.2.2.1,
       syncBranchHeaded_subst hA ρ_d h.2.2.2.2.2⟩
  | .mu y ρ', h => by
      by_cases hxy : x == y
      · simpa only [substProc, if_pos hxy] using h
      · show SyncBranchHeaded (substProc x A (.mu y ρ'))
        rw [substProc, if_neg hxy]
        exact syncBranchHeaded_subst hA ρ' h

-- ───────────────────────────────────────────────────────────────────
-- §4  Label stability of headed terms, for offers
-- ───────────────────────────────────────────────────────────────────

/-- **Offer stability of headed terms**: an offer of the substituted term is
    matched — same channel, same value — by an offer of the original. The
    surface of a headed term is untouched by substitution (cf.
    `headed_localTr_subst`); only continuations differ. -/
theorem headed_sendOffer_subst {x : Var} {A : Proc} {σ : LocalStore}
    {γ : ChanView} {c : ChanId} {v : Val} {s' : LocalState} :
    ∀ ρ : Proc, headed ρ → SendOffer env N ⟨substProc x A ρ, σ, γ⟩ c v s' →
      ∃ s'', SendOffer env N ⟨ρ, σ, γ⟩ c v s''
  | .skip, _, h => by simp only [substProc] at h; cases h
  | .div, _, h => by simp only [substProc] at h; cases h
  | .evtPfx _ _, _, h => by
      simp only [substProc] at h
      cases h with
      | here => exact ⟨_, .here⟩
  | .guard b ρ', hh, h => by
      simp only [substProc] at h
      cases h with
      | guardT hb hoff =>
          obtain ⟨t, hoff'⟩ := headed_sendOffer_subst ρ' hh hoff
          exact ⟨_, .guardT hb hoff'⟩
  | .extChoice ρ₁ ρ₂, hh, h => by
      simp only [substProc] at h
      cases h with
      | extL hoff =>
          obtain ⟨t, hoff'⟩ := headed_sendOffer_subst ρ₁ hh.1 hoff
          exact ⟨_, .extL hoff'⟩
      | extR hoff =>
          obtain ⟨t, hoff'⟩ := headed_sendOffer_subst ρ₂ hh.2 hoff
          exact ⟨_, .extR hoff'⟩
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, hh, h => by
      simp only [substProc] at h
      cases h with
      | extDefaultL hoff =>
          obtain ⟨t, hoff'⟩ := headed_sendOffer_subst ρ₁ hh.1 hoff
          exact ⟨_, .extDefaultL hoff'⟩
      | extDefaultR hoff =>
          obtain ⟨t, hoff'⟩ := headed_sendOffer_subst ρ₂ hh.2.1 hoff
          exact ⟨_, .extDefaultR hoff'⟩
      | extDefault hn₁ hn₂ hoff =>
          obtain ⟨t, hoff'⟩ := headed_sendOffer_subst ρ_d hh.2.2 hoff
          rw [canStep_subst (headed_recGuarded ρ₁ hh.1)] at hn₁
          rw [canStep_subst (headed_recGuarded ρ₂ hh.2.1)] at hn₂
          exact ⟨_, .extDefault hn₁ hn₂ hoff'⟩
  | .seq _ _, hh, _ => hh.elim
  | .mu _ _, hh, _ => hh.elim
  | .rvar _, hh, _ => hh.elim

/-- `RecvOffer` analogue of `headed_sendOffer_subst` (the external value is
    carried through unchanged). -/
theorem headed_recvOffer_subst {x : Var} {A : Proc} {σ : LocalStore}
    {γ : ChanView} {c : ChanId} {v : Val} {s' : LocalState} :
    ∀ ρ : Proc, headed ρ → RecvOffer env N ⟨substProc x A ρ, σ, γ⟩ c v s' →
      ∃ s'', RecvOffer env N ⟨ρ, σ, γ⟩ c v s''
  | .skip, _, h => by simp only [substProc] at h; cases h
  | .div, _, h => by simp only [substProc] at h; cases h
  | .evtPfx _ _, _, h => by
      simp only [substProc] at h
      cases h with
      | here => exact ⟨_, .here⟩
  | .guard b ρ', hh, h => by
      simp only [substProc] at h
      cases h with
      | guardT hb hoff =>
          obtain ⟨t, hoff'⟩ := headed_recvOffer_subst ρ' hh hoff
          exact ⟨_, .guardT hb hoff'⟩
  | .extChoice ρ₁ ρ₂, hh, h => by
      simp only [substProc] at h
      cases h with
      | extL hoff =>
          obtain ⟨t, hoff'⟩ := headed_recvOffer_subst ρ₁ hh.1 hoff
          exact ⟨_, .extL hoff'⟩
      | extR hoff =>
          obtain ⟨t, hoff'⟩ := headed_recvOffer_subst ρ₂ hh.2 hoff
          exact ⟨_, .extR hoff'⟩
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, hh, h => by
      simp only [substProc] at h
      cases h with
      | extDefaultL hoff =>
          obtain ⟨t, hoff'⟩ := headed_recvOffer_subst ρ₁ hh.1 hoff
          exact ⟨_, .extDefaultL hoff'⟩
      | extDefaultR hoff =>
          obtain ⟨t, hoff'⟩ := headed_recvOffer_subst ρ₂ hh.2.1 hoff
          exact ⟨_, .extDefaultR hoff'⟩
      | extDefault hn₁ hn₂ hoff =>
          obtain ⟨t, hoff'⟩ := headed_recvOffer_subst ρ_d hh.2.2 hoff
          rw [canStep_subst (headed_recGuarded ρ₁ hh.1)] at hn₁
          rw [canStep_subst (headed_recGuarded ρ₂ hh.2.1)] at hn₂
          exact ⟨_, .extDefault hn₁ hn₂ hoff'⟩
  | .seq _ _, hh, _ => hh.elim
  | .mu _ _, hh, _ => hh.elim
  | .rvar _, hh, _ => hh.elim

/-- `SyncBranchDisjoint` is stable under substitution of a sync-branch-headed,
    sync-branch-disjoint term (cf. `bdp_subst`). New choice nodes come either
    verbatim from the substituend (`hAd`), or from `ρ` with substituted sides:
    headedness keeps offered channels/values unchanged
    (`headed_sendOffer_subst`/`headed_recvOffer_subst`) and — for clause 4 —
    `terminated` unchanged (`terminated_subst`, funded by `headed_recGuarded`
    of the headed default), so the original clauses apply. -/
theorem sbd_subst {x : Var} {A : Proc}
    (hAd : SyncBranchDisjoint env N A) :
    ∀ ρ : Proc, SyncBranchHeaded ρ → SyncBranchDisjoint env N ρ →
      SyncBranchDisjoint env N (substProc x A ρ)
  | .skip, _, _ | .div, _, _ => trivial
  | .rvar y, _, _ => by
      by_cases hxy : x == y
      · simp only [substProc, if_pos hxy]; exact hAd
      · simp only [substProc, if_neg hxy]; trivial
  | .seq ρ₁ ρ₂, hh, hd =>
      ⟨sbd_subst hAd ρ₁ hh.1 hd.1, sbd_subst hAd ρ₂ hh.2 hd.2⟩
  | .evtPfx _ k, hh, hd => sbd_subst hAd k hh hd
  | .guard _ ρ, hh, hd => sbd_subst hAd ρ hh hd
  | .mu y ρ', hh, hd => by
      by_cases hxy : x == y
      · simpa only [substProc, if_pos hxy] using hd
      · show SyncBranchDisjoint env N (substProc x A (.mu y ρ'))
        rw [substProc, if_neg hxy]
        exact sbd_subst hAd ρ' hh hd
  | .extChoice ρ₁ ρ₂, hh, hd => by
      obtain ⟨hh₁, hh₂, hb₁, hb₂⟩ := hh
      obtain ⟨hd₁, hd₂, hss, hrr⟩ := hd
      refine ⟨sbd_subst hAd ρ₁ hb₁ hd₁, sbd_subst hAd ρ₂ hb₂ hd₂, ?_, ?_⟩
      · intro σ γ c v₁ v₂ s₁ s₂ h₁ h₂
        obtain ⟨t₁, h₁'⟩ := headed_sendOffer_subst ρ₁ hh₁ h₁
        obtain ⟨t₂, h₂'⟩ := headed_sendOffer_subst ρ₂ hh₂ h₂
        exact hss σ γ c v₁ v₂ t₁ t₂ h₁' h₂'
      · intro σ γ c v₁ v₂ s₁ s₂ h₁ h₂
        obtain ⟨t₁, h₁'⟩ := headed_recvOffer_subst ρ₁ hh₁ h₁
        obtain ⟨t₂, h₂'⟩ := headed_recvOffer_subst ρ₂ hh₂ h₂
        exact hrr σ γ c v₁ v₂ t₁ t₂ h₁' h₂'
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, hh, hd => by
      obtain ⟨hh₁, hh₂, hh_d, hb₁, hb₂, hb_d⟩ := hh
      obtain ⟨hd₁, hd₂, hdd, hss, hrr, hs1d, hs2d, hr1d, hr2d, htc⟩ := hd
      refine ⟨sbd_subst hAd ρ₁ hb₁ hd₁, sbd_subst hAd ρ₂ hb₂ hd₂,
        sbd_subst hAd ρ_d hb_d hdd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro σ γ c v₁ v₂ s₁ s₂ h₁ h₂
        obtain ⟨t₁, h₁'⟩ := headed_sendOffer_subst ρ₁ hh₁ h₁
        obtain ⟨t₂, h₂'⟩ := headed_sendOffer_subst ρ₂ hh₂ h₂
        exact hss σ γ c v₁ v₂ t₁ t₂ h₁' h₂'
      · intro σ γ c v₁ v₂ s₁ s₂ h₁ h₂
        obtain ⟨t₁, h₁'⟩ := headed_recvOffer_subst ρ₁ hh₁ h₁
        obtain ⟨t₂, h₂'⟩ := headed_recvOffer_subst ρ₂ hh₂ h₂
        exact hrr σ γ c v₁ v₂ t₁ t₂ h₁' h₂'
      · intro σ γ c v₁ v₂ s₁ s₂ h₁ h₂
        obtain ⟨t₁, h₁'⟩ := headed_sendOffer_subst ρ₁ hh₁ h₁
        obtain ⟨t₂, h₂'⟩ := headed_sendOffer_subst ρ_d hh_d h₂
        exact hs1d σ γ c v₁ v₂ t₁ t₂ h₁' h₂'
      · intro σ γ c v₁ v₂ s₁ s₂ h₁ h₂
        obtain ⟨t₁, h₁'⟩ := headed_sendOffer_subst ρ₂ hh₂ h₁
        obtain ⟨t₂, h₂'⟩ := headed_sendOffer_subst ρ_d hh_d h₂
        exact hs2d σ γ c v₁ v₂ t₁ t₂ h₁' h₂'
      · intro σ γ c v₁ v₂ s₁ s₂ h₁ h₂
        obtain ⟨t₁, h₁'⟩ := headed_recvOffer_subst ρ₁ hh₁ h₁
        obtain ⟨t₂, h₂'⟩ := headed_recvOffer_subst ρ_d hh_d h₂
        exact hr1d σ γ c v₁ v₂ t₁ t₂ h₁' h₂'
      · intro σ γ c v₁ v₂ s₁ s₂ h₁ h₂
        obtain ⟨t₁, h₁'⟩ := headed_recvOffer_subst ρ₂ hh₂ h₁
        obtain ⟨t₂, h₂'⟩ := headed_recvOffer_subst ρ_d hh_d h₂
        exact hr2d σ γ c v₁ v₂ t₁ t₂ h₁' h₂'
      · intro σ γ ht'
        rw [terminated_subst (headed_recGuarded ρ_d hh_d)] at ht'
        obtain ⟨hts₁, hts₂, htr₁, htr₂⟩ := htc σ γ ht'
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro c v s' h'
          obtain ⟨t, h''⟩ := headed_sendOffer_subst ρ₁ hh₁ h'
          exact hts₁ c v t h''
        · intro c v s' h'
          obtain ⟨t, h''⟩ := headed_sendOffer_subst ρ₂ hh₂ h'
          exact hts₂ c v t h''
        · intro c v s' h'
          obtain ⟨t, h''⟩ := headed_recvOffer_subst ρ₁ hh₁ h'
          exact htr₁ c v t h''
        · intro c v s' h'
          obtain ⟨t, h''⟩ := headed_recvOffer_subst ρ₂ hh₂ h'
          exact htr₂ c v t h''

-- ───────────────────────────────────────────────────────────────────
-- §5  Terminated terms are offer-free (under the sync discipline)
-- ───────────────────────────────────────────────────────────────────

/-- A terminated term makes no send offer. NOT hypothesis-free (unlike
    `terminated_no_localTr`): by note (a) of the header, `terminated` of a
    default choice only stipulates `¬ canStep` of the branches, which a sync
    offer survives — clause 4 of `SyncBranchDisjoint` closes exactly that
    hole. Needed to keep `seqStep`/`seqTerm` offers apart in `sendOffer_det`. -/
theorem terminated_no_sendOffer {s : LocalState} {c : ChanId} {v : Val}
    {s' : LocalState} (h : SendOffer env N s c v s') :
    SyncBranchDisjoint env N s.proc → s.proc.recGuarded →
    SyncBranchHeaded s.proc → terminated N s.store s.view s.proc → False := by
  induction h with
  | here => exact fun _ _ _ ht => ht
  | guardT _ _ ih => exact fun hd hg hh ht => ih hd hg hh ht.2
  | extL _ ih => exact fun _ _ _ ht => ht
  | extR _ ih => exact fun _ _ _ ht => ht
  | extDefaultL hoff _ =>
      intro hd _ _ ht
      obtain ⟨_, _, _, _, _, _, _, _, _, htc⟩ := hd
      exact (htc _ _ ht.2.2).1 _ _ _ hoff
  | extDefaultR hoff _ =>
      intro hd _ _ ht
      obtain ⟨_, _, _, _, _, _, _, _, _, htc⟩ := hd
      exact (htc _ _ ht.2.2).2.1 _ _ _ hoff
  | extDefault _ _ _ ih =>
      intro hd hg hh ht
      obtain ⟨_, _, hdd, _, _, _, _, _, _, _⟩ := hd
      obtain ⟨_, _, _, _, _, hb_d⟩ := hh
      exact ih hdd hg.2.2 hb_d ht.2.2
  | seqStep _ ih => exact fun hd hg hh ht => ih hd.1 hg.1 hh.1 ht.1
  | seqTerm _ _ ih => exact fun hd hg hh ht => ih hd.2 hg.2 hh.2 ht.2
  | @muUnfold x ρ σ γ c v s' _ ih =>
      intro hd hg hh ht
      have hg' : ρ.recGuarded := hg
      exact ih (sbd_subst hd ρ hh hd) (recGuarded_subst ρ hg')
        (syncBranchHeaded_subst hh ρ hh)
        (by rw [terminated_subst hg']; exact ht)

/-- `RecvOffer` analogue of `terminated_no_sendOffer`. -/
theorem terminated_no_recvOffer {s : LocalState} {c : ChanId} {v : Val}
    {s' : LocalState} (h : RecvOffer env N s c v s') :
    SyncBranchDisjoint env N s.proc → s.proc.recGuarded →
    SyncBranchHeaded s.proc → terminated N s.store s.view s.proc → False := by
  induction h with
  | here => exact fun _ _ _ ht => ht
  | guardT _ _ ih => exact fun hd hg hh ht => ih hd hg hh ht.2
  | extL _ ih => exact fun _ _ _ ht => ht
  | extR _ ih => exact fun _ _ _ ht => ht
  | extDefaultL hoff _ =>
      intro hd _ _ ht
      obtain ⟨_, _, _, _, _, _, _, _, _, htc⟩ := hd
      exact (htc _ _ ht.2.2).2.2.1 _ _ _ hoff
  | extDefaultR hoff _ =>
      intro hd _ _ ht
      obtain ⟨_, _, _, _, _, _, _, _, _, htc⟩ := hd
      exact (htc _ _ ht.2.2).2.2.2 _ _ _ hoff
  | extDefault _ _ _ ih =>
      intro hd hg hh ht
      obtain ⟨_, _, hdd, _, _, _, _, _, _, _⟩ := hd
      obtain ⟨_, _, _, _, _, hb_d⟩ := hh
      exact ih hdd hg.2.2 hb_d ht.2.2
  | seqStep _ ih => exact fun hd hg hh ht => ih hd.1 hg.1 hh.1 ht.1
  | seqTerm _ _ ih => exact fun hd hg hh ht => ih hd.2 hg.2 hh.2 ht.2
  | @muUnfold x ρ σ γ c v s' _ ih =>
      intro hd hg hh ht
      have hg' : ρ.recGuarded := hg
      exact ih (sbd_subst hd ρ hh hd) (recGuarded_subst ρ hg')
        (syncBranchHeaded_subst hh ρ hh)
        (by rw [terminated_subst hg']; exact ht)

-- ───────────────────────────────────────────────────────────────────
-- §6  Offer determinism — the local ingredient of global sync determinism
-- ───────────────────────────────────────────────────────────────────

/-- **Send-offer determinism**: under the sync branch discipline, a state
    offers at most one value and one continuation per channel. Induction as
    in `local_det`: guard pairs share the (re-evaluated) guard; same-side
    choice pairs go to the IH, cross-side and branch-vs-default pairs are
    killed by `SyncBranchDisjoint` (clauses 1–3); `seqStep`/`seqTerm` clashes
    by `terminated_no_sendOffer` (clause 4); μ-unfold pairs by the
    substitution stability triple (`sbd_subst`, `recGuarded_subst`,
    `syncBranchHeaded_subst`). -/
theorem sendOffer_det {s : LocalState} {c : ChanId} {v₁ v₂ : Val}
    {s₁ s₂ : LocalState}
    (hsbd : SyncBranchDisjoint env N s.proc) (hg : s.proc.recGuarded)
    (hbh : SyncBranchHeaded s.proc)
    (h₁ : SendOffer env N s c v₁ s₁) (h₂ : SendOffer env N s c v₂ s₂) :
    v₁ = v₂ ∧ s₁ = s₂ := by
  induction h₁ generalizing v₂ s₂ with
  | here =>
      cases h₂ with
      | here => exact ⟨rfl, rfl⟩
  | guardT hb hoff ih =>
      cases h₂ with
      | guardT hb₂ hoff₂ => exact ih hsbd hg hbh hoff₂
  | extL hoff ih =>
      obtain ⟨hd₁, hd₂, hss, hrr⟩ := hsbd
      obtain ⟨hh₁, hh₂, hb₁, hb₂⟩ := hbh
      cases h₂ with
      | extL hoff₂ => exact ih hd₁ hg.1 hb₁ hoff₂
      | extR hoff₂ => exact (hss _ _ _ _ _ _ _ hoff hoff₂).elim
  | extR hoff ih =>
      obtain ⟨hd₁, hd₂, hss, hrr⟩ := hsbd
      obtain ⟨hh₁, hh₂, hb₁, hb₂⟩ := hbh
      cases h₂ with
      | extL hoff₂ => exact (hss _ _ _ _ _ _ _ hoff₂ hoff).elim
      | extR hoff₂ => exact ih hd₂ hg.2 hb₂ hoff₂
  | extDefaultL hoff ih =>
      obtain ⟨hd₁, hd₂, hdd, hss, hrr, hs1d, hs2d, hr1d, hr2d, htc⟩ := hsbd
      obtain ⟨hh₁, hh₂, hh_d, hb₁, hb₂, hb_d⟩ := hbh
      cases h₂ with
      | extDefaultL hoff₂ => exact ih hd₁ hg.1 hb₁ hoff₂
      | extDefaultR hoff₂ => exact (hss _ _ _ _ _ _ _ hoff hoff₂).elim
      | extDefault _ _ hoff₂ => exact (hs1d _ _ _ _ _ _ _ hoff hoff₂).elim
  | extDefaultR hoff ih =>
      obtain ⟨hd₁, hd₂, hdd, hss, hrr, hs1d, hs2d, hr1d, hr2d, htc⟩ := hsbd
      obtain ⟨hh₁, hh₂, hh_d, hb₁, hb₂, hb_d⟩ := hbh
      cases h₂ with
      | extDefaultL hoff₂ => exact (hss _ _ _ _ _ _ _ hoff₂ hoff).elim
      | extDefaultR hoff₂ => exact ih hd₂ hg.2.1 hb₂ hoff₂
      | extDefault _ _ hoff₂ => exact (hs2d _ _ _ _ _ _ _ hoff hoff₂).elim
  | extDefault hn₁ hn₂ hoff ih =>
      obtain ⟨hd₁, hd₂, hdd, hss, hrr, hs1d, hs2d, hr1d, hr2d, htc⟩ := hsbd
      obtain ⟨hh₁, hh₂, hh_d, hb₁, hb₂, hb_d⟩ := hbh
      cases h₂ with
      | extDefaultL hoff₂ => exact (hs1d _ _ _ _ _ _ _ hoff₂ hoff).elim
      | extDefaultR hoff₂ => exact (hs2d _ _ _ _ _ _ _ hoff₂ hoff).elim
      | extDefault _ _ hoff₂ => exact ih hdd hg.2.2 hb_d hoff₂
  | seqStep hoff ih =>
      cases h₂ with
      | seqStep hoff₂ =>
          obtain ⟨hv, hs⟩ := ih hsbd.1 hg.1 hbh.1 hoff₂
          injection hs with e₁ e₂ e₃
          subst e₁; subst e₂; subst e₃
          exact ⟨hv, rfl⟩
      | seqTerm hterm₂ _ =>
          exact (terminated_no_sendOffer hoff hsbd.1 hg.1 hbh.1 hterm₂).elim
  | seqTerm hterm hoff ih =>
      cases h₂ with
      | seqStep hoff₂ =>
          exact (terminated_no_sendOffer hoff₂ hsbd.1 hg.1 hbh.1 hterm).elim
      | seqTerm _ hoff₂ => exact ih hsbd.2 hg.2 hbh.2 hoff₂
  | @muUnfold x ρ σ γ c v s' hoff ih =>
      cases h₂ with
      | muUnfold hoff₂ =>
          exact ih (sbd_subst hsbd ρ hbh hsbd) (recGuarded_subst ρ hg)
            (syncBranchHeaded_subst hbh ρ hbh) hoff₂

/-- **Recv-offer determinism**: the value is external (supplied by the
    rendezvous), so determinism is of the continuation, *given* the same
    value. Same induction as `sendOffer_det`. -/
theorem recvOffer_det {s : LocalState} {c : ChanId} {v : Val}
    {s₁ s₂ : LocalState}
    (hsbd : SyncBranchDisjoint env N s.proc) (hg : s.proc.recGuarded)
    (hbh : SyncBranchHeaded s.proc)
    (h₁ : RecvOffer env N s c v s₁) (h₂ : RecvOffer env N s c v s₂) :
    s₁ = s₂ := by
  induction h₁ generalizing s₂ with
  | here =>
      cases h₂ with
      | here => rfl
  | guardT hb hoff ih =>
      cases h₂ with
      | guardT hb₂ hoff₂ => exact ih hsbd hg hbh hoff₂
  | extL hoff ih =>
      obtain ⟨hd₁, hd₂, hss, hrr⟩ := hsbd
      obtain ⟨hh₁, hh₂, hb₁, hb₂⟩ := hbh
      cases h₂ with
      | extL hoff₂ => exact ih hd₁ hg.1 hb₁ hoff₂
      | extR hoff₂ => exact (hrr _ _ _ _ _ _ _ hoff hoff₂).elim
  | extR hoff ih =>
      obtain ⟨hd₁, hd₂, hss, hrr⟩ := hsbd
      obtain ⟨hh₁, hh₂, hb₁, hb₂⟩ := hbh
      cases h₂ with
      | extL hoff₂ => exact (hrr _ _ _ _ _ _ _ hoff₂ hoff).elim
      | extR hoff₂ => exact ih hd₂ hg.2 hb₂ hoff₂
  | extDefaultL hoff ih =>
      obtain ⟨hd₁, hd₂, hdd, hss, hrr, hs1d, hs2d, hr1d, hr2d, htc⟩ := hsbd
      obtain ⟨hh₁, hh₂, hh_d, hb₁, hb₂, hb_d⟩ := hbh
      cases h₂ with
      | extDefaultL hoff₂ => exact ih hd₁ hg.1 hb₁ hoff₂
      | extDefaultR hoff₂ => exact (hrr _ _ _ _ _ _ _ hoff hoff₂).elim
      | extDefault _ _ hoff₂ => exact (hr1d _ _ _ _ _ _ _ hoff hoff₂).elim
  | extDefaultR hoff ih =>
      obtain ⟨hd₁, hd₂, hdd, hss, hrr, hs1d, hs2d, hr1d, hr2d, htc⟩ := hsbd
      obtain ⟨hh₁, hh₂, hh_d, hb₁, hb₂, hb_d⟩ := hbh
      cases h₂ with
      | extDefaultL hoff₂ => exact (hrr _ _ _ _ _ _ _ hoff₂ hoff).elim
      | extDefaultR hoff₂ => exact ih hd₂ hg.2.1 hb₂ hoff₂
      | extDefault _ _ hoff₂ => exact (hr2d _ _ _ _ _ _ _ hoff hoff₂).elim
  | extDefault hn₁ hn₂ hoff ih =>
      obtain ⟨hd₁, hd₂, hdd, hss, hrr, hs1d, hs2d, hr1d, hr2d, htc⟩ := hsbd
      obtain ⟨hh₁, hh₂, hh_d, hb₁, hb₂, hb_d⟩ := hbh
      cases h₂ with
      | extDefaultL hoff₂ => exact (hr1d _ _ _ _ _ _ _ hoff₂ hoff).elim
      | extDefaultR hoff₂ => exact (hr2d _ _ _ _ _ _ _ hoff₂ hoff).elim
      | extDefault _ _ hoff₂ => exact ih hdd hg.2.2 hb_d hoff₂
  | seqStep hoff ih =>
      cases h₂ with
      | seqStep hoff₂ =>
          have hs := ih hsbd.1 hg.1 hbh.1 hoff₂
          injection hs with e₁ e₂ e₃
          subst e₁; subst e₂; subst e₃
          rfl
      | seqTerm hterm₂ _ =>
          exact (terminated_no_recvOffer hoff hsbd.1 hg.1 hbh.1 hterm₂).elim
  | seqTerm hterm hoff ih =>
      cases h₂ with
      | seqStep hoff₂ =>
          exact (terminated_no_recvOffer hoff₂ hsbd.1 hg.1 hbh.1 hterm).elim
      | seqTerm _ hoff₂ => exact ih hsbd.2 hg.2 hbh.2 hoff₂
  | @muUnfold x ρ σ γ c v s' hoff ih =>
      cases h₂ with
      | muUnfold hoff₂ =>
          exact ih (sbd_subst hsbd ρ hbh hsbd) (recGuarded_subst ρ hg)
            (syncBranchHeaded_subst hbh ρ hbh) hoff₂

end CoreFi
