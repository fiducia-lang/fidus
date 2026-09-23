import CoreFi.Glts
import CoreFi.WellFormed
import CoreFi.Determinism
import CoreFi.DeadlockFree

/-!
# thm:determinism's global lift: per-label determinism

The paper states (thm:determinism): for every reachable global configuration
and label `ℓ ∈ Σ_g`, at most one `ℓ`-successor. Its proof has two
ingredients: *routing* (a computation-event label names its PD; a channel
label's channel identifies the unique stepping PD) and *(Wf3) branch
disjointness* (at most one branch of that PD fires). This file mechanises
both over the glts (`GlobalTr`, `Glts.lean`):

* **Routing** — `localTr_send_mentions` / `localTr_recv_mentions`: a
  channel-labelled local step starts from a term mentioning that channel;
  with `DFInv`'s `MentionsBounded` and `ChanUsageWf` this pins the stepping
  PD to the channel's declared endpoint. `UndeclaredSkip` dismisses steps
  attributed to PDs outside `prog.pds` (they sit at `Skip`, which has no
  step), and is carried along `GlobalTr` runs.
* **`BranchDisjointObs`** + **`local_det_obs`** — `local_det` modulo guard
  erasure: branch disjointness per *base* event gives one successor per
  observed local label; substitution-stable via `bdp_obs_subst`.
* **`DetWf`** (`LocalWf ∧ BranchHeaded ∧ BranchDisjointObs`) — the
  determinism bundle, preserved by every local step (`detWf_localTr`).
* **`global_det_comp` / `global_det_send` / `global_det_recv`** — the per-label
  statements for computation-event, send and recv labels; each `Ileave` step
  is a single local step, so routing plus `local_det_obs` closes every case.
  Sync labels and the combined `global_det` are in `Sync.lean`.

**Hypothesis strength.** The per-PD bundle `hdet` is assumed at the
configuration; deriving it from `WellFormed` at reachable states (threading
`HandlerShaped`, since the handler wrapper's `rvar` tail falsifies
`recGuarded` of the whole term) is the open item — see the status note at
the end of the file.

An earlier line composed abstracted local LTSs (computation events hidden
to τ and collapsed); its determinism development, including the
counterexamples that shaped the absorption rules, is archived on branch
`alts-glts` (tag `alts-glts-2026-09-23`).
-/

namespace CoreFi

open Cslib

-- ───────────────────────────────────────────────────────────────────
-- Routing: a channel-labelled step mentions its channel
-- ───────────────────────────────────────────────────────────────────

section Routing

variable {env : FnEnv} {N : ChanId → ℕ}

/-- A local step whose label is a (possibly guarded) send on `c` starts from
    a process that syntactically mentions a send on `c`. -/
theorem localTr_send_mentions {s s' : LocalState} {l : LocalLabel} {c : ChanId}
    {v : Val} (h : LocalTr env N s l s') (hbase : l.base = .send c v) :
    mentionsSend c s.proc := by
  induction h with
  | divStep => simp [LocalLabel.base] at hbase
  | evtComp => simp [LocalLabel.base] at hbase
  | evtSend _ _ =>
      simp only [LocalLabel.base, PrimEvent.send.injEq] at hbase
      exact Or.inl hbase.1
  | evtLoss _ _ =>
      simp only [LocalLabel.base, PrimEvent.send.injEq] at hbase
      exact Or.inl hbase.1
  | evtRecv _ => simp [LocalLabel.base] at hbase
  | guardT _ _ ih => exact ih (by rwa [gmerge_base] at hbase)
  | extL _ ih => exact Or.inl (ih hbase)
  | extR _ ih => exact Or.inr (ih hbase)
  | extDefaultL _ ih => exact Or.inl (ih hbase)
  | extDefaultR _ ih => exact Or.inr (Or.inl (ih hbase))
  | extDefault _ _ _ ih => exact Or.inr (Or.inr (ih hbase))
  | seqStep _ ih => exact Or.inl (ih hbase)
  | seqTerm _ _ ih => exact Or.inr (ih hbase)
  | @muUnfold x ρ _ _ _ _ _ _ _ ih =>
      rcases mentions_substProc ρ (ih hbase) with h | h
      · exact h
      · exact h

/-- Likewise for receives. -/
theorem localTr_recv_mentions {s s' : LocalState} {l : LocalLabel} {c : ChanId}
    {v : Val} (h : LocalTr env N s l s') (hbase : l.base = .recv c v) :
    mentionsRecv c s.proc := by
  induction h with
  | divStep => simp [LocalLabel.base] at hbase
  | evtComp => simp [LocalLabel.base] at hbase
  | evtSend _ _ => simp [LocalLabel.base] at hbase
  | evtLoss _ _ => simp [LocalLabel.base] at hbase
  | evtRecv _ =>
      simp only [LocalLabel.base, PrimEvent.recv.injEq] at hbase
      exact Or.inl hbase.1
  | guardT _ _ ih => exact ih (by rwa [gmerge_base] at hbase)
  | extL _ ih => exact Or.inl (ih hbase)
  | extR _ ih => exact Or.inr (ih hbase)
  | extDefaultL _ ih => exact Or.inl (ih hbase)
  | extDefaultR _ ih => exact Or.inr (Or.inl (ih hbase))
  | extDefault _ _ _ ih => exact Or.inr (Or.inr (ih hbase))
  | seqStep _ ih => exact Or.inl (ih hbase)
  | seqTerm _ _ ih => exact Or.inr (ih hbase)
  | @muUnfold x ρ _ _ _ _ _ _ _ ih =>
      rcases mentions_substProc ρ (ih hbase) with h | h
      · exact h
      · exact h

end Routing

-- ───────────────────────────────────────────────────────────────────
-- §6 per-observed-label determinism, step 1:
-- observed-label branch disjointness + local determinism
-- ───────────────────────────────────────────────────────────────────

section ObsDet

variable {env : FnEnv} {N : ChanId → ℕ}

/-- `BranchDisjointObs ρ`: exactly `BranchDisjointProc` with the choice-node
    condition strengthened from "same label" to "same *base* event": no two
    steps of the two branches from the same `(σ, γ)` may have labels with the
    same `LocalLabel.base` (guards erased). This is the disjointness the
    observed-label determinism (`local_det_obs`) needs — at the glts level the
    label is the guard-erased channel event, so two branches offering the same
    base event with different guards would still be a per-label clash. -/
def BranchDisjointObs : Proc → Prop
  | .skip | .div | .rvar _ => True
  | .seq ρ₁ ρ₂ => BranchDisjointObs ρ₁ ∧ BranchDisjointObs ρ₂
  | .evtPfx _ k => BranchDisjointObs k
  | .guard _ ρ => BranchDisjointObs ρ
  | .mu _ ρ => BranchDisjointObs ρ
  | .extChoice ρ₁ ρ₂ =>
      BranchDisjointObs ρ₁ ∧ BranchDisjointObs ρ₂ ∧
      (∀ (σ : LocalStore) (γ : ChanView) (l₁ l₂ : LocalLabel) (s₁ s₂ : LocalState),
        LocalTr env N ⟨ρ₁, σ, γ⟩ l₁ s₁ → LocalTr env N ⟨ρ₂, σ, γ⟩ l₂ s₂ →
        l₁.base = l₂.base → False)
  | .extChoiceDefault ρ₁ ρ₂ ρ_d =>
      -- As in `BranchDisjointProc`, no branch-vs-default clause is needed:
      -- Ext-Default's negative premises exclude a branch firing alongside the
      -- default, via `canStep_of_localTr`.
      BranchDisjointObs ρ₁ ∧ BranchDisjointObs ρ₂ ∧ BranchDisjointObs ρ_d ∧
      (∀ (σ : LocalStore) (γ : ChanView) (l₁ l₂ : LocalLabel) (s₁ s₂ : LocalState),
        LocalTr env N ⟨ρ₁, σ, γ⟩ l₁ s₁ → LocalTr env N ⟨ρ₂, σ, γ⟩ l₂ s₂ →
        l₁.base = l₂.base → False)

/-- `BranchDisjointObs` is stable under substitution of a branch-headed,
    observed-disjoint term — exactly parallel to `bdp_subst`. Substituted
    choice branches offer the *same labels* as the originals
    (`headed_localTr_subst`), hence the same bases, so the original
    disjointness applies. -/
theorem bdp_obs_subst {x : Var} {A : Proc}
    (hAd : BranchDisjointObs (env := env) (N := N) A) :
    ∀ (ρ : Proc), BranchHeaded ρ → BranchDisjointObs (env := env) (N := N) ρ →
      BranchDisjointObs (env := env) (N := N) (substProc x A ρ)
  | .skip, _, _ | .div, _, _ => trivial
  | .rvar y, _, _ => by
      by_cases hxy : x == y
      · simp only [substProc, if_pos hxy]; exact hAd
      · simp only [substProc, if_neg hxy]; trivial
  | .seq ρ₁ ρ₂, hh, hd => ⟨bdp_obs_subst hAd ρ₁ hh.1 hd.1, bdp_obs_subst hAd ρ₂ hh.2 hd.2⟩
  | .evtPfx _ k, hh, hd => bdp_obs_subst hAd k hh hd
  | .guard _ ρ, hh, hd => bdp_obs_subst hAd ρ hh hd
  | .mu y ρ', hh, hd => by
      by_cases hxy : x == y
      · simpa only [substProc, if_pos hxy] using hd
      · show BranchDisjointObs (substProc x A (.mu y ρ'))
        rw [substProc, if_neg hxy]
        exact bdp_obs_subst hAd ρ' hh hd
  | .extChoice ρ₁ ρ₂, hh, hd => by
      refine ⟨bdp_obs_subst hAd ρ₁ hh.2.2.1 hd.1, bdp_obs_subst hAd ρ₂ hh.2.2.2 hd.2.1, ?_⟩
      intro σ γ l₁ l₂ s₁ s₂ h₁ h₂ hbase
      obtain ⟨s₁', h₁'⟩ := headed_localTr_subst ρ₁ hh.1 h₁
      obtain ⟨s₂', h₂'⟩ := headed_localTr_subst ρ₂ hh.2.1 h₂
      exact hd.2.2 σ γ l₁ l₂ s₁' s₂' h₁' h₂' hbase
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, hh, hd => by
      refine ⟨bdp_obs_subst hAd ρ₁ hh.2.2.1 hd.1, bdp_obs_subst hAd ρ₂ hh.2.2.2.1 hd.2.1,
        bdp_obs_subst hAd ρ_d hh.2.2.2.2 hd.2.2.1, ?_⟩
      intro σ γ l₁ l₂ s₁ s₂ h₁ h₂ hbase
      obtain ⟨s₁', h₁'⟩ := headed_localTr_subst ρ₁ hh.1 h₁
      obtain ⟨s₂', h₂'⟩ := headed_localTr_subst ρ₂ hh.2.1 h₂
      exact hd.2.2.2 σ γ l₁ l₂ s₁' s₂' h₁' h₂' hbase

/-- **Local determinism per observed label** (`local_det` modulo guard
    erasure): two steps from one state whose labels share the same *base*
    event reach the same successor. The adaptation of `local_det`:

    * `Guard-T`/`Guard-T`: both derivations from the same `[b]ρ` node carry
      the same guard `b`; `gmerge_base` strips it from the base equation, so
      the IH applies to the inner steps (no `gmerge` injectivity needed).
    * `Send` vs `Loss`: the buffer conditions `|q| < N c` vs `|q| = N c` on
      the *same* queue are contradictory (as in `local_det`; the sent values
      agree automatically — both are `⟦e⟧(σ,γ)`).
    * `Recv`/`Recv`: `γ.lookup c` is a function, so the dequeued head and
      tail agree.
    * Cross-branch clashes are killed by `BranchDisjointObs` (which takes the
      base equation directly); everything else is label-independent and
      identical to `local_det`. -/
theorem local_det_obs {s s₁ s₂ l₁ l₂}
    (hbdp : BranchDisjointObs (env := env) (N := N) s.proc) (hg : s.proc.recGuarded)
    (hbh : BranchHeaded s.proc)
    (hbase : l₁.base = l₂.base)
    (h₁ : LocalTr env N s l₁ s₁) (h₂ : LocalTr env N s l₂ s₂) :
    s₁ = s₂ := by
  induction h₁ generalizing l₂ s₂ with
  | divStep => cases h₂ with | divStep => rfl
  | evtComp => cases h₂ with | evtComp => rfl
  | @evtSend c e k σ γ q hq hlt =>
      cases h₂ with
      | evtSend hq' _ => rw [hq] at hq'; injection hq' with hq'; rw [hq']
      | evtLoss hq' hfull => rw [hq] at hq'; injection hq' with hq'; subst hq'; omega
  | @evtLoss c e k σ γ q hq hfull =>
      cases h₂ with
      | evtSend hq' hlt' => rw [hq] at hq'; injection hq' with hq'; subst hq'; omega
      | evtLoss _ _ => rfl
  | @evtRecv c x k σ γ v q' hq =>
      cases h₂ with
      | evtRecv hq₂ =>
          rw [hq] at hq₂
          injection hq₂ with hq₂
          injection hq₂ with hv hq₂
          rw [hv, hq₂]
  | @guardT b ρ' ρ₁' σ σ₁' γ γ₁' l₁' hb hstep ih =>
      cases h₂ with
      | guardT hb₂ hstep₂ =>
          simp only [gmerge_base] at hbase
          exact ih hbdp hg hbh hbase hstep₂
  | @extL ρ₁ ρ₁' ρ₂ σ σ' γ γ' l₁' hstep ih =>
      cases h₂ with
      | extL hstep₂ => exact ih hbdp.1 hg.1 hbh.2.2.1 hbase hstep₂
      | extR hstep₂ => exact (hbdp.2.2 _ _ _ _ _ _ hstep hstep₂ hbase).elim
  | @extR ρ₁ ρ₂ ρ₂' σ σ' γ γ' l₁' hstep ih =>
      cases h₂ with
      | extL hstep₂ => exact (hbdp.2.2 _ _ _ _ _ _ hstep₂ hstep hbase.symm).elim
      | extR hstep₂ => exact ih hbdp.2.1 hg.2 hbh.2.2.2 hbase hstep₂
  | @extDefaultL ρ₁ ρ₁' ρ₂ ρ_d σ σ' γ γ' l₁' hstep ih =>
      cases h₂ with
      | extDefaultL hstep₂ => exact ih hbdp.1 hg.1 hbh.2.2.1 hbase hstep₂
      | extDefaultR hstep₂ => exact (hbdp.2.2.2 _ _ _ _ _ _ hstep hstep₂ hbase).elim
      | extDefault h₂1 _ _ => exact (h₂1 (canStep_of_localTr hstep hg.1)).elim
  | @extDefaultR ρ₁ ρ₂ ρ₂' ρ_d σ σ' γ γ' l₁' hstep ih =>
      cases h₂ with
      | extDefaultL hstep₂ => exact (hbdp.2.2.2 _ _ _ _ _ _ hstep₂ hstep hbase.symm).elim
      | extDefaultR hstep₂ => exact ih hbdp.2.1 hg.2.1 hbh.2.2.2.1 hbase hstep₂
      | extDefault _ h₂2 _ => exact (h₂2 (canStep_of_localTr hstep hg.2.1)).elim
  | @extDefault ρ₁ ρ₂ ρ_d ρ_d' σ σ' γ γ' l₁' h₁1 h₁2 hstep ih =>
      cases h₂ with
      | extDefaultL hstep₂ => exact (h₁1 (canStep_of_localTr hstep₂ hg.1)).elim
      | extDefaultR hstep₂ => exact (h₁2 (canStep_of_localTr hstep₂ hg.2.1)).elim
      | extDefault _ _ hstep₂ => exact ih hbdp.2.2.1 hg.2.2 hbh.2.2.2.2 hbase hstep₂
  | @seqStep ρ₁ ρ₁' ρ₂ σ σ' γ γ' l₁' hstep ih =>
      cases h₂ with
      | seqStep hstep₂ =>
          injection ih hbdp.1 hg.1 hbh.1 hbase hstep₂ with h1 h2 h3
          subst h1; subst h2; subst h3; rfl
      | seqTerm hterm₂ _ => exact absurd hstep (fun h => terminated_no_localTr hterm₂ hg.1 h)
  | @seqTerm ρ₁ ρ₂ ρ₂' σ σ' γ γ' l₁' hterm hstep ih =>
      cases h₂ with
      | seqStep hstep₂ => exact absurd hstep₂ (fun h => terminated_no_localTr hterm hg.1 h)
      | seqTerm _ hstep₂ => exact ih hbdp.2 hg.2 hbh.2 hbase hstep₂
  | @muUnfold x ρ' ρ'' σ σ' γ γ' l₁' hstep ih =>
      cases h₂ with
      | muUnfold hstep₂ =>
          exact ih (bdp_obs_subst hbdp ρ' hbh hbdp) (recGuarded_subst ρ' hg)
            (branchHeaded_subst hbh ρ' hbh) hbase hstep₂

-- ───────────────────────────────────────────────────────────────────
-- §6 per-observed-label determinism, step 2:
-- the determinism bundle is preserved by local steps
-- ───────────────────────────────────────────────────────────────────

/-- `BranchHeaded` is preserved by every local step: each rule's target is a
    continuation (a subterm), a `seq` of a stepped left component, or the
    μ-unfolding — all shapes `branchHeaded_subst` and the structural
    conjunctions cover. -/
theorem branchHeaded_localTr {s l s'} (h : LocalTr env N s l s')
    (hbh : BranchHeaded s.proc) : BranchHeaded s'.proc := by
  induction h with
  | divStep => trivial
  | evtComp => exact hbh
  | evtSend _ _ => exact hbh
  | evtLoss _ _ => exact hbh
  | evtRecv _ => exact hbh
  | guardT _ _ ih => exact ih hbh
  | extL _ ih => exact ih hbh.2.2.1
  | extR _ ih => exact ih hbh.2.2.2
  | extDefaultL _ ih => exact ih hbh.2.2.1
  | extDefaultR _ ih => exact ih hbh.2.2.2.1
  | extDefault _ _ _ ih => exact ih hbh.2.2.2.2
  | seqStep _ ih => exact ⟨ih hbh.1, hbh.2⟩
  | seqTerm _ _ ih => exact ih hbh.2
  | @muUnfold x ρ _ _ _ _ _ _ _ ih => exact ih (branchHeaded_subst hbh ρ hbh)

/-- `BranchDisjointObs` is preserved by every local step (given
    `BranchHeaded`, needed for the μ-unfold case via `bdp_obs_subst`). -/
theorem bdo_localTr {s l s'} (h : LocalTr env N s l s')
    (hbh : BranchHeaded s.proc)
    (hbdp : BranchDisjointObs (env := env) (N := N) s.proc) :
    BranchDisjointObs (env := env) (N := N) s'.proc := by
  induction h with
  | divStep => trivial
  | evtComp => exact hbdp
  | evtSend _ _ => exact hbdp
  | evtLoss _ _ => exact hbdp
  | evtRecv _ => exact hbdp
  | guardT _ _ ih => exact ih hbh hbdp
  | extL _ ih => exact ih hbh.2.2.1 hbdp.1
  | extR _ ih => exact ih hbh.2.2.2 hbdp.2.1
  | extDefaultL _ ih => exact ih hbh.2.2.1 hbdp.1
  | extDefaultR _ ih => exact ih hbh.2.2.2.1 hbdp.2.1
  | extDefault _ _ _ ih => exact ih hbh.2.2.2.2 hbdp.2.2.1
  | seqStep _ ih => exact ⟨ih hbh.1 hbdp.1, hbdp.2⟩
  | seqTerm _ _ ih => exact ih hbh.2 hbdp.2
  | @muUnfold x ρ _ _ _ _ _ _ _ ih =>
      exact ih (branchHeaded_subst hbh ρ hbh) (bdp_obs_subst hbdp ρ hbh hbdp)

/-- The determinism well-formedness bundle at a local state: the `LocalWf`
    subject-reduction bundle plus headed, observed-disjoint choices.

    `recGuarded` — what `local_det_obs` consumes — is **not** on its own
    preserved by steps (`recGuarded (evt → k) = ⊤` says nothing about `k`),
    so the bundle carries `LocalWf` instead, which *is* preserved
    (`localWf_step`) and implies `recGuarded` at every state
    (`recGuarded_of_closed_allMuGuarded`). -/
def DetWf (ρ : Proc) : Prop :=
  LocalWf ρ ∧ BranchHeaded ρ ∧ BranchDisjointObs (env := env) (N := N) ρ

theorem DetWf.recGuarded {ρ : Proc} (h : DetWf (env := env) (N := N) ρ) :
    ρ.recGuarded :=
  recGuarded_of_closed_allMuGuarded ρ h.1.1 h.1.2.1

/-- The determinism bundle is preserved by every local step — the
    `localWf_preserved`-style preservation for the determinism bundle. -/
theorem detWf_localTr {s l s'} (h : LocalTr env N s l s')
    (hdet : DetWf (env := env) (N := N) s.proc) :
    DetWf (env := env) (N := N) s'.proc :=
  ⟨localWf_step h hdet.1, branchHeaded_localTr h hdet.2.1,
   bdo_localTr h hdet.2.1 hdet.2.2⟩

-- ───────────────────────────────────────────────────────────────────
-- §6 per-observed-label determinism, step 4:
-- the undeclared-PD invariant (skip processes never step)
-- ───────────────────────────────────────────────────────────────────

/-- `Skip` has no local transition (it is terminal — no rule matches it). -/
theorem skip_no_localTr {σ : LocalStore} {γ : ChanView} {l : LocalLabel}
    {s' : LocalState} (h : LocalTr env N ⟨.skip, σ, γ⟩ l s') : False := by
  cases h

end ObsDet

section GlobalDet

/-- Undeclared PDs sit at `Skip`: the runtime invariant that lets the routing
    argument dismiss steps attributed to PDs outside `prog.pds`. -/
def UndeclaredSkip (prog : Program) (gs : GlobalState) : Prop :=
  ∀ p, p ∉ prog.pds → gs.proc p = .skip

/-- `UndeclaredSkip` holds initially: an undeclared PD's lookup misses, so
    `initGlobalState` assigns it `Skip`. -/
theorem undeclaredSkip_init (prog : Program) (initStore : InitStoreFn)
    (Γ₀ : ChanState) :
    UndeclaredSkip prog (initGlobalState prog initStore Γ₀) := by
  intro p hp
  have hnone : prog.pdDecl.lookup p = none :=
    Finmap.lookup_eq_none.mpr (fun hmem => hp (Finmap.mem_keys.mpr hmem))
  simp [initGlobalState, hnone]

/-- `UndeclaredSkip` is preserved by every global transition: a step of PD
    `p₀` either leaves an undeclared PD's process untouched, or — if `p₀`
    itself were undeclared — would be a local step from `Skip`, which is
    impossible (`skip_no_localTr`). -/
theorem undeclaredSkip_step {prog : Program} {env : FnEnv}
    {gs gs' : GlobalState} {α : GlobalLabel}
    (h : GlobalTr prog env gs α gs') (hus : UndeclaredSkip prog gs) :
    UndeclaredSkip prog gs' := by
  cases h with
  | @ileave p₀ l sp' gs hloc =>
      intro q hq
      by_cases hqp : q = p₀
      · subst hqp
        exfalso
        have hstate : gs.localStateOf q = ⟨.skip, gs.store q, gs.chan⟩ := by
          rw [GlobalState.localStateOf, hus q hq]
        rw [hstate] at hloc
        exact skip_no_localTr hloc
      · rw [gs.setLocalFrom_proc_ne sp' hqp]
        exact hus q hq
  | @gSync c ch v ss' sr' gs hch hkind hΓ hne hs hr =>
      -- An undeclared endpoint would have to offer from `Skip` — impossible.
      intro q hq
      by_cases hqr : q = ch.receiver
      · subst hqr
        exfalso
        have hstate : gs.localStateOf ch.receiver
            = ⟨.skip, gs.store ch.receiver, gs.chan⟩ := by
          rw [GlobalState.localStateOf, hus _ hq]
        rw [hstate] at hr
        exact skip_no_recvOffer hr
      · rw [(gs.setLocalFrom ch.sender ss').setLocalFrom_proc_ne sr' hqr]
        by_cases hqs : q = ch.sender
        · subst hqs
          exfalso
          have hstate : gs.localStateOf ch.sender
              = ⟨.skip, gs.store ch.sender, gs.chan⟩ := by
            rw [GlobalState.localStateOf, hus _ hq]
          rw [hstate] at hs
          exact skip_no_sendOffer hs
        · rw [gs.setLocalFrom_proc_ne ss' hqs]
          exact hus q hq

/-- `UndeclaredSkip` holds at every reachable configuration. -/
theorem undeclaredSkip_reachable {prog : Program} {env : FnEnv}
    {gs₀ gs : GlobalState}
    (hus₀ : UndeclaredSkip prog gs₀) (hreach : Reachable prog env gs₀ gs) :
    UndeclaredSkip prog gs := by
  obtain ⟨μs, hsteps⟩ := hreach
  revert hus₀
  induction hsteps with
  | refl => exact id
  | stepL hstep _ ih => exact fun h => ih (undeclaredSkip_step hstep h)

-- ───────────────────────────────────────────────────────────────────
-- thm:determinism over the direct glts: per-label successor uniqueness
-- for computation-event, send and recv labels (sync labels: `Sync.lean`)
-- ───────────────────────────────────────────────────────────────────

/-- Inversion of a computation-event-labelled transition: it is an `Ileave`
    step of the PD named in the label, whose local label has base `α`. -/
theorem globalTr_comp_inv {prog : Program} {env : FnEnv} {gs gs' : GlobalState}
    {α : GlobalLabel} {q : PDId} {a : Var}
    (h : GlobalTr prog env gs α gs') (hα : α = .comp q a) :
    ∃ (l : LocalLabel) (sp' : LocalState),
      l.base = .comp a ∧
      LocalTr env prog.capacity (gs.localStateOf q) l sp' ∧
      gs' = gs.setLocalFrom q sp' := by
  cases h with
  | @ileave p l sp' gs hloc =>
      obtain ⟨rfl, hb⟩ := liftLabel_eq_comp hα
      exact ⟨l, sp', hb, hloc, rfl⟩
  | gSync _ _ _ _ _ _ => simp at hα

/-- Inversion of a send-labelled transition: an `Ileave` step of some PD
    whose local label has base `c!v`. -/
theorem globalTr_send_inv {prog : Program} {env : FnEnv} {gs gs' : GlobalState}
    {α : GlobalLabel} {c : ChanId} {v : Val}
    (h : GlobalTr prog env gs α gs') (hα : α = .send c v) :
    ∃ (p : PDId) (l : LocalLabel) (sp' : LocalState),
      l.base = .send c v ∧
      LocalTr env prog.capacity (gs.localStateOf p) l sp' ∧
      gs' = gs.setLocalFrom p sp' := by
  cases h with
  | @ileave p l sp' gs hloc => exact ⟨p, l, sp', liftLabel_eq_send hα, hloc, rfl⟩
  | gSync _ _ _ _ _ _ => simp at hα

/-- Inversion of a recv-labelled transition: an `Ileave` step of some PD
    whose local label has base `c?v`. -/
theorem globalTr_recv_inv {prog : Program} {env : FnEnv} {gs gs' : GlobalState}
    {α : GlobalLabel} {c : ChanId} {v : Val}
    (h : GlobalTr prog env gs α gs') (hα : α = .recv c v) :
    ∃ (p : PDId) (l : LocalLabel) (sp' : LocalState),
      l.base = .recv c v ∧
      LocalTr env prog.capacity (gs.localStateOf p) l sp' ∧
      gs' = gs.setLocalFrom p sp' := by
  cases h with
  | @ileave p l sp' gs hloc => exact ⟨p, l, sp', liftLabel_eq_recv hα, hloc, rfl⟩
  | gSync _ _ _ _ _ _ => simp at hα

/-- A PD that takes a local step is declared (an undeclared PD sits at `Skip`,
    which has no step). -/
theorem mem_pds_of_localTr {prog : Program} {env : FnEnv} {gs : GlobalState}
    {p : PDId} {l : LocalLabel} {sp' : LocalState}
    (hus : UndeclaredSkip prog gs)
    (hloc : LocalTr env prog.capacity (gs.localStateOf p) l sp') : p ∈ prog.pds := by
  by_contra hp
  have hstate : gs.localStateOf p = ⟨.skip, gs.store p, gs.chan⟩ := by
    rw [GlobalState.localStateOf, hus p hp]
  rw [hstate] at hloc
  exact skip_no_localTr hloc

/-- **Per-label determinism, computation events** (`thm:determinism`, case
    `α`): the label names the stepping PD, so two `p.α`-transitions from one
    configuration are two local steps of `p` with the same base label, and
    `local_det_obs` makes their successors coincide. -/
theorem global_det_comp {prog : Program} {env : FnEnv} {gs gs₁ gs₂ : GlobalState}
    {q : PDId} {a : Var}
    (hus : UndeclaredSkip prog gs)
    (hdet : ∀ p ∈ prog.pds,
      BranchDisjointObs (env := env) (N := prog.capacity) (gs.proc p) ∧
      LocalWf (gs.proc p) ∧ BranchHeaded (gs.proc p))
    (h₁ : GlobalTr prog env gs (.comp q a) gs₁)
    (h₂ : GlobalTr prog env gs (.comp q a) gs₂) : gs₁ = gs₂ := by
  obtain ⟨l₁, sp₁, hb₁, hloc₁, rfl⟩ := globalTr_comp_inv h₁ rfl
  obtain ⟨l₂, sp₂, hb₂, hloc₂, rfl⟩ := globalTr_comp_inv h₂ rfl
  obtain ⟨hbdp, hlwf, hbh⟩ := hdet q (mem_pds_of_localTr hus hloc₁)
  have hg : (gs.proc q).recGuarded :=
    recGuarded_of_closed_allMuGuarded _ hlwf.1 hlwf.2.1
  rw [local_det_obs hbdp hg hbh (hb₁.trans hb₂.symm) hloc₁ hloc₂]

/-- **Per-label determinism, send labels** (`thm:determinism`, case `c!v`):
    endpoint routing — the mention lemma plus `DFInv`'s `MentionsBounded` and
    `ChanUsageWf` — pins both stepping PDs to `c`'s unique declared sender;
    `local_det_obs` then forces the same successor. -/
theorem global_det_send {prog : Program} {env : FnEnv} {gs gs₁ gs₂ : GlobalState}
    {c : ChanId} {v : Val}
    (hwf : WellFormed prog) (hdf : DFInv prog gs) (hus : UndeclaredSkip prog gs)
    (hdet : ∀ p ∈ prog.pds,
      BranchDisjointObs (env := env) (N := prog.capacity) (gs.proc p) ∧
      LocalWf (gs.proc p) ∧ BranchHeaded (gs.proc p))
    (h₁ : GlobalTr prog env gs (.send c v) gs₁)
    (h₂ : GlobalTr prog env gs (.send c v) gs₂) : gs₁ = gs₂ := by
  obtain ⟨p₁, l₁, sp₁, hb₁, hloc₁, rfl⟩ := globalTr_send_inv h₁ rfl
  obtain ⟨p₂, l₂, sp₂, hb₂, hloc₂, rfl⟩ := globalTr_send_inv h₂ rfl
  have hsender : ∀ (p : PDId) (l : LocalLabel) (sp : LocalState),
      l.base = .send c v →
      LocalTr env prog.capacity (gs.localStateOf p) l sp →
      p ∈ prog.pds ∧ ∃ ch, prog.chanDecl.lookup c = some ch ∧ ch.sender = p := by
    intro p l sp hb hloc
    have hp : p ∈ prog.pds := mem_pds_of_localTr hus hloc
    have hm : mentionsSend c (gs.proc p) := localTr_send_mentions hloc hb
    obtain ⟨⟨pd, hpd, _⟩, hmb⟩ := hdf p hp
    have hbody : mentionsSend c pd.notifiedBody := by
      have := hmb.1 c hm
      rwa [bodyOf_eq hpd] at this
    exact ⟨hp, (hwf.chanUsage p pd hpd).1 c hbody⟩
  obtain ⟨hp₁, ch₁, hch₁, hs₁⟩ := hsender p₁ l₁ sp₁ hb₁ hloc₁
  obtain ⟨hp₂, ch₂, hch₂, hs₂⟩ := hsender p₂ l₂ sp₂ hb₂ hloc₂
  have hch : ch₁ = ch₂ := by
    have := hch₁.symm.trans hch₂
    injection this
  have hpp : p₁ = p₂ := by rw [← hs₁, ← hs₂, hch]
  subst hpp
  obtain ⟨hbdp, hlwf, hbh⟩ := hdet p₁ hp₁
  have hg : (gs.proc p₁).recGuarded :=
    recGuarded_of_closed_allMuGuarded _ hlwf.1 hlwf.2.1
  rw [local_det_obs hbdp hg hbh (hb₁.trans hb₂.symm) hloc₁ hloc₂]

/-- **Per-label determinism, recv labels** (`thm:determinism`, case `c?v`):
    as for sends, with routing to `c`'s unique declared receiver. -/
theorem global_det_recv {prog : Program} {env : FnEnv} {gs gs₁ gs₂ : GlobalState}
    {c : ChanId} {v : Val}
    (hwf : WellFormed prog) (hdf : DFInv prog gs) (hus : UndeclaredSkip prog gs)
    (hdet : ∀ p ∈ prog.pds,
      BranchDisjointObs (env := env) (N := prog.capacity) (gs.proc p) ∧
      LocalWf (gs.proc p) ∧ BranchHeaded (gs.proc p))
    (h₁ : GlobalTr prog env gs (.recv c v) gs₁)
    (h₂ : GlobalTr prog env gs (.recv c v) gs₂) : gs₁ = gs₂ := by
  obtain ⟨p₁, l₁, sp₁, hb₁, hloc₁, rfl⟩ := globalTr_recv_inv h₁ rfl
  obtain ⟨p₂, l₂, sp₂, hb₂, hloc₂, rfl⟩ := globalTr_recv_inv h₂ rfl
  have hreceiver : ∀ (p : PDId) (l : LocalLabel) (sp : LocalState),
      l.base = .recv c v →
      LocalTr env prog.capacity (gs.localStateOf p) l sp →
      p ∈ prog.pds ∧ ∃ ch, prog.chanDecl.lookup c = some ch ∧ ch.receiver = p := by
    intro p l sp hb hloc
    have hp : p ∈ prog.pds := mem_pds_of_localTr hus hloc
    have hm : mentionsRecv c (gs.proc p) := localTr_recv_mentions hloc hb
    obtain ⟨⟨pd, hpd, _⟩, hmb⟩ := hdf p hp
    have hbody : mentionsRecv c pd.notifiedBody := by
      have := hmb.2 c hm
      rwa [bodyOf_eq hpd] at this
    exact ⟨hp, (hwf.chanUsage p pd hpd).2 c hbody⟩
  obtain ⟨hp₁, ch₁, hch₁, hr₁⟩ := hreceiver p₁ l₁ sp₁ hb₁ hloc₁
  obtain ⟨hp₂, ch₂, hch₂, hr₂⟩ := hreceiver p₂ l₂ sp₂ hb₂ hloc₂
  have hch : ch₁ = ch₂ := by
    have := hch₁.symm.trans hch₂
    injection this
  have hpp : p₁ = p₂ := by rw [← hr₁, ← hr₂, hch]
  subst hpp
  obtain ⟨hbdp, hlwf, hbh⟩ := hdet p₁ hp₁
  have hg : (gs.proc p₁).recGuarded :=
    recGuarded_of_closed_allMuGuarded _ hlwf.1 hlwf.2.1
  rw [local_det_obs hbdp hg hbh (hb₁.trans hb₂.symm) hloc₁ hloc₂]

end GlobalDet

/-!
## Status

Per-label determinism over the glts is proved for every label shape:
`global_det_comp`, `global_det_send`, `global_det_recv` here, `global_det_sync`
and the combined `global_det` in `Sync.lean`.

**Remaining**: instantiating the `hdet` bundle (`BranchDisjointObs ∧ LocalWf ∧
BranchHeaded` of each declared PD's runtime term) and the sync discipline at
reachable configurations. Reachable runtime terms are handler-shaped
(`handler` or `k ; handler`, `DeadlockFree.lean`), and the wrapper's bare
`rvar` tail falsifies `recGuarded`/`LocalWf` of the whole term, so the bundle
must be threaded through `HandlerShaped` (as `shaped_localTr_of_canStep` does
for `canStep`), and the syntactic Wf3 (`choicesWf`) must be bridged to the
semantic `BranchDisjointObs`.
-/

end CoreFi
