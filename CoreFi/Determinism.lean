import CoreFi.Llts
import CoreFi.WellTyped

/-!
# §6 Determinism (thm:determinism, local ingredient)

Reconstructed on the new local layer (guarded labels, γ in the local state).
**Fully proved — no sorries** (the old mechanisation sorry'd the Wf3 link and
the μ-unfold case).

`local_det`: for a process satisfying `BranchDisjointProc` and `BranchHeaded`,
the same starting state and the same label produce the same successor.
Proved by induction on `LocalTr`, using:

* `bdp_subst` — branch disjointness survives μ-unfolding. This needs
  `BranchHeaded`: every choice branch offers its first event *syntactically*
  (`[b] evt → ρ` shapes, as in all paper examples). **Audit finding**: with a
  bare-`rvar` branch (e.g. `μX. f→(X □ f→X)`) determinism genuinely fails
  after unfolding — Wf3's "branches offering the same event" is only
  well-defined for syntactically headed branches, so the paper's Wf3 should
  state this shape requirement (currently implicit in its examples);
* `canStep_of_localTr` (`Llts.lean`) to rule out an `Ext-Default` firing
  alongside an actual step of a branch it assumes stuck — this also makes
  branch-vs-default disjointness conditions in `BranchDisjointProc` redundant;
* `terminated_no_localTr` to rule out `Seq`/`Seq-Term` clashing (a process
  cannot be simultaneously terminated and mid-step);
* `gmerge` injectivity to line up `Guard-T`'s two derivations;
* `Send`/`Loss` never clash: their buffer conditions on the same queue are
  mutually exclusive.

Remaining (tracked in the audit): the syntactic Wf3 → `BranchDisjointProc`
bridge (requires re-basing `WellTyped.firstChanEvent` on headed branches),
and the alts/glts lift of per-label determinism.
-/

namespace CoreFi

variable {env : FnEnv} {N : ChanId → ℕ}

-- ───────────────────────────────────────────────────────────────────
-- §6.1  BranchDisjointProc — the local determinism ingredient
-- ───────────────────────────────────────────────────────────────────

/-- `BranchDisjointProc ρ`: for every `extChoice`/`extChoiceDefault` node in
    `ρ`, no two distinct branches can produce the *same label* from the *same*
    `(σ, γ)`. (`recGuarded` is threaded in separately, at the point of use, to
    justify the `mu` case's substitution step — it plays no role here.) -/
def BranchDisjointProc : Proc → Prop
  | .skip | .div | .rvar _ => True
  | .seq ρ₁ ρ₂ => BranchDisjointProc ρ₁ ∧ BranchDisjointProc ρ₂
  | .evtPfx _ k => BranchDisjointProc k
  | .guard _ ρ => BranchDisjointProc ρ
  | .mu _ ρ => BranchDisjointProc ρ
  | .extChoice ρ₁ ρ₂ =>
      BranchDisjointProc ρ₁ ∧ BranchDisjointProc ρ₂ ∧
      (∀ (σ : LocalStore) (γ : ChanView) (l : LocalLabel) (s₁ s₂ : LocalState),
        LocalTr env N ⟨ρ₁, σ, γ⟩ l s₁ → LocalTr env N ⟨ρ₂, σ, γ⟩ l s₂ → False)
  | .extChoiceDefault ρ₁ ρ₂ ρ_d =>
      -- No branch-vs-default disjointness needed: Ext-Default's negative
      -- premises (`¬ canStep ρᵢ`) already exclude a branch firing alongside
      -- the default, via `canStep_of_localTr`.
      BranchDisjointProc ρ₁ ∧ BranchDisjointProc ρ₂ ∧ BranchDisjointProc ρ_d ∧
      (∀ σ γ l s₁ s₂, LocalTr env N ⟨ρ₁, σ, γ⟩ l s₁ → LocalTr env N ⟨ρ₂, σ, γ⟩ l s₂ → False)

-- ── BDP projections ─────────────────────────────────────────────────

private lemma bdp_seq₁ {ρ₁ ρ₂ : Proc} (h : BranchDisjointProc (env := env) (N := N) (.seq ρ₁ ρ₂)) :
    BranchDisjointProc (env := env) (N := N) ρ₁ := h.1
private lemma bdp_seq₂ {ρ₁ ρ₂ : Proc} (h : BranchDisjointProc (env := env) (N := N) (.seq ρ₁ ρ₂)) :
    BranchDisjointProc (env := env) (N := N) ρ₂ := h.2
private lemma bdp_ext₁ {ρ₁ ρ₂ : Proc} (h : BranchDisjointProc (env := env) (N := N) (.extChoice ρ₁ ρ₂)) :
    BranchDisjointProc (env := env) (N := N) ρ₁ := h.1
private lemma bdp_ext₂ {ρ₁ ρ₂ : Proc} (h : BranchDisjointProc (env := env) (N := N) (.extChoice ρ₁ ρ₂)) :
    BranchDisjointProc (env := env) (N := N) ρ₂ := h.2.1
private lemma bdp_ext_disj {ρ₁ ρ₂ : Proc} (h : BranchDisjointProc (env := env) (N := N) (.extChoice ρ₁ ρ₂)) :
    ∀ σ γ l s₁ s₂, LocalTr env N ⟨ρ₁, σ, γ⟩ l s₁ → LocalTr env N ⟨ρ₂, σ, γ⟩ l s₂ → False := h.2.2
private lemma bdp_extDef₁ {ρ₁ ρ₂ ρ_d : Proc}
    (h : BranchDisjointProc (env := env) (N := N) (.extChoiceDefault ρ₁ ρ₂ ρ_d)) :
    BranchDisjointProc (env := env) (N := N) ρ₁ := h.1
private lemma bdp_extDef₂ {ρ₁ ρ₂ ρ_d : Proc}
    (h : BranchDisjointProc (env := env) (N := N) (.extChoiceDefault ρ₁ ρ₂ ρ_d)) :
    BranchDisjointProc (env := env) (N := N) ρ₂ := h.2.1
private lemma bdp_extDefD {ρ₁ ρ₂ ρ_d : Proc}
    (h : BranchDisjointProc (env := env) (N := N) (.extChoiceDefault ρ₁ ρ₂ ρ_d)) :
    BranchDisjointProc (env := env) (N := N) ρ_d := h.2.2.1
private lemma bdp_extDef_disj12 {ρ₁ ρ₂ ρ_d : Proc}
    (h : BranchDisjointProc (env := env) (N := N) (.extChoiceDefault ρ₁ ρ₂ ρ_d)) :
    ∀ σ γ l s₁ s₂, LocalTr env N ⟨ρ₁, σ, γ⟩ l s₁ → LocalTr env N ⟨ρ₂, σ, γ⟩ l s₂ → False :=
  h.2.2.2

-- ───────────────────────────────────────────────────────────────────
-- §6.1b  Headed branches — the shape that makes Wf3 substitution-stable
-- ───────────────────────────────────────────────────────────────────

/-- A term whose *surface* (the part the first transition inspects) is fixed
    syntax: guards, event prefixes, terminal `skip`/`div`, and nested choices
    (the n-ary choice encoding). Bare `rvar`, `mu`, and `seq` are excluded.
    A choice branch of this shape offers its first event *syntactically*, so
    μ-unfolding (substitution) cannot change the labels it offers. -/
def headed : Proc → Prop
  | .skip | .div => True
  | .evtPfx _ _ => True
  | .guard _ ρ => headed ρ
  | .extChoice ρ₁ ρ₂ => headed ρ₁ ∧ headed ρ₂
  | .extChoiceDefault ρ₁ ρ₂ ρ_d => headed ρ₁ ∧ headed ρ₂ ∧ headed ρ_d
  | .seq _ _ | .mu _ _ | .rvar _ => False

/-- Every external choice in the term has `headed` branches (and default).
    All paper examples have this shape (`[b] evt → ρ` branches; `default Skip`).
    A bare-`rvar` branch — e.g. `μX. f→(X □ f→X)` — is excluded: after
    unfolding, such a choice offers the same event from both branches with no
    guard to separate them, so determinism genuinely fails (audit finding;
    Wf3's "branches offering the same event" is only well-defined when each
    branch's first event is syntactically determined). -/
def BranchHeaded : Proc → Prop
  | .skip | .div | .rvar _ => True
  | .seq ρ₁ ρ₂ => BranchHeaded ρ₁ ∧ BranchHeaded ρ₂
  | .evtPfx _ k => BranchHeaded k
  | .guard _ ρ => BranchHeaded ρ
  | .mu _ ρ => BranchHeaded ρ
  | .extChoice ρ₁ ρ₂ =>
      headed ρ₁ ∧ headed ρ₂ ∧ BranchHeaded ρ₁ ∧ BranchHeaded ρ₂
  | .extChoiceDefault ρ₁ ρ₂ ρ_d =>
      -- ρ_d need not be headed: it is never compared for branch disjointness
      -- (Ext-Default's negative premises exclude branch-vs-default clashes),
      -- so the `default X` else-continue idiom is admissible.
      headed ρ₁ ∧ headed ρ₂ ∧
      BranchHeaded ρ₁ ∧ BranchHeaded ρ₂ ∧ BranchHeaded ρ_d

/-- A headed term is trivially `recGuarded`: both predicates stop at event
    prefixes, and `headed` excludes the only failing case (`rvar`). -/
theorem headed_recGuarded : ∀ (ρ : Proc), headed ρ → ρ.recGuarded
  | .skip, _ | .div, _ => trivial
  | .evtPfx _ _, _ => trivial
  | .guard _ ρ, h => headed_recGuarded ρ h
  | .extChoice ρ₁ ρ₂, h => ⟨headed_recGuarded ρ₁ h.1, headed_recGuarded ρ₂ h.2⟩
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, h =>
      ⟨headed_recGuarded ρ₁ h.1, headed_recGuarded ρ₂ h.2.1, headed_recGuarded ρ_d h.2.2⟩

/-- Substitution preserves headedness (it only rewrites *under* event
    prefixes, never the surface). -/
theorem headed_subst {x : Var} {A : Proc} :
    ∀ (ρ : Proc), headed ρ → headed (substProc x A ρ)
  | .skip, _ | .div, _ => trivial
  | .evtPfx _ _, _ => trivial
  | .guard _ ρ, h => headed_subst ρ h
  | .extChoice ρ₁ ρ₂, h => ⟨headed_subst ρ₁ h.1, headed_subst ρ₂ h.2⟩
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, h =>
      ⟨headed_subst ρ₁ h.1, headed_subst ρ₂ h.2.1, headed_subst ρ_d h.2.2⟩

/-- Substitution preserves `BranchHeaded`, provided the substituend is itself
    `BranchHeaded` (its choice nodes are planted verbatim). -/
theorem branchHeaded_subst {x : Var} {A : Proc} (hA : BranchHeaded A) :
    ∀ (ρ : Proc), BranchHeaded ρ → BranchHeaded (substProc x A ρ)
  | .skip, _ | .div, _ => trivial
  | .rvar y, _ => by
      by_cases hxy : x == y
      · simp only [substProc, if_pos hxy]; exact hA
      · simp only [substProc, if_neg hxy]; trivial
  | .seq ρ₁ ρ₂, h => ⟨branchHeaded_subst hA ρ₁ h.1, branchHeaded_subst hA ρ₂ h.2⟩
  | .evtPfx _ k, h => branchHeaded_subst hA k h
  | .guard _ ρ, h => branchHeaded_subst hA ρ h
  | .extChoice ρ₁ ρ₂, h =>
      ⟨headed_subst ρ₁ h.1, headed_subst ρ₂ h.2.1,
       branchHeaded_subst hA ρ₁ h.2.2.1, branchHeaded_subst hA ρ₂ h.2.2.2⟩
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, h =>
      ⟨headed_subst ρ₁ h.1, headed_subst ρ₂ h.2.1,
       branchHeaded_subst hA ρ₁ h.2.2.1, branchHeaded_subst hA ρ₂ h.2.2.2.1,
       branchHeaded_subst hA ρ_d h.2.2.2.2⟩
  | .mu y ρ', h => by
      by_cases hxy : x == y
      · simpa only [substProc, if_pos hxy] using h
      · show BranchHeaded (substProc x A (.mu y ρ'))
        rw [substProc, if_neg hxy]
        exact branchHeaded_subst hA ρ' h

/-- **Label stability of headed terms**: a first step of the substituted term
    is matched, with the *same label*, by a first step of the original. The
    surface of a headed term is untouched by substitution; only continuations
    (and hence successor states) differ. -/
theorem headed_localTr_subst {env : FnEnv} {N : ChanId → ℕ} {x : Var} {A : Proc}
    {σ : LocalStore} {γ : ChanView} {l : LocalLabel} {s' : LocalState} :
    ∀ (ρ : Proc), headed ρ → LocalTr env N ⟨substProc x A ρ, σ, γ⟩ l s' →
      ∃ s'', LocalTr env N ⟨ρ, σ, γ⟩ l s''
  | .skip, _, h => by simp only [substProc] at h; cases h
  | .div, _, h => by
      simp only [substProc] at h
      cases h with
      | divStep => exact ⟨_, .divStep⟩
  | .evtPfx e k, _, h => by
      simp only [substProc] at h
      cases h with
      | evtComp => exact ⟨_, .evtComp⟩
      | evtSend hq hlt => exact ⟨_, .evtSend hq hlt⟩
      | evtLoss hq hfull => exact ⟨_, .evtLoss hq hfull⟩
      | evtRecv hq => exact ⟨_, .evtRecv hq⟩
  | .guard b ρ', hh, h => by
      simp only [substProc] at h
      cases h with
      | guardT hb hstep =>
          obtain ⟨s'', hstep'⟩ := headed_localTr_subst ρ' hh hstep
          exact ⟨_, .guardT hb hstep'⟩
  | .extChoice ρ₁ ρ₂, hh, h => by
      simp only [substProc] at h
      cases h with
      | extL hstep =>
          obtain ⟨s'', hstep'⟩ := headed_localTr_subst ρ₁ hh.1 hstep
          exact ⟨_, .extL hstep'⟩
      | extR hstep =>
          obtain ⟨s'', hstep'⟩ := headed_localTr_subst ρ₂ hh.2 hstep
          exact ⟨_, .extR hstep'⟩
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, hh, h => by
      simp only [substProc] at h
      cases h with
      | extDefaultL hstep =>
          obtain ⟨s'', hstep'⟩ := headed_localTr_subst ρ₁ hh.1 hstep
          exact ⟨_, .extDefaultL hstep'⟩
      | extDefaultR hstep =>
          obtain ⟨s'', hstep'⟩ := headed_localTr_subst ρ₂ hh.2.1 hstep
          exact ⟨_, .extDefaultR hstep'⟩
      | extDefault hn₁ hn₂ hstep =>
          obtain ⟨s'', hstep'⟩ := headed_localTr_subst ρ_d hh.2.2 hstep
          rw [canStep_subst (headed_recGuarded ρ₁ hh.1)] at hn₁
          rw [canStep_subst (headed_recGuarded ρ₂ hh.2.1)] at hn₂
          exact ⟨_, .extDefault hn₁ hn₂ hstep'⟩

/-- `BranchDisjointProc` is stable under substitution of a branch-headed,
    branch-disjoint term — the key fact for determinism across μ-unfolding.
    New choice nodes come either verbatim from the substituend (`hA`/`hAd`),
    or from `ρ` with substituted branches: headedness keeps the offered labels
    unchanged (`headed_localTr_subst`), so the original disjointness applies. -/
theorem bdp_subst {x : Var} {A : Proc}
    (hAd : BranchDisjointProc (env := env) (N := N) A) :
    ∀ (ρ : Proc), BranchHeaded ρ → BranchDisjointProc (env := env) (N := N) ρ →
      BranchDisjointProc (env := env) (N := N) (substProc x A ρ)
  | .skip, _, _ | .div, _, _ => trivial
  | .rvar y, _, _ => by
      by_cases hxy : x == y
      · simp only [substProc, if_pos hxy]; exact hAd
      · simp only [substProc, if_neg hxy]; trivial
  | .seq ρ₁ ρ₂, hh, hd => ⟨bdp_subst hAd ρ₁ hh.1 hd.1, bdp_subst hAd ρ₂ hh.2 hd.2⟩
  | .evtPfx _ k, hh, hd => bdp_subst hAd k hh hd
  | .guard _ ρ, hh, hd => bdp_subst hAd ρ hh hd
  | .mu y ρ', hh, hd => by
      by_cases hxy : x == y
      · simpa only [substProc, if_pos hxy] using hd
      · show BranchDisjointProc (substProc x A (.mu y ρ'))
        rw [substProc, if_neg hxy]
        exact bdp_subst hAd ρ' hh hd
  | .extChoice ρ₁ ρ₂, hh, hd => by
      refine ⟨bdp_subst hAd ρ₁ hh.2.2.1 hd.1, bdp_subst hAd ρ₂ hh.2.2.2 hd.2.1, ?_⟩
      intro σ γ l s₁ s₂ h₁ h₂
      obtain ⟨s₁', h₁'⟩ := headed_localTr_subst ρ₁ hh.1 h₁
      obtain ⟨s₂', h₂'⟩ := headed_localTr_subst ρ₂ hh.2.1 h₂
      exact hd.2.2 σ γ l s₁' s₂' h₁' h₂'
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, hh, hd => by
      refine ⟨bdp_subst hAd ρ₁ hh.2.2.1 hd.1, bdp_subst hAd ρ₂ hh.2.2.2.1 hd.2.1,
        bdp_subst hAd ρ_d hh.2.2.2.2 hd.2.2.1, ?_⟩
      intro σ γ l s₁ s₂ h₁ h₂
      obtain ⟨s₁', h₁'⟩ := headed_localTr_subst ρ₁ hh.1 h₁
      obtain ⟨s₂', h₂'⟩ := headed_localTr_subst ρ₂ hh.2.1 h₂
      exact hd.2.2.2 σ γ l s₁' s₂' h₁' h₂'

-- ───────────────────────────────────────────────────────────────────
-- §6.2  Guard-label algebra: `gmerge b` is injective
-- ───────────────────────────────────────────────────────────────────

/-- Structural depth of a guard formula — used only to show `BExpr.and b b' ≠ b`
    (a compound formula can't equal one of its own strict subterms). -/
private def BExpr.depth : BExpr → ℕ
  | .tt | .ff | .eq _ _ => 0
  | .not b => b.depth + 1
  | .and b₁ b₂ | .or b₁ b₂ => max b₁.depth b₂.depth + 1

private theorem and_ne_left (b b' : BExpr) : BExpr.and b b' ≠ b := by
  intro h
  have hd : (BExpr.and b b').depth = b.depth := by rw [h]
  simp only [BExpr.depth] at hd
  omega

private theorem gmerge_inj {b : BExpr} {l₁ l₂ : LocalLabel} (h : gmerge b l₁ = gmerge b l₂) :
    l₁ = l₂ := by
  cases l₁ with
  | ev ℓ₁ =>
    cases l₂ with
    | ev ℓ₂ => simp only [gmerge, LocalLabel.gev.injEq] at h; simp [h.2]
    | gev b₂ ℓ₂ =>
      simp only [gmerge, LocalLabel.gev.injEq] at h
      exact absurd h.1.symm (and_ne_left b b₂)
  | gev b₁ ℓ₁ =>
    cases l₂ with
    | ev ℓ₂ =>
      simp only [gmerge, LocalLabel.gev.injEq] at h
      exact absurd h.1 (and_ne_left b b₁)
    | gev b₂ ℓ₂ =>
      simp only [gmerge, LocalLabel.gev.injEq] at h
      injection h.1 with _ hb₁₂
      simp [hb₁₂, h.2]

-- ───────────────────────────────────────────────────────────────────
-- §6.3  Local determinism (thm:determinism, local ingredient)
-- ───────────────────────────────────────────────────────────────────

/-- **Local determinism**: for a branch-disjoint, branch-headed, guarded
    process, the same starting state and the same label produce the same
    successor state.
    `BranchDisjointProc` rules out cross-branch clashes at every choice node;
    `BranchHeaded` makes that disjointness stable under μ-unfolding
    (`bdp_subst`); `recGuarded` justifies the `mu` case's `canStep` bookkeeping;
    `Send`/`Loss` never clash because `γ.lookup c` is a function (the room/full
    conditions on the *same* queue are mutually exclusive); a branch firing
    alongside `Ext-Default` is excluded by the negative premises via
    `canStep_of_localTr`; `Seq`/`Seq-Term` never clash by
    `terminated_no_localTr`; `Guard-T`'s two derivations line up via `gmerge`
    injectivity. -/
theorem local_det {s s₁ s₂ l}
    (hbdp : BranchDisjointProc (env := env) (N := N) s.proc) (hg : s.proc.recGuarded)
    (hbh : BranchHeaded s.proc)
    (h₁ : LocalTr env N s l s₁) (h₂ : LocalTr env N s l s₂) :
    s₁ = s₂ := by
  induction h₁ generalizing s₂ with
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
      | evtRecv hq' =>
          rw [hq] at hq'
          injection hq' with hq'
          injection hq' with _ hq'
          rw [hq']
  | @guardT b ρ' ρ₁' σ σ₁' γ γ₁' l₁ hb hstep ih =>
      generalize hL : gmerge b l₁ = L at h₂
      cases h₂ with
      | guardT hb₂ hstep₂ =>
          cases gmerge_inj hL
          exact ih hbdp hg hbh hstep₂
  | @extL ρ₁ ρ₁' ρ₂ σ σ' γ γ' l₁ hstep ih =>
      cases h₂ with
      | extL hstep₂ => exact ih (bdp_ext₁ hbdp) hg.1 hbh.2.2.1 hstep₂
      | extR hstep₂ => exact (bdp_ext_disj hbdp _ _ _ _ _ hstep hstep₂).elim
  | @extR ρ₁ ρ₂ ρ₂' σ σ' γ γ' l₁ hstep ih =>
      cases h₂ with
      | extL hstep₂ => exact (bdp_ext_disj hbdp _ _ _ _ _ hstep₂ hstep).elim
      | extR hstep₂ => exact ih (bdp_ext₂ hbdp) hg.2 hbh.2.2.2 hstep₂
  | @extDefaultL ρ₁ ρ₁' ρ₂ ρ_d σ σ' γ γ' l₁ hstep ih =>
      cases h₂ with
      | extDefaultL hstep₂ => exact ih (bdp_extDef₁ hbdp) hg.1 hbh.2.2.1 hstep₂
      | extDefaultR hstep₂ => exact (bdp_extDef_disj12 hbdp _ _ _ _ _ hstep hstep₂).elim
      | extDefault h₂1 _ _ => exact (h₂1 (canStep_of_localTr hstep hg.1)).elim
  | @extDefaultR ρ₁ ρ₂ ρ₂' ρ_d σ σ' γ γ' l₁ hstep ih =>
      cases h₂ with
      | extDefaultL hstep₂ => exact (bdp_extDef_disj12 hbdp _ _ _ _ _ hstep₂ hstep).elim
      | extDefaultR hstep₂ => exact ih (bdp_extDef₂ hbdp) hg.2.1 hbh.2.2.2.1 hstep₂
      | extDefault _ h₂2 _ => exact (h₂2 (canStep_of_localTr hstep hg.2.1)).elim
  | @extDefault ρ₁ ρ₂ ρ_d ρ_d' σ σ' γ γ' l₁ h₁1 h₁2 hstep ih =>
      cases h₂ with
      | extDefaultL hstep₂ => exact (h₁1 (canStep_of_localTr hstep₂ hg.1)).elim
      | extDefaultR hstep₂ => exact (h₁2 (canStep_of_localTr hstep₂ hg.2.1)).elim
      | extDefault _ _ hstep₂ => exact ih (bdp_extDefD hbdp) hg.2.2 hbh.2.2.2.2 hstep₂
  | @seqStep ρ₁ ρ₁' ρ₂ σ σ' γ γ' l₁ hstep ih =>
      cases h₂ with
      | seqStep hstep₂ =>
          injection ih (bdp_seq₁ hbdp) hg.1 hbh.1 hstep₂ with h1 h2 h3
          subst h1; subst h2; subst h3; rfl
      | seqTerm hterm₂ _ => exact absurd hstep (fun h => terminated_no_localTr hterm₂ hg.1 h)
  | @seqTerm ρ₁ ρ₂ ρ₂' σ σ' γ γ' l₁ hterm hstep ih =>
      cases h₂ with
      | seqStep hstep₂ => exact absurd hstep₂ (fun h => terminated_no_localTr hterm hg.1 h)
      | seqTerm _ hstep₂ => exact ih (bdp_seq₂ hbdp) hg.2 hbh.2 hstep₂
  | @muUnfold x ρ' ρ'' σ σ' γ γ' l₁ hstep ih =>
      cases h₂ with
      | muUnfold hstep₂ =>
          exact ih (bdp_subst hbdp ρ' hbh hbdp) (recGuarded_subst ρ' hg)
            (branchHeaded_subst hbh ρ' hbh) hstep₂

end CoreFi
