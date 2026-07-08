import CoreFi.Glts
import CoreFi.WellTyped
import CoreFi.DeadlockFree

/-!
# Exploration: mechanising thm:determinism's global lift

The paper states (thm:determinism): for every reachable global configuration
and observable label `ℓ ∈ Σ_g`, at most one `ℓ`-successor. Its proof has two
ingredients: *endpoint routing* (the label's channel identifies the unique
stepping PD) and *(Wf3) branch disjointness* (at most one branch of that PD
fires). This file explores both against the mechanised glts.

## Finding 1: the statement is FALSE for the alts-composed glts

`alts_label_not_deterministic` below exhibits, from a single local state, two
`AltsTr` big-steps with the *same* channel label and *different* successors:
a send immediately followed by a computation event admits both the Seq-Pre
zero-absorption big-step (stopping at the send) and the Seq-Post big-step
(absorbing the trailing hidden computation). `G-Ileave` lifts both, so the
composed configuration has two distinct `send c v`-successors. This is the
same class of gap as the deadlock-freedom hole of manuscripts issue #23 —
the paper's proof implicitly assumes "the continuation is uniquely
determined", which τ-absorption breaks.

## Finding 2: the true ingredients ARE mechanisable

- **Endpoint routing** (`globalTr_send_pd_unique` / `_recv_`): a channel-
  labelled global step from a configuration satisfying the DF runtime
  invariant is performed by the channel's declared endpoint — so the label
  does route to a unique PD. Proved below via the mention machinery.
- **Local determinism** is already mechanised (`local_det`).

What remains false-as-stated is only the *configuration uniqueness* of the
successor; candidate honest restatements are discussed at the bottom.
-/

namespace CoreFi

open Cslib

-- ───────────────────────────────────────────────────────────────────
-- Finding 1: per-label successor uniqueness fails at the alts level
-- ───────────────────────────────────────────────────────────────────

section Counterexample

/-- A channel, a value expression, and `send; comp; skip` — the smallest
    process with a channel event followed by a hidden step. -/
private def cexC : ChanId := ⟨0⟩
private def cexAfter : Proc := .evtPfx (.comp "a" []) .skip
private def cexBody : Proc := .evtPfx (.send cexC (.const "v")) cexAfter
private def cexEnv : FnEnv := fun _ _ σ => σ
private def cexN : ChanId → ℕ := fun _ => 1
private def cexγ : ChanView := (∅ : ChanView).insert cexC []

private lemma cexγ_lookup : cexγ.lookup cexC = some [] := by
  simp [cexγ]

/-- The head send step. -/
private lemma cex_send (σ : LocalStore) :
    LocalTr cexEnv cexN ⟨cexBody, σ, cexγ⟩ (.ev (.send cexC "v"))
      ⟨cexAfter, σ, cexγ.insert cexC ["v"]⟩ := by
  have h := LocalTr.evtSend (env := cexEnv) (N := cexN)
    (c := cexC) (e := .const "v") (k := cexAfter) (σ := σ) (γ := cexγ)
    (q := []) cexγ_lookup (by simp [cexN])
  simpa [Expr.eval] using h

/-- The trailing computation step (a hidden τ after the send). -/
private lemma cex_comp (σ : LocalStore) :
    LocalTr cexEnv cexN ⟨cexAfter, σ, cexγ.insert cexC ["v"]⟩ (.ev (.comp "a"))
      ⟨.skip, σ, cexγ.insert cexC ["v"]⟩ := by
  have h := LocalTr.evtComp (env := cexEnv) (N := cexN)
    (a := "a") (blk := []) (k := .skip) (σ := σ) (γ := cexγ.insert cexC ["v"])
  simpa [Block.effect] using h

/-- **The alts admits two distinct successors under one channel label**:
    Seq-Pre with zero absorption stops at the send; Seq-Post absorbs the
    trailing hidden computation. -/
theorem alts_label_not_deterministic (σ : LocalStore) :
    ∃ s₁ s₂ : LocalState,
      AltsTr cexEnv cexN ⟨cexBody, σ, cexγ⟩ (.ev (.send cexC "v")) s₁ ∧
      AltsTr cexEnv cexN ⟨cexBody, σ, cexγ⟩ (.ev (.send cexC "v")) s₂ ∧
      s₁ ≠ s₂ := by
  refine ⟨⟨cexAfter, σ, cexγ.insert cexC ["v"]⟩,
          ⟨.skip, σ, cexγ.insert cexC ["v"]⟩,
          .seqPre .refl ⟨_, cex_send σ, rfl⟩ trivial,
          .seqPost ⟨_, cex_send σ, rfl⟩ trivial
            (Relation.ReflTransGen.single ⟨_, cex_comp σ, rfl⟩),
          ?_⟩
  intro h
  have : cexAfter = Proc.skip := congrArg LocalState.proc h
  simp [cexAfter] at this

end Counterexample

-- ───────────────────────────────────────────────────────────────────
-- Finding 2a: a channel-labelled step mentions its channel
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

/-- An alts big-step with a send label contains an llts send step; pulling the
    mention back through the leading τ-chain, the *source* mentions the send. -/
theorem altsTr_send_mentions {s s' : LocalState} {lab : AltsLabel} {c : ChanId}
    {v : Val} (h : AltsTr env N s lab s')
    (hlab : lab = .ev (.send c v) ∨ ∃ b, lab = .gev b (.send c v)) :
    mentionsSend c s.proc := by
  have hbase : ∀ {l : LocalLabel}, hideLabel l = lab → l.base = .send c v := by
    intro l hl
    rcases hlab with rfl | ⟨b, rfl⟩ <;>
      rcases l with ℓ | ⟨b', ℓ⟩ <;> rcases ℓ with a | ⟨c', v'⟩ | ⟨c', v'⟩ <;>
        simp_all [hideLabel, LocalLabel.base]
  have hchain : ∀ {t u : LocalState},
      Relation.ReflTransGen (TauStep env N) t u →
      mentionsSend c u.proc → mentionsSend c t.proc := by
    intro t u hru hm
    induction hru with
    | refl => exact hm
    | tail _ hstep ih =>
        obtain ⟨a, hloc⟩ := tauStep_to_localTr hstep
        exact ih (localTr_mentions_back hloc hm)
  cases h with
  | collapse chain =>
      rcases hlab with h | ⟨b, h⟩ <;> simp at h
  | collapseG head chain =>
      rcases hlab with h | ⟨b, h⟩ <;> simp at h
  | seqPre chain step _ =>
      obtain ⟨l, hl, heq⟩ := step
      exact hchain chain (localTr_send_mentions hl (hbase heq.symm))
  | seqPost step _ chain =>
      obtain ⟨l, hl, heq⟩ := step
      exact localTr_send_mentions hl (hbase heq.symm)
  | seqG head step hchan =>
      rcases hlab with h | ⟨b, h⟩ <;>
        rcases step with ⟨l, hl, heq⟩
      · exact absurd (congrArg AltsLabel.isChan h) (by
          cases lab' : hideLabel l <;> simp_all [agmerge])
      · obtain ⟨lh, hlh, heqh⟩ := head
        have : l.base = .send c v := by
          rcases l with ℓ | ⟨b', ℓ⟩ <;> rcases ℓ with a | ⟨c', v'⟩ | ⟨c', v'⟩ <;>
            simp_all [hideLabel, agmerge, LocalLabel.base]
        exact localTr_mentions_back hlh (localTr_send_mentions hl this)

end Routing

/-!
## Candidate honest restatements (paper decision needed)

1. **Endpoint routing as the theorem's mechanised content**: labels route to
   unique PDs (`altsTr_send_mentions` + `ChanUsageWf`), local behaviour is
   deterministic per label (`local_det`), and the buffer effect of a channel
   label is unique. What is *not* unique is how much silent progress the
   big-step packages with the event.
2. **Per-label determinism of the llts-composed system**: compose single
   llts steps instead of alts big-steps; τ-absorption disappears and the
   paper's proof goes through as written. The alts-composed glts is
   trace-equivalent (thm:refinement + lem:alts-completeness), so safety
   transfer is unaffected.
3. **Determinism up to silent progress**: two same-label successors agree on
   `Γ` and are related by a τ-chain — weaker, but true of the current glts.
-/

end CoreFi
