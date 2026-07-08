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

## Finding 1: bidirectional absorption falsified the statement — rule refined

With the original rule table, a send immediately followed by a computation
event admitted two big-steps under the same channel label: Seq-Pre with zero
absorption (stopping at the send) and Seq-Post (absorbing the trailing hidden
computation) — two distinct successors, both lifted by `G-Ileave`, falsifying
per-label successor uniqueness. The machine-checked counterexample
(`alts_label_not_deterministic`) is in this branch's first commit; **the
rule set is now refined to leading-only absorption** (Seq-Post removed,
`Alts.lean`), which kills that counterexample: trailing silent progress is
instead absorbed as the leading chain of the *next* event's big-step, so the
packaging is canonical.

The second nondeterminism source was *hiding-induced choice*: a state
co-enabling a computation-headed branch and another branch (e.g.
`(α → c!w → ρ₁) □ (c!e → ρ₂)`) yields two same-label big-steps via
different leading chains. This is closed by the **committedness** premise
on absorption (`CommittedTau`, `Alts.lean`): an absorbed hidden step must
be its state's only enabled move, so absorption never resolves a choice —
a choice-resolving hidden step stays an explicit (unobservable)
Collapse/Collapse-G big-step, and each resolved branch fires its events
from a different state. A strengthened (Wf3) — computation-headed branches
guard-exclusive with every sibling — is then needed only to guarantee
committedness holds everywhere in well-typed programs (keeping the
abstraction maximally collapsed) and for the trace-level "same inputs,
same outputs" reading; the per-label theorem no longer depends on it.

## Finding 2: the true ingredients ARE mechanisable

- **Endpoint routing** (`altsTr_send_mentions` and the local lemmas below):
  a channel-labelled (big-)step starts from a process that syntactically
  mentions the channel, which `ChanUsageWf` turns into the unique declared
  endpoint.
- **Local determinism** is already mechanised (`local_det`).

The remaining work towards the full per-label theorem is listed at the
bottom of this file.
-/

namespace CoreFi

open Cslib

-- ───────────────────────────────────────────────────────────────────
-- Finding 1: resolved by the leading-only absorption refinement
-- ───────────────────────────────────────────────────────────────────

/- The Seq-Post counterexample lived here; see the first commit of this
branch for the machine-checked version against the bidirectional rules. -/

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
      Relation.ReflTransGen (CommittedTau env N) t u →
      mentionsSend c u.proc → mentionsSend c t.proc := by
    intro t u hru hm
    induction hru with
    | refl => exact hm
    | tail _ hstep ih =>
        obtain ⟨a, hloc⟩ := tauStep_to_localTr hstep.1
        exact ih (localTr_mentions_back hloc hm)
  cases h with
  | collapse chain =>
      rcases hlab with h | ⟨b, h⟩ <;> simp at h
  | collapseG head chain =>
      rcases hlab with h | ⟨b, h⟩ <;> simp at h
  | seqPre chain step _ =>
      obtain ⟨l, hl, heq⟩ := step
      exact hchain chain (localTr_send_mentions hl (hbase heq.symm))
  | seqG head _ step hchan =>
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
## Road to full per-label determinism (after both rule refinements)

1. **Canonical absorption** — done by the rules: leading-only (no Seq-Post)
   and committed-only (`CommittedTau`). Committed chains are deterministic
   by definition, and a state offering a channel event is never committed,
   so competing derivations of one observable label must fire the event at
   the same state.
2. **Local determinism per observed label**: `local_det` modulo guard
   erasure — two steps with the same *base* event from one state coincide
   (the Wf3 disjointness argument; needs the observed-label variant of
   `BranchDisjointProc`). The main remaining proof work.
3. **Endpoint routing** (this file): the label picks the stepping PD.

Paper-side, the strengthened (Wf3) — computation-headed branches
guard-exclusive with every sibling — is recommended but now serves
effectiveness (maximal collapse) and the trace-level spirit, not the
theorem itself.
-/

end CoreFi
