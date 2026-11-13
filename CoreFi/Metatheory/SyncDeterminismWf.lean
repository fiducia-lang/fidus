module

public import CoreFi.Metatheory.DeterminismWf

/-!
# Offer determinism from well-formedness, and the sync clause along runs

`G-Sync` fires a rendezvous from a `SendOffer` of the sender and a
`RecvOffer` of the receiver. Per-label determinism of rendezvous labels
therefore needs offer determinism: two send offers on the same sync channel
from one local state agree on the value and the continuation, and two
receive offers of the same value agree on the continuation.

Offers are structural and do **not** witness `canStep`: a branch under a `default` may be stuck yet still *offer*, so
`Ext-Default`'s negative premises do not separate a branch offer from a
default-arm offer the way they separate steps. This is exactly what the sync
clause of Wf3 (`defaultSyncFree`, `WellFormed.lean`) rules out: no branch
under a `default` heads a sync-channel event, so on a **sync** channel a
default choice offers only through its default arm. Offer determinism is
thus proved here from `LocalWf` plus `defaultSyncFree` at the declared sync
channels.

The sync clause must accompany the term along runs: `defaultSyncFree` is
preserved by substitution, local steps and offers, and `DetInv` carries it,
with the `LocalWf` bundle, for every declared PD's residual along `GlobalTr`
runs; a PD's invocation then has both (`DetInv.invocation`), the fresh body's
coming from `WellFormed`.
-/

@[expose] public section

namespace CoreFi

variable {env : FnEnv} {N : ChanId → ℕ}

-- ───────────────────────────────────────────────────────────────────
-- The sync clause under substitution, steps and offers
-- ───────────────────────────────────────────────────────────────────

section SyncFree
variable {isSync : ChanId → Prop}

/-- `defaultHeads P` survives substitution into a `choicesWf`/`branchWf`
    term: the branches of a default choice are rewritten pointwise
    (`branchesOf_subst`) with their head events unchanged
    (`evtHead_subst_leaf`). -/
theorem defaultHeads_subst {P : Option EvtHead → Prop} {x : Var} {A : Proc}
    (hA : defaultHeads P A) :
    ∀ ρ : Proc, (choicesWf ρ ∨ branchWf ρ) → defaultHeads P ρ → defaultHeads P (substProc x A ρ)
  | .skip, _, _ => trivial
  | .div, _, _ => trivial
  | .rvar y, _, _ => by
      by_cases hxy : x = y
      · subst hxy; simpa [substProc] using hA
      · have hbeq : ¬ (x == y) := by simpa [beq_iff_eq] using hxy
        show defaultHeads P (if x == y then A else .rvar y)
        rw [ite_eq_right hbeq]; trivial
  | .seq ρ₁ ρ₂, hw, hd => by
      have hw' : choicesWf (.seq ρ₁ ρ₂) := hw.elim id (fun h => h.elim)
      exact ⟨defaultHeads_subst hA ρ₁ (Or.inl hw'.1) hd.1,
             defaultHeads_subst hA ρ₂ (Or.inl hw'.2) hd.2⟩
  | .evtPfx _ k, hw, hd => by
      have hw' : choicesWf k := hw.elim id id
      exact defaultHeads_subst hA k (Or.inl hw') hd
  | .guard _ ρ, hw, hd => by
      have hw' : branchWf ρ := hw.elim (fun h => h.elim) id
      exact defaultHeads_subst hA ρ (Or.inr hw') hd
  | .extChoice ρ₁ ρ₂, hw, hd => by
      have hb : branchWf ρ₁ ∧ branchWf ρ₂ := hw.elim (fun h => ⟨h.1, h.2.1⟩) id
      exact ⟨defaultHeads_subst hA ρ₁ (Or.inr hb.1) hd.1,
             defaultHeads_subst hA ρ₂ (Or.inr hb.2) hd.2⟩
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, hw, hd => by
      have hw' : choicesWf (.extChoiceDefault ρ₁ ρ₂ ρ_d) := hw.elim id (fun h => h.elim)
      obtain ⟨hb₁, hb₂, -, hwd⟩ := hw'
      obtain ⟨hcl, hd₁, hd₂, hdd⟩ := hd
      show defaultHeads P
        (.extChoiceDefault (substProc x A ρ₁) (substProc x A ρ₂) (substProc x A ρ_d))
      refine ⟨?_, defaultHeads_subst hA ρ₁ (Or.inr hb₁) hd₁,
        defaultHeads_subst hA ρ₂ (Or.inr hb₂) hd₂,
        defaultHeads_subst hA ρ_d (Or.inl hwd) hdd⟩
      intro pr hpr
      rw [branchesOf_subst ρ₁ hb₁, branchesOf_subst ρ₂ hb₂, ← List.map_append,
        List.mem_map] at hpr
      obtain ⟨q, hq, rfl⟩ := hpr
      have hshape : (∃ e k, q.2 = Proc.evtPfx e k) ∨ q.2 = Proc.div := by
        rcases List.mem_append.mp hq with h | h
        · exact branchesOf_shape ρ₁ hb₁ q h
        · exact branchesOf_shape ρ₂ hb₂ q h
      show P (evtHead (substProc x A q.2))
      rw [evtHead_subst_leaf hshape]
      exact hcl q hq
  | .mu y ρ, hw, hd => by
      have hw' : choicesWf ρ := hw.elim id (fun h => h.elim)
      by_cases hxy : x = y
      · subst hxy; simpa [substProc] using hd
      · have hbeq : ¬ (x == y) := by simpa [beq_iff_eq] using hxy
        show defaultHeads P (if x == y then .mu y ρ else .mu y (substProc x A ρ))
        rw [ite_eq_right hbeq]
        exact defaultHeads_subst hA ρ (Or.inl hw') hd

/-- The sync clause survives substitution of a sync-free term. -/
theorem defaultSyncFree_subst {x : Var} {A : Proc} (hA : defaultSyncFree isSync A) :
    ∀ ρ : Proc, (choicesWf ρ ∨ branchWf ρ) → defaultSyncFree isSync ρ →
      defaultSyncFree isSync (substProc x A ρ) :=
  defaultHeads_subst hA

/-- `defaultHeads P` is preserved by every local step (side conditions as in
    `localWf_preserved`, which supplies the bundle for the μ-unfold case). -/
theorem defaultHeads_localTr {P : Option EvtHead → Prop} {s : LocalState} {l : LocalLabel}
    {s' : LocalState} (h : LocalTr env N s l s') :
    s.proc.closed → s.proc.allMuGuarded → s.proc.musClosed →
    (choicesWf s.proc ∨ branchWf s.proc) →
    defaultHeads P s.proc → defaultHeads P s'.proc := by
  induction h with
  | divStep => intro _ _ _ _ hd; exact hd
  | evtComp => intro _ _ _ _ hd; exact hd
  | evtSend _ _ => intro _ _ _ _ hd; exact hd
  | evtLoss _ _ => intro _ _ _ _ hd; exact hd
  | evtRecv _ => intro _ _ _ _ hd; exact hd
  | guardT _ _ ih =>
      intro hc hg hm hw hd
      exact ih hc hg hm (Or.inr (hw.elim (fun h => h.elim) id)) hd
  | extL _ ih =>
      intro hc hg hm hw hd
      exact ih hc.1 hg.1 hm.1 (Or.inr (hw.elim (fun h => h.1) (fun h => h.1))) hd.1
  | extR _ ih =>
      intro hc hg hm hw hd
      exact ih hc.2 hg.2 hm.2 (Or.inr (hw.elim (fun h => h.2.1) (fun h => h.2))) hd.2
  | extDefaultL _ ih =>
      intro hc hg hm hw hd
      exact ih hc.1 hg.1 hm.1 (Or.inr (hw.elim (fun h => h.1) (fun h => h.elim))) hd.2.1
  | extDefaultR _ ih =>
      intro hc hg hm hw hd
      exact ih hc.2.1 hg.2.1 hm.2.1 (Or.inr (hw.elim (fun h => h.2.1) (fun h => h.elim))) hd.2.2.1
  | extDefault _ _ _ ih =>
      intro hc hg hm hw hd
      exact ih hc.2.2 hg.2.2 hm.2.2 (Or.inl (hw.elim (fun h => h.2.2.2) (fun h => h.elim))) hd.2.2.2
  | seqStep _ ih =>
      intro hc hg hm hw hd
      have hw' := hw.elim id (fun h => h.elim)
      exact ⟨ih hc.1 hg.1 hm.1 (Or.inl hw'.1) hd.1, hd.2⟩
  | seqTerm _ _ ih =>
      intro hc hg hm hw hd
      have hw' := hw.elim id (fun h => h.elim)
      exact ih hc.2 hg.2 hm.2 (Or.inl hw'.2) hd.2
  | @muUnfold y ρ _ _ _ _ _ _ _ ih =>
      intro hc hg hm hw hd
      have hw' : choicesWf (Proc.mu y ρ) := hw.elim id (fun h => h.elim)
      exact ih (Proc.closed_substProc hc hc) (allMuGuarded_subst hg ρ hm.2 hg.2)
        (musClosed_subst hm ρ hm.2) (Or.inl (choicesWf_subst hw' hm ρ hm.2 hw'))
        (defaultHeads_subst hd ρ (Or.inl hw') hd)

/-- The sync clause is preserved by every local step. -/
theorem defaultSyncFree_localTr {s : LocalState} {l : LocalLabel} {s' : LocalState}
    (h : LocalTr env N s l s') :
    s.proc.closed → s.proc.allMuGuarded → s.proc.musClosed →
    (choicesWf s.proc ∨ branchWf s.proc) →
    defaultSyncFree isSync s.proc → defaultSyncFree isSync s'.proc :=
  defaultHeads_localTr h

/-- `defaultSyncFree` is preserved by firing a send offer. -/
theorem defaultSyncFree_sendOffer {s : LocalState} {c : ChanId} {v : Val} {s' : LocalState}
    (h : SendOffer env N s c v s') :
    s.proc.closed → s.proc.allMuGuarded → s.proc.musClosed →
    (choicesWf s.proc ∨ branchWf s.proc) →
    defaultSyncFree isSync s.proc → defaultSyncFree isSync s'.proc := by
  induction h with
  | here => intro _ _ _ _ hd; exact hd
  | guardT _ _ ih =>
      intro hc hg hm hw hd
      exact ih hc hg hm (Or.inr (hw.elim (fun h => h.elim) id)) hd
  | extL _ ih =>
      intro hc hg hm hw hd
      exact ih hc.1 hg.1 hm.1 (Or.inr (hw.elim (fun h => h.1) (fun h => h.1))) hd.1
  | extR _ ih =>
      intro hc hg hm hw hd
      exact ih hc.2 hg.2 hm.2 (Or.inr (hw.elim (fun h => h.2.1) (fun h => h.2))) hd.2
  | extDefaultL _ ih =>
      intro hc hg hm hw hd
      exact ih hc.1 hg.1 hm.1 (Or.inr (hw.elim (fun h => h.1) (fun h => h.elim))) hd.2.1
  | extDefaultR _ ih =>
      intro hc hg hm hw hd
      exact ih hc.2.1 hg.2.1 hm.2.1 (Or.inr (hw.elim (fun h => h.2.1) (fun h => h.elim))) hd.2.2.1
  | extDefault _ _ _ ih =>
      intro hc hg hm hw hd
      exact ih hc.2.2 hg.2.2 hm.2.2 (Or.inl (hw.elim (fun h => h.2.2.2) (fun h => h.elim))) hd.2.2.2
  | seqStep _ ih =>
      intro hc hg hm hw hd
      have hw' := hw.elim id (fun h => h.elim)
      exact ⟨ih hc.1 hg.1 hm.1 (Or.inl hw'.1) hd.1, hd.2⟩
  | seqTerm _ _ ih =>
      intro hc hg hm hw hd
      have hw' := hw.elim id (fun h => h.elim)
      exact ih hc.2 hg.2 hm.2 (Or.inl hw'.2) hd.2
  | @muUnfold y ρ _ _ _ _ _ _ ih =>
      intro hc hg hm hw hd
      have hw' : choicesWf (Proc.mu y ρ) := hw.elim id (fun h => h.elim)
      exact ih (Proc.closed_substProc hc hc) (allMuGuarded_subst hg ρ hm.2 hg.2)
        (musClosed_subst hm ρ hm.2) (Or.inl (choicesWf_subst hw' hm ρ hm.2 hw'))
        (defaultSyncFree_subst hd ρ (Or.inl hw') hd)

/-- `defaultSyncFree` is preserved by firing a receive offer. -/
theorem defaultSyncFree_recvOffer {s : LocalState} {c : ChanId} {v : Val} {s' : LocalState}
    (h : RecvOffer env N s c v s') :
    s.proc.closed → s.proc.allMuGuarded → s.proc.musClosed →
    (choicesWf s.proc ∨ branchWf s.proc) →
    defaultSyncFree isSync s.proc → defaultSyncFree isSync s'.proc := by
  induction h with
  | here => intro _ _ _ _ hd; exact hd
  | guardT _ _ ih =>
      intro hc hg hm hw hd
      exact ih hc hg hm (Or.inr (hw.elim (fun h => h.elim) id)) hd
  | extL _ ih =>
      intro hc hg hm hw hd
      exact ih hc.1 hg.1 hm.1 (Or.inr (hw.elim (fun h => h.1) (fun h => h.1))) hd.1
  | extR _ ih =>
      intro hc hg hm hw hd
      exact ih hc.2 hg.2 hm.2 (Or.inr (hw.elim (fun h => h.2.1) (fun h => h.2))) hd.2
  | extDefaultL _ ih =>
      intro hc hg hm hw hd
      exact ih hc.1 hg.1 hm.1 (Or.inr (hw.elim (fun h => h.1) (fun h => h.elim))) hd.2.1
  | extDefaultR _ ih =>
      intro hc hg hm hw hd
      exact ih hc.2.1 hg.2.1 hm.2.1 (Or.inr (hw.elim (fun h => h.2.1) (fun h => h.elim))) hd.2.2.1
  | extDefault _ _ _ ih =>
      intro hc hg hm hw hd
      exact ih hc.2.2 hg.2.2 hm.2.2 (Or.inl (hw.elim (fun h => h.2.2.2) (fun h => h.elim))) hd.2.2.2
  | seqStep _ ih =>
      intro hc hg hm hw hd
      have hw' := hw.elim id (fun h => h.elim)
      exact ⟨ih hc.1 hg.1 hm.1 (Or.inl hw'.1) hd.1, hd.2⟩
  | seqTerm _ _ ih =>
      intro hc hg hm hw hd
      have hw' := hw.elim id (fun h => h.elim)
      exact ih hc.2 hg.2 hm.2 (Or.inl hw'.2) hd.2
  | @muUnfold y ρ _ _ _ _ _ _ ih =>
      intro hc hg hm hw hd
      have hw' : choicesWf (Proc.mu y ρ) := hw.elim id (fun h => h.elim)
      exact ih (Proc.closed_substProc hc hc) (allMuGuarded_subst hg ρ hm.2 hg.2)
        (musClosed_subst hm ρ hm.2) (Or.inl (choicesWf_subst hw' hm ρ hm.2 hw'))
        (defaultSyncFree_subst hd ρ (Or.inl hw') hd)

-- ───────────────────────────────────────────────────────────────────
-- Offers from branch trees
-- ───────────────────────────────────────────────────────────────────

/-- A send offer from an event-headed branch tree comes from exactly one
    collected branch: merged guard true, head `c!`, and the offer is the
    leaf's own. -/
theorem branchWf_sendOffer :
    ∀ {ρ : Proc}, branchWf ρ →
      ∀ {σ : LocalStore} {γ : ChanView} {c : ChanId} {v : Val} {s' : LocalState},
        SendOffer env N ⟨ρ, σ, γ⟩ c v s' →
        ∃ i, ∃ hi : i < (branchesOf ρ).length,
          ((branchesOf ρ)[i]).1.eval σ γ = true ∧
          evtHead ((branchesOf ρ)[i]).2 = some (.send c) ∧
          SendOffer env N ⟨((branchesOf ρ)[i]).2, σ, γ⟩ c v s'
  | .evtPfx e k, _, σ, γ, c, v, s', h => by
      refine ⟨0, by simp [branchesOf], rfl, ?_, h⟩
      cases h; rfl
  | .div, _, _, _, _, _, _, h => by cases h
  | .guard b ρ, hb, σ, γ, c, v, s', h => by
      cases h with
      | guardT hbt hoff =>
          obtain ⟨i, hi, hg, hh, hoff'⟩ := branchWf_sendOffer (ρ := ρ) hb hoff
          refine ⟨i, by simpa [branchesOf] using hi, ?_, ?_, ?_⟩
          · simp only [branchesOf, List.getElem_map, BExpr.eval]
            rw [hbt, hg]; rfl
          · simpa only [branchesOf, List.getElem_map] using hh
          · simpa only [branchesOf, List.getElem_map] using hoff'
  | .extChoice ρ₁ ρ₂, hb, σ, γ, c, v, s', h => by
      cases h with
      | extL hoff =>
          obtain ⟨i, hi, hg, hh, hoff'⟩ := branchWf_sendOffer hb.1 hoff
          refine ⟨i, ?_, ?_, ?_, ?_⟩
          · simp only [branchesOf, List.length_append]; omega
          · simpa only [branchesOf, List.getElem_append_left hi] using hg
          · simpa only [branchesOf, List.getElem_append_left hi] using hh
          · simpa only [branchesOf, List.getElem_append_left hi] using hoff'
      | extR hoff =>
          obtain ⟨i, hi, hg, hh, hoff'⟩ := branchWf_sendOffer hb.2 hoff
          refine ⟨i + (branchesOf ρ₁).length, ?_, ?_, ?_, ?_⟩
          · simp only [branchesOf, List.length_append]; omega
          · simpa only [branchesOf, List.getElem_append_right' (branchesOf ρ₁) hi] using hg
          · simpa only [branchesOf, List.getElem_append_right' (branchesOf ρ₁) hi] using hh
          · simpa only [branchesOf, List.getElem_append_right' (branchesOf ρ₁) hi] using hoff'
  | .skip, h, _, _, _, _, _, _ => h.elim
  | .seq _ _, h, _, _, _, _, _, _ => h.elim
  | .mu _ _, h, _, _, _, _, _, _ => h.elim
  | .rvar _, h, _, _, _, _, _, _ => h.elim
  | .extChoiceDefault _ _ _, h, _, _, _, _, _, _ => h.elim

/-- Receive-offer analogue of `branchWf_sendOffer`. -/
theorem branchWf_recvOffer :
    ∀ {ρ : Proc}, branchWf ρ →
      ∀ {σ : LocalStore} {γ : ChanView} {c : ChanId} {v : Val} {s' : LocalState},
        RecvOffer env N ⟨ρ, σ, γ⟩ c v s' →
        ∃ i, ∃ hi : i < (branchesOf ρ).length,
          ((branchesOf ρ)[i]).1.eval σ γ = true ∧
          evtHead ((branchesOf ρ)[i]).2 = some (.recv c) ∧
          RecvOffer env N ⟨((branchesOf ρ)[i]).2, σ, γ⟩ c v s'
  | .evtPfx e k, _, σ, γ, c, v, s', h => by
      refine ⟨0, by simp [branchesOf], rfl, ?_, h⟩
      cases h; rfl
  | .div, _, _, _, _, _, _, h => by cases h
  | .guard b ρ, hb, σ, γ, c, v, s', h => by
      cases h with
      | guardT hbt hoff =>
          obtain ⟨i, hi, hg, hh, hoff'⟩ := branchWf_recvOffer (ρ := ρ) hb hoff
          refine ⟨i, by simpa [branchesOf] using hi, ?_, ?_, ?_⟩
          · simp only [branchesOf, List.getElem_map, BExpr.eval]
            rw [hbt, hg]; rfl
          · simpa only [branchesOf, List.getElem_map] using hh
          · simpa only [branchesOf, List.getElem_map] using hoff'
  | .extChoice ρ₁ ρ₂, hb, σ, γ, c, v, s', h => by
      cases h with
      | extL hoff =>
          obtain ⟨i, hi, hg, hh, hoff'⟩ := branchWf_recvOffer hb.1 hoff
          refine ⟨i, ?_, ?_, ?_, ?_⟩
          · simp only [branchesOf, List.length_append]; omega
          · simpa only [branchesOf, List.getElem_append_left hi] using hg
          · simpa only [branchesOf, List.getElem_append_left hi] using hh
          · simpa only [branchesOf, List.getElem_append_left hi] using hoff'
      | extR hoff =>
          obtain ⟨i, hi, hg, hh, hoff'⟩ := branchWf_recvOffer hb.2 hoff
          refine ⟨i + (branchesOf ρ₁).length, ?_, ?_, ?_, ?_⟩
          · simp only [branchesOf, List.length_append]; omega
          · simpa only [branchesOf, List.getElem_append_right' (branchesOf ρ₁) hi] using hg
          · simpa only [branchesOf, List.getElem_append_right' (branchesOf ρ₁) hi] using hh
          · simpa only [branchesOf, List.getElem_append_right' (branchesOf ρ₁) hi] using hoff'
  | .skip, h, _, _, _, _, _, _ => h.elim
  | .seq _ _, h, _, _, _, _, _, _ => h.elim
  | .mu _ _, h, _, _, _, _, _, _ => h.elim
  | .rvar _, h, _, _, _, _, _, _ => h.elim
  | .extChoiceDefault _ _ _, h, _, _, _, _, _, _ => h.elim

/-- Two send offers on one channel from a Wf3-disjoint branch tree agree on
    value and continuation: same leaf (a `here`), or two branches with head
    `c!` and both guards true, against `branchesDisjoint`. -/
theorem branchTree_sendOffer_det {ρ : Proc} (hb : branchWf ρ)
    (hd : branchesDisjoint (branchesOf ρ))
    {σ : LocalStore} {γ : ChanView} {c : ChanId} {v₁ v₂ : Val} {s₁ s₂ : LocalState}
    (h₁ : SendOffer env N ⟨ρ, σ, γ⟩ c v₁ s₁) (h₂ : SendOffer env N ⟨ρ, σ, γ⟩ c v₂ s₂) :
    v₁ = v₂ ∧ s₁ = s₂ := by
  obtain ⟨i, hi, hg₁, hh₁, ho₁⟩ := branchWf_sendOffer hb h₁
  obtain ⟨j, hj, hg₂, hh₂, ho₂⟩ := branchWf_sendOffer hb h₂
  by_cases hij : i = j
  · subst hij
    rcases branchesOf_shape ρ hb _ (List.getElem_mem hi) with ⟨e, k, hleaf⟩ | hleaf
    · rw [hleaf] at ho₁ ho₂
      cases ho₁ with
      | here => cases ho₂ with | here => exact ⟨rfl, rfl⟩
    · rw [hleaf] at ho₁; cases ho₁
  · exfalso
    have hR := List.pairwise_iff_getElem.mp hd
    have hheads : evtHead ((branchesOf ρ)[i]).2 = evtHead ((branchesOf ρ)[j]).2 := by
      rw [hh₁, hh₂]
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · exact hR i j hi hj hlt hheads σ γ ⟨hg₁, hg₂⟩
    · exact hR j i hj hi hgt hheads.symm σ γ ⟨hg₂, hg₁⟩

/-- Receive-offer analogue: same value in, same continuation out. -/
theorem branchTree_recvOffer_det {ρ : Proc} (hb : branchWf ρ)
    (hd : branchesDisjoint (branchesOf ρ))
    {σ : LocalStore} {γ : ChanView} {c : ChanId} {v : Val} {s₁ s₂ : LocalState}
    (h₁ : RecvOffer env N ⟨ρ, σ, γ⟩ c v s₁) (h₂ : RecvOffer env N ⟨ρ, σ, γ⟩ c v s₂) :
    s₁ = s₂ := by
  obtain ⟨i, hi, hg₁, hh₁, ho₁⟩ := branchWf_recvOffer hb h₁
  obtain ⟨j, hj, hg₂, hh₂, ho₂⟩ := branchWf_recvOffer hb h₂
  by_cases hij : i = j
  · subst hij
    rcases branchesOf_shape ρ hb _ (List.getElem_mem hi) with ⟨e, k, hleaf⟩ | hleaf
    · rw [hleaf] at ho₁ ho₂
      cases ho₁ with
      | here => cases ho₂ with | here => rfl
    · rw [hleaf] at ho₁; cases ho₁
  · exfalso
    have hR := List.pairwise_iff_getElem.mp hd
    have hheads : evtHead ((branchesOf ρ)[i]).2 = evtHead ((branchesOf ρ)[j]).2 := by
      rw [hh₁, hh₂]
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · exact hR i j hi hj hlt hheads σ γ ⟨hg₁, hg₂⟩
    · exact hR j i hj hi hgt hheads.symm σ γ ⟨hg₂, hg₁⟩

-- ───────────────────────────────────────────────────────────────────
-- No branch under a default offers a sync event
-- ───────────────────────────────────────────────────────────────────

/-- Under the sync clause, a branch of a default choice never offers a send
    on a sync channel. -/
theorem no_branch_sendOffer_sync {ρ₁ ρ₂ ρ_d : Proc}
    (hb₁ : branchWf ρ₁) (hb₂ : branchWf ρ₂)
    (hd : defaultSyncFree isSync (.extChoiceDefault ρ₁ ρ₂ ρ_d))
    {σ : LocalStore} {γ : ChanView} {c : ChanId} (hc : isSync c) {v : Val} {s' : LocalState} :
    (SendOffer env N ⟨ρ₁, σ, γ⟩ c v s' → False) ∧
    (SendOffer env N ⟨ρ₂, σ, γ⟩ c v s' → False) := by
  constructor
  · intro h
    obtain ⟨i, hi, -, hh, -⟩ := branchWf_sendOffer hb₁ h
    exact (hd.1 _ (List.mem_append_left _ (List.getElem_mem hi)) c hc).1 hh
  · intro h
    obtain ⟨i, hi, -, hh, -⟩ := branchWf_sendOffer hb₂ h
    exact (hd.1 _ (List.mem_append_right _ (List.getElem_mem hi)) c hc).1 hh

/-- Under the sync clause, a branch of a default choice never offers a
    receive on a sync channel. -/
theorem no_branch_recvOffer_sync {ρ₁ ρ₂ ρ_d : Proc}
    (hb₁ : branchWf ρ₁) (hb₂ : branchWf ρ₂)
    (hd : defaultSyncFree isSync (.extChoiceDefault ρ₁ ρ₂ ρ_d))
    {σ : LocalStore} {γ : ChanView} {c : ChanId} (hc : isSync c) {v : Val} {s' : LocalState} :
    (RecvOffer env N ⟨ρ₁, σ, γ⟩ c v s' → False) ∧
    (RecvOffer env N ⟨ρ₂, σ, γ⟩ c v s' → False) := by
  constructor
  · intro h
    obtain ⟨i, hi, -, hh, -⟩ := branchWf_recvOffer hb₁ h
    exact (hd.1 _ (List.mem_append_left _ (List.getElem_mem hi)) c hc).2 hh
  · intro h
    obtain ⟨i, hi, -, hh, -⟩ := branchWf_recvOffer hb₂ h
    exact (hd.1 _ (List.mem_append_right _ (List.getElem_mem hi)) c hc).2 hh

-- ───────────────────────────────────────────────────────────────────
-- Terminated terms offer nothing on sync channels
-- ───────────────────────────────────────────────────────────────────

/-- A terminated `LocalWf`, sync-free term makes no send offer on a sync
    channel (offer analogue of `terminated_no_localTr`, from Wf3 alone). -/
theorem terminated_no_sendOffer_wf {s : LocalState} {c : ChanId} {v : Val} {s' : LocalState}
    (h : SendOffer env N s c v s') :
    LocalWf s.proc → defaultSyncFree isSync s.proc → isSync c →
    terminated N s.store s.view s.proc → False := by
  induction h with
  | here => intro _ _ _ ht; exact ht
  | guardT _ _ _ => intro hw _ _ _; exact (hw.2.2.2 : choicesWf (.guard _ _)).elim
  | extL _ _ => intro _ _ _ ht; exact ht
  | extR _ _ => intro _ _ _ ht; exact ht
  | @extDefaultL ρ₁ ρ₂ ρ_d _ _ _ _ _ hoff _ =>
      intro hw hd hc _
      obtain ⟨hb₁, hb₂, -, -⟩ : choicesWf (.extChoiceDefault ρ₁ ρ₂ ρ_d) := hw.2.2.2
      exact (no_branch_sendOffer_sync hb₁ hb₂ hd hc).1 hoff
  | @extDefaultR ρ₁ ρ₂ ρ_d _ _ _ _ _ hoff _ =>
      intro hw hd hc _
      obtain ⟨hb₁, hb₂, -, -⟩ : choicesWf (.extChoiceDefault ρ₁ ρ₂ ρ_d) := hw.2.2.2
      exact (no_branch_sendOffer_sync hb₁ hb₂ hd hc).2 hoff
  | extDefault _ _ _ ih =>
      intro hw hd hc ht
      exact ih (LocalWf.default_arm hw) hd.2.2.2 hc ht.2.2
  | seqStep _ ih => intro hw hd hc ht; exact ih (LocalWf.seq_left hw) hd.1 hc ht.1
  | seqTerm _ _ ih => intro hw hd hc ht; exact ih (LocalWf.seq_right hw) hd.2 hc ht.2
  | @muUnfold x ρ _ _ _ _ _ _ ih =>
      intro hw hd hc ht
      exact ih (LocalWf.unfold hw) (defaultSyncFree_subst hd ρ (Or.inl hw.2.2.2) hd) hc
        (by rw [terminated_subst hw.2.1.1]; exact ht)

/-- Receive-offer analogue of `terminated_no_sendOffer_wf`. -/
theorem terminated_no_recvOffer_wf {s : LocalState} {c : ChanId} {v : Val} {s' : LocalState}
    (h : RecvOffer env N s c v s') :
    LocalWf s.proc → defaultSyncFree isSync s.proc → isSync c →
    terminated N s.store s.view s.proc → False := by
  induction h with
  | here => intro _ _ _ ht; exact ht
  | guardT _ _ _ => intro hw _ _ _; exact (hw.2.2.2 : choicesWf (.guard _ _)).elim
  | extL _ _ => intro _ _ _ ht; exact ht
  | extR _ _ => intro _ _ _ ht; exact ht
  | @extDefaultL ρ₁ ρ₂ ρ_d _ _ _ _ _ hoff _ =>
      intro hw hd hc _
      obtain ⟨hb₁, hb₂, -, -⟩ : choicesWf (.extChoiceDefault ρ₁ ρ₂ ρ_d) := hw.2.2.2
      exact (no_branch_recvOffer_sync hb₁ hb₂ hd hc).1 hoff
  | @extDefaultR ρ₁ ρ₂ ρ_d _ _ _ _ _ hoff _ =>
      intro hw hd hc _
      obtain ⟨hb₁, hb₂, -, -⟩ : choicesWf (.extChoiceDefault ρ₁ ρ₂ ρ_d) := hw.2.2.2
      exact (no_branch_recvOffer_sync hb₁ hb₂ hd hc).2 hoff
  | extDefault _ _ _ ih =>
      intro hw hd hc ht
      exact ih (LocalWf.default_arm hw) hd.2.2.2 hc ht.2.2
  | seqStep _ ih => intro hw hd hc ht; exact ih (LocalWf.seq_left hw) hd.1 hc ht.1
  | seqTerm _ _ ih => intro hw hd hc ht; exact ih (LocalWf.seq_right hw) hd.2 hc ht.2
  | @muUnfold x ρ _ _ _ _ _ _ ih =>
      intro hw hd hc ht
      exact ih (LocalWf.unfold hw) (defaultSyncFree_subst hd ρ (Or.inl hw.2.2.2) hd) hc
        (by rw [terminated_subst hw.2.1.1]; exact ht)

-- ───────────────────────────────────────────────────────────────────
-- Offer determinism from `LocalWf` and the sync clause
-- ───────────────────────────────────────────────────────────────────

/-- **Send-offer determinism from well-formedness**: on a sync channel, two
    send offers from a `LocalWf`, sync-free state agree on the value and the
    continuation. -/
theorem sendOffer_det_wf {s s₁ s₂ : LocalState} {c : ChanId} {v₁ v₂ : Val}
    (hw : LocalWf s.proc) (hd : defaultSyncFree isSync s.proc) (hc : isSync c)
    (h₁ : SendOffer env N s c v₁ s₁) (h₂ : SendOffer env N s c v₂ s₂) :
    v₁ = v₂ ∧ s₁ = s₂ := by
  induction h₁ generalizing v₂ s₂ with
  | here => cases h₂ with | here => exact ⟨rfl, rfl⟩
  | guardT _ _ _ => exact (hw.2.2.2 : choicesWf (.guard _ _)).elim
  | @extL ρ₁ ρ₂ _ _ _ _ _ hoff _ =>
      obtain ⟨hb₁, hb₂, hdis, -⟩ : choicesWf (.extChoice ρ₁ ρ₂) := hw.2.2.2
      exact branchTree_sendOffer_det (ρ := .extChoice ρ₁ ρ₂) ⟨hb₁, hb₂⟩ hdis (.extL hoff) h₂
  | @extR ρ₁ ρ₂ _ _ _ _ _ hoff _ =>
      obtain ⟨hb₁, hb₂, hdis, -⟩ : choicesWf (.extChoice ρ₁ ρ₂) := hw.2.2.2
      exact branchTree_sendOffer_det (ρ := .extChoice ρ₁ ρ₂) ⟨hb₁, hb₂⟩ hdis (.extR hoff) h₂
  | @extDefaultL ρ₁ ρ₂ ρ_d _ _ _ _ _ hoff _ =>
      obtain ⟨hb₁, hb₂, -, -⟩ : choicesWf (.extChoiceDefault ρ₁ ρ₂ ρ_d) := hw.2.2.2
      exact ((no_branch_sendOffer_sync hb₁ hb₂ hd hc).1 hoff).elim
  | @extDefaultR ρ₁ ρ₂ ρ_d _ _ _ _ _ hoff _ =>
      obtain ⟨hb₁, hb₂, -, -⟩ : choicesWf (.extChoiceDefault ρ₁ ρ₂ ρ_d) := hw.2.2.2
      exact ((no_branch_sendOffer_sync hb₁ hb₂ hd hc).2 hoff).elim
  | @extDefault ρ₁ ρ₂ ρ_d _ _ _ _ _ _ _ _ ih =>
      obtain ⟨hb₁, hb₂, -, -⟩ : choicesWf (.extChoiceDefault ρ₁ ρ₂ ρ_d) := hw.2.2.2
      cases h₂ with
      | extDefaultL hoff₂ => exact ((no_branch_sendOffer_sync hb₁ hb₂ hd hc).1 hoff₂).elim
      | extDefaultR hoff₂ => exact ((no_branch_sendOffer_sync hb₁ hb₂ hd hc).2 hoff₂).elim
      | extDefault _ _ hoff₂ => exact ih (LocalWf.default_arm hw) hd.2.2.2 hc hoff₂
  | seqStep hoff ih =>
      cases h₂ with
      | seqStep hoff₂ =>
          obtain ⟨hv, hs⟩ := ih (LocalWf.seq_left hw) hd.1 hc hoff₂
          injection hs with e₁ e₂ e₃
          subst e₁; subst e₂; subst e₃
          exact ⟨hv, rfl⟩
      | seqTerm hterm₂ _ =>
          exact (terminated_no_sendOffer_wf hoff (LocalWf.seq_left hw) hd.1 hc hterm₂).elim
  | seqTerm hterm hoff ih =>
      cases h₂ with
      | seqStep hoff₂ =>
          exact (terminated_no_sendOffer_wf hoff₂ (LocalWf.seq_left hw) hd.1 hc hterm).elim
      | seqTerm _ hoff₂ => exact ih (LocalWf.seq_right hw) hd.2 hc hoff₂
  | @muUnfold x ρ _ _ _ _ _ _ ih =>
      cases h₂ with
      | muUnfold hoff₂ =>
          exact ih (LocalWf.unfold hw) (defaultSyncFree_subst hd ρ (Or.inl hw.2.2.2) hd) hc hoff₂

/-- **Receive-offer determinism from well-formedness**: on a sync channel,
    two receive offers of the same value from a `LocalWf`, sync-free state
    agree on the continuation. -/
theorem recvOffer_det_wf {s s₁ s₂ : LocalState} {c : ChanId} {v : Val}
    (hw : LocalWf s.proc) (hd : defaultSyncFree isSync s.proc) (hc : isSync c)
    (h₁ : RecvOffer env N s c v s₁) (h₂ : RecvOffer env N s c v s₂) : s₁ = s₂ := by
  induction h₁ generalizing s₂ with
  | here => cases h₂ with | here => rfl
  | guardT _ _ _ => exact (hw.2.2.2 : choicesWf (.guard _ _)).elim
  | @extL ρ₁ ρ₂ _ _ _ _ _ hoff _ =>
      obtain ⟨hb₁, hb₂, hdis, -⟩ : choicesWf (.extChoice ρ₁ ρ₂) := hw.2.2.2
      exact branchTree_recvOffer_det (ρ := .extChoice ρ₁ ρ₂) ⟨hb₁, hb₂⟩ hdis (.extL hoff) h₂
  | @extR ρ₁ ρ₂ _ _ _ _ _ hoff _ =>
      obtain ⟨hb₁, hb₂, hdis, -⟩ : choicesWf (.extChoice ρ₁ ρ₂) := hw.2.2.2
      exact branchTree_recvOffer_det (ρ := .extChoice ρ₁ ρ₂) ⟨hb₁, hb₂⟩ hdis (.extR hoff) h₂
  | @extDefaultL ρ₁ ρ₂ ρ_d _ _ _ _ _ hoff _ =>
      obtain ⟨hb₁, hb₂, -, -⟩ : choicesWf (.extChoiceDefault ρ₁ ρ₂ ρ_d) := hw.2.2.2
      exact ((no_branch_recvOffer_sync hb₁ hb₂ hd hc).1 hoff).elim
  | @extDefaultR ρ₁ ρ₂ ρ_d _ _ _ _ _ hoff _ =>
      obtain ⟨hb₁, hb₂, -, -⟩ : choicesWf (.extChoiceDefault ρ₁ ρ₂ ρ_d) := hw.2.2.2
      exact ((no_branch_recvOffer_sync hb₁ hb₂ hd hc).2 hoff).elim
  | @extDefault ρ₁ ρ₂ ρ_d _ _ _ _ _ _ _ _ ih =>
      obtain ⟨hb₁, hb₂, -, -⟩ : choicesWf (.extChoiceDefault ρ₁ ρ₂ ρ_d) := hw.2.2.2
      cases h₂ with
      | extDefaultL hoff₂ => exact ((no_branch_recvOffer_sync hb₁ hb₂ hd hc).1 hoff₂).elim
      | extDefaultR hoff₂ => exact ((no_branch_recvOffer_sync hb₁ hb₂ hd hc).2 hoff₂).elim
      | extDefault _ _ hoff₂ => exact ih (LocalWf.default_arm hw) hd.2.2.2 hc hoff₂
  | seqStep hoff ih =>
      cases h₂ with
      | seqStep hoff₂ =>
          have hs := ih (LocalWf.seq_left hw) hd.1 hc hoff₂
          injection hs with e₁ e₂ e₃
          subst e₁; subst e₂; subst e₃
          rfl
      | seqTerm hterm₂ _ =>
          exact (terminated_no_recvOffer_wf hoff (LocalWf.seq_left hw) hd.1 hc hterm₂).elim
  | seqTerm hterm hoff ih =>
      cases h₂ with
      | seqStep hoff₂ =>
          exact (terminated_no_recvOffer_wf hoff₂ (LocalWf.seq_left hw) hd.1 hc hterm).elim
      | seqTerm _ hoff₂ => exact ih (LocalWf.seq_right hw) hd.2 hc hoff₂
  | @muUnfold x ρ _ _ _ _ _ _ ih =>
      cases h₂ with
      | muUnfold hoff₂ =>
          exact ih (LocalWf.unfold hw) (defaultSyncFree_subst hd ρ (Or.inl hw.2.2.2) hd) hc hoff₂

end SyncFree

-- ───────────────────────────────────────────────────────────────────
-- The determinism invariant along global runs
-- ───────────────────────────────────────────────────────────────────

/-- The sync clause of Wf3 at a term, relative to the declared sync channels. -/
abbrev SyncFree (prog : Program) (ρ : Proc) : Prop :=
  defaultSyncFree (fun c => c ∈ prog.syncChans) ρ

/-- The body's sync clause, from `WellFormed`. -/
theorem WellFormed.bodySyncFree {prog : Program} (hwf : WellFormed prog) {p : PDId}
    {pd : Orchestration} (hpd : prog.orchestrations.lookup p = some pd) :
    SyncFree prog pd.notifiedBody :=
  hwf.defaultsSyncFree p pd hpd

/-- The protected body's sync clause, from `WellFormed`. -/
theorem WellFormed.protectedSyncFree {prog : Program} (hwf : WellFormed prog) {p : PDId}
    {pd : Orchestration} (hpd : prog.orchestrations.lookup p = some pd) :
    SyncFree prog pd.protectedBody :=
  defaultHeads_mono (fun _ hl => localHead_syncFree hl) _ (hwf.protectedWf.defaultsLocal p pd hpd)

/-- Every declared PD's residual, and the residual of every protected run,
    satisfies the bundle and the sync clause. -/
structure DetInv (prog : Program) (gs : GlobalState) : Prop where
  procs : ∀ p ∈ prog.pds, LocalWf (gs.proc p) ∧ SyncFree prog (gs.proc p)
  frames : ∀ p, ∀ f ∈ gs.calls p, LocalWf f.proc ∧ SyncFree prog f.proc

/-- The bundle and the sync clause of a declared PD's invocation: the
    residual's, or the body's. -/
theorem DetInv.invocation {prog : Program} {gs : GlobalState}
    (hwf : WellFormed prog) (hdet : DetInv prog gs) {p : PDId} (hp : p ∈ prog.pds) :
    LocalWf (gs.invocation prog p) ∧ SyncFree prog (gs.invocation prog p) := by
  obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
  rcases gs.invocation_cases prog p with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h]
  · rw [bodyOf_eq hpd]; exact ⟨hwf.bodyWf hpd, hwf.bodySyncFree hpd⟩
  · exact hdet.procs p hp

/-- The bundle and the sync clause of a declared PD's protected body. -/
theorem WellFormed.protected_det {prog : Program} (hwf : WellFormed prog) {p : PDId}
    (hp : p ∈ prog.pds) :
    LocalWf (protectedOf prog p) ∧ SyncFree prog (protectedOf prog p) := by
  obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
  rw [protectedOf_eq hpd]
  exact ⟨hwf.protectedLocalWf hpd, hwf.protectedSyncFree hpd⟩

/-- `DetInv` holds at the initial configuration: every PD is parked at `Skip`,
    and none is in a call. -/
theorem detInv_init (prog : Program) (initStore : InitStoreFn) (Γ₀ : ChanState) :
    DetInv prog (initGlobalState initStore Γ₀) :=
  ⟨fun _ _ => ⟨localWf_skip, trivial⟩, fun _ _ hf => by simp [initGlobalState] at hf⟩

/-- `DetInv` is preserved by every global transition: a residual that moves
    is the target of a step, or of an offer, of a term that has the bundle
    and the sync clause. -/
theorem detInv_step {prog : Program} {env : FnEnv} {gs gs' : GlobalState}
    {α : GlobalLabel} (hwf : WellFormed prog)
    (h : GlobalTr prog env gs α gs') (hinv : DetInv prog gs) : DetInv prog gs' := by
  -- Settling leaves a residual as it is or resets it to `Skip`.
  have hsettle : ∀ (gs₁ : GlobalState) (q : PDId),
      LocalWf (gs₁.proc q) ∧ SyncFree prog (gs₁.proc q) →
      LocalWf ((gs₁.settle prog).proc q) ∧ SyncFree prog ((gs₁.settle prog).proc q) := by
    intro gs₁ q hq
    rcases GlobalState.settle_proc_cases prog gs₁ q with h | h <;> rw [h]
    · exact ⟨localWf_skip, trivial⟩
    · exact hq
  cases h with
  | @ileave p₀ l sp' gs hruns hloc =>
    refine ⟨fun q hq => hsettle _ q ?_, fun q g hg => ?_⟩
    · cases hc : gs.calls p₀ with
      | cons f rest => rw [GlobalState.setRun_proc_of_cons hc]; exact hinv.procs q hq
      | nil =>
        rw [GlobalState.setRun_of_nil hc]
        rw [GlobalState.runState_of_nil hc] at hloc
        by_cases hqp : q = p₀
        · subst hqp
          obtain ⟨hk, hsf⟩ := hinv.invocation hwf hq
          rw [GlobalState.setLocalFrom_proc_self]
          exact ⟨localWf_step hloc hk,
            defaultSyncFree_localTr hloc hk.1 hk.2.1 hk.2.2.1 (Or.inl hk.2.2.2) hsf⟩
        · rw [gs.setLocalFrom_proc_ne sp' hqp]
          exact hinv.procs q hq
    · rcases GlobalState.mem_setRun_calls (GlobalState.mem_settle_calls hg) with
        hg | ⟨f, rest, rfl, hc, rfl⟩
      · exact hinv.frames q g hg
      · rw [GlobalState.runState_of_cons hc] at hloc
        obtain ⟨hk, hsf⟩ := hinv.frames q f (by rw [hc]; exact List.mem_cons_self)
        exact ⟨localWf_step hloc hk,
          defaultSyncFree_localTr hloc hk.1 hk.2.1 hk.2.2.1 (Or.inl hk.2.2.2) hsf⟩
  | @gSync c ch v p₀ ss' sr' gs hch hkind hΓ hne hruns hsender hidle hs hr =>
    refine ⟨fun q hq => hsettle _ q ?_, fun q g hg => ?_⟩
    · show LocalWf ((gs.setRun p₀ ss').proc q) ∧ SyncFree prog ((gs.setRun p₀ ss').proc q)
      cases hc : gs.calls p₀ with
      | cons f rest => rw [GlobalState.setRun_proc_of_cons hc]; exact hinv.procs q hq
      | nil =>
        rw [GlobalState.setRun_of_nil hc]
        rw [GlobalState.runState_of_nil hc] at hs
        by_cases hqp : q = p₀
        · subst hqp
          obtain ⟨hk, hsf⟩ := hinv.invocation hwf hq
          rw [GlobalState.setLocalFrom_proc_self]
          exact ⟨localWf_sendOffer' hs hk,
            defaultSyncFree_sendOffer hs hk.1 hk.2.1 hk.2.2.1 (Or.inl hk.2.2.2) hsf⟩
        · rw [gs.setLocalFrom_proc_ne ss' hqp]
          exact hinv.procs q hq
    · rcases GlobalState.mem_enter_calls (GlobalState.mem_settle_calls hg) with hg | ⟨rfl, rfl⟩
      · rcases GlobalState.mem_setRun_calls hg with hg | ⟨f, rest, rfl, hc, rfl⟩
        · exact hinv.frames q g hg
        · rw [GlobalState.runState_of_cons hc] at hs
          obtain ⟨hk, hsf⟩ := hinv.frames q f (by rw [hc]; exact List.mem_cons_self)
          exact ⟨localWf_sendOffer' hs hk,
            defaultSyncFree_sendOffer hs hk.1 hk.2.1 hk.2.2.1 (Or.inl hk.2.2.2) hsf⟩
      · -- The callee's frame: the target of its protected body's offer.
        obtain ⟨hk, hsf⟩ := hwf.protected_det (hwf.chanEp c ch hch)
        exact ⟨localWf_recvOffer' hr hk,
          defaultSyncFree_recvOffer hr hk.1 hk.2.1 hk.2.2.1 (Or.inl hk.2.2.2) hsf⟩

/-- `DetInv` holds at every reachable configuration. -/
theorem detInv_reachable {prog : Program} {env : FnEnv} {gs₀ gs : GlobalState}
    (hwf : WellFormed prog) (hinv₀ : DetInv prog gs₀)
    (hreach : Reachable prog env gs₀ gs) : DetInv prog gs := by
  obtain ⟨μs, hsteps⟩ := hreach
  revert hinv₀
  induction hsteps with
  | refl => exact id
  | stepL hstep _ ih => exact fun h => ih (detInv_step hwf hstep h)

end CoreFi
