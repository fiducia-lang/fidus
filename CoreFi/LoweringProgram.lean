import CoreFi.CcfgDet
import CoreFi.Preservation

/-!
# Lowering correctness at the program level

The local hypotheses of `LoweringCorrect` and `CcfgDet` follow from the
program's well-formedness (`WellFormed`), the fragment (`Program.Lowerable`:
tail recursion and no receive under a default, per PD) and the buffer
invariant `GammaBufWf` that every reachable global state satisfies:

* the sync clause read as "not in the domain of Γ" follows from the declared
  sync clause, because a body mentions only declared channels (`ChanUsageWf`)
  and Γ's domain is exactly the async channels;
* buffers within capacity is the second clause of `GammaBufWf`.

`notified_correct`: from any reachable global state, each PD's handler and
its `notified` graph are bisimilar (`handler_isBisimulation`), and the
correspondence survives the other PDs' changes to Γ (`HRel.env_change`).
-/

namespace CoreFi

/-- The fragment, per PD: tail recursion and no receive directly under a
    default. Tail recursion is grammar; the receive clause is what makes the
    fallthrough guard exact and is what the C backend requires. -/
def Program.Lowerable (prog : Program) : Prop :=
  ∀ (p : PDId) (pd : PDDecl), prog.pdDecl.lookup p = some pd →
    pd.notifiedBody.tailRec ∧ pd.notifiedBody.defaultRecvFree

-- ───────────────────────────────────────────────────────────────────
-- The sync clause in the view
-- ───────────────────────────────────────────────────────────────────

/-- What a branch leaf mentions, the tree mentions. -/
theorem mentions_of_branch {P : Evt → Prop} :
    ∀ ρ : Proc, ∀ pr ∈ branchesOf ρ, mentions P pr.2 → mentions P ρ
  | .guard b ρ, pr, hpr, hm => by
      simp only [branchesOf, List.mem_map] at hpr
      obtain ⟨q, hq, rfl⟩ := hpr
      exact mentions_of_branch ρ q hq hm
  | .extChoice ρ₁ ρ₂, pr, hpr, hm => by
      simp only [branchesOf, List.mem_append] at hpr
      rcases hpr with h | h
      · exact Or.inl (mentions_of_branch ρ₁ pr h hm)
      · exact Or.inr (mentions_of_branch ρ₂ pr h hm)
  | .skip, pr, hpr, hm | .div, pr, hpr, hm | .rvar _, pr, hpr, hm | .evtPfx _ _, pr, hpr, hm
  | .seq _ _, pr, hpr, hm | .mu _ _, pr, hpr, hm | .extChoiceDefault _ _ _, pr, hpr, hm => by
      simp only [branchesOf, List.mem_singleton] at hpr; subst hpr; exact hm

theorem mentionsSend_of_head {c : ChanId} : ∀ ρ : Proc, evtHead ρ = some (.send c) → mentionsSend c ρ
  | .evtPfx (.send c' e) k, h => by
      simp only [evtHead, Option.some.injEq, EvtHead.send.injEq] at h
      exact Or.inl (by simp [Evt.sendsOn, h])
  | .evtPfx (.comp _ _) _, h | .evtPfx (.recv _ _) _, h | .div, h => by simp [evtHead] at h
  | .skip, h | .rvar _, h | .guard _ _, h | .extChoice _ _, h | .extChoiceDefault _ _ _, h
  | .seq _ _, h | .mu _ _, h => by simp [evtHead] at h

theorem mentionsRecv_of_head {c : ChanId} : ∀ ρ : Proc, evtHead ρ = some (.recv c) → mentionsRecv c ρ
  | .evtPfx (.recv c' x) k, h => by
      simp only [evtHead, Option.some.injEq, EvtHead.recv.injEq] at h
      exact Or.inl (by simp [Evt.recvsOn, h])
  | .evtPfx (.comp _ _) _, h | .evtPfx (.send _ _) _, h | .div, h => by simp [evtHead] at h
  | .skip, h | .rvar _, h | .guard _ _, h | .extChoice _ _, h | .extChoiceDefault _ _ _, h
  | .seq _ _, h | .mu _ _, h => by simp [evtHead] at h

/-- The declared sync clause, read in a view whose domain is the async
    channels, for a term that mentions only declared channels. -/
theorem defaultSyncFree_view {prog : Program} {N : ChanId → ℕ} {Γ : ChanState}
    (hΓ : GammaBufWf prog N Γ) :
    ∀ ρ : Proc, defaultSyncFree (fun c => c ∈ prog.syncChans) ρ →
      (∀ c, mentionsSend c ρ → ∃ ch, prog.chanDecl.lookup c = some ch) →
      (∀ c, mentionsRecv c ρ → ∃ ch, prog.chanDecl.lookup c = some ch) →
      defaultSyncFree (fun c => Γ.lookup c = none) ρ
  | .skip, _, _, _ | .div, _, _, _ | .rvar _, _, _, _ => trivial
  | .seq ρ₁ ρ₂, hd, hs, hr =>
      ⟨defaultSyncFree_view hΓ ρ₁ hd.1 (fun c h => hs c (Or.inl h)) (fun c h => hr c (Or.inl h)),
       defaultSyncFree_view hΓ ρ₂ hd.2 (fun c h => hs c (Or.inr h)) (fun c h => hr c (Or.inr h))⟩
  | .evtPfx _ k, hd, hs, hr =>
      defaultSyncFree_view hΓ k hd (fun c h => hs c (Or.inr h)) (fun c h => hr c (Or.inr h))
  | .guard _ ρ, hd, hs, hr => defaultSyncFree_view hΓ ρ hd hs hr
  | .extChoice ρ₁ ρ₂, hd, hs, hr =>
      ⟨defaultSyncFree_view hΓ ρ₁ hd.1 (fun c h => hs c (Or.inl h)) (fun c h => hr c (Or.inl h)),
       defaultSyncFree_view hΓ ρ₂ hd.2 (fun c h => hs c (Or.inr h)) (fun c h => hr c (Or.inr h))⟩
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, hd, hs, hr => by
      obtain ⟨hcl, hd₁, hd₂, hdd⟩ := hd
      refine ⟨?_,
        defaultSyncFree_view hΓ ρ₁ hd₁ (fun c h => hs c (Or.inl h)) (fun c h => hr c (Or.inl h)),
        defaultSyncFree_view hΓ ρ₂ hd₂ (fun c h => hs c (Or.inr (Or.inl h)))
          (fun c h => hr c (Or.inr (Or.inl h))),
        defaultSyncFree_view hΓ ρ_d hdd (fun c h => hs c (Or.inr (Or.inr h)))
          (fun c h => hr c (Or.inr (Or.inr h)))⟩
      intro pr hpr c hc
      -- a channel the branch heads is declared; not async (no buffer), so sync
      have hdecl : (evtHead pr.2 = some (.send c) ∨ evtHead pr.2 = some (.recv c)) →
          c ∈ prog.syncChans := by
        intro hh
        have hmem : ∃ ch, prog.chanDecl.lookup c = some ch := by
          rcases hh with hh | hh
          · rcases List.mem_append.mp hpr with h | h
            · exact hs c (Or.inl (mentions_of_branch ρ₁ pr h (mentionsSend_of_head _ hh)))
            · exact hs c (Or.inr (Or.inl (mentions_of_branch ρ₂ pr h (mentionsSend_of_head _ hh))))
          · rcases List.mem_append.mp hpr with h | h
            · exact hr c (Or.inl (mentions_of_branch ρ₁ pr h (mentionsRecv_of_head _ hh)))
            · exact hr c (Or.inr (Or.inl (mentions_of_branch ρ₂ pr h (mentionsRecv_of_head _ hh))))
        obtain ⟨ch, hch⟩ := hmem
        cases hk : ch.kind with
        | sync => exact Program.mem_syncChans_of_lookup hch hk
        | async =>
          have := (hΓ.1 c).mpr (Program.mem_asyncChans_of_lookup hch hk)
          rw [hc] at this; cases this
      constructor
      · intro hh; exact (hcl pr hpr c (hdecl (Or.inl hh))).1 hh
      · intro hh; exact (hcl pr hpr c (hdecl (Or.inr hh))).2 hh
  | .mu _ ρ, hd, hs, hr => defaultSyncFree_view hΓ ρ hd hs hr

-- ───────────────────────────────────────────────────────────────────
-- The local hypotheses from the program
-- ───────────────────────────────────────────────────────────────────

/-- Buffers are within capacity in a view satisfying `GammaBufWf`. -/
theorem hcap_of_gammaBufWf {prog : Program} {N : ChanId → ℕ} {Γ : ChanState}
    (hΓ : GammaBufWf prog N Γ) : ∀ c q, Γ.lookup c = some q → q.length ≤ N c := by
  intro c q hq
  have := hΓ.2 c (hΓ.async_of_lookup hq)
  simpa [ChanState.qlen, hq] using this

/-- The bundle of a PD's body, from the program. -/
theorem lowerWf_of_wellFormed {prog : Program} {N : ChanId → ℕ} {Γ : ChanState} {p : PDId}
    {pd : PDDecl} (hwf : WellFormed prog) (hlow : prog.Lowerable)
    (hd : prog.pdDecl.lookup p = some pd) (hΓ : GammaBufWf prog N Γ) :
    LowerWf (fun c => Γ.lookup c = none) pd.notifiedBody where
  closed := hwf.notifiedClosed p pd hd
  guarded := hwf.notifiedGuarded p pd hd
  mus := hwf.notifiedMusClosed p pd hd
  choices := Or.inl (hwf.wf3 p pd hd)
  tail := (hlow p pd hd).1
  drf := (hlow p pd hd).2
  dsf := defaultSyncFree_view hΓ _ (hwf.defaultsSyncFree p pd hd)
    (fun c hm => let ⟨ch, h, _⟩ := (hwf.chanUsage p pd hd).1 c hm; ⟨ch, h⟩)
    (fun c hm => let ⟨ch, h, _⟩ := (hwf.chanUsage p pd hd).2 c hm; ⟨ch, h⟩)

/-- The correspondence survives a change of Γ by the other PDs: the located
    residual does not depend on the view, and the two data-state invariants
    are re-established from `GammaBufWf`. -/
theorem HRel.env_change {prog : Program} {N : ChanId → ℕ} {body ρ : Proc} {σ : LocalStore}
    {Γ Γ' : ChanState} {ℓ : ℕ} (h : HRel body N ⟨ρ, σ, Γ⟩ ⟨ℓ, σ, Γ⟩)
    (hΓ : GammaBufWf prog N Γ) (hΓ' : GammaBufWf prog N Γ') :
    HRel body N ⟨ρ, σ, Γ'⟩ ⟨ℓ, σ, Γ'⟩ := by
  have hdom : ∀ c, Γ'.lookup c = none ↔ Γ.lookup c = none := by
    intro c
    rw [← Option.not_isSome_iff_eq_none, ← Option.not_isSome_iff_eq_none, hΓ.1, hΓ'.1]
  obtain ⟨-, -, hwfb, -, hshape⟩ := h
  refine ⟨rfl, rfl, hwfb.view_congr hdom, hcap_of_gammaBufWf hΓ', ?_⟩
  rcases hshape with h | ⟨ρ', E, L, hp, hloc, hown, hwfρ⟩
  · exact Or.inl h
  · exact Or.inr ⟨ρ', E, L, hp, hloc, hown, hwfρ.view_congr hdom⟩

/-- **Lowering correctness, from the program.** For a well-formed program in
    the fragment, from any reachable global state, each PD's handler and its
    `notified` graph are bisimilar (labels by event), the handler's initial
    state related to the graph's head over the PD's store and the shared Γ. -/
theorem notified_correct {prog : Program} {envF : FnEnv} {gs₀ gs : GlobalState} {p : PDId}
    {pd : PDDecl} (hwf : WellFormed prog) (hlow : prog.Lowerable)
    (hinv₀ : Invariants prog prog.capacity gs₀) (hreach : Reachable prog envF gs₀ gs)
    (hd : prog.pdDecl.lookup p = some pd) :
    (sumLTS pd.notifiedBody envF prog.capacity).IsBisimulation
        (hrelSum pd.notifiedBody prog.capacity) ∧
      hrelSum pd.notifiedBody prog.capacity (.inl ⟨pd.handler, gs.store p, gs.chan⟩)
        (.inr ⟨pd.notifiedCcfg.init, gs.store p, gs.chan⟩) :=
  have hΓ : GammaBufWf prog prog.capacity gs.chan := (invariants_reachable hinv₀ hreach).gamWf
  pd.notifiedCcfg_correct envF prog.capacity (lowerWf_of_wellFormed hwf hlow hd hΓ)
    (hcap_of_gammaBufWf hΓ)

end CoreFi
