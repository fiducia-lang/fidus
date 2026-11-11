import CoreFi.Microkit.ParkWf

/-!
# Every quiet PD is park-stable

`ParkStable` (`ParkWf.lean`) holds of a quiet PD wherever it is quiet: at its
head, or at a receive in the middle of its invocation. It asks three things
of the term the PD is at (`Settled`):

* no guard reads a buffer (`Proc.guardsBufFree`);
* no receive sits beside a `default` (Wf3's default clause, `defaultHeads`);
* every send has room: its channel has a buffer, within capacity.

`quiet_stable`: such a term that cannot step is, under any other buffers,
terminated exactly when it was, enabled only by a value on a channel it
waits on, and waiting on what it did. `parkStable_of_settled` reads
`ParkStable` off it, for the residual and for the body.

The third holds in the async fragment, where a quiet PD is blocked at
receives only. A send on a sync channel blocks as well; that case waits,
with G-Sync, for the protected entry point (`Park.lean`).
-/

namespace CoreFi

/-- A branch tree whose leaves head computations or async sends offers no
    receive. -/
theorem not_waitsOn_of_localHeads {isSync : ChanId → Prop} {N : ChanId → ℕ} {σ : LocalStore}
    {γ : ChanView} :
    ∀ ρ : Proc, (∀ pr ∈ branchesOf ρ, localHead isSync (evtHead pr.2)) →
      ∀ c, ¬ waitsOn N σ γ ρ c
  | .guard b ρ, h, c, hw => by
      rw [waitsOn] at hw
      exact not_waitsOn_of_localHeads ρ (fun pr hpr => h (.and b pr.1, pr.2)
        (by rw [branchesOf]; exact List.mem_map.mpr ⟨pr, hpr, rfl⟩)) c hw.2
  | .extChoice ρ₁ ρ₂, h, c, hw => by
      rw [waitsOn] at hw
      rcases hw with hw | hw
      · exact not_waitsOn_of_localHeads ρ₁ (fun pr hpr => h pr
          (by rw [branchesOf]; exact List.mem_append.mpr (.inl hpr))) c hw
      · exact not_waitsOn_of_localHeads ρ₂ (fun pr hpr => h pr
          (by rw [branchesOf]; exact List.mem_append.mpr (.inr hpr))) c hw
  | .evtPfx (.recv c' x) k, h, _, _ => h (.tt, .evtPfx (.recv c' x) k) (by simp [branchesOf])
  | .evtPfx (.comp _ _) _, _, _, hw => hw
  | .evtPfx (.send _ _) _, _, _, hw => hw
  | .skip, _, _, hw | .div, _, _, hw | .rvar _, _, _, hw => hw
  | .seq ρ₁ ρ₂, h, _, _ => h (.tt, .seq ρ₁ ρ₂) (by simp [branchesOf])
  | .mu x ρ, h, _, _ => h (.tt, .mu x ρ) (by simp [branchesOf])
  | .extChoiceDefault ρ₁ ρ₂ ρd, h, _, _ =>
      h (.tt, .extChoiceDefault ρ₁ ρ₂ ρd) (by simp [branchesOf])

/-- **A quiet term stays as it is under other buffers.** Its guards read no
    buffer, no receive sits beside a `default`, and its sends have room: then
    with any buffers `γ'` it is terminated exactly when it was, it is enabled
    only by a value on a channel it waits on, and it waits on what it did. -/
theorem quiet_stable {isSync : ChanId → Prop} {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView}
    (γ' : ChanView) :
    ∀ ρ : Proc, ρ.guardsBufFree → defaultHeads (localHead isSync) ρ →
      (∀ c, mentionsSend c ρ → ∃ q, γ.lookup c = some q ∧ q.length ≤ N c) →
      ¬ canStep N σ γ ρ →
      (terminated N σ γ' ρ ↔ terminated N σ γ ρ) ∧
      (canStep N σ γ' ρ → ∃ c, waitsOn N σ γ ρ c ∧ hasValue γ' c) ∧
      (∀ c, waitsOn N σ γ' ρ c ↔ waitsOn N σ γ ρ c)
  | .skip, _, _, _, _ => ⟨Iff.rfl, fun h => h.elim, fun _ => Iff.rfl⟩
  | .div, _, _, _, hq => (hq trivial).elim
  | .rvar _, _, _, _, _ => ⟨Iff.rfl, fun h => h.elim, fun _ => Iff.rfl⟩
  | .evtPfx (.comp _ _) _, _, _, _, hq => (hq trivial).elim
  | .evtPfx (.send c _) _, _, _, hs, hq => (hq (hs c (Or.inl rfl))).elim
  | .evtPfx (.recv c _) _, _, _, _, _ => ⟨Iff.rfl, fun h => ⟨c, rfl, h⟩, fun _ => Iff.rfl⟩
  | .guard b ρ, hg, hd, hs, hq => by
      -- The guard has the value it had.
      have hb : b.eval σ γ' = b.eval σ γ := BExpr.eval_bufFree b hg.1
      by_cases hbt : b.eval σ γ = true
      · obtain ⟨ih₁, ih₂, ih₃⟩ := quiet_stable γ' ρ hg.2 hd hs (fun hc => hq ⟨hbt, hc⟩)
        refine ⟨?_, fun hc => ?_, fun c => ?_⟩
        · show (b.eval σ γ' = true ∧ _) ↔ (b.eval σ γ = true ∧ _)
          rw [hb, ih₁]
        · obtain ⟨c, hw, hv⟩ := ih₂ hc.2
          exact ⟨c, ⟨hbt, hw⟩, hv⟩
        · show (b.eval σ γ' = true ∧ _) ↔ (b.eval σ γ = true ∧ _)
          rw [hb, ih₃ c]
      · refine ⟨?_, fun hc => absurd (hb ▸ hc.1) hbt, fun c => ?_⟩
        · show (b.eval σ γ' = true ∧ _) ↔ (b.eval σ γ = true ∧ _)
          rw [hb]; simp [hbt]
        · show (b.eval σ γ' = true ∧ _) ↔ (b.eval σ γ = true ∧ _)
          rw [hb]; simp [hbt]
  | .extChoice ρ₁ ρ₂, hg, hd, hs, hq => by
      obtain ⟨-, ih₁, ih₁'⟩ := quiet_stable γ' ρ₁ hg.1 hd.1 (fun c hc => hs c (Or.inl hc))
        (fun hc => hq (Or.inl hc))
      obtain ⟨-, ih₂, ih₂'⟩ := quiet_stable γ' ρ₂ hg.2 hd.2 (fun c hc => hs c (Or.inr hc))
        (fun hc => hq (Or.inr hc))
      refine ⟨Iff.rfl, fun hc => ?_, fun c => or_congr (ih₁' c) (ih₂' c)⟩
      rcases hc with h | h
      · obtain ⟨c, hw, hv⟩ := ih₁ h
        exact ⟨c, Or.inl hw, hv⟩
      · obtain ⟨c, hw, hv⟩ := ih₂ h
        exact ⟨c, Or.inr hw, hv⟩
  | .extChoiceDefault ρ₁ ρ₂ ρd, hg, hd, hs, hq => by
      obtain ⟨hheads, hd₁, hd₂, hdd⟩ := hd
      obtain ⟨-, ih₁, ih₁'⟩ := quiet_stable γ' ρ₁ hg.1 hd₁ (fun c hc => hs c (Or.inl hc))
        (fun hc => hq (Or.inl hc))
      obtain ⟨-, ih₂, ih₂'⟩ := quiet_stable γ' ρ₂ hg.2.1 hd₂
        (fun c hc => hs c (Or.inr (Or.inl hc))) (fun hc => hq (Or.inr (Or.inl hc)))
      obtain ⟨ihd, ihd₂, ihd'⟩ := quiet_stable γ' ρd hg.2.2 hdd
        (fun c hc => hs c (Or.inr (Or.inr hc))) (fun hc => hq (Or.inr (Or.inr hc)))
      -- A branch beside a `default` offers no receive, so it stays disabled.
      have hc₁ : ¬ canStep N σ γ' ρ₁ := fun h => by
        obtain ⟨c, hw, -⟩ := ih₁ h
        exact not_waitsOn_of_localHeads ρ₁
          (fun pr hpr => hheads pr (List.mem_append.mpr (.inl hpr))) c hw
      have hc₂ : ¬ canStep N σ γ' ρ₂ := fun h => by
        obtain ⟨c, hw, -⟩ := ih₂ h
        exact not_waitsOn_of_localHeads ρ₂
          (fun pr hpr => hheads pr (List.mem_append.mpr (.inr hpr))) c hw
      refine ⟨⟨fun h => ⟨fun hc => hq (Or.inl hc), fun hc => hq (Or.inr (Or.inl hc)),
          ihd.mp h.2.2⟩, fun h => ⟨hc₁, hc₂, ihd.mpr h.2.2⟩⟩, fun hc => ?_,
        fun c => or_congr (ih₁' c) (or_congr (ih₂' c) (ihd' c))⟩
      rcases hc with h | h | h
      · exact absurd h hc₁
      · exact absurd h hc₂
      · obtain ⟨c, hw, hv⟩ := ihd₂ h
        exact ⟨c, Or.inr (Or.inr hw), hv⟩
  | .seq ρ₁ ρ₂, hg, hd, hs, hq => by
      obtain ⟨iht, ih₁, ih₁'⟩ := quiet_stable γ' ρ₁ hg.1 hd.1 (fun c hc => hs c (Or.inl hc))
        (fun hc => hq (Or.inl hc))
      by_cases ht : terminated N σ γ ρ₁
      · -- The left has ended: the right is at the frontier, and is quiet too.
        obtain ⟨iht₂, ih₂, ih₂'⟩ := quiet_stable γ' ρ₂ hg.2 hd.2
          (fun c hc => hs c (Or.inr hc)) (fun hc => hq (Or.inr ⟨ht, hc⟩))
        refine ⟨and_congr iht iht₂, fun hc => ?_, fun c => or_congr (ih₁' c)
          (and_congr iht (ih₂' c))⟩
        rcases hc with h | ⟨-, h⟩
        · obtain ⟨c, hw, hv⟩ := ih₁ h
          exact ⟨c, Or.inl hw, hv⟩
        · obtain ⟨c, hw, hv⟩ := ih₂ h
          exact ⟨c, Or.inr ⟨ht, hw⟩, hv⟩
      · have ht' : ¬ terminated N σ γ' ρ₁ := fun h => ht (iht.mp h)
        refine ⟨⟨fun h => absurd h.1 ht', fun h => absurd h.1 ht⟩, fun hc => ?_, fun c => ?_⟩
        · rcases hc with h | ⟨h, -⟩
          · obtain ⟨c, hw, hv⟩ := ih₁ h
            exact ⟨c, Or.inl hw, hv⟩
          · exact absurd h ht'
        · constructor
          · rintro (h | ⟨h, -⟩)
            · exact Or.inl ((ih₁' c).mp h)
            · exact absurd h ht'
          · rintro (h | ⟨h, -⟩)
            · exact Or.inl ((ih₁' c).mpr h)
            · exact absurd h ht
  | .mu _ ρ, hg, hd, hs, hq => quiet_stable γ' ρ hg hd hs hq

/-- What `quiet_stable` asks of a term in a configuration: no guard reads a
    buffer, no receive sits beside a `default`, and every send has room. -/
def Settled (prog : Program) (gs : GlobalState) (ρ : Proc) : Prop :=
  ρ.guardsBufFree ∧ defaultHeads (localHead (· ∈ prog.syncChans)) ρ ∧
    ∀ c, mentionsSend c ρ → ∃ q, gs.chan.lookup c = some q ∧ q.length ≤ prog.capacity c

/-- **Every quiet PD is park-stable**, whatever it is quiet at: its head, or
    a receive in the middle of its invocation. -/
theorem parkStable_of_settled {prog : Program} {gs : GlobalState} {p : PDId}
    (hres : Settled prog gs (gs.proc p)) (hbody : Settled prog gs (bodyOf prog p)) :
    ParkStable prog gs p := by
  intro Γ' hquiet
  have hι : Settled prog gs (gs.invocation prog p) := by
    rcases gs.invocation_cases prog p with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  -- The residual is terminated under `Γ'` exactly when it was: the same invocation.
  have hsame : (gs.withChan Γ').invocation prog p = gs.invocation prog p := by
    rcases gs.invocation_cases prog p with ⟨ht, h⟩ | ⟨ht, h⟩
    · have hst := quiet_stable Γ' (gs.proc p) hres.1 hres.2.1 hres.2.2
        (terminated_not_canStep _ ht)
      rw [h]
      exact GlobalState.invocation_of_terminated (gs := gs.withChan Γ') (hst.1.mpr ht)
    · have hq : ¬ canStep prog.capacity (gs.store p) gs.chan (gs.proc p) := by
        have := hquiet
        unfold GlobalState.quiet at this
        rwa [h] at this
      have hst := quiet_stable Γ' (gs.proc p) hres.1 hres.2.1 hres.2.2 hq
      rw [h]
      exact GlobalState.invocation_of_not_terminated (gs := gs.withChan Γ')
        (fun ht' => ht (hst.1.mp ht'))
  obtain ⟨-, hen, hw⟩ := quiet_stable Γ' (gs.invocation prog p) hι.1 hι.2.1 hι.2.2 hquiet
  unfold GlobalState.quiet GlobalState.waits
  rw [hsame]
  refine ⟨fun hnq => ?_, fun _ c hc => (hw c).mp hc⟩
  obtain ⟨c, hc, hv⟩ := hen (not_not.mp hnq)
  exact ⟨c, hc, fun hv₀ => hquiet (canStep_of_waitsOn _ c hc hv₀), hv⟩

end CoreFi
