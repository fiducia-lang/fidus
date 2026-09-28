import CoreFi.Located
import CoreFi.SubjectReduction
import CoreFi.SyncDeterminismWf

/-!
# Forward simulation: llts steps are graph steps

For a term located in a graph (`Located`), every step of the llts from the
term is a step of the graph's interpretation from the location, with the
same event and the same effect on `(σ, γ)`, and the residual is located at
the target (`Located.fwd`). Termination of the term is a silent path to the
exit (`Located.terminated_silent`).

Labels are compared through `LocalLabel.base`: event-less edges consume a
pending guard that the llts carries into the next label through Seq-Term, so
the guard annotations differ while the events agree — the labels the glts
observes (`liftLabel`).

## Hypotheses

`LowerWf isSync ρ`: the local well-formedness bundle (`LocalWf`), tail
recursion, no receive under a default, and the sync clause. `isSync` is
instantiated at "not in the domain of γ", which is what the local Send/Recv
rules test; the two data-state facts used are that every buffer in γ is
within capacity and that the guards of the branches under a default coincide
with their enabledness, which `defaultRecvFree` and the sync clause make
true for computation and async-send heads.

## Head forms

`LocatedH` is `Located` without `eps`; `Located.to_head` peels the silent
prefix off a derivation, yielding a head form at a location reached by
`Silent` with its exactness.
-/

namespace CoreFi

-- ───────────────────────────────────────────────────────────────────
-- Head forms
-- ───────────────────────────────────────────────────────────────────

/-- `Located` without the `eps` rule. -/
inductive LocatedH (G : Ccfg) :
    LoopEnv → Proc → ℕ → ℕ → Option BExpr → List Edge → (ℕ → Prop) → Prop
  | skip {env ℓᵢ ℓₒ g L} (hne : ℓᵢ ≠ ℓₒ) (he : ⟨ℓᵢ, g, none, ℓₒ⟩ ∈ G.edges)
      (hL : ∀ ℓ, L ℓ ↔ ℓ = ℓᵢ) :
      LocatedH G env .skip ℓᵢ ℓₒ g [⟨ℓᵢ, g, none, ℓₒ⟩] L
  | skip_here {env ℓₒ L} (hL : ∀ ℓ, ¬ L ℓ) : LocatedH G env .skip ℓₒ ℓₒ none [] L
  | div {env ℓᵢ ℓₒ g ℓ_h L} (hne : ℓᵢ ≠ ℓₒ) (hne' : ℓ_h ≠ ℓₒ)
      (he : ⟨ℓᵢ, g, some hangEvt, ℓ_h⟩ ∈ G.edges)
      (hl : ⟨ℓ_h, none, some hangEvt, ℓ_h⟩ ∈ G.edges)
      (hown : G.Owns ℓ_h [⟨ℓ_h, none, some hangEvt, ℓ_h⟩])
      (hL : ∀ ℓ, L ℓ ↔ ℓ = ℓᵢ ∨ ℓ = ℓ_h) :
      LocatedH G env .div ℓᵢ ℓₒ g [⟨ℓᵢ, g, some hangEvt, ℓ_h⟩] L
  | rvar {env y ℓᵢ ℓₒ g ℓ_h L} (hne : ℓᵢ ≠ ℓₒ) (hy : env y = some ℓ_h)
      (he : ⟨ℓᵢ, g, none, ℓ_h⟩ ∈ G.edges) (hL : ∀ ℓ, L ℓ ↔ ℓ = ℓᵢ) :
      LocatedH G env (.rvar y) ℓᵢ ℓₒ g [⟨ℓᵢ, g, none, ℓ_h⟩] L
  | evtPfx_skip {env e ℓᵢ ℓₒ g L} (hne : ℓᵢ ≠ ℓₒ) (he : ⟨ℓᵢ, g, some e, ℓₒ⟩ ∈ G.edges)
      (hL : ∀ ℓ, L ℓ ↔ ℓ = ℓᵢ) :
      LocatedH G env (.evtPfx e .skip) ℓᵢ ℓₒ g [⟨ℓᵢ, g, some e, ℓₒ⟩] L
  | evtPfx_rvar {env e y ℓᵢ ℓₒ g ℓ_h L} (hne : ℓᵢ ≠ ℓₒ) (hy : env y = some ℓ_h)
      (he : ⟨ℓᵢ, g, some e, ℓ_h⟩ ∈ G.edges) (hL : ∀ ℓ, L ℓ ↔ ℓ = ℓᵢ) :
      LocatedH G env (.evtPfx e (.rvar y)) ℓᵢ ℓₒ g [⟨ℓᵢ, g, some e, ℓ_h⟩] L
  | evtPfx {env e k ℓᵢ ℓₒ g ℓ' E' L L'} (hne : ℓᵢ ≠ ℓₒ) (he : ⟨ℓᵢ, g, some e, ℓ'⟩ ∈ G.edges)
      (hk : Located G env k ℓ' ℓₒ none E' L') (hown : G.Owns ℓ' E')
      (hL : ∀ ℓ, L ℓ ↔ ℓ = ℓᵢ ∨ L' ℓ) :
      LocatedH G env (.evtPfx e k) ℓᵢ ℓₒ g [⟨ℓᵢ, g, some e, ℓ'⟩] L
  | guard {env b ρ ℓᵢ ℓₒ g E L} (h : Located G env ρ ℓᵢ ℓₒ (pendGuard g b) E L) :
      LocatedH G env (.guard b ρ) ℓᵢ ℓₒ g E L
  | extChoice {env ρ₁ ρ₂ ℓᵢ ℓₒ g E₁ E₂ L₁ L₂ L}
      (h₁ : Located G env ρ₁ ℓᵢ ℓₒ g E₁ L₁) (h₂ : Located G env ρ₂ ℓᵢ ℓₒ g E₂ L₂)
      (hL : ∀ ℓ, L ℓ ↔ L₁ ℓ ∨ L₂ ℓ) :
      LocatedH G env (.extChoice ρ₁ ρ₂) ℓᵢ ℓₒ g (E₁ ++ E₂) L
  | default_skip {env ρ₁ ρ₂ ℓᵢ ℓₒ g E₁ E₂ L₁ L₂ L} (hne : ℓᵢ ≠ ℓₒ)
      (h₁ : Located G env ρ₁ ℓᵢ ℓₒ g E₁ L₁) (h₂ : Located G env ρ₂ ℓᵢ ℓₒ g E₂ L₂)
      (he : ⟨ℓᵢ, pendGuard g (defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂)), none, ℓₒ⟩
              ∈ G.edges)
      (hL : ∀ ℓ, L ℓ ↔ ℓ = ℓᵢ ∨ L₁ ℓ ∨ L₂ ℓ) :
      LocatedH G env (.extChoiceDefault ρ₁ ρ₂ .skip) ℓᵢ ℓₒ g
        (E₁ ++ E₂ ++ [⟨ℓᵢ, pendGuard g (defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂)), none, ℓₒ⟩])
        L
  | default {env ρ₁ ρ₂ ρ_d ℓᵢ ℓₒ g E₁ E₂ ℓ_d E_d L₁ L₂ L_d L} (hne : ℓᵢ ≠ ℓₒ)
      (h₁ : Located G env ρ₁ ℓᵢ ℓₒ g E₁ L₁) (h₂ : Located G env ρ₂ ℓᵢ ℓₒ g E₂ L₂)
      (he : ⟨ℓᵢ, some (defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂)), none, ℓ_d⟩ ∈ G.edges)
      (hd : Located G env ρ_d ℓ_d ℓₒ g E_d L_d) (hown : G.Owns ℓ_d E_d)
      (hL : ∀ ℓ, L ℓ ↔ ℓ = ℓᵢ ∨ L₁ ℓ ∨ L₂ ℓ ∨ L_d ℓ) :
      LocatedH G env (.extChoiceDefault ρ₁ ρ₂ ρ_d) ℓᵢ ℓₒ g
        (E₁ ++ E₂ ++ [⟨ℓᵢ, some (defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂)), none, ℓ_d⟩])
        L
  | seq {env ρ₁ ρ₂ ℓᵢ ℓₒ g ℓₘ E₁ E₂ L₁ L₂ L} (hne : ℓᵢ ≠ ℓₘ) (hne' : ℓₘ ≠ ℓₒ)
      (h₁ : Located G env ρ₁ ℓᵢ ℓₘ g E₁ L₁) (h₂ : Located G env ρ₂ ℓₘ ℓₒ none E₂ L₂)
      (hown : G.Owns ℓₘ E₂) (hexit : ¬ L₁ ℓₒ)
      (hL : ∀ ℓ, L ℓ ↔ L₁ ℓ ∨ L₂ ℓ) :
      LocatedH G env (.seq ρ₁ ρ₂) ℓᵢ ℓₒ g E₁ L
  | seq_skipL {env ρ₁ ρ₂ ℓᵢ ℓₒ g E₂ L₂} (hs : ρ₁.isSkip = true)
      (h₂ : Located G env ρ₂ ℓᵢ ℓₒ g E₂ L₂) :
      LocatedH G env (.seq ρ₁ ρ₂) ℓᵢ ℓₒ g E₂ L₂
  | seq_skipR {env ρ₁ ρ₂ ℓᵢ ℓₒ g E₁ L₁} (hs : ρ₂.isSkip = true)
      (h₁ : Located G env ρ₁ ℓᵢ ℓₒ g E₁ L₁) :
      LocatedH G env (.seq ρ₁ ρ₂) ℓᵢ ℓₒ g E₁ L₁
  | seq_rvar {env ρ₁ y ℓᵢ ℓₒ g ℓ_h E₁ L₁} (hne : ℓᵢ ≠ ℓ_h) (hy : env y = some ℓ_h)
      (h₁ : Located G env ρ₁ ℓᵢ ℓ_h g E₁ L₁) (hexit : ¬ L₁ ℓₒ) :
      LocatedH G env (.seq ρ₁ (.rvar y)) ℓᵢ ℓₒ g E₁ L₁
  | mu {env y ρ ℓᵢ ℓₒ E L} (hne : ℓᵢ ≠ ℓₒ)
      (h : Located G (env.bind y ℓᵢ) ρ ℓᵢ ℓₒ none E L) :
      LocatedH G env (.mu y ρ) ℓᵢ ℓₒ none E L

theorem LocatedH.toLocated {G : Ccfg} {env ρ ℓᵢ ℓₒ g E L} (h : LocatedH G env ρ ℓᵢ ℓₒ g E L) :
    Located G env ρ ℓᵢ ℓₒ g E L := by
  cases h with
  | skip hne he hL => exact .skip hne he hL
  | skip_here hL => exact .skip_here hL
  | div hne hne' he hl hown hL => exact .div hne hne' he hl hown hL
  | rvar hne hy he hL => exact .rvar hne hy he hL
  | evtPfx_skip hne he hL => exact .evtPfx_skip hne he hL
  | evtPfx_rvar hne hy he hL => exact .evtPfx_rvar hne hy he hL
  | evtPfx hne he hk hown hL => exact .evtPfx hne he hk hown hL
  | guard h => exact .guard h
  | extChoice h₁ h₂ hL => exact .extChoice h₁ h₂ hL
  | default_skip hne h₁ h₂ he hL => exact .default_skip hne h₁ h₂ he hL
  | default hne h₁ h₂ he hd hown hL => exact .default hne h₁ h₂ he hd hown hL
  | seq hne hne' h₁ h₂ hown hexit hL => exact .seq hne hne' h₁ h₂ hown hexit hL
  | seq_skipL hs h₂ => exact .seq_skipL hs h₂
  | seq_skipR hs h₁ => exact .seq_skipR hs h₁
  | seq_rvar hne hy h₁ hexit => exact .seq_rvar hne hy h₁ hexit
  | mu hne h => exact .mu hne h

/-- Peel the silent prefix off a derivation: a head form at a location reached
    silently, with the guard consumed along the way, exact unless nothing was
    peeled; the head's footprint is within the term's and holds its location. -/
theorem Located.to_head {G : Ccfg} {env ρ ℓᵢ ℓₒ g E L} {σ : LocalStore} {γ : ChanView}
    (h : Located G env ρ ℓᵢ ℓₒ g E L) (hg : guardHolds σ γ g) :
    ∃ ℓs g' Es Ls, Ccfg.Silent G ℓᵢ ℓs σ γ ∧ guardHolds σ γ g' ∧
      LocatedH G env ρ ℓs ℓₒ g' Es Ls ∧ (∀ ℓ, Ls ℓ → L ℓ) ∧
      (G.Owns ℓs Es ∨ (ℓs = ℓᵢ ∧ Es = E ∧ g' = g)) := by
  induction h with
  | skip hne he hL => exact ⟨_, _, _, _, .refl, hg, .skip hne he hL, fun _ h => h, Or.inr ⟨rfl, rfl, rfl⟩⟩
  | skip_here hL => exact ⟨_, _, _, _, .refl, hg, .skip_here hL, fun _ h => h, Or.inr ⟨rfl, rfl, rfl⟩⟩
  | div hne hne' he hl hown hL =>
    exact ⟨_, _, _, _, .refl, hg, .div hne hne' he hl hown hL, fun _ h => h, Or.inr ⟨rfl, rfl, rfl⟩⟩
  | rvar hne hy he hL => exact ⟨_, _, _, _, .refl, hg, .rvar hne hy he hL, fun _ h => h, Or.inr ⟨rfl, rfl, rfl⟩⟩
  | evtPfx_skip hne he hL =>
    exact ⟨_, _, _, _, .refl, hg, .evtPfx_skip hne he hL, fun _ h => h, Or.inr ⟨rfl, rfl, rfl⟩⟩
  | evtPfx_rvar hne hy he hL =>
    exact ⟨_, _, _, _, .refl, hg, .evtPfx_rvar hne hy he hL, fun _ h => h, Or.inr ⟨rfl, rfl, rfl⟩⟩
  | evtPfx hne he hk hown hL =>
    exact ⟨_, _, _, _, .refl, hg, .evtPfx hne he hk hown hL, fun _ h => h, Or.inr ⟨rfl, rfl, rfl⟩⟩
  | eps hne he hk hown hL ih =>
    obtain ⟨ℓs, g', Es, Ls, hs, hg', hH, hsub, hex⟩ := ih trivial
    refine ⟨ℓs, g', Es, Ls, .eps he rfl hg hs, hg', hH, fun ℓ hℓ => (hL ℓ).mpr (Or.inr (hsub ℓ hℓ)),
      Or.inl ?_⟩
    rcases hex with hex | ⟨rfl, rfl, _⟩
    · exact hex
    · exact hown
  | guard h => exact ⟨_, _, _, _, .refl, hg, .guard h, fun _ h => h, Or.inr ⟨rfl, rfl, rfl⟩⟩
  | extChoice h₁ h₂ hL =>
    exact ⟨_, _, _, _, .refl, hg, .extChoice h₁ h₂ hL, fun _ h => h, Or.inr ⟨rfl, rfl, rfl⟩⟩
  | default_skip hne h₁ h₂ he hL =>
    exact ⟨_, _, _, _, .refl, hg, .default_skip hne h₁ h₂ he hL, fun _ h => h, Or.inr ⟨rfl, rfl, rfl⟩⟩
  | default hne h₁ h₂ he hd hown hL =>
    exact ⟨_, _, _, _, .refl, hg, .default hne h₁ h₂ he hd hown hL, fun _ h => h,
      Or.inr ⟨rfl, rfl, rfl⟩⟩
  | seq hne hne' h₁ h₂ hown hexit hL =>
    exact ⟨_, _, _, _, .refl, hg, .seq hne hne' h₁ h₂ hown hexit hL, fun _ h => h,
      Or.inr ⟨rfl, rfl, rfl⟩⟩
  | seq_skipL hs h₂ =>
    exact ⟨_, _, _, _, .refl, hg, .seq_skipL hs h₂, fun _ h => h, Or.inr ⟨rfl, rfl, rfl⟩⟩
  | seq_skipR hs h₁ =>
    exact ⟨_, _, _, _, .refl, hg, .seq_skipR hs h₁, fun _ h => h, Or.inr ⟨rfl, rfl, rfl⟩⟩
  | seq_rvar hne hy h₁ hexit =>
    exact ⟨_, _, _, _, .refl, hg, .seq_rvar hne hy h₁ hexit, fun _ h => h, Or.inr ⟨rfl, rfl, rfl⟩⟩
  | mu hne h => exact ⟨_, _, _, _, .refl, hg, .mu hne h, fun _ h => h, Or.inr ⟨rfl, rfl, rfl⟩⟩

-- ───────────────────────────────────────────────────────────────────
-- The well-formedness bundle carried by the simulation
-- ───────────────────────────────────────────────────────────────────

/-- What the simulation assumes of a term: the local bundle, tail recursion,
    no receive under a default, the sync clause. -/
structure LowerWf (isSync : ChanId → Prop) (ρ : Proc) : Prop where
  closed  : ρ.closed
  guarded : ρ.allMuGuarded
  mus     : ρ.musClosed
  choices : choicesWf ρ ∨ branchWf ρ
  tail    : ρ.tailRec
  drf     : ρ.defaultRecvFree
  dsf     : defaultSyncFree isSync ρ

theorem Proc.tailRec_subst {y : Var} {ρ₀ : Proc} (hA : (Proc.mu y ρ₀).tailRec) :
    ∀ ρ : Proc, ρ.tailRec → (substProc y (.mu y ρ₀) ρ).tailRec
  | .skip, _ => trivial
  | .div, _ => trivial
  | .rvar z, _ => by
      simp only [substProc]; split
      · exact hA
      · trivial
  | .evtPfx e k, h => Proc.tailRec_subst hA k h
  | .guard b ρ, h => Proc.tailRec_subst hA ρ h
  | .extChoice ρ₁ ρ₂, h => ⟨Proc.tailRec_subst hA ρ₁ h.1, Proc.tailRec_subst hA ρ₂ h.2⟩
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, h =>
      ⟨Proc.tailRec_subst hA ρ₁ h.1, Proc.tailRec_subst hA ρ₂ h.2.1, Proc.tailRec_subst hA ρ_d h.2.2⟩
  | .seq ρ₁ ρ₂, h => by
      obtain ⟨hcl, h₁, h₂⟩ := h
      show (Proc.seq (substProc y (.mu y ρ₀) ρ₁) (substProc y (.mu y ρ₀) ρ₂)).tailRec
      rw [substProc_closed_id hcl]
      exact ⟨hcl, h₁, Proc.tailRec_subst hA ρ₂ h₂⟩
  | .mu z ρ, h => by
      simp only [substProc]; split
      · exact h
      · exact Proc.tailRec_subst hA ρ h

theorem Proc.defaultRecvFree_subst {y : Var} {ρ₀ : Proc} (hA : (Proc.mu y ρ₀).defaultRecvFree) :
    ∀ ρ : Proc, (choicesWf ρ ∨ branchWf ρ) → ρ.defaultRecvFree →
      (substProc y (.mu y ρ₀) ρ).defaultRecvFree
  | .skip, _, _ => trivial
  | .div, _, _ => trivial
  | .rvar z, _, _ => by
      simp only [substProc]; split
      · exact hA
      · trivial
  | .seq ρ₁ ρ₂, hw, hd => by
      have hw' : choicesWf (.seq ρ₁ ρ₂) := hw.elim id (fun h => h.elim)
      exact ⟨Proc.defaultRecvFree_subst hA ρ₁ (Or.inl hw'.1) hd.1,
             Proc.defaultRecvFree_subst hA ρ₂ (Or.inl hw'.2) hd.2⟩
  | .evtPfx _ k, hw, hd => by
      have hw' : choicesWf k := hw.elim id id
      exact Proc.defaultRecvFree_subst hA k (Or.inl hw') hd
  | .guard _ ρ, hw, hd => by
      have hw' : branchWf ρ := hw.elim (fun h => h.elim) id
      exact Proc.defaultRecvFree_subst hA ρ (Or.inr hw') hd
  | .extChoice ρ₁ ρ₂, hw, hd => by
      have hb : branchWf ρ₁ ∧ branchWf ρ₂ := hw.elim (fun h => ⟨h.1, h.2.1⟩) id
      exact ⟨Proc.defaultRecvFree_subst hA ρ₁ (Or.inr hb.1) hd.1,
             Proc.defaultRecvFree_subst hA ρ₂ (Or.inr hb.2) hd.2⟩
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, hw, hd => by
      have hw' : choicesWf (.extChoiceDefault ρ₁ ρ₂ ρ_d) := hw.elim id (fun h => h.elim)
      obtain ⟨hb₁, hb₂, -, hwd⟩ := hw'
      obtain ⟨hcl, hd₁, hd₂, hdd⟩ := hd
      show Proc.defaultRecvFree
        (.extChoiceDefault (substProc y (.mu y ρ₀) ρ₁) (substProc y (.mu y ρ₀) ρ₂)
          (substProc y (.mu y ρ₀) ρ_d))
      refine ⟨?_, Proc.defaultRecvFree_subst hA ρ₁ (Or.inr hb₁) hd₁,
        Proc.defaultRecvFree_subst hA ρ₂ (Or.inr hb₂) hd₂,
        Proc.defaultRecvFree_subst hA ρ_d (Or.inl hwd) hdd⟩
      intro pr hpr c
      rw [branchesOf_subst ρ₁ hb₁, branchesOf_subst ρ₂ hb₂, ← List.map_append,
        List.mem_map] at hpr
      obtain ⟨q, hq, rfl⟩ := hpr
      have hshape : (∃ e k, q.2 = Proc.evtPfx e k) ∨ q.2 = Proc.div := by
        rcases List.mem_append.mp hq with h | h
        · exact branchesOf_shape ρ₁ hb₁ q h
        · exact branchesOf_shape ρ₂ hb₂ q h
      show evtHead (substProc y (.mu y ρ₀) q.2) ≠ _
      rw [evtHead_subst_leaf hshape]
      exact hcl q hq c
  | .mu z ρ, hw, hd => by
      have hw' : choicesWf ρ := hw.elim id (fun h => h.elim)
      simp only [substProc]; split
      · exact hd
      · exact Proc.defaultRecvFree_subst hA ρ (Or.inl hw') hd

/-- The bundle survives unfolding a loop. -/
theorem LowerWf.unfold {isSync : ChanId → Prop} {y : Var} {ρ : Proc}
    (h : LowerWf isSync (.mu y ρ)) : LowerWf isSync (substProc y (.mu y ρ) ρ) := by
  have hc : choicesWf (Proc.mu y ρ) := h.choices.elim id (fun h => h.elim)
  have hcl : (Proc.mu y ρ).closed := h.closed
  have hg : (Proc.mu y ρ).allMuGuarded := h.guarded
  have hm : (Proc.mu y ρ).musClosed := h.mus
  exact {
    closed := Proc.closed_substProc hcl hcl
    guarded := allMuGuarded_subst hg ρ hm.2 hg.2
    mus := musClosed_subst hm ρ hm.2
    choices := Or.inl (choicesWf_subst hc hm ρ hm.2 hc)
    tail := Proc.tailRec_subst h.tail ρ h.tail
    drf := Proc.defaultRecvFree_subst h.drf ρ (Or.inl hc) h.drf
    dsf := defaultSyncFree_subst h.dsf ρ (Or.inl hc) h.dsf }

-- ───────────────────────────────────────────────────────────────────
-- Branches, enabledness and the fallthrough guard
-- ───────────────────────────────────────────────────────────────────

theorem guardHolds_pendGuard {σ : LocalStore} {γ : ChanView} (g : Option BExpr) (b : BExpr) :
    guardHolds σ γ (pendGuard g b) ↔ guardHolds σ γ g ∧ b.eval σ γ = true := by
  cases g <;> simp [pendGuard, guardHolds, BExpr.eval]

/-- A choice tree is enabled iff one of its collected branches has its merged
    guard true and its leaf enabled. -/
theorem canStep_iff_branches {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView} :
    ∀ ρ : Proc, branchWf ρ →
      (canStep N σ γ ρ ↔ ∃ p ∈ branchesOf ρ, p.1.eval σ γ = true ∧ canStep N σ γ p.2)
  | .evtPfx e k, _ => by
      simp only [branchesOf, List.mem_singleton]
      constructor
      · intro h; exact ⟨_, rfl, rfl, h⟩
      · rintro ⟨p, rfl, -, h⟩; exact h
  | .div, _ => by
      simp only [branchesOf, List.mem_singleton]
      constructor
      · intro h; exact ⟨_, rfl, rfl, h⟩
      · rintro ⟨p, rfl, -, h⟩; exact h
  | .guard b ρ, h => by
      rw [canStep, canStep_iff_branches ρ h]
      simp only [branchesOf, List.mem_map]
      constructor
      · rintro ⟨hb, p, hp, hg, hc⟩
        exact ⟨(.and b p.1, p.2), ⟨p, hp, rfl⟩, by simp [BExpr.eval, hb, hg], hc⟩
      · rintro ⟨q, ⟨p, hp, rfl⟩, hg, hc⟩
        simp only [BExpr.eval, Bool.and_eq_true] at hg
        exact ⟨hg.1, p, hp, hg.2, hc⟩
  | .extChoice ρ₁ ρ₂, h => by
      rw [canStep, canStep_iff_branches ρ₁ h.1, canStep_iff_branches ρ₂ h.2]
      simp only [branchesOf, List.mem_append]
      constructor
      · rintro (⟨p, hp, hg, hc⟩ | ⟨p, hp, hg, hc⟩)
        · exact ⟨p, Or.inl hp, hg, hc⟩
        · exact ⟨p, Or.inr hp, hg, hc⟩
      · rintro ⟨p, hp | hp, hg, hc⟩
        · exact Or.inl ⟨p, hp, hg, hc⟩
        · exact Or.inr ⟨p, hp, hg, hc⟩
  | .skip, h | .rvar _, h | .seq _ _, h | .mu _ _, h | .extChoiceDefault _ _ _, h => h.elim

/-- A branch leaf that heads neither a receive nor an event on a channel
    outside γ is enabled whenever γ is within capacity. -/
theorem leaf_canStep {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView} {ρ : Proc}
    (hshape : (∃ e k, ρ = Proc.evtPfx e k) ∨ ρ = Proc.div)
    (hrecv : ∀ c, evtHead ρ ≠ some (.recv c))
    (hsync : ∀ c, γ.lookup c = none → evtHead ρ ≠ some (.send c) ∧ evtHead ρ ≠ some (.recv c))
    (hcap : ∀ c q, γ.lookup c = some q → q.length ≤ N c) : canStep N σ γ ρ := by
  rcases hshape with ⟨e, k, rfl⟩ | rfl
  · cases e with
    | comp a blk => exact trivial
    | send c ex =>
      show ∃ q, γ.lookup c = some q ∧ q.length ≤ N c
      cases hq : γ.lookup c with
      | none => exact absurd rfl (hsync c hq).1
      | some q => exact ⟨q, rfl, hcap c q hq⟩
    | recv c x => exact absurd rfl (hrecv c)
  · exact trivial

theorem defaultGuard_eval_iff {σ : LocalStore} {γ : ChanView} (bs : List (BExpr × Proc)) :
    (defaultGuard bs).eval σ γ = true ↔ ∀ p ∈ bs, p.1.eval σ γ = false := by
  simp only [defaultGuard, BExpr.eval]
  induction bs with
  | nil => simp [BExpr.eval]
  | cons p bs ih => simp [List.foldr, BExpr.eval, ih]

/-- The fallthrough guard is Ext-Default's negative premise, for branches
    whose guards coincide with their enabledness. -/
theorem default_fallthrough_iff {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView} {ρ₁ ρ₂ : Proc}
    (hb₁ : branchWf ρ₁) (hb₂ : branchWf ρ₂)
    (hrecv : ∀ pr ∈ branchesOf ρ₁ ++ branchesOf ρ₂, ∀ c, evtHead pr.2 ≠ some (.recv c))
    (hsync : ∀ pr ∈ branchesOf ρ₁ ++ branchesOf ρ₂, ∀ c, γ.lookup c = none →
      evtHead pr.2 ≠ some (.send c) ∧ evtHead pr.2 ≠ some (.recv c))
    (hcap : ∀ c q, γ.lookup c = some q → q.length ≤ N c) :
    (defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂)).eval σ γ = true ↔
      (¬ canStep N σ γ ρ₁ ∧ ¬ canStep N σ γ ρ₂) := by
  rw [defaultGuard_eval_iff, canStep_iff_branches ρ₁ hb₁, canStep_iff_branches ρ₂ hb₂]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨p, hp, hg, -⟩
      have := h p (List.mem_append_left _ hp); simp [this] at hg
    · rintro ⟨p, hp, hg, -⟩
      have := h p (List.mem_append_right _ hp); simp [this] at hg
  · rintro ⟨h₁, h₂⟩ p hp
    have hcs : canStep N σ γ p.2 := leaf_canStep
      (by rcases List.mem_append.mp hp with h | h
          · exact branchesOf_shape ρ₁ hb₁ p h
          · exact branchesOf_shape ρ₂ hb₂ p h)
      (hrecv p hp) (hsync p hp) hcap
    cases hg : p.1.eval σ γ
    · rfl
    · exfalso
      rcases List.mem_append.mp hp with h | h
      · exact h₁ ⟨p, h, hg, hcs⟩
      · exact h₂ ⟨p, h, hg, hcs⟩

-- ───────────────────────────────────────────────────────────────────
-- Termination is a silent path to the exit
-- ───────────────────────────────────────────────────────────────────

theorem Located.terminated_silent {G : Ccfg} {env : LoopEnv} {N : ChanId → ℕ} {ρ : Proc}
    {ℓᵢ ℓₒ : ℕ} {g : Option BExpr} {E : List Edge} {L : ℕ → Prop}
    {σ : LocalStore} {γ : ChanView}
    (h : Located G env ρ ℓᵢ ℓₒ g E L)
    (hwf : choicesWf ρ ∨ branchWf ρ) (hdrf : ρ.defaultRecvFree)
    (hdsf : defaultSyncFree (fun c => γ.lookup c = none) ρ)
    (hcap : ∀ c q, γ.lookup c = some q → q.length ≤ N c)
    (hg : guardHolds σ γ g) (ht : terminated N σ γ ρ) : Ccfg.Silent G ℓᵢ ℓₒ σ γ := by
  induction h with
  | skip _ he _ => exact .eps he rfl hg .refl
  | skip_here _ => exact .refl
  | div => rw [terminated] at ht; exact ht.elim
  | rvar => rw [terminated] at ht; exact ht.elim
  | evtPfx_skip => rw [terminated] at ht; exact ht.elim
  | evtPfx_rvar => rw [terminated] at ht; exact ht.elim
  | evtPfx => rw [terminated] at ht; exact ht.elim
  | eps _ he _ _ _ ih => exact .eps he rfl hg (ih hwf hdrf hdsf trivial ht)
  | @guard _ b ρ _ _ g _ _ _ ih =>
    rw [terminated] at ht
    have hwf' : choicesWf ρ ∨ branchWf ρ := hwf.elim (fun h => h.elim) Or.inr
    exact ih hwf' hdrf hdsf ((guardHolds_pendGuard g b).mpr ⟨hg, ht.1⟩) ht.2
  | extChoice => rw [terminated] at ht; exact ht.elim
  | @default_skip _ ρ₁ ρ₂ _ _ g _ _ _ _ _ _ _ _ he _ _ _ =>
    rw [terminated] at ht
    obtain ⟨h₁, h₂, -⟩ := ht
    have hwf' : choicesWf (.extChoiceDefault ρ₁ ρ₂ .skip) := hwf.elim id (fun h => h.elim)
    obtain ⟨hb₁, hb₂, -, -⟩ := hwf'
    have hd : (defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂)).eval σ γ = true :=
      (default_fallthrough_iff hb₁ hb₂ hdrf.1 hdsf.1 hcap).mpr ⟨h₁, h₂⟩
    exact .eps he rfl ((guardHolds_pendGuard g _).mpr ⟨hg, hd⟩) .refl
  | @default _ ρ₁ ρ₂ ρ_d _ _ _ _ _ _ _ _ _ _ _ _ _ _ he _ _ _ _ _ ih_d =>
    rw [terminated] at ht
    obtain ⟨h₁, h₂, htd⟩ := ht
    have hwf' : choicesWf (.extChoiceDefault ρ₁ ρ₂ ρ_d) := hwf.elim id (fun h => h.elim)
    obtain ⟨hb₁, hb₂, -, hwd⟩ := hwf'
    have hd : (defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂)).eval σ γ = true :=
      (default_fallthrough_iff hb₁ hb₂ hdrf.1 hdsf.1 hcap).mpr ⟨h₁, h₂⟩
    exact .eps he rfl hd (ih_d (Or.inl hwd) hdrf.2.2.2 hdsf.2.2.2 hg htd)
  | @seq _ ρ₁ ρ₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    rw [terminated] at ht
    have hwf' : choicesWf (.seq ρ₁ ρ₂) := hwf.elim id (fun h => h.elim)
    exact (ih₁ (Or.inl hwf'.1) hdrf.1 hdsf.1 hg ht.1).trans
      (ih₂ (Or.inl hwf'.2) hdrf.2 hdsf.2 trivial ht.2)
  | @seq_skipL _ ρ₁ ρ₂ _ _ _ _ _ _ _ ih₂ =>
    rw [terminated] at ht
    have hwf' : choicesWf (.seq ρ₁ ρ₂) := hwf.elim id (fun h => h.elim)
    exact ih₂ (Or.inl hwf'.2) hdrf.2 hdsf.2 hg ht.2
  | @seq_skipR _ ρ₁ ρ₂ _ _ _ _ _ _ _ ih₁ =>
    rw [terminated] at ht
    have hwf' : choicesWf (.seq ρ₁ ρ₂) := hwf.elim id (fun h => h.elim)
    exact ih₁ (Or.inl hwf'.1) hdrf.1 hdsf.1 hg ht.1
  | seq_rvar => rw [terminated] at ht; exact ht.2.elim
  | @mu _ y ρ _ _ _ _ _ _ ih =>
    rw [terminated] at ht
    have hwf' : choicesWf ρ := hwf.elim id (fun h => h.elim)
    exact ih (Or.inl hwf') hdrf hdsf hg ht

-- ───────────────────────────────────────────────────────────────────
-- Forward simulation
-- ───────────────────────────────────────────────────────────────────

/-- The bundle for a sub-term, from the bundle of the term. -/
theorem LowerWf.sub {isSync : ChanId → Prop} {ρ : Proc} (_ : LowerWf isSync ρ) {k : Proc}
    (hcl : k.closed) (hg : k.allMuGuarded) (hm : k.musClosed) (hc : choicesWf k ∨ branchWf k)
    (ht : k.tailRec) (hd : k.defaultRecvFree) (hs : defaultSyncFree isSync k) :
    LowerWf isSync k := ⟨hcl, hg, hm, hc, ht, hd, hs⟩

/-- **Forward simulation.** A local step of a located term is a run-once step
    of the graph from its location, with the same event and the same effect,
    and the residual is located at the target: exactly and within the term's
    footprint, or skip-like at the exit. Labels agree through `base`. -/
theorem Located.fwd {G : Ccfg} {envF : FnEnv} {N : ChanId → ℕ}
    {s s' : LocalState} {l : LocalLabel} (hstep : LocalTr envF N s l s') :
    ∀ {env : LoopEnv} {ℓᵢ ℓₒ : ℕ} {g : Option BExpr} {E : List Edge} {L : ℕ → Prop},
      Located G env s.proc ℓᵢ ℓₒ g E L →
      (G.Owns ℓᵢ E ∨ branchWf s.proc) →
      LowerWf (fun c => s.view.lookup c = none) s.proc →
      (∀ c q, s.view.lookup c = some q → q.length ≤ N c) →
      guardHolds s.store s.view g →
      ∃ ℓ' l' E' L', Ccfg.Step G false envF N ⟨ℓᵢ, s.store, s.view⟩ l' ⟨ℓ', s'.store, s'.view⟩ ∧
        l'.base = l.base ∧ Located G env s'.proc ℓ' ℓₒ none E' L' ∧ (∀ ℓ, L' ℓ → L ℓ) ∧
        ((G.Owns ℓ' E' ∧ L' ℓ') ∨ (ℓ' = ℓₒ ∧ s'.proc.isSkip = true ∧ E' = [])) := by
  induction hstep with
  | @divStep σ γ =>
    intro env ℓᵢ ℓₒ g E L hloc hexact hwf hcap hg
    obtain ⟨ℓs, g', Es, Ls, hsil, hg', hH, hLs, hex⟩ := hloc.to_head hg
    cases hH with
    | div hne hne' he hl hown hL =>
      refine ⟨_, _, _, fun ℓ => ℓ = _, Ccfg.Step.of_silent hsil (.comp he rfl hg'), by rw [edgeLabel_base]; rfl,
        .div hne' hne' hl hl hown (fun _ => by simp), ?_, Or.inl ⟨hown, rfl⟩⟩
      intro ℓ hℓ; simp only at hℓ; subst hℓ; exact hLs _ ((hL _).mpr (Or.inr rfl))
  | @evtComp a blk k σ γ =>
    intro env ℓᵢ ℓₒ g E L hloc hexact hwf hcap hg
    obtain ⟨ℓs, g', Es, Ls, hsil, hg', hH, hLs, hex⟩ := hloc.to_head hg
    cases hH with
    | evtPfx_skip hne he hL =>
      exact ⟨_, _, _, fun _ => False, Ccfg.Step.of_silent hsil (.comp he rfl hg'), by rw [edgeLabel_base]; rfl,
        .skip_here (fun _ h => h), fun _ h => h.elim, Or.inr ⟨rfl, rfl, rfl⟩⟩
    | evtPfx_rvar hne hy he hL => exact (show False from hwf.closed).elim
    | evtPfx hne he hk hown hL =>
      have hwfk : choicesWf k := hwf.choices.elim id id
      rcases hk.start_mem (Or.inl hwfk) with hst | ⟨hsk, rfl, -, rfl⟩
      · exact ⟨_, _, _, _, Ccfg.Step.of_silent hsil (.comp he rfl hg'), by rw [edgeLabel_base]; rfl, hk,
          fun ℓ hℓ => hLs _ ((hL _).mpr (Or.inr hℓ)), Or.inl ⟨hown, hst⟩⟩
      · exact ⟨_, _, _, _, Ccfg.Step.of_silent hsil (.comp he rfl hg'), by rw [edgeLabel_base]; rfl, hk,
          fun ℓ hℓ => hLs _ ((hL _).mpr (Or.inr hℓ)), Or.inr ⟨rfl, hsk, rfl⟩⟩
  | @evtSend c ex k σ γ q hq hlt =>
    intro env ℓᵢ ℓₒ g E L hloc hexact hwf hcap hg
    obtain ⟨ℓs, g', Es, Ls, hsil, hg', hH, hLs, hex⟩ := hloc.to_head hg
    cases hH with
    | evtPfx_skip hne he hL =>
      exact ⟨_, _, _, fun _ => False, Ccfg.Step.of_silent hsil (.send he rfl hg' hq hlt), by rw [edgeLabel_base]; rfl,
        .skip_here (fun _ h => h), fun _ h => h.elim, Or.inr ⟨rfl, rfl, rfl⟩⟩
    | evtPfx_rvar hne hy he hL => exact (show False from hwf.closed).elim
    | evtPfx hne he hk hown hL =>
      have hwfk : choicesWf k := hwf.choices.elim id id
      rcases hk.start_mem (Or.inl hwfk) with hst | ⟨hsk, rfl, -, rfl⟩
      · exact ⟨_, _, _, _, Ccfg.Step.of_silent hsil (.send he rfl hg' hq hlt), by rw [edgeLabel_base]; rfl, hk,
          fun ℓ hℓ => hLs _ ((hL _).mpr (Or.inr hℓ)), Or.inl ⟨hown, hst⟩⟩
      · exact ⟨_, _, _, _, Ccfg.Step.of_silent hsil (.send he rfl hg' hq hlt), by rw [edgeLabel_base]; rfl, hk,
          fun ℓ hℓ => hLs _ ((hL _).mpr (Or.inr hℓ)), Or.inr ⟨rfl, hsk, rfl⟩⟩
  | @evtLoss c ex k σ γ q hq hfull =>
    intro env ℓᵢ ℓₒ g E L hloc hexact hwf hcap hg
    obtain ⟨ℓs, g', Es, Ls, hsil, hg', hH, hLs, hex⟩ := hloc.to_head hg
    cases hH with
    | evtPfx_skip hne he hL =>
      exact ⟨_, _, _, fun _ => False, Ccfg.Step.of_silent hsil (.loss he rfl hg' hq hfull), by rw [edgeLabel_base]; rfl,
        .skip_here (fun _ h => h), fun _ h => h.elim, Or.inr ⟨rfl, rfl, rfl⟩⟩
    | evtPfx_rvar hne hy he hL => exact (show False from hwf.closed).elim
    | evtPfx hne he hk hown hL =>
      have hwfk : choicesWf k := hwf.choices.elim id id
      rcases hk.start_mem (Or.inl hwfk) with hst | ⟨hsk, rfl, -, rfl⟩
      · exact ⟨_, _, _, _, Ccfg.Step.of_silent hsil (.loss he rfl hg' hq hfull), by rw [edgeLabel_base]; rfl, hk,
          fun ℓ hℓ => hLs _ ((hL _).mpr (Or.inr hℓ)), Or.inl ⟨hown, hst⟩⟩
      · exact ⟨_, _, _, _, Ccfg.Step.of_silent hsil (.loss he rfl hg' hq hfull), by rw [edgeLabel_base]; rfl, hk,
          fun ℓ hℓ => hLs _ ((hL _).mpr (Or.inr hℓ)), Or.inr ⟨rfl, hsk, rfl⟩⟩
  | @evtRecv c x k σ γ v q' hq =>
    intro env ℓᵢ ℓₒ g E L hloc hexact hwf hcap hg
    obtain ⟨ℓs, g', Es, Ls, hsil, hg', hH, hLs, hex⟩ := hloc.to_head hg
    cases hH with
    | evtPfx_skip hne he hL =>
      exact ⟨_, _, _, fun _ => False, Ccfg.Step.of_silent hsil (.recv he rfl hg' hq), by rw [edgeLabel_base]; rfl,
        .skip_here (fun _ h => h), fun _ h => h.elim, Or.inr ⟨rfl, rfl, rfl⟩⟩
    | evtPfx_rvar hne hy he hL => exact (show False from hwf.closed).elim
    | evtPfx hne he hk hown hL =>
      have hwfk : choicesWf k := hwf.choices.elim id id
      rcases hk.start_mem (Or.inl hwfk) with hst | ⟨hsk, rfl, -, rfl⟩
      · exact ⟨_, _, _, _, Ccfg.Step.of_silent hsil (.recv he rfl hg' hq), by rw [edgeLabel_base]; rfl, hk,
          fun ℓ hℓ => hLs _ ((hL _).mpr (Or.inr hℓ)), Or.inl ⟨hown, hst⟩⟩
      · exact ⟨_, _, _, _, Ccfg.Step.of_silent hsil (.recv he rfl hg' hq), by rw [edgeLabel_base]; rfl, hk,
          fun ℓ hℓ => hLs _ ((hL _).mpr (Or.inr hℓ)), Or.inr ⟨rfl, hsk, rfl⟩⟩
  | @guardT b ρ' ρ'' σ σ' γ γ' l hb hstep' ih =>
    intro env ℓᵢ ℓₒ g E L hloc hexact hwf hcap hg
    obtain ⟨ℓs, g', Es, Ls, hsil, hg', hH, hLs, hex⟩ := hloc.to_head hg
    cases hH with
    | guard h' =>
      have hexact' : G.Owns ℓs Es ∨ branchWf ρ' := by
        rcases hex with h | ⟨rfl, rfl, rfl⟩
        · exact Or.inl h
        · exact hexact
      have hwf' : LowerWf (fun c => γ.lookup c = none) ρ' :=
        hwf.sub hwf.closed hwf.guarded hwf.mus (Or.inr (hwf.choices.elim (fun h => h.elim) id))
          hwf.tail hwf.drf hwf.dsf
      obtain ⟨ℓ', l', E', L', hst, hb', hloc', hsub, hres⟩ :=
        ih h' hexact' hwf' hcap ((guardHolds_pendGuard g' b).mpr ⟨hg', hb⟩)
      exact ⟨ℓ', l', E', L', Ccfg.Step.of_silent hsil hst, by rw [hb', gmerge_base], hloc',
        fun ℓ hℓ => hLs _ (hsub ℓ hℓ), hres⟩
  | @extL ρ₁ ρ₁' ρ₂ σ σ' γ γ' l _ ih =>
    intro env ℓᵢ ℓₒ g E L hloc hexact hwf hcap hg
    obtain ⟨ℓs, g', Es, Ls, hsil, hg', hH, hLs, hex⟩ := hloc.to_head hg
    cases hH with
    | extChoice h₁ h₂ hL =>
      have hb : branchWf ρ₁ ∧ branchWf ρ₂ := hwf.choices.elim (fun h => ⟨h.1, h.2.1⟩) id
      have hwf₁ : LowerWf (fun c => γ.lookup c = none) ρ₁ :=
        hwf.sub hwf.closed.1 hwf.guarded.1 hwf.mus.1 (Or.inr hb.1) hwf.tail.1 hwf.drf.1 hwf.dsf.1
      obtain ⟨ℓ', l', E', L', hst, hb', hloc', hsub, hres⟩ := ih h₁ (Or.inr hb.1) hwf₁ hcap hg'
      exact ⟨ℓ', l', E', L', Ccfg.Step.of_silent hsil hst, hb', hloc',
        fun ℓ hℓ => hLs _ ((hL _).mpr (Or.inl (hsub ℓ hℓ))), hres⟩
  | @extR ρ₁ ρ₂ ρ₂' σ σ' γ γ' l _ ih =>
    intro env ℓᵢ ℓₒ g E L hloc hexact hwf hcap hg
    obtain ⟨ℓs, g', Es, Ls, hsil, hg', hH, hLs, hex⟩ := hloc.to_head hg
    cases hH with
    | extChoice h₁ h₂ hL =>
      have hb : branchWf ρ₁ ∧ branchWf ρ₂ := hwf.choices.elim (fun h => ⟨h.1, h.2.1⟩) id
      have hwf₂ : LowerWf (fun c => γ.lookup c = none) ρ₂ :=
        hwf.sub hwf.closed.2 hwf.guarded.2 hwf.mus.2 (Or.inr hb.2) hwf.tail.2 hwf.drf.2 hwf.dsf.2
      obtain ⟨ℓ', l', E', L', hst, hb', hloc', hsub, hres⟩ := ih h₂ (Or.inr hb.2) hwf₂ hcap hg'
      exact ⟨ℓ', l', E', L', Ccfg.Step.of_silent hsil hst, hb', hloc',
        fun ℓ hℓ => hLs _ ((hL _).mpr (Or.inr (hsub ℓ hℓ))), hres⟩
  | @extDefaultL ρ₁ ρ₁' ρ₂ ρ_d σ σ' γ γ' l _ ih =>
    intro env ℓᵢ ℓₒ g E L hloc hexact hwf hcap hg
    obtain ⟨ℓs, g', Es, Ls, hsil, hg', hH, hLs, hex⟩ := hloc.to_head hg
    have hwf' : choicesWf (.extChoiceDefault ρ₁ ρ₂ ρ_d) := hwf.choices.elim id (fun h => h.elim)
    have hwf₁ : LowerWf (fun c => γ.lookup c = none) ρ₁ :=
      hwf.sub hwf.closed.1 hwf.guarded.1 hwf.mus.1 (Or.inr hwf'.1) hwf.tail.1 hwf.drf.2.1
        hwf.dsf.2.1
    cases hH with
    | default_skip hne h₁ h₂ he hL =>
      obtain ⟨ℓ', l', E', L', hst, hb', hloc', hsub, hres⟩ := ih h₁ (Or.inr hwf'.1) hwf₁ hcap hg'
      exact ⟨ℓ', l', E', L', Ccfg.Step.of_silent hsil hst, hb', hloc',
        fun ℓ hℓ => hLs _ ((hL _).mpr (Or.inr (Or.inl (hsub ℓ hℓ)))), hres⟩
    | default hne h₁ h₂ he hd hown hL =>
      obtain ⟨ℓ', l', E', L', hst, hb', hloc', hsub, hres⟩ := ih h₁ (Or.inr hwf'.1) hwf₁ hcap hg'
      exact ⟨ℓ', l', E', L', Ccfg.Step.of_silent hsil hst, hb', hloc',
        fun ℓ hℓ => hLs _ ((hL _).mpr (Or.inr (Or.inl (hsub ℓ hℓ)))), hres⟩
  | @extDefaultR ρ₁ ρ₂ ρ₂' ρ_d σ σ' γ γ' l _ ih =>
    intro env ℓᵢ ℓₒ g E L hloc hexact hwf hcap hg
    obtain ⟨ℓs, g', Es, Ls, hsil, hg', hH, hLs, hex⟩ := hloc.to_head hg
    have hwf' : choicesWf (.extChoiceDefault ρ₁ ρ₂ ρ_d) := hwf.choices.elim id (fun h => h.elim)
    have hwf₂ : LowerWf (fun c => γ.lookup c = none) ρ₂ :=
      hwf.sub hwf.closed.2.1 hwf.guarded.2.1 hwf.mus.2.1 (Or.inr hwf'.2.1) hwf.tail.2.1
        hwf.drf.2.2.1 hwf.dsf.2.2.1
    cases hH with
    | default_skip hne h₁ h₂ he hL =>
      obtain ⟨ℓ', l', E', L', hst, hb', hloc', hsub, hres⟩ := ih h₂ (Or.inr hwf'.2.1) hwf₂ hcap hg'
      exact ⟨ℓ', l', E', L', Ccfg.Step.of_silent hsil hst, hb', hloc',
        fun ℓ hℓ => hLs _ ((hL _).mpr (Or.inr (Or.inr (hsub ℓ hℓ)))), hres⟩
    | default hne h₁ h₂ he hd hown hL =>
      obtain ⟨ℓ', l', E', L', hst, hb', hloc', hsub, hres⟩ := ih h₂ (Or.inr hwf'.2.1) hwf₂ hcap hg'
      exact ⟨ℓ', l', E', L', Ccfg.Step.of_silent hsil hst, hb', hloc',
        fun ℓ hℓ => hLs _ ((hL _).mpr (Or.inr (Or.inr (Or.inl (hsub ℓ hℓ))))), hres⟩
  | @extDefault ρ₁ ρ₂ ρ_d ρ_d' σ σ' γ γ' l h₁ h₂ hd ih =>
    intro env ℓᵢ ℓₒ g E L hloc hexact hwf hcap hg
    obtain ⟨ℓs, g', Es, Ls, hsil, hg', hH, hLs, hex⟩ := hloc.to_head hg
    have hwf' : choicesWf (.extChoiceDefault ρ₁ ρ₂ ρ_d) := hwf.choices.elim id (fun h => h.elim)
    obtain ⟨hb₁, hb₂, -, hwd⟩ := hwf'
    have hdg : (defaultGuard (branchesOf ρ₁ ++ branchesOf ρ₂)).eval σ γ = true :=
      (default_fallthrough_iff hb₁ hb₂ hwf.drf.1 hwf.dsf.1 hcap).mpr ⟨h₁, h₂⟩
    cases hH with
    | default_skip hne h₁' h₂' he hL => cases hd
    | default hne h₁' h₂' he hd' hown hL =>
      have hwfd : LowerWf (fun c => γ.lookup c = none) ρ_d :=
        hwf.sub hwf.closed.2.2 hwf.guarded.2.2 hwf.mus.2.2 (Or.inl hwd) hwf.tail.2.2
          hwf.drf.2.2.2 hwf.dsf.2.2.2
      obtain ⟨ℓ', l', E', L', hst, hb', hloc', hsub, hres⟩ := ih hd' (Or.inl hown) hwfd hcap hg'
      exact ⟨ℓ', l', E', L', Ccfg.Step.of_silent hsil (.eps he rfl hdg hst), hb', hloc',
        fun ℓ hℓ => hLs _ ((hL _).mpr (Or.inr (Or.inr (Or.inr (hsub ℓ hℓ))))), hres⟩
  | @seqStep ρ₁ ρ₁' ρ₂ σ σ' γ γ' l hstep' ih =>
    intro env ℓᵢ ℓₒ g E L hloc hexact hwf hcap hg
    obtain ⟨ℓs, g', Es, Ls, hsil, hg', hH, hLs, hex⟩ := hloc.to_head hg
    have hwf' : choicesWf (.seq ρ₁ ρ₂) := hwf.choices.elim id (fun h => h.elim)
    cases hH with
    | seq hne hne' h₁ h₂ hown hexit hL =>
      rename_i ℓₘ E₂ L₁ L₂
      have hexact₁ : G.Owns ℓs Es ∨ branchWf ρ₁ := by
        rcases hex with h | ⟨rfl, rfl, rfl⟩
        · exact Or.inl h
        · exact hexact.elim Or.inl (fun h => h.elim)
      have hwf₁ : LowerWf (fun c => γ.lookup c = none) ρ₁ :=
        hwf.sub hwf.closed.1 hwf.guarded.1 hwf.mus.1 (Or.inl hwf'.1) hwf.tail.2.1 hwf.drf.1
          hwf.dsf.1
      obtain ⟨ℓ', l', E', L', hst, hb', hloc', hsub, hres⟩ := ih h₁ hexact₁ hwf₁ hcap hg'
      rcases hres with ⟨hown', hL'⟩ | ⟨rfl, hsk, rfl⟩
      · have hne₁ : ℓ' ≠ ℓₘ := fun h => h₁.exit_not_mem (h ▸ hsub ℓ' hL')
        refine ⟨ℓ', l', E', fun ℓ => L' ℓ ∨ L₂ ℓ, Ccfg.Step.of_silent hsil hst, hb',
          .seq hne₁ hne' hloc' h₂ hown (fun h => hexit (hsub _ h)) (fun _ => Iff.rfl), ?_,
          Or.inl ⟨hown', Or.inl hL'⟩⟩
        intro ℓ hℓ
        rcases hℓ with hℓ | hℓ
        · exact hLs _ ((hL _).mpr (Or.inl (hsub ℓ hℓ)))
        · exact hLs _ ((hL _).mpr (Or.inr hℓ))
      · refine ⟨_, l', E₂, L₂, Ccfg.Step.of_silent hsil hst, hb', .seq_skipL hsk h₂,
          fun ℓ hℓ => hLs _ ((hL _).mpr (Or.inr hℓ)), Or.inl ⟨hown, ?_⟩⟩
        rcases h₂.start_mem (Or.inl hwf'.2) with h | ⟨-, h, -⟩
        · exact h
        · exact absurd h hne'
    | seq_skipL hs h₂ => exact absurd hstep' (Proc.isSkip_not_step hs)
    | seq_skipR hs h₁ =>
      have hexact₁ : G.Owns ℓs Es ∨ branchWf ρ₁ := by
        rcases hex with h | ⟨rfl, rfl, rfl⟩
        · exact Or.inl h
        · exact hexact.elim Or.inl (fun h => h.elim)
      have hwf₁ : LowerWf (fun c => γ.lookup c = none) ρ₁ :=
        hwf.sub hwf.closed.1 hwf.guarded.1 hwf.mus.1 (Or.inl hwf'.1) hwf.tail.2.1 hwf.drf.1
          hwf.dsf.1
      obtain ⟨ℓ', l', E', L', hst, hb', hloc', hsub, hres⟩ := ih h₁ hexact₁ hwf₁ hcap hg'
      refine ⟨ℓ', l', E', L', Ccfg.Step.of_silent hsil hst, hb', .seq_skipR hs hloc',
        fun ℓ hℓ => hLs _ (hsub ℓ hℓ), ?_⟩
      rcases hres with h | ⟨rfl, hsk, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl, by simp [Proc.isSkip, hsk, hs], rfl⟩
    | seq_rvar hne hy h₁ hexit => exact (show False from hwf.closed.2).elim
  | @seqTerm ρ₁ ρ₂ ρ₂' σ σ' γ γ' l hterm hstep' ih =>
    intro env ℓᵢ ℓₒ g E L hloc hexact hwf hcap hg
    obtain ⟨ℓs, g', Es, Ls, hsil, hg', hH, hLs, hex⟩ := hloc.to_head hg
    have hwf' : choicesWf (.seq ρ₁ ρ₂) := hwf.choices.elim id (fun h => h.elim)
    have hwf₂ : LowerWf (fun c => γ.lookup c = none) ρ₂ :=
      hwf.sub hwf.closed.2 hwf.guarded.2 hwf.mus.2 (Or.inl hwf'.2) hwf.tail.2.2 hwf.drf.2
        hwf.dsf.2
    cases hH with
    | seq hne hne' h₁ h₂ hown hexit hL =>
      have hsil₁ := h₁.terminated_silent (Or.inl hwf'.1) hwf.drf.1 hwf.dsf.1 hcap hg' hterm
      obtain ⟨ℓ', l', E', L', hst, hb', hloc', hsub, hres⟩ := ih h₂ (Or.inl hown) hwf₂ hcap trivial
      exact ⟨ℓ', l', E', L', Ccfg.Step.of_silent (hsil.trans hsil₁) hst, hb', hloc',
        fun ℓ hℓ => hLs _ ((hL _).mpr (Or.inr (hsub ℓ hℓ))), hres⟩
    | seq_skipL hs h₂ =>
      have hexact₂ : G.Owns ℓs Es ∨ branchWf ρ₂ := by
        rcases hex with h | ⟨rfl, rfl, rfl⟩
        · exact Or.inl h
        · exact hexact.elim Or.inl (fun h => h.elim)
      obtain ⟨ℓ', l', E', L', hst, hb', hloc', hsub, hres⟩ := ih h₂ hexact₂ hwf₂ hcap hg'
      exact ⟨ℓ', l', E', L', Ccfg.Step.of_silent hsil hst, hb', hloc',
        fun ℓ hℓ => hLs _ (hsub ℓ hℓ), hres⟩
    | seq_skipR hs h₁ => exact absurd hstep' (Proc.isSkip_not_step hs)
    | seq_rvar hne hy h₁ hexit => exact (show False from hwf.closed.2).elim
  | @muUnfold y ρ₀ ρ' σ σ' γ γ' l hstep' ih =>
    intro env ℓᵢ ℓₒ g E L hloc hexact hwf hcap hg
    obtain ⟨ℓs, g', Es, Ls, hsil, hg', hH, hLs, hex⟩ := hloc.to_head hg
    cases hH with
    | mu hne h =>
      have hown : G.Owns ℓs Es := by
        rcases hex with hh | ⟨rfl, rfl, rfl⟩
        · exact hh
        · exact hexact.elim id (fun h => h.elim)
      have hmu : ∀ env', Located G env' (.mu y ρ₀) ℓs ℓₒ none Es Ls :=
        fun env' => (Located.mu hne h).env_any hwf.closed
      obtain ⟨L', hloc', hup, hdown⟩ := Located.subst hmu hown h hwf.tail
      obtain ⟨ℓ', l', E', L'', hst, hb', hloc'', hsub, hres⟩ :=
        ih hloc' (Or.inl hown) hwf.unfold hcap trivial
      refine ⟨ℓ', l', E', L'', Ccfg.Step.of_silent hsil hst, hb', hloc'', ?_, hres⟩
      intro ℓ hℓ
      rcases hdown ℓ (hsub ℓ hℓ) with hh | hh
      · exact hLs _ hh
      · exact hLs _ hh

end CoreFi
