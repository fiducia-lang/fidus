import CoreFi.LoweringBwd
import Cslib.Foundations.Semantics.LTS.Bisimulation

/-!
# Correctness of the lowering

The interpretation of a PD's `notified` graph (`Ccfg.Step` with `loop = true`
on `PDDecl.notifiedCcfg`) and the llts of its handler `μX.(body; X)` are
bisimilar up to the guard annotation of labels (`LocalLabel.base`, what the
glts observes), from the initial states `⟨handler, σ₀, γ₀⟩` and `⟨0, σ₀, γ₀⟩`.

`HRel` relates the handler state `⟨body' ; handler, σ, γ⟩` to `⟨ℓ, σ, γ⟩` when
the residual `body'` is located at `ℓ` in the graph, exactly; the handler
itself is related to the head. `HRel.fwd` and `HRel.bwd` are the two clauses;
`handler_isBisimulation` states them as a `Cslib.LTS.IsBisimulation` on the sum
of the two systems relabelled by `base`.

## Hypotheses

The body is in the fragment and well-formed (`LowerWf`), with the sync
predicate read as "not in the domain of γ"; the buffers in γ are within
capacity. Both are invariant along steps (`LowerWf.step`, `hcap_localTr`).
-/

namespace CoreFi

/-- The event-loop handler of a body: `PDDecl.handler` by its body. -/
def hdlOf (body : Proc) : Proc := .mu notifiedVar (.seq body (.rvar notifiedVar))

theorem PDDecl.handler_eq (d : PDDecl) : d.handler = hdlOf d.notifiedBody := rfl

/-- One unfolding of the handler is `body ; handler`. -/
theorem hdlOf_unfold {body : Proc} (hcl : body.closed) :
    substProc notifiedVar (hdlOf body) (.seq body (.rvar notifiedVar)) =
      .seq body (hdlOf body) := by
  simp [substProc, substProc_closed_id hcl]

/-- The same, with the handler unfolded as rule Rec writes it. -/
theorem hdlOf_unfold' {body : Proc} (hcl : body.closed) :
    substProc notifiedVar (.mu notifiedVar (.seq body (.rvar notifiedVar)))
      (.seq body (.rvar notifiedVar)) = .seq body (hdlOf body) :=
  hdlOf_unfold hcl

theorem toCcfg_init (ρ : Proc) : ρ.toCcfg.init = 0 := rfl

theorem toCcfg_exits (ρ : Proc) : ρ.toCcfg.exits = {1} := rfl

/-- The bundle read in a view with the same domain. -/
theorem LowerWf.view_congr {γ γ' : ChanView} {ρ : Proc}
    (hdom : ∀ c, γ'.lookup c = none ↔ γ.lookup c = none)
    (h : LowerWf (fun c => γ.lookup c = none) ρ) : LowerWf (fun c => γ'.lookup c = none) ρ :=
  { h with dsf := defaultSyncFree_mono (fun c hc => (hdom c).mp hc) _ h.dsf }

/-- The handler-graph correspondence. -/
def HRel (body : Proc) (N : ChanId → ℕ) (s : LocalState) (c : CcfgState) : Prop :=
  s.store = c.store ∧ s.view = c.view ∧
  LowerWf (fun ch => s.view.lookup ch = none) body ∧
  (∀ ch q, s.view.lookup ch = some q → q.length ≤ N ch) ∧
  ((s.proc = hdlOf body ∧ c.loc = 0) ∨
   (∃ ρ E L, s.proc = .seq ρ (hdlOf body) ∧
      Located body.toCcfg (fun _ => none) ρ c.loc 1 none E L ∧ body.toCcfg.Owns c.loc E ∧
      LowerWf (fun ch => s.view.lookup ch = none) ρ))

/-- The initial states are related. -/
theorem HRel.init {body : Proc} {N : ChanId → ℕ} {σ₀ : LocalStore} {γ₀ : ChanView}
    (hwf : LowerWf (fun c => γ₀.lookup c = none) body)
    (hcap : ∀ c q, γ₀.lookup c = some q → q.length ≤ N c) :
    HRel body N ⟨hdlOf body, σ₀, γ₀⟩ ⟨0, σ₀, γ₀⟩ :=
  ⟨rfl, rfl, hwf, hcap, Or.inl ⟨rfl, rfl⟩⟩

/-- **Forward clause.** A handler step is matched by a looping graph step. -/
theorem HRel.fwd {body : Proc} {envF : FnEnv} {N : ChanId → ℕ} {s s' : LocalState}
    {l : LocalLabel} (hstep : LocalTr envF N s l s') :
    ∀ {c : CcfgState}, HRel body N s c →
      ∃ c' l', Ccfg.Step body.toCcfg true envF N c l' c' ∧ l'.base = l.base ∧ HRel body N s' c' := by
  induction hstep with
  | @muUnfold y ρ₀ ρ' σ σ' γ γ' l hstep' ih =>
    intro c hR
    obtain ⟨hσ, hγ, hwfb, hcap, hshape⟩ := hR
    rcases hshape with ⟨hp, hℓ⟩ | ⟨ρ, E, L, hp, -⟩
    · simp only [hdlOf, Proc.mu.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      have hcl : body.closed := hwfb.closed
      have hloc₀ := (Proc.toCcfg_located body hcl hwfb.guarded).1
      have hown₀ := (Proc.toCcfg_located body hcl hwfb.guarded).2
      have hR' : HRel body N ⟨substProc notifiedVar (hdlOf body) (.seq body (.rvar notifiedVar)), σ, γ⟩
          ⟨0, σ, γ⟩ := by
        refine ⟨rfl, rfl, hwfb, hcap, Or.inr ⟨body, _, _, ?_, hloc₀, hown₀, hwfb⟩⟩
        simp only [hdlOf_unfold hcl]
      obtain ⟨c', l', hst, hb, hR''⟩ := ih hR'
      refine ⟨c', l', ?_, hb, hR''⟩
      have : c = ⟨0, σ, γ⟩ := by
        cases c; simp only [CcfgState.mk.injEq]; exact ⟨hℓ, hσ.symm, hγ.symm⟩
      rw [this]; exact hst
    · cases hp
  | @seqStep ρ₁ ρ₁' ρ₂ σ σ' γ γ' l hstep' _ =>
    intro c hR
    obtain ⟨hσ, hγ, hwfb, hcap, hshape⟩ := hR
    rcases hshape with ⟨hp, -⟩ | ⟨ρ, E, L, hp, hloc, hown, hwfρ⟩
    · simp [hdlOf] at hp
    · simp only [Proc.seq.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨ℓ', l', E', L', hst, hb, hloc', -, hres⟩ :=
        Located.fwd hstep' hloc (Or.inl hown) hwfρ hcap trivial
      obtain ⟨ℓc, σc, γc⟩ := c
      simp only at hσ hγ hloc hown
      subst hσ hγ
      refine ⟨⟨ℓ', σ', γ'⟩, l', hst.mono, hb, rfl, rfl,
        hwfb.view_congr (localTr_view_dom (LocalTr.seqStep (ρ₂ := hdlOf body) hstep')),
        hcap_localTr (LocalTr.seqStep (ρ₂ := hdlOf body) hstep') hcap,
        Or.inr ⟨ρ₁', E', L', rfl, hloc', ?_, LowerWf.step hstep' hwfρ⟩⟩
      rcases hres with ⟨hown', -⟩ | ⟨rfl, -, rfl⟩
      · exact hown'
      · exact Proc.toCcfg_exit_owns_nil body
  | @seqTerm ρ₁ ρ₂ ρ₂' σ σ' γ γ' l hterm hstep' ih =>
    intro c hR
    obtain ⟨hσ, hγ, hwfb, hcap, hshape⟩ := hR
    rcases hshape with ⟨hp, -⟩ | ⟨ρ, E, L, hp, hloc, hown, hwfρ⟩
    · simp [hdlOf] at hp
    · simp only [Proc.seq.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨c', l', hst, hb, hR'⟩ := ih (c := ⟨0, σ, γ⟩) ⟨rfl, rfl, hwfb, hcap, Or.inl ⟨rfl, rfl⟩⟩
      obtain ⟨ℓc, σc, γc⟩ := c
      simp only at hσ hγ hloc hown
      subst hσ hγ
      have hsil : Ccfg.Silent body.toCcfg ℓc 1 σ γ :=
        hloc.terminated_silent hwfρ.choices hwfρ.drf hwfρ.dsf hcap trivial hterm
      refine ⟨c', l', Ccfg.Step.of_silent hsil (.reenter rfl ?_ hst), hb, hR'⟩
      rw [toCcfg_exits]; exact Finset.mem_singleton_self 1
  | divStep => intro c hR; rcases hR with ⟨-, -, -, -, ⟨hp, -⟩ | ⟨_, _, _, hp, -⟩⟩ <;> simp [hdlOf] at hp
  | evtComp => intro c hR; rcases hR with ⟨-, -, -, -, ⟨hp, -⟩ | ⟨_, _, _, hp, -⟩⟩ <;> simp [hdlOf] at hp
  | evtSend => intro c hR; rcases hR with ⟨-, -, -, -, ⟨hp, -⟩ | ⟨_, _, _, hp, -⟩⟩ <;> simp [hdlOf] at hp
  | evtLoss => intro c hR; rcases hR with ⟨-, -, -, -, ⟨hp, -⟩ | ⟨_, _, _, hp, -⟩⟩ <;> simp [hdlOf] at hp
  | evtRecv => intro c hR; rcases hR with ⟨-, -, -, -, ⟨hp, -⟩ | ⟨_, _, _, hp, -⟩⟩ <;> simp [hdlOf] at hp
  | guardT => intro c hR; rcases hR with ⟨-, -, -, -, ⟨hp, -⟩ | ⟨_, _, _, hp, -⟩⟩ <;> simp [hdlOf] at hp
  | extL => intro c hR; rcases hR with ⟨-, -, -, -, ⟨hp, -⟩ | ⟨_, _, _, hp, -⟩⟩ <;> simp [hdlOf] at hp
  | extR => intro c hR; rcases hR with ⟨-, -, -, -, ⟨hp, -⟩ | ⟨_, _, _, hp, -⟩⟩ <;> simp [hdlOf] at hp
  | extDefaultL => intro c hR; rcases hR with ⟨-, -, -, -, ⟨hp, -⟩ | ⟨_, _, _, hp, -⟩⟩ <;> simp [hdlOf] at hp
  | extDefaultR => intro c hR; rcases hR with ⟨-, -, -, -, ⟨hp, -⟩ | ⟨_, _, _, hp, -⟩⟩ <;> simp [hdlOf] at hp
  | extDefault => intro c hR; rcases hR with ⟨-, -, -, -, ⟨hp, -⟩ | ⟨_, _, _, hp, -⟩⟩ <;> simp [hdlOf] at hp

/-- **Backward clause, from a located residual.** -/
theorem HRel.bwd_seq {body : Proc} {envF : FnEnv} {N : ChanId → ℕ} {ρ : Proc} {ℓ ℓ' : ℕ}
    {σ σ' : LocalStore} {γ γ' : ChanView} {l' : LocalLabel} {E : List Edge} {L : ℕ → Prop}
    (hst : Ccfg.Step body.toCcfg true envF N ⟨ℓ, σ, γ⟩ l' ⟨ℓ', σ', γ'⟩)
    (hloc : Located body.toCcfg (fun _ => none) ρ ℓ 1 none E L) (hown : body.toCcfg.Owns ℓ E)
    (hwfb : LowerWf (fun c => γ.lookup c = none) body)
    (hwfρ : LowerWf (fun c => γ.lookup c = none) ρ)
    (hcap : ∀ c q, γ.lookup c = some q → q.length ≤ N c) :
    ∃ s' l, LocalTr envF N ⟨.seq ρ (hdlOf body), σ, γ⟩ l s' ∧ l.base = l'.base ∧
      HRel body N s' ⟨ℓ', σ', γ'⟩ := by
  have hcl : body.closed := hwfb.closed
  have hloc₀ := (Proc.toCcfg_located body hcl hwfb.guarded).1
  have hown₀ := (Proc.toCcfg_located body hcl hwfb.guarded).2
  -- a run-once step from a located term, closed: a step of the term
  have run_once : ∀ {ρ ℓ E L}, Located body.toCcfg (fun _ => none) ρ ℓ 1 none E L →
      body.toCcfg.Owns ℓ E → LowerWf (fun c => γ.lookup c = none) ρ →
      Ccfg.Step body.toCcfg false envF N ⟨ℓ, σ, γ⟩ l' ⟨ℓ', σ', γ'⟩ →
      ∃ ρ' l, LocalTr envF N ⟨ρ, σ, γ⟩ l ⟨ρ', σ', γ'⟩ ∧ l.base = l'.base ∧
        ∃ E' L', Located body.toCcfg (fun _ => none) ρ' ℓ' 1 none E' L' ∧
          body.toCcfg.Owns ℓ' E' := by
    intro ρ ℓ E L hloc hown hwfρ hst
    obtain ⟨e, he, hsrc, hvia⟩ := hst.via
    obtain ⟨-, hres⟩ := hloc.bwd (Or.inl hown) hwfρ.toOpen hcap e (hown e he hsrc) hvia
    rcases hres with ⟨ρ', l, hstep, hb, hr⟩ | ⟨-, hexit⟩
    · obtain ⟨E', L', hloc', -, hres'⟩ := hr.closed
      refine ⟨ρ', l, hstep, hb, E', L', hloc', ?_⟩
      rcases hres' with ⟨hown', -⟩ | ⟨rfl, -, rfl⟩
      · exact hown'
      · exact Proc.toCcfg_exit_owns_nil body
    · obtain ⟨e', he', hsrc', -⟩ := hexit.via
      exact absurd (Proc.toCcfg_exit_owns_nil body e' he' hsrc') (by simp)
  rcases Ccfg.step_loop_decomp hst with hst | ⟨hex, hst⟩
  · obtain ⟨ρ', l, hstep, hb, E', L', hloc', hown'⟩ := run_once hloc hown hwfρ hst
    refine ⟨⟨.seq ρ' (hdlOf body), σ', γ'⟩, l, .seqStep hstep, hb, rfl, rfl,
      hwfb.view_congr (localTr_view_dom (LocalTr.seqStep (ρ₂ := hdlOf body) hstep)),
      hcap_localTr (LocalTr.seqStep (ρ₂ := hdlOf body) hstep) hcap,
      Or.inr ⟨ρ', E', L', rfl, hloc', hown', LowerWf.step hstep hwfρ⟩⟩
  · -- the residual is finished: the handler restarts
    obtain ⟨ℓe, hℓe, hsil⟩ := Ccfg.atExit_iff_silent.mp hex
    rw [toCcfg_exits, Finset.mem_singleton] at hℓe
    subst hℓe
    obtain ⟨-, hterm, -⟩ := hloc.silent_terminated hown hwfρ.toOpen hcap hsil hloc.exit_not_mem
    rw [toCcfg_init] at hst
    obtain ⟨body', l, hstepb, hb, E', L', hloc', hown'⟩ := run_once hloc₀ hown₀ hwfb hst
    have hstep : LocalTr envF N ⟨.seq ρ (hdlOf body), σ, γ⟩ l ⟨.seq body' (hdlOf body), σ', γ'⟩ := by
      refine .seqTerm hterm (.muUnfold ?_)
      rw [hdlOf_unfold' hcl]
      exact .seqStep hstepb
    refine ⟨⟨.seq body' (hdlOf body), σ', γ'⟩, l, hstep, hb, rfl, rfl,
      hwfb.view_congr (localTr_view_dom hstep), hcap_localTr hstep hcap,
      Or.inr ⟨body', E', L', rfl, hloc', hown', LowerWf.step hstepb hwfb⟩⟩

/-- **Backward clause.** A looping graph step is matched by a handler step. -/
theorem HRel.bwd {body : Proc} {envF : FnEnv} {N : ChanId → ℕ} {s : LocalState}
    {c c' : CcfgState} {l' : LocalLabel}
    (hst : Ccfg.Step body.toCcfg true envF N c l' c') (hR : HRel body N s c) :
    ∃ s' l, LocalTr envF N s l s' ∧ l.base = l'.base ∧ HRel body N s' c' := by
  obtain ⟨ℓ, σ, γ⟩ := c
  obtain ⟨ℓ', σ', γ'⟩ := c'
  obtain ⟨hσ, hγ, hwfb, hcap, hshape⟩ := hR
  simp only at hσ hγ hcap hwfb
  obtain ⟨ρs, σs, γs⟩ := s
  simp only at hσ hγ hcap hwfb hshape
  subst hσ hγ
  have hcl : body.closed := hwfb.closed
  rcases hshape with ⟨hp, hℓ⟩ | ⟨ρ, E, L, hp, hloc, hown, hwfρ⟩
  · subst hp hℓ
    have hloc₀ := (Proc.toCcfg_located body hcl hwfb.guarded).1
    have hown₀ := (Proc.toCcfg_located body hcl hwfb.guarded).2
    obtain ⟨s', l, hstep, hb, hR'⟩ := HRel.bwd_seq hst hloc₀ hown₀ hwfb hwfb hcap
    refine ⟨s', l, .muUnfold ?_, hb, hR'⟩
    rw [hdlOf_unfold' hcl]; exact hstep
  · subst hp
    exact HRel.bwd_seq hst hloc hown hwfb hwfρ hcap

-- ───────────────────────────────────────────────────────────────────
-- As a CSLib bisimulation
-- ───────────────────────────────────────────────────────────────────

open Cslib

/-- The handler's llts and the graph's looping interpretation side by side,
    labelled by the event (`base`). -/
def sumLTS (body : Proc) (envF : FnEnv) (N : ChanId → ℕ) :
    LTS (LocalState ⊕ CcfgState) PrimEvent where
  Tr := fun a μ b =>
    match a, b with
    | .inl s, .inl s' => ∃ l, LocalTr envF N s l s' ∧ l.base = μ
    | .inr c, .inr c' => ∃ l, Ccfg.Step body.toCcfg true envF N c l c' ∧ l.base = μ
    | _, _ => False

/-- `HRel` on the sum, in both directions. -/
def hrelSum (body : Proc) (N : ChanId → ℕ) : (LocalState ⊕ CcfgState) → (LocalState ⊕ CcfgState) → Prop
  | .inl s, .inr c => HRel body N s c
  | .inr c, .inl s => HRel body N s c
  | _, _ => False

/-- **The lowering is correct.** `HRel` is a bisimulation between the handler's
    llts and the looping interpretation of the body's graph, labels compared by
    event; the initial states are related (`HRel.init`). -/
theorem handler_isBisimulation (body : Proc) (envF : FnEnv) (N : ChanId → ℕ) :
    (sumLTS body envF N).IsBisimulation (hrelSum body N) := by
  intro a b hr μ
  rcases a with s | c <;> rcases b with s' | c'
  · exact hr.elim
  · refine ⟨?_, ?_⟩
    · rintro (s₁ | c₁) htr
      · obtain ⟨l, hstep, rfl⟩ := htr
        obtain ⟨c₂, l', hst, hb, hR⟩ := HRel.fwd hstep hr
        exact ⟨.inr c₂, ⟨l', hst, hb⟩, hR⟩
      · exact htr.elim
    · rintro (s₁ | c₁) htr
      · exact htr.elim
      · obtain ⟨l', hst, rfl⟩ := htr
        obtain ⟨s₂, l, hstep, hb, hR⟩ := HRel.bwd hst hr
        exact ⟨.inl s₂, ⟨l, hstep, hb⟩, hR⟩
  · refine ⟨?_, ?_⟩
    · rintro (s₁ | c₁) htr
      · exact htr.elim
      · obtain ⟨l', hst, rfl⟩ := htr
        obtain ⟨s₂, l, hstep, hb, hR⟩ := HRel.bwd hst hr
        exact ⟨.inl s₂, ⟨l, hstep, hb⟩, hR⟩
    · rintro (s₁ | c₁) htr
      · obtain ⟨l, hstep, rfl⟩ := htr
        obtain ⟨c₂, l', hst, hb, hR⟩ := HRel.fwd hstep hr
        exact ⟨.inr c₂, ⟨l', hst, hb⟩, hR⟩
      · exact htr.elim
  · exact hr.elim

/-- The handler of a PD and its `notified` graph are bisimilar from their
    initial states. -/
theorem PDDecl.notifiedCcfg_correct (d : PDDecl) (envF : FnEnv) (N : ChanId → ℕ)
    {σ₀ : LocalStore} {γ₀ : ChanView}
    (hwf : LowerWf (fun c => γ₀.lookup c = none) d.notifiedBody)
    (hcap : ∀ c q, γ₀.lookup c = some q → q.length ≤ N c) :
    (sumLTS d.notifiedBody envF N).IsBisimulation (hrelSum d.notifiedBody N) ∧
      hrelSum d.notifiedBody N (.inl ⟨d.handler, σ₀, γ₀⟩) (.inr ⟨d.notifiedCcfg.init, σ₀, γ₀⟩) :=
  ⟨handler_isBisimulation _ _ _, HRel.init hwf hcap⟩

end CoreFi
