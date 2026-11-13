module

public import CoreFi.Ccfg.OfferBwd
public import Cslib.Foundations.Semantics.LTS.Bisimulation

/-!
# Correctness of the flattening, one invocation

The llts of a body and the interpretation of its graph (`Proc.toCcfg`) are
bisimilar up to the guard annotation of
labels (`LocalLabel.base`, what the glts observes), from `⟨body, σ, γ⟩` and
the head `⟨0, σ, γ⟩`. `IRel` relates a residual to the location it is located
at, exactly (`Located`, owning the location's edges — none at the exit), over
the same store and view; `IRel.fwd` and `IRel.bwd` are the two clauses
(`Located.fwd`, `Located.bwd`), and `invocation_isBisimulation` states them
as a `Cslib.LTS.IsBisimulation` between the llts and the graph's
interpretation, each labelled by the event (`localEventLTS`,
`Ccfg.eventLTS`).

The re-invocation is not the graph's: HandlerLoop is a rule of the global
composition (`GlobalState.invocation`), where a PD in its event loop is
replaced by a fresh body — on the graph side, the exit by the head. So the
correspondence is stated per invocation, of any body.

A rendezvous moves its two ends by offers, which `IRel` carries too
(`IRel.fwd_offer`, `IRel.bwd_offer`); and a run ends on both sides alike
(`IRel.terminated_iff`, `IRel.waitsOn_iff`).

Nothing here is MicroKit's. The graphs of MicroKit's entry points, their
correctness from the program (`notifiedCcfg_correct`, `protectedCcfg_correct`,
`parked_invocation_correct`, `boot_invocation_correct`) and the whole
system, every run of either entry point across rendezvous, are in
`Microkit/GraphsSound.lean`.
-/

@[expose] public section

namespace CoreFi

open Cslib

-- ───────────────────────────────────────────────────────────────────
-- The graph of an entry point: head, exit
-- ───────────────────────────────────────────────────────────────────

theorem Proc.toCcfg_exits (ρ : Proc) : ρ.toCcfg.exits = {1} := rfl

/-- The exit has no edge: every edge starts at the head or at a fresh location. -/
theorem Proc.toCcfg_exit_owns_nil (ρ : Proc) : ρ.toCcfg.Owns 1 [] := by
  intro e he hsrc
  have he' : e ∈ (ρ.flatten (fun _ => none) 0 1 none 2).1 := he
  rcases Proc.flatten_src (fun _ => none) ρ 0 1 none 2 e he' with h | ⟨h, _⟩ <;> omega

-- ───────────────────────────────────────────────────────────────────
-- The invocation–graph correspondence
-- ───────────────────────────────────────────────────────────────────

/-- The residual is located at the graph's location, exactly — owning its
    edges, none at the exit — over the same store and view, with the bundle
    and the buffers within capacity. -/
def IRel (body : Proc) (N : ChanId → ℕ) (s : LocalState) (c : CcfgState) : Prop :=
  s.store = c.store ∧ s.view = c.view ∧
  FlattenWf s.proc ∧
  (∀ ch q, s.view.lookup ch = some q → q.length ≤ N ch) ∧
  ∃ E L, Located body.toCcfg (fun _ => none) s.proc c.loc 1 none E L ∧ body.toCcfg.Owns c.loc E

/-- The fresh body is related to the head. -/
theorem IRel.init {body : Proc} {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView}
    (hwf : FlattenWf body)
    (hcap : ∀ c q, γ.lookup c = some q → q.length ≤ N c) :
    IRel body N ⟨body, σ, γ⟩ ⟨0, σ, γ⟩ :=
  ⟨rfl, rfl, hwf, hcap, _, _, (Proc.toCcfg_located body hwf.closed hwf.guarded).1,
    (Proc.toCcfg_located body hwf.closed hwf.guarded).2⟩

/-- **Forward clause.** A local step of the residual is matched by a step of
    the graph from its location. -/
theorem IRel.fwd {body : Proc} {envF : FnEnv} {N : ChanId → ℕ} {s s' : LocalState}
    {l : LocalLabel} (hstep : LocalTr envF N s l s') {c : CcfgState} (hR : IRel body N s c) :
    ∃ c' l', Ccfg.Step body.toCcfg envF N c l' c' ∧ l'.base = l.base ∧ IRel body N s' c' := by
  obtain ⟨ρ, σ, γ⟩ := s
  obtain ⟨ℓ, σc, γc⟩ := c
  obtain ⟨hσ, hγ, hwf, hcap, E, L, hloc, hown⟩ := hR
  dsimp only at hσ hγ hwf hcap hloc hown
  subst hσ hγ
  obtain ⟨ℓ', l', E', L', hst, hb, hloc', -, hres⟩ :=
    Located.fwd hstep hloc (Or.inl hown) hwf hcap trivial
  refine ⟨⟨ℓ', s'.store, s'.view⟩, l', hst, hb, rfl, rfl, FlattenWf.step hstep hwf,
    hcap_localTr hstep hcap, E', L', hloc', ?_⟩
  rcases hres with ⟨hown', -⟩ | ⟨rfl, -, rfl⟩
  · exact hown'
  · exact Proc.toCcfg_exit_owns_nil body

/-- **Backward clause.** A step of the graph from the residual's location is
    matched by a local step of the residual; the exit has no step. -/
theorem IRel.bwd {body : Proc} {envF : FnEnv} {N : ChanId → ℕ} {s : LocalState}
    {c c' : CcfgState} {l' : LocalLabel}
    (hst : Ccfg.Step body.toCcfg envF N c l' c') (hR : IRel body N s c) :
    ∃ s' l, LocalTr envF N s l s' ∧ l.base = l'.base ∧ IRel body N s' c' := by
  obtain ⟨ρ, σ, γ⟩ := s
  obtain ⟨ℓ, σc, γc⟩ := c
  obtain ⟨ℓ', σ', γ'⟩ := c'
  obtain ⟨hσ, hγ, hwf, hcap, E, L, hloc, hown⟩ := hR
  dsimp only at hσ hγ hwf hcap hloc hown
  subst hσ hγ
  obtain ⟨e, he, hsrc, hvia⟩ := hst.via
  obtain ⟨-, hres⟩ := hloc.bwd (Or.inl hown) hwf.toOpen hcap e (hown e he hsrc) hvia
  rcases hres with ⟨ρ', l, hstep, hb, hr⟩ | ⟨-, hexit⟩
  · obtain ⟨E', L', hloc', -, hres'⟩ := hr.closed
    refine ⟨⟨ρ', σ', γ'⟩, l, hstep, hb, rfl, rfl, FlattenWf.step hstep hwf,
      hcap_localTr hstep hcap, E', L', hloc', ?_⟩
    rcases hres' with ⟨hown', -⟩ | ⟨rfl, -, rfl⟩
    · exact hown'
    · exact Proc.toCcfg_exit_owns_nil body
  · obtain ⟨e', he', hsrc', -⟩ := hexit.via
    exact absurd (Proc.toCcfg_exit_owns_nil body e' he' hsrc') (by simp)

-- ───────────────────────────────────────────────────────────────────
-- As a CSLib bisimulation
-- ───────────────────────────────────────────────────────────────────

/-- The llts, labelled by the event (`base`). -/
def localEventLTS (envF : FnEnv) (N : ChanId → ℕ) : LTS LocalState PrimEvent where
  Tr s μ s' := ∃ l, LocalTr envF N s l s' ∧ l.base = μ

/-- A graph's interpretation, labelled by the event. -/
def Ccfg.eventLTS (G : Ccfg) (envF : FnEnv) (N : ChanId → ℕ) : LTS CcfgState PrimEvent where
  Tr c μ c' := ∃ l, Ccfg.Step G envF N c l c' ∧ l.base = μ

/-- **The flattening is correct, per invocation.** `IRel` is a bisimulation
    between the llts and the interpretation of a body's graph, labels
    compared by event. -/
theorem invocation_isBisimulation (body : Proc) (envF : FnEnv) (N : ChanId → ℕ) :
    LTS.IsBisimulation (localEventLTS envF N) (body.toCcfg.eventLTS envF N) (IRel body N) := by
  intro s c hr μ
  refine ⟨?_, ?_⟩
  · rintro s₁ ⟨l, hstep, rfl⟩
    obtain ⟨c₂, l', hst, hb, hR⟩ := IRel.fwd hstep hr
    exact ⟨c₂, ⟨l', hst, hb⟩, hR⟩
  · rintro c₁ ⟨l', hst, rfl⟩
    obtain ⟨s₂, l, hstep, hb, hR⟩ := IRel.bwd hst hr
    exact ⟨s₂, ⟨l, hstep, hb⟩, hR⟩

-- ───────────────────────────────────────────────────────────────────
-- Offers, and how a run ends, read on the graph
-- ───────────────────────────────────────────────────────────────────

/-- **Offers, forward.** An offer of the residual is an offer of the graph
    from its location, and the two stay related. -/
theorem IRel.fwd_offer {body : Proc} {N : ChanId → ℕ}
    {fire : Evt → LocalStore → ChanView → LocalStore → Prop} {s s' : LocalState}
    (hoff : EvtOffer N fire s s') {c : CcfgState} (hR : IRel body N s c) :
    ∃ c', Ccfg.EvtOffer body.toCcfg fire c c' ∧ IRel body N s' c' := by
  obtain ⟨ρ, σ, γ⟩ := s
  obtain ⟨ℓ, σc, γc⟩ := c
  obtain ⟨hσ, hγ, hwf, hcap, E, L, hloc, hown⟩ := hR
  dsimp only at hσ hγ hwf hcap hloc hown
  subst hσ hγ
  obtain ⟨ℓ', E', L', hof, hloc', -, hres⟩ := Located.fwd_offer hoff hloc (Or.inl hown) hwf trivial
  have hγ' : s'.view = γ := hoff.view_eq
  refine ⟨⟨ℓ', s'.store, s'.view⟩, hof, rfl, rfl, FlattenWf.offer hoff hwf,
    by rw [hγ']; exact hcap, E', L', hloc', ?_⟩
  rcases hres with ⟨hown', -⟩ | ⟨rfl, -, rfl⟩
  · exact hown'
  · exact Proc.toCcfg_exit_owns_nil body

/-- **Offers, backward.** An offer of the graph from the residual's location
    is an offer of the residual, and the two stay related; the exit offers
    nothing. `fire` offers no computation event. -/
theorem IRel.bwd_offer {body : Proc} {N : ChanId → ℕ}
    {fire : Evt → LocalStore → ChanView → LocalStore → Prop}
    (hfire : ∀ a blk σ γ σ', ¬ fire (.comp a blk) σ γ σ')
    {s : LocalState} {c c' : CcfgState}
    (hof : Ccfg.EvtOffer body.toCcfg fire c c') (hR : IRel body N s c) :
    ∃ s', EvtOffer N fire s s' ∧ IRel body N s' c' := by
  obtain ⟨ρ, σ, γ⟩ := s
  obtain ⟨ℓ, σc, γc⟩ := c
  obtain ⟨ℓ', σ', γ'⟩ := c'
  obtain ⟨hσ, hγ, hwf, hcap, E, L, hloc, hown⟩ := hR
  dsimp only at hσ hγ hwf hcap hloc hown
  subst hσ hγ
  obtain ⟨e, he, hsrc, hvia⟩ := hof.via
  obtain ⟨-, hres⟩ := hloc.bwd_offer (N := N) hfire (Or.inl hown) hwf.toOpen e (hown e he hsrc) hvia
  rcases hres with ⟨ρ', hoff, hr⟩ | ⟨-, hexit⟩
  · obtain ⟨E', L', hloc', -, hres'⟩ := hr.closed
    have hγ' : γ' = γ := hoff.view_eq
    refine ⟨⟨ρ', σ', γ'⟩, hoff, rfl, rfl, FlattenWf.offer hoff hwf,
      by rw [hγ']; exact hcap, E', L', hloc', ?_⟩
    rcases hres' with ⟨hown', -⟩ | ⟨rfl, -, rfl⟩
    · exact hown'
    · exact Proc.toCcfg_exit_owns_nil body
  · obtain ⟨e', he', hsrc', -⟩ := hexit.via
    exact absurd (Proc.toCcfg_exit_owns_nil body e' he' hsrc') (by simp)

/-- Silently to an exit is at an exit. -/
theorem Ccfg.AtExit.of_silent {G : Ccfg} {ℓ ℓ' : ℕ} {σ : LocalStore} {γ : ChanView}
    (hs : Ccfg.Silent G ℓ ℓ' σ γ) (hx : ℓ' ∈ G.exits) : Ccfg.AtExit G ℓ σ γ := by
  induction hs with
  | refl => exact .here hx
  | eps he hevt hg _ ih => exact .eps he hevt hg (ih hx)

/-- At an exit is silently to one. -/
theorem Ccfg.AtExit.silent {G : Ccfg} {ℓ : ℕ} {σ : LocalStore} {γ : ChanView}
    (h : Ccfg.AtExit G ℓ σ γ) : ∃ X ∈ G.exits, Ccfg.Silent G ℓ X σ γ := by
  induction h with
  | here hex => exact ⟨_, hex, .refl⟩
  | eps he hevt hg _ ih =>
    obtain ⟨X, hX, hs⟩ := ih
    exact ⟨X, hX, .eps he hevt hg hs⟩

/-- The residual has terminated exactly when its location is at the exit. -/
theorem IRel.terminated_iff {body : Proc} {N : ChanId → ℕ} {ρ : Proc} {σ : LocalStore}
    {γ : ChanView} {ℓ : ℕ} (hR : IRel body N ⟨ρ, σ, γ⟩ ⟨ℓ, σ, γ⟩) :
    terminated N σ γ ρ ↔ Ccfg.AtExit body.toCcfg ℓ σ γ := by
  obtain ⟨-, -, hwf, hcap, E, L, hloc, hown⟩ := hR
  constructor
  · intro ht
    exact Ccfg.AtExit.of_silent (hloc.terminated_silent trivial ht)
      (by rw [Proc.toCcfg_exits]; exact Finset.mem_singleton_self 1)
  · intro hx
    obtain ⟨X, hX, hs⟩ := hx.silent
    rw [Proc.toCcfg_exits, Finset.mem_singleton] at hX
    subst hX
    exact (hloc.silent_terminated hown hwf.toOpen hcap hs hloc.exit_not_mem).2.1

/-- The residual waits on `c` exactly when the graph does at its location. -/
theorem IRel.waitsOn_iff {body : Proc} {N : ChanId → ℕ} {ρ : Proc} {σ : LocalStore}
    {γ : ChanView} {ℓ : ℕ} {c : ChanId} (hR : IRel body N ⟨ρ, σ, γ⟩ ⟨ℓ, σ, γ⟩) :
    waitsOn N σ γ ρ c ↔ Ccfg.WaitsOn body.toCcfg ℓ σ γ c := by
  have hwf := hR.2.2.1
  have hr := recGuarded_of_closed_allMuGuarded ρ hwf.closed hwf.guarded
  constructor
  · intro hw
    obtain ⟨_, hoff⟩ := EvtOffer.of_waitsOn (N := N) default ρ hr hwf.guarded hwf.mus hw
    obtain ⟨c', hof, -⟩ := hR.fwd_offer hoff
    exact ⟨default, c', hof⟩
  · rintro ⟨_, _, hof⟩
    obtain ⟨_, hoff, -⟩ := hR.bwd_offer recvFire_not_comp hof
    exact hoff.waitsOn hr

/-- The residual can step exactly when the graph can at its location. -/
theorem IRel.canStep_iff {body : Proc} {N : ChanId → ℕ} (envF : FnEnv) {ρ : Proc}
    {σ : LocalStore} {γ : ChanView} {ℓ : ℕ} (hR : IRel body N ⟨ρ, σ, γ⟩ ⟨ℓ, σ, γ⟩) :
    canStep N σ γ ρ ↔ ∃ l c', Ccfg.Step body.toCcfg envF N ⟨ℓ, σ, γ⟩ l c' := by
  have hwf := hR.2.2.1
  have hr := recGuarded_of_closed_allMuGuarded ρ hwf.closed hwf.guarded
  constructor
  · intro hc
    obtain ⟨l, s', hstep⟩ := localTr_of_canStep (env := envF) ρ hr hwf.mus hc
    obtain ⟨c', l', hst, -, -⟩ := hR.fwd hstep
    exact ⟨l', c', hst⟩
  · rintro ⟨l', c', hst⟩
    obtain ⟨s', l, hstep, -, -⟩ := hR.bwd hst
    exact canStep_of_localTr hstep hr

end CoreFi
