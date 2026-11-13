module

public import CoreFi.Ccfg.FlattenBwd
public import CoreFi.Microkit.BootSound
public import Cslib.Foundations.Semantics.LTS.Bisimulation

/-!
# Correctness of the flattening, one invocation

The llts of a notified body and the interpretation of its graph
(`Orchestration.notifiedCcfg`) are bisimilar up to the guard annotation of
labels (`LocalLabel.base`, what the glts observes), from `⟨body, σ, γ⟩` and
the head `⟨0, σ, γ⟩`. `IRel` relates a residual to the location it is located
at, exactly (`Located`, owning the location's edges — none at the exit), over
the same store and view; `IRel.fwd` and `IRel.bwd` are the two clauses
(`Located.fwd`, `Located.bwd`), and `invocation_isBisimulation` states them
as a `Cslib.LTS.IsHomBisimulation` on the sum of the two systems labelled by
event.

The re-invocation is not the graph's: MK-Restart is a rule of the global
composition (`GlobalState.invocation`), where a PD in its event loop is
replaced by a fresh body — on the graph side, the exit by the head. So the
correspondence is stated per invocation, and lifted to the program at a
parked PD of any reachable configuration (`parked_invocation_correct`) and at
the boot (`boot_invocation_correct`), where every PD is parked.

## From the program

The bundle `FlattenWf` reads the sync predicate as "not in the domain of γ".
From the program it follows from `WellFormed` and the buffer invariant of the
reachable configuration: the declared default clause becomes the view's
(`defaultHeads_localHead_view`), because a body mentions only declared
channels and Γ's domain is exactly the async ones; buffers within capacity is
the invariant's second clause (`hcap_of_gammaBufWf`).

Not covered: a residual mid-invocation across a call, and a `protected`
body. `G-Sync` moves the sender by an offer, which the graph's interpretation
does not read (a sync event's edge has no buffer to fire on, as the llts has
no rule for it), so the location of a residual is not carried across
`G-Sync` here; and only `notified` is flattened.
-/

@[expose] public section

namespace CoreFi

open Cslib

-- ───────────────────────────────────────────────────────────────────
-- The graph of an entry point: head, exit
-- ───────────────────────────────────────────────────────────────────

theorem Proc.toCcfg_init (ρ : Proc) : ρ.toCcfg.init = 0 := rfl

theorem Proc.toCcfg_exits (ρ : Proc) : ρ.toCcfg.exits = {1} := rfl

/-- The exit has no edge: every edge starts at the head or at a fresh location. -/
theorem Proc.toCcfg_exit_owns_nil (ρ : Proc) : ρ.toCcfg.Owns 1 [] := by
  intro e he hsrc
  have he' : e ∈ (ρ.flatten (fun _ => none) 0 1 none 2).1 := he
  rcases Proc.flatten_src (fun _ => none) ρ 0 1 none 2 e he' with h | ⟨h, _⟩ <;> omega

/-- The bundle read in a view with the same domain. -/
theorem FlattenWf.view_congr {γ γ' : ChanView} {ρ : Proc}
    (hdom : ∀ c, γ'.lookup c = none ↔ γ.lookup c = none)
    (h : FlattenWf (fun c => γ.lookup c = none) ρ) :
    FlattenWf (fun c => γ'.lookup c = none) ρ :=
  ⟨h.grammatical, h.choices,
    defaultHeads_mono (fun _ hl => localHead_mono (fun c hc => (hdom c).mp hc) hl) _ h.defaults⟩

-- ───────────────────────────────────────────────────────────────────
-- The invocation–graph correspondence
-- ───────────────────────────────────────────────────────────────────

/-- The residual is located at the graph's location, exactly — owning its
    edges, none at the exit — over the same store and view, with the bundle
    read in that view and the buffers within capacity. -/
def IRel (body : Proc) (N : ChanId → ℕ) (s : LocalState) (c : CcfgState) : Prop :=
  s.store = c.store ∧ s.view = c.view ∧
  FlattenWf (fun ch => s.view.lookup ch = none) s.proc ∧
  (∀ ch q, s.view.lookup ch = some q → q.length ≤ N ch) ∧
  ∃ E L, Located body.toCcfg (fun _ => none) s.proc c.loc 1 none E L ∧ body.toCcfg.Owns c.loc E

/-- The fresh body is related to the head. -/
theorem IRel.init {body : Proc} {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView}
    (hwf : FlattenWf (fun c => γ.lookup c = none) body)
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

/-- The body's llts and its graph's interpretation side by side, labelled by
    the event (`base`). -/
def invocationLTS (body : Proc) (envF : FnEnv) (N : ChanId → ℕ) :
    LTS (LocalState ⊕ CcfgState) PrimEvent where
  Tr := fun a μ b =>
    match a, b with
    | .inl s, .inl s' => ∃ l, LocalTr envF N s l s' ∧ l.base = μ
    | .inr c, .inr c' => ∃ l, Ccfg.Step body.toCcfg envF N c l c' ∧ l.base = μ
    | _, _ => False

/-- `IRel` on the sum, in both directions. -/
def irelSum (body : Proc) (N : ChanId → ℕ) :
    (LocalState ⊕ CcfgState) → (LocalState ⊕ CcfgState) → Prop
  | .inl s, .inr c => IRel body N s c
  | .inr c, .inl s => IRel body N s c
  | _, _ => False

/-- **The flattening is correct, per invocation.** `IRel` is a bisimulation
    between a body's llts and its graph's interpretation, labels compared by
    event. -/
theorem invocation_isBisimulation (body : Proc) (envF : FnEnv) (N : ChanId → ℕ) :
    LTS.IsHomBisimulation (invocationLTS body envF N) (irelSum body N) := by
  intro a b hr μ
  rcases a with s | c <;> rcases b with s' | c'
  · exact hr.elim
  · refine ⟨?_, ?_⟩
    · rintro (s₁ | c₁) htr
      · obtain ⟨l, hstep, rfl⟩ := htr
        obtain ⟨c₂, l', hst, hb, hR⟩ := IRel.fwd hstep hr
        exact ⟨.inr c₂, ⟨l', hst, hb⟩, hR⟩
      · exact htr.elim
    · rintro (s₁ | c₁) htr
      · exact htr.elim
      · obtain ⟨l', hst, rfl⟩ := htr
        obtain ⟨s₂, l, hstep, hb, hR⟩ := IRel.bwd hst hr
        exact ⟨.inl s₂, ⟨l, hstep, hb⟩, hR⟩
  · refine ⟨?_, ?_⟩
    · rintro (s₁ | c₁) htr
      · exact htr.elim
      · obtain ⟨l', hst, rfl⟩ := htr
        obtain ⟨s₂, l, hstep, hb, hR⟩ := IRel.bwd hst hr
        exact ⟨.inl s₂, ⟨l, hstep, hb⟩, hR⟩
    · rintro (s₁ | c₁) htr
      · obtain ⟨l, hstep, rfl⟩ := htr
        obtain ⟨c₂, l', hst, hb, hR⟩ := IRel.fwd hstep hr
        exact ⟨.inr c₂, ⟨l', hst, hb⟩, hR⟩
      · exact htr.elim
  · exact hr.elim

/-- A PD's body and its `notified` graph are bisimilar from a fresh
    invocation and the head. -/
theorem Orchestration.notifiedCcfg_correct (d : Orchestration) (envF : FnEnv) (N : ChanId → ℕ)
    {σ : LocalStore} {γ : ChanView}
    (hwf : FlattenWf (fun c => γ.lookup c = none) d.notifiedBody)
    (hcap : ∀ c q, γ.lookup c = some q → q.length ≤ N c) :
    LTS.IsHomBisimulation (invocationLTS d.notifiedBody envF N)
        (irelSum d.notifiedBody N) ∧
      irelSum d.notifiedBody N (.inl ⟨d.notifiedBody, σ, γ⟩)
        (.inr ⟨d.notifiedCcfg.init, σ, γ⟩) :=
  ⟨invocation_isBisimulation _ _ _, IRel.init hwf hcap⟩

-- ───────────────────────────────────────────────────────────────────
-- From the program: the bundle in the view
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

theorem mentionsSend_of_head {c : ChanId} :
    ∀ ρ : Proc, evtHead ρ = some (.send c) → mentionsSend c ρ
  | .evtPfx (.send c' e) k, h => by
      simp only [evtHead, Option.some.injEq, EvtHead.send.injEq] at h
      exact Or.inl (by simp [Evt.sendsOn, h])
  | .evtPfx (.comp _ _) _, h | .evtPfx (.recv _ _) _, h | .div, h => by simp [evtHead] at h
  | .skip, h | .rvar _, h | .guard _ _, h | .extChoice _ _, h | .extChoiceDefault _ _ _, h
  | .seq _ _, h | .mu _ _, h => by simp [evtHead] at h

/-- The declared default clause, read in a view whose domain is the async
    channels, for a term whose sends are declared: a branch under a `default`
    heading a send does so on a declared channel that is not sync, so it is
    async and buffered. -/
theorem defaultHeads_localHead_view {prog : Program} {N : ChanId → ℕ} {Γ : ChanState}
    (hΓ : GammaBufWf prog N Γ) :
    ∀ ρ : Proc, defaultHeads (localHead (· ∈ prog.syncChans)) ρ →
      (∀ c, mentionsSend c ρ → ∃ ch, prog.channels.lookup c = some ch) →
      defaultHeads (localHead (fun c => Γ.lookup c = none)) ρ
  | .skip, _, _ | .div, _, _ | .rvar _, _, _ => trivial
  | .seq ρ₁ ρ₂, hd, hs =>
      ⟨defaultHeads_localHead_view hΓ ρ₁ hd.1 (fun c h => hs c (Or.inl h)),
       defaultHeads_localHead_view hΓ ρ₂ hd.2 (fun c h => hs c (Or.inr h))⟩
  | .evtPfx _ k, hd, hs => defaultHeads_localHead_view hΓ k hd (fun c h => hs c (Or.inr h))
  | .guard _ ρ, hd, hs => defaultHeads_localHead_view hΓ ρ hd hs
  | .extChoice ρ₁ ρ₂, hd, hs =>
      ⟨defaultHeads_localHead_view hΓ ρ₁ hd.1 (fun c h => hs c (Or.inl h)),
       defaultHeads_localHead_view hΓ ρ₂ hd.2 (fun c h => hs c (Or.inr h))⟩
  | .extChoiceDefault ρ₁ ρ₂ ρ_d, hd, hs => by
      obtain ⟨hcl, hd₁, hd₂, hdd⟩ := hd
      refine ⟨fun pr hpr => ?_,
        defaultHeads_localHead_view hΓ ρ₁ hd₁ (fun c h => hs c (Or.inl h)),
        defaultHeads_localHead_view hΓ ρ₂ hd₂ (fun c h => hs c (Or.inr (Or.inl h))),
        defaultHeads_localHead_view hΓ ρ_d hdd (fun c h => hs c (Or.inr (Or.inr h)))⟩
      have hl := hcl pr hpr
      revert hl
      generalize hh : evtHead pr.2 = h₀
      rcases h₀ with _ | ⟨a⟩ | ⟨c⟩ | ⟨c⟩ <;> intro hl
      · exact hl.elim
      · trivial
      · show ¬ Γ.lookup c = none
        have hmem : ∃ ch, prog.channels.lookup c = some ch := by
          rcases List.mem_append.mp hpr with h | h
          · exact hs c (Or.inl (mentions_of_branch ρ₁ pr h (mentionsSend_of_head _ hh)))
          · exact hs c (Or.inr (Or.inl (mentions_of_branch ρ₂ pr h (mentionsSend_of_head _ hh))))
        obtain ⟨ch, hch⟩ := hmem
        cases hk : ch.kind with
        | sync => exact absurd (Program.mem_syncChans_of_lookup hch hk) hl
        | async =>
          have := (hΓ.1 c).mpr (Program.mem_asyncChans_of_lookup hch hk)
          intro hnone; rw [hnone] at this; cases this
      · exact hl.elim
  | .mu _ ρ, hd, hs => defaultHeads_localHead_view hΓ ρ hd hs

/-- Buffers are within capacity in a view satisfying `GammaBufWf`. -/
theorem hcap_of_gammaBufWf {prog : Program} {N : ChanId → ℕ} {Γ : ChanState}
    (hΓ : GammaBufWf prog N Γ) : ∀ c q, Γ.lookup c = some q → q.length ≤ N c := by
  intro c q hq
  have := hΓ.2 c (hΓ.async_of_lookup hq)
  simpa [ChanState.qlen, hq] using this

/-- The bundle of a PD's body in a view, from the program. -/
theorem flattenWf_of_wellFormed {prog : Program} {N : ChanId → ℕ} {Γ : ChanState} {p : PDId}
    {pd : Orchestration} (hwf : WellFormed prog)
    (hd : prog.orchestrations.lookup p = some pd) (hΓ : GammaBufWf prog N Γ) :
    FlattenWf (fun c => Γ.lookup c = none) pd.notifiedBody where
  grammatical := hwf.notifiedGrammatical p pd hd
  choices := Or.inl (hwf.wf3 p pd hd)
  defaults := defaultHeads_localHead_view hΓ _ (hwf.defaultsLocal p pd hd)
    (fun c hm => let ⟨ch, h, _⟩ := (hwf.chanUsage p pd hd).1 c hm; ⟨ch, h⟩)

/-- The correspondence survives a change of Γ by the other PDs: the located
    residual does not depend on the view, and the two data-state clauses are
    re-established from the buffer invariant. -/
theorem IRel.env_change {prog : Program} {N : ChanId → ℕ} {body ρ : Proc} {σ : LocalStore}
    {Γ Γ' : ChanState} {ℓ : ℕ} (h : IRel body N ⟨ρ, σ, Γ⟩ ⟨ℓ, σ, Γ⟩)
    (hΓ : GammaBufWf prog N Γ) (hΓ' : GammaBufWf prog N Γ') :
    IRel body N ⟨ρ, σ, Γ'⟩ ⟨ℓ, σ, Γ'⟩ := by
  have hdom : ∀ c, Γ'.lookup c = none ↔ Γ.lookup c = none := by
    intro c
    rw [← Option.not_isSome_iff_eq_none, ← Option.not_isSome_iff_eq_none, hΓ.1, hΓ'.1]
  obtain ⟨-, -, hwf, -, E, L, hloc, hown⟩ := h
  exact ⟨rfl, rfl, hwf.view_congr hdom, hcap_of_gammaBufWf hΓ', E, L, hloc, hown⟩

-- ───────────────────────────────────────────────────────────────────
-- From the program: a parked PD, and the boot
-- ───────────────────────────────────────────────────────────────────

/-- **Flattening correctness, from the program.** In a well-formed system,
    at any reachable configuration, a parked PD's invocation — the fresh body
    (MK-Restart) — and the head of its `notified` graph are related by a
    bisimulation, over the PD's store and the shared Γ. -/
theorem parked_invocation_correct {prog : Program} {envF : FnEnv} {gs₀ gs : GlobalState}
    {p : PDId} {pd : Orchestration} (hwf : WellFormed prog)
    (hinv₀ : Invariants prog prog.capacity gs₀) (hreach : Reachable prog envF gs₀ gs)
    (hd : prog.orchestrations.lookup p = some pd)
    (hparked : gs.proc p = .skip) :
    LTS.IsHomBisimulation (invocationLTS pd.notifiedBody envF prog.capacity)
        (irelSum pd.notifiedBody prog.capacity) ∧
      irelSum pd.notifiedBody prog.capacity (.inl (gs.invocationState prog p))
        (.inr ⟨pd.notifiedCcfg.init, gs.store p, gs.chan⟩) := by
  have hΓ : GammaBufWf prog prog.capacity gs.chan := (invariants_reachable hinv₀ hreach).gamWf
  have hinv : gs.invocationState prog p = ⟨pd.notifiedBody, gs.store p, gs.chan⟩ := by
    rw [GlobalState.invocationState, gs.invocation_of_skip hparked, bodyOf_eq hd]
  rw [hinv]
  exact pd.notifiedCcfg_correct envF prog.capacity (flattenWf_of_wellFormed hwf hd hΓ)
    (hcap_of_gammaBufWf hΓ)

/-- At the booted configuration every PD is parked: each declared PD's first
    invocation and the head of its graph are related by a bisimulation. -/
theorem boot_invocation_correct {prog : Program} {envF : FnEnv} {gs₀ : GlobalState}
    {p : PDId} {pd : Orchestration} (hwf : WellFormed prog) (hboot : Boot prog envF gs₀)
    (hd : prog.orchestrations.lookup p = some pd) :
    LTS.IsHomBisimulation (invocationLTS pd.notifiedBody envF prog.capacity)
        (irelSum pd.notifiedBody prog.capacity) ∧
      irelSum pd.notifiedBody prog.capacity (.inl (gs₀.invocationState prog p))
        (.inr ⟨pd.notifiedCcfg.init, gs₀.store p, gs₀.chan⟩) := by
  obtain ⟨store, Γ₀, rfl⟩ := hboot.exists_init
  exact parked_invocation_correct hwf hboot.invariants ⟨[], .refl⟩ hd rfl

end CoreFi
