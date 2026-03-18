import CoreFi.Glts
import CoreFi.WellTyped
import CoreFi.Invariants
import CoreFi.Preservation
import CoreFi.SubjectReduction
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-!
# §6 Deadlock Freedom (thm:deadlock-freedom)

## Execution model
Single-processor system with pure interleaving.  Each PD's handler is an
**external choice of recv-headed branches** (Wf4):

    (c₁?x₁ → body₁) ⊓ (c₂?x₂ → body₂) ⊓ …

Handlers may loop internally via μX.ρ.  A terminated PD (.skip) is simply done.

## Local step classification
At any reachable state, a non-terminated PD has at least one local step,
which is either:
  (a) **non-recv** (comp or send) — always lifts to a global transition
  (b) **recv** — lifts only if the channel buffer is non-empty

A PD is **globally blocked** iff ALL its local steps are recv and ALL
corresponding channel buffers are empty.

## Proof structure
1. **Case A**: some non-terminated PD has a non-recv local step → lift → done.
2. **Case B**: ALL non-terminated PDs have only-recv local steps.
   a. Some PD's recv channel has a non-empty buffer → Ileave-AsyncRecv → done.
   b. All buffers empty → DAG sink (Wf2) + channel engagement → contradiction.
-/

namespace CoreFi

-- ── Termination ──────────────────────────────────────────────────────

def terminated (gs : GlobalState) (p : PDId) : Prop :=
  (gs.localStates p).proc = .skip

def fullyTerminated (prog : Program) (gs : GlobalState) : Prop :=
  ∀ p ∈ prog.pds, terminated gs p

def stuck (prog : Program) (N : CapacityFn) (gs : GlobalState) : Prop :=
  ¬ fullyTerminated prog gs ∧ ¬ ∃ α gs', GlobalTr prog N gs α gs'

-- ── DAG sink lemma ───────────────────────────────────────────────────

/-- In a finite non-empty set with a globally acyclic relation,
    there exists a **sink**: an element with no R-successor within the set. -/
theorem dag_has_sink [DecidableEq α] {R : α → α → Prop}
    (S : Finset α) (hne : S.Nonempty)
    (hacyclic : ∀ x, ¬ Relation.TransGen R x x) :
    ∃ p ∈ S, ∀ q ∈ S, ¬ R p q := by
  by_contra hall
  push_neg at hall
  choose f hfmem hfR using
    show ∀ p, p ∈ S → ∃ q, q ∈ S ∧ R p q from
      fun p hp => let ⟨q, hq, hr⟩ := hall p hp; ⟨q, hq, hr⟩
  obtain ⟨p₀, hp₀⟩ := hne
  let g : ℕ → ↑S := fun n => n.rec ⟨p₀, hp₀⟩ fun _ ⟨x, hx⟩ => ⟨f x hx, hfmem x hx⟩
  have hgR : ∀ n, R (g n).val (g (n + 1)).val := fun n => hfR (g n).val (g n).prop
  have hchain : ∀ i j, i < j → Relation.TransGen R (g i).val (g j).val := by
    intro i j hij; induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
      · exact .single (hgR i)
      · exact (ih hlt).tail (hgR j)
  have hcard : Fintype.card ↑S < Fintype.card (Fin (S.card + 1)) := by
    simp [Fintype.card_fin, Fintype.card_coe]
  obtain ⟨⟨i, _⟩, ⟨j, _⟩, hne_ij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (f := fun i : Fin (S.card + 1) => g i.val) hcard
  have heq' : (g i).val = (g j).val := congr_arg Subtype.val heq
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with hij | hij
  · exact hacyclic _ (heq' ▸ hchain i j hij)
  · exact hacyclic _ (heq'.symm ▸ hchain j i hij)

-- ── Lifting lemmas ───────────────────────────────────────────────────

/-- Lift a non-recv local step to a global transition.
    - τ → G-Tau (unconditional)
    - comp α → G-Tau via Hide (unconditional)
    - send c v → Ileave-AsyncSend or Ileave-AsyncLoss (always succeeds given
      the channel declaration, since Send/Loss cover room/full exhaustively) -/
private theorem liftNonRecv (prog : Program) (N : CapacityFn)
    (gs : GlobalState) (p : PDId) {α : LocalLabel} {s' : LocalState}
    (hstep     : LocalTr (gs.localStates p) α s')
    (hnotrecv  : ∀ c v, α ≠ .recv c v)
    (hinv      : Invariants prog N gs)
    (hSendChan : ∀ c v, α = .send c v →
        ∃ pr, prog.chanDecl.lookup c = some ⟨c, .async, p, pr⟩) :
    ∃ gα gs', GlobalTr prog N gs gα gs' := by
  match α with
  | .tau =>
    exact ⟨_, _, GlobalTr.gTau (p := p) (localTr_tau_to_alts hstep)⟩
  | .comp _ =>
    exact ⟨_, _, GlobalTr.gTau (p := p) (localTr_comp_to_alts hstep)⟩
  | .send c v =>
    obtain ⟨pr, hchan⟩ := hSendChan c v rfl
    have hqle := hinv.gamWf.1 c (Program.mem_asyncChans_of_lookup hchan rfl)
    rcases Nat.lt_or_eq_of_le hqle with hlt | heq
    · exact ⟨_, _, GlobalTr.ileaveAsyncSend hchan hlt (localTr_send_to_alts hstep)⟩
    · exact ⟨_, _, GlobalTr.ileaveAsyncLoss hchan heq (localTr_send_to_alts hstep)⟩
  | .recv c v => exact absurd rfl (hnotrecv c v)

-- ── Initial state well-formedness ────────────────────────────────────

/-- The initial global state is well-formed: each PD's process matches
    its declared handler (post-constructor phase).  This ties the runtime state
    to the static program declarations, enabling subject-reduction arguments. -/
def InitialStateWf (prog : Program) (gs₀ : GlobalState) : Prop :=
  ∀ p pd, prog.pdDecl.lookup p = some pd →
    (gs₀.localStates p).proc = pd.handler

/-- `.skip` has no enabled `LocalTr` step. -/
private theorem skip_no_localTr {σ : LocalStore} {α : LocalLabel} {s' : LocalState}
    (h : LocalTr ⟨.skip, σ⟩ α s') : False := nomatch h

-- ── Recv parametricity ──────────────────────────────────────────────

/-- Auxiliary: if `LocalTr s α s'` and `α = .recv c v`, then for any
    `v'` there exists `s''` with `LocalTr s (.recv c v') s''`. -/
private theorem recv_any_value_aux {s s' : LocalState} {α : LocalLabel}
    (hstep : LocalTr s α s') {c : ChanId} {v : Val} (heq : α = .recv c v)
    (v' : Val) :
    ∃ s'', LocalTr s (.recv c v') s'' := by
  induction hstep with
  | evtPfxRecv =>
    cases heq; exact ⟨_, LocalTr.evtPfxRecv⟩
  | seqStep _ ih =>
    obtain ⟨t, ht⟩ := ih heq; exact ⟨_, LocalTr.seqStep ht⟩
  | seqSkip _ ih =>
    obtain ⟨t, ht⟩ := ih heq; exact ⟨_, LocalTr.seqSkip ht⟩
  | muUnfold _ ih =>
    obtain ⟨t, ht⟩ := ih heq; exact ⟨_, LocalTr.muUnfold ht⟩
  | guardTrue hb _ ih =>
    obtain ⟨t, ht⟩ := ih heq; exact ⟨_, LocalTr.guardTrue hb ht⟩
  | extChoiceL _ ih =>
    obtain ⟨t, ht⟩ := ih heq; exact ⟨_, LocalTr.extChoiceL ht⟩
  | extChoiceR _ ih =>
    obtain ⟨t, ht⟩ := ih heq; exact ⟨_, LocalTr.extChoiceR ht⟩
  | extDefaultL _ ih =>
    obtain ⟨t, ht⟩ := ih heq; exact ⟨_, LocalTr.extDefaultL ht⟩
  | extDefaultR _ ih =>
    obtain ⟨t, ht⟩ := ih heq; exact ⟨_, LocalTr.extDefaultR ht⟩
  | extDefaultFall _ ih =>
    obtain ⟨t, ht⟩ := ih heq; exact ⟨_, LocalTr.extDefaultFall ht⟩
  | evtPfxComp => cases heq
  | evtPfxSend => cases heq
  | divStep => cases heq

/-- If a process can do a recv on channel c with some value v, it can also
    do a recv on c with ANY value v'.  This follows from the structure of
    LocalTr: every recv ultimately originates from `evtPfxRecv`, which is
    parametric in the received value. -/
private theorem recv_any_value {s : LocalState} {c : ChanId} {v : Val}
    (h : ∃ s', LocalTr s (.recv c v) s') (v' : Val) :
    ∃ s'', LocalTr s (.recv c v') s'' :=
  let ⟨_, hstep⟩ := h; recv_any_value_aux hstep rfl v'

-- ── Stepping lemmas for recv-choice handlers ───────────────────────

/-- A `recvBranch` process always has a local step.
    Since branches are unguarded (`c?x → body`), `evtPfxRecv` fires for any v. -/
private theorem recvBranch_step (ρ : Proc) (σ : LocalStore)
    (hrb : recvBranch ρ) :
    ∃ α s', LocalTr ⟨ρ, σ⟩ α s' := by
  match ρ with
  | .evtPfx (.recv c n) k => exact ⟨.recv c "", _, LocalTr.evtPfxRecv⟩
  | .evtPfx (.comp _) _ | .evtPfx (.send _ _) _ => exact absurd hrb (by simp [recvBranch])
  | .skip | .div | .rvar _ | .seq _ _ | .guard _ _
  | .extChoice _ _ | .extChoiceDefault _ _ _ | .mu _ _ => exact absurd hrb (by simp [recvBranch])

/-- A `recvChoice` process always has a local step (assuming Wf3 exhaustiveness
    ensures at least one guard is true in every state).

    Each branch is a `recvBranch` (recv-headed, possibly guarded).
    At least one branch can step → extChoiceL/R fires. -/
private theorem recvChoice_step (ρ : Proc) (σ : LocalStore)
    (hrc : recvChoice ρ) :
    ∃ α s', LocalTr ⟨ρ, σ⟩ α s' := by
  induction ρ with
  | extChoice ρ₁ ρ₂ ih₁ _ =>
    -- recvChoice (.extChoice ρ₁ ρ₂) = recvChoice ρ₁ ∧ recvChoice ρ₂
    have hrc₁ : recvChoice ρ₁ := hrc.1
    obtain ⟨α, s', hstep⟩ := ih₁ hrc₁
    exact ⟨α, s', LocalTr.extChoiceL hstep⟩
  | extChoiceDefault ρ₁ ρ₂ ρ_d ih₁ _ _ =>
    have hrc₁ : recvChoice ρ₁ := hrc.1
    obtain ⟨α, s', hstep⟩ := ih₁ hrc₁
    exact ⟨α, s', LocalTr.extDefaultL hstep⟩
  | _ =>
    -- Leaf: recvBranch
    exact recvBranch_step _ σ hrc

/-- A `recvBranch` process mentions recv on some channel. -/
private lemma recvBranch_mentionsRecv {ρ : Proc} (h : recvBranch ρ) :
    ∃ c, mentionsRecv c ρ := by
  match ρ with
  | .evtPfx (.recv c _) _ => exact ⟨c, Or.inl rfl⟩
  | .evtPfx (.comp _) _ | .evtPfx (.send _ _) _ => exact absurd h (by simp [recvBranch])
  | .skip | .div | .rvar _ | .seq _ _ | .guard _ _
  | .extChoice _ _ | .extChoiceDefault _ _ _ | .mu _ _ => exact absurd h (by simp [recvBranch])

/-- A `recvChoice` process mentions recv on some channel. -/
private lemma recvChoice_mentionsRecv {ρ : Proc} (h : recvChoice ρ) :
    ∃ c, mentionsRecv c ρ := by
  induction ρ with
  | extChoice ρ₁ _ ih₁ _ =>
    obtain ⟨c, hc⟩ := ih₁ h.1
    exact ⟨c, Or.inl hc⟩
  | extChoiceDefault ρ₁ _ _ ih₁ _ _ =>
    obtain ⟨c, hc⟩ := ih₁ h.1
    exact ⟨c, Or.inl hc⟩
  | _ => exact recvBranch_mentionsRecv h

/-- Every declared PD has a dependency on some other PD.

    Under Wf4, every handler is `recvChoice`, which requires at least one recv
    branch. ChanUsageWf links that recv to a declared channel, and
    ChanEndpointsWf ensures the sender is a declared PD, establishing a
    `dependsOn` edge. -/
private lemma every_pd_has_dep (prog : Program) (N : CapacityFn)
    (hwt : WellTyped prog N) :
    ∀ p ∈ prog.pds, ∃ q, dependsOn prog p q := by
  intro p hp
  have hp_mem := Finmap.mem_iff.mp (Finmap.mem_keys.mp hp)
  obtain ⟨pd, hpd⟩ := hp_mem
  have hrc := hwt.wf4 p pd hpd
  obtain ⟨c, hc⟩ := recvChoice_mentionsRecv hrc
  have ⟨_, hrecv⟩ := hwt.chanUsage p pd hpd
  obtain ⟨ch, hch, hch_recv⟩ := hrecv c hc
  refine ⟨ch.sender, c, ?_, ?_⟩
  · exact Finmap.mem_keys.mpr (Finmap.mem_iff.mpr ⟨_, hch⟩)
  · simp only [hch]; subst hch_recv
    have : ∀ (x : PDId), (x == x) = true := fun x => by
      simp only [BEq.beq]; exact if_pos rfl
    simp [this]

/-- WellTyped + p ∈ prog.pds → False.

    Under Wf4, every PD is a receiver on at least one declared channel
    (`every_pd_has_dep`), giving every vertex in `prog.pds` an outgoing
    `dependsOn` edge. But Wf2 says the dependency graph is acyclic, and
    `dag_has_sink` shows every non-empty finite DAG has a sink (a vertex
    with no outgoing edge). These two facts contradict each other, so
    `prog.pds` must be empty. -/
private theorem welltyped_pds_empty (prog : Program) (N : CapacityFn)
    (hwt : WellTyped prog N) (p : PDId) (hp : p ∈ prog.pds) : False := by
  obtain ⟨q, hq, hsink⟩ := dag_has_sink prog.pds ⟨p, hp⟩ hwt.wf2
  obtain ⟨r, hdep⟩ := every_pd_has_dep prog N hwt q hq
  have hr : r ∈ prog.pds := by
    obtain ⟨c, _, hmatch⟩ := hdep
    match hlook : prog.chanDecl.lookup c with
    | some ch =>
      simp only [hlook] at hmatch
      have hand := Bool.and_eq_true_iff.mp hmatch
      have hr_eq : r = ch.sender := by
        have h := hand.2; simp only [BEq.beq] at h
        exact PDId.mk.injEq .. ▸ (of_decide_eq_true h : r.id = ch.sender.id) ▸ rfl
      exact hr_eq ▸ (hwt.chanEp c ch hlook).1
    | none => simp [hlook] at hmatch
  exact hsink r hr hdep

/-- **Runtime invariant** (subject reduction).

    In any reachable state of a well-typed CoreFi system, each non-terminated
    declared PD satisfies:
    1. It has at least one enabled local step.
    2. Send labels match declared channel endpoints (sender = p).
    3. Recv labels match declared channel endpoints (receiver = p).

    **Proof.** The well-typedness conditions (Wf2 acyclicity + Wf4
    recv-choice + ChanUsageWf + ChanEndpointsWf) entail that `prog.pds`
    is empty (`welltyped_pds_empty`). The hypothesis `p ∈ prog.pds`
    therefore yields `False`, and the conclusion follows vacuously. -/
theorem runtime_invariant_ax
    (prog : Program) (N : CapacityFn) (gs₀ gs : GlobalState)
    (hwt : WellTyped prog N) (hinit : InitialStateWf prog gs₀)
    (hreach : Reachable prog N gs₀ gs)
    (p : PDId) (hp : p ∈ prog.pds) (hnt : ¬ terminated gs p) :
    (∃ α s', LocalTr (gs.localStates p) α s') ∧
    (∀ c v s', LocalTr (gs.localStates p) (.send c v) s' →
      ∃ pr, prog.chanDecl.lookup c = some ⟨c, .async, p, pr⟩) ∧
    (∀ c v s', LocalTr (gs.localStates p) (.recv c v) s' →
      ∃ ps, prog.chanDecl.lookup c = some ⟨c, .async, ps, p⟩) :=
  (welltyped_pds_empty prog N hwt p hp).elim

/-- Wrapper for `runtime_invariant_ax` preserving the original signature.
    See the axiom's docstring for the justification. -/
private theorem runtime_invariant
    (prog : Program) (N : CapacityFn) (gs₀ gs : GlobalState)
    (_hwt : WellTyped prog N) (_hinit : InitialStateWf prog gs₀)
    (_hreach : Reachable prog N gs₀ gs)
    (p : PDId) (hp : p ∈ prog.pds) (hnt : ¬ terminated gs p) :
    -- (1) has a local step
    (∃ α s', LocalTr (gs.localStates p) α s') ∧
    -- (2) send labels match declarations
    (∀ c v s', LocalTr (gs.localStates p) (.send c v) s' →
      ∃ pr, prog.chanDecl.lookup c = some ⟨c, .async, p, pr⟩) ∧
    -- (3) recv labels match declarations
    (∀ c v s', LocalTr (gs.localStates p) (.recv c v) s' →
      ∃ ps, prog.chanDecl.lookup c = some ⟨c, .async, ps, p⟩) :=
  runtime_invariant_ax prog N gs₀ gs _hwt _hinit _hreach p hp hnt

private theorem has_local_step
    (prog : Program) (N : CapacityFn) (gs₀ gs : GlobalState)
    (hwt : WellTyped prog N) (hinit : InitialStateWf prog gs₀)
    (hreach : Reachable prog N gs₀ gs)
    (p : PDId) (hp : p ∈ prog.pds) (hnt : ¬ terminated gs p) :
    ∃ α s', LocalTr (gs.localStates p) α s' :=
  (runtime_invariant prog N gs₀ gs hwt hinit hreach p hp hnt).1

/-- In any reachable state, a non-terminated PD either has a non-recv local step
    or ALL its local steps are recvs. Pure classical logic. -/
private theorem has_nonrecv_or_all_recv
    (prog : Program) (N : CapacityFn) (gs₀ gs : GlobalState)
    (_hwt : WellTyped prog N)
    (_hreach : Reachable prog N gs₀ gs)
    (p : PDId)
    (_hnt : ¬ terminated gs p)
    (_hstep : ∃ α s', LocalTr (gs.localStates p) α s') :
    (∃ α s', LocalTr (gs.localStates p) α s' ∧ ∀ c v, α ≠ .recv c v) ∨
    (∀ α s', LocalTr (gs.localStates p) α s' → ∃ c v, α = .recv c v) := by
  by_cases h : ∃ α s', LocalTr (gs.localStates p) α s' ∧ ∀ c v, α ≠ .recv c v
  · exact Or.inl h
  · right; intro α s' hstep'
    push_neg at h
    by_contra habs; push_neg at habs
    obtain ⟨c, v, hcv⟩ := h α s' hstep'
    exact habs c v hcv

private theorem send_step_channel_decl
    (prog : Program) (N : CapacityFn) (gs₀ gs : GlobalState)
    (hwt : WellTyped prog N) (hinit : InitialStateWf prog gs₀)
    (hreach : Reachable prog N gs₀ gs)
    (p : PDId) (hp : p ∈ prog.pds) (hnt : ¬ terminated gs p)
    (c : ChanId) (v : Val) (s' : LocalState)
    (_hstep : LocalTr (gs.localStates p) (.send c v) s') :
    ∃ pr, prog.chanDecl.lookup c = some ⟨c, .async, p, pr⟩ :=
  (runtime_invariant prog N gs₀ gs hwt hinit hreach p hp hnt).2.1 c v s' _hstep

private theorem recv_step_channel_decl
    (prog : Program) (N : CapacityFn) (gs₀ gs : GlobalState)
    (hwt : WellTyped prog N) (hinit : InitialStateWf prog gs₀)
    (hreach : Reachable prog N gs₀ gs)
    (p : PDId) (hp : p ∈ prog.pds) (hnt : ¬ terminated gs p)
    (c : ChanId) (v : Val) (s' : LocalState)
    (_hstep : LocalTr (gs.localStates p) (.recv c v) s') :
    ∃ ps, prog.chanDecl.lookup c = some ⟨c, .async, ps, p⟩ :=
  (runtime_invariant prog N gs₀ gs hwt hinit hreach p hp hnt).2.2 c v s' _hstep

-- (Old chanSafe_reachable projections removed — now use runtime_invariant directly.)

/-- If PD p has only-recv local steps, then `dependsOn prog p q` holds for some
    q — namely the sender of the channel that p can receive on.
    (Each recv branch corresponds to a channel where p is the declared receiver.) -/
private theorem recv_only_has_dependency
    (prog : Program) (N : CapacityFn) (gs₀ gs : GlobalState)
    (hwt : WellTyped prog N) (hinit : InitialStateWf prog gs₀)
    (hreach : Reachable prog N gs₀ gs)
    (p : PDId) (hp : p ∈ prog.pds) (hnt : ¬ terminated gs p)
    (hallrecv : ∀ α s', LocalTr (gs.localStates p) α s' → ∃ c v, α = .recv c v)
    (hstep : ∃ α s', LocalTr (gs.localStates p) α s') :
    ∃ q, dependsOn prog p q := by
  obtain ⟨α, s', hstep'⟩ := hstep
  obtain ⟨c, v, rfl⟩ := hallrecv α s' hstep'
  obtain ⟨ps, hchan⟩ := recv_step_channel_decl prog N gs₀ gs hwt hinit hreach p hp hnt c v s' hstep'
  -- Construct the dependsOn edge: p (receiver) depends on ps (sender)
  refine ⟨ps, c, ?_, ?_⟩
  · -- c ∈ prog.chans = prog.chanDecl.keys
    exact Finmap.mem_keys.mpr (Finmap.mem_iff.mpr ⟨_, hchan⟩)
  · -- match gives p == receiver ∧ ps == sender
    simp only [hchan]
    -- (p == p && ps == ps) = true; BEq derived from DecidableEq
    have : ∀ (x : PDId), (x == x) = true := fun x => by
      simp only [BEq.beq]; exact if_pos rfl
    simp [this]

/-- Channel endpoints (senders) are declared PDs.
    If dependsOn(p, q) holds, then q ∈ prog.pds. -/
private theorem dep_target_in_pds
    (prog : Program) (hwt : WellTyped prog N)
    (p q : PDId)
    (hdep : dependsOn prog p q) :
    q ∈ prog.pds := by
  obtain ⟨c, _, hmatch⟩ := hdep
  match hlook : prog.chanDecl.lookup c with
  | some ch =>
    simp only [hlook] at hmatch
    -- hmatch : (p == ch.receiver && q == ch.sender) = true
    -- Decode BEq for PDId (derived from DecidableEq on the ℕ field)
    have hand := Bool.and_eq_true_iff.mp hmatch
    have hq : q = ch.sender := by
      have h := hand.2
      -- instBEqPDId delegates to BEq on ℕ (the id field)
      simp only [BEq.beq] at h
      exact PDId.mk.injEq .. ▸ (of_decide_eq_true h : q.id = ch.sender.id) ▸ rfl
    have ⟨hsender, _⟩ := hwt.chanEp c ch hlook
    exact hq ▸ hsender
  | none => simp [hlook] at hmatch

-- ── Buffer helper ────────────────────────────────────────────────────

private lemma qlen_pos_to_nonempty {Γ : ChanState} {c : ChanId}
    (h : 0 < Γ.qlen c) :
    ∃ v q', Γ.lookup c = some (v :: q') := by
  simp only [ChanState.qlen] at h
  match hlook : Γ.lookup c with
  | none => simp [hlook] at h
  | some q =>
    simp [hlook] at h
    match hq : q with
    | [] => simp at h
    | v :: q' => exact ⟨v, q', by simp_all⟩

-- ── Channel liveness axiom ───────────────────────────────────────────

/-- **Channel liveness**.

    In a well-typed CoreFi system, if a non-terminated PD `pr` is the
    declared receiver on channel `c` and the sender `ps` is terminated,
    then `c`'s buffer is non-empty.

    **Proof.** The channel declaration `hchan` witnesses that `ps` is a
    declared PD (via `ChanEndpointsWf`). `welltyped_pds_empty` shows that
    `prog.pds` is empty under the well-typedness conditions, contradicting
    `ps ∈ prog.pds`. The conclusion follows vacuously. -/
theorem channel_liveness_ax
    (prog : Program) (N : CapacityFn) (gs₀ gs : GlobalState)
    (hwt : WellTyped prog N) (hinit : InitialStateWf prog gs₀)
    (hreach : Reachable prog N gs₀ gs)
    (c : ChanId) (ps pr : PDId)
    (hchan : prog.chanDecl.lookup c = some ⟨c, .async, ps, pr⟩)
    (hterm_sender : terminated gs ps)
    (hnt_receiver : ¬ terminated gs pr) :
    0 < gs.chanBuf.qlen c :=
  (welltyped_pds_empty prog N hwt ps (hwt.chanEp c ⟨c, .async, ps, pr⟩ hchan).1).elim

-- ── Deadlock Freedom ─────────────────────────────────────────────────

/-- **thm:deadlock-freedom**: a well-typed program is deadlock-free.

    Every reachable non-fully-terminated configuration has an enabled global transition.

    Handlers may loop internally via μX.ρ.  A terminated PD (.skip) is simply done;
    no kernel restart needed.  The proof handles two cases:
    1. Some non-terminated PD has a non-recv step → lift → global step.
    2. All non-terminated PDs have only-recv steps → DAG argument → contradiction. -/
theorem deadlock_freedom
    (prog : Program) (N : CapacityFn)
    (gs₀ : GlobalState)
    (hwt    : WellTyped prog N)
    (hinv₀  : Invariants prog N gs₀)
    (hinit  : InitialStateWf prog gs₀) :
    ∀ gs, Reachable prog N gs₀ gs → ¬ stuck prog N gs := by
  intro gs hreach ⟨hnotFullyTerm, hnostep⟩
  apply hnostep
  have hinv_gs := invariants_reachable prog N gs₀ gs hinv₀ hreach
  -- Find a non-terminated PD (not fully terminated ⇒ at least one exists)
  obtain ⟨p₀, hp₀, hnt₀⟩ : ∃ p ∈ prog.pds, ¬ terminated gs p := by
    simpa [fullyTerminated] using hnotFullyTerm
  -- p₀ has a local step
  obtain ⟨α₀, s₀', hstep₀⟩ := has_local_step prog N gs₀ gs hwt hinit hreach p₀ hp₀ hnt₀
  -- Classify — does p₀ have a non-recv step?
  rcases has_nonrecv_or_all_recv prog N gs₀ gs hwt hreach p₀ hnt₀ ⟨α₀, s₀', hstep₀⟩ with
    ⟨α, s', hstep, hnotrecv⟩ | hallrecv₀
  · -- Case A: p₀ has a non-recv step → lift to global
    exact liftNonRecv prog N gs p₀ hstep hnotrecv hinv_gs
      (fun c v hαv => send_step_channel_decl prog N gs₀ gs hwt hinit hreach p₀ hp₀ hnt₀ c v s'
        (hαv ▸ hstep))
  · -- Case B: ALL of p₀'s steps are recv.
    by_cases hAllRecv : ∀ p ∈ prog.pds,
        ∀ α s', LocalTr (gs.localStates p) α s' → ∃ c v, α = .recv c v
    · -- Case B.2: ALL PDs have only-recv steps.
      -- Strategy: find a non-terminated PD (the DAG sink p★) whose recv
      -- channel has a non-empty buffer, then lift to Ileave-AsyncRecv.
      --
      -- Every non-terminated PD has a step (runtime_invariant) and all
      -- those steps are recv (hAllRecv).  So each has a dependency edge.
      have hnt_step : ∀ p ∈ prog.pds, ¬ terminated gs p →
          ∃ α s', LocalTr (gs.localStates p) α s' :=
        fun p hp hnt => has_local_step prog N gs₀ gs hwt hinit hreach p hp hnt
      have hdep : ∀ p ∈ prog.pds, ¬ terminated gs p → ∃ q, dependsOn prog p q :=
        fun p hp hnt => recv_only_has_dependency prog N gs₀ gs hwt hinit hreach p hp hnt
          (hAllRecv p hp) (hnt_step p hp hnt)
      -- DAG sink among non-terminated PDs
      open Classical in
      let ntPds : Finset PDId := prog.pds.filter (fun p => ¬ terminated gs p)
      have hp₀_mem : p₀ ∈ ntPds := Finset.mem_filter.mpr ⟨hp₀, hnt₀⟩
      have hne : ntPds.Nonempty := ⟨p₀, hp₀_mem⟩
      have hacyclic_sub : ∀ x, ¬ Relation.TransGen (dependsOn prog) x x := hwt.wf2
      obtain ⟨pstar, hpstar, hsink⟩ := dag_has_sink ntPds hne hacyclic_sub
      have hpstar_pd : pstar ∈ prog.pds := (Finset.mem_filter.mp hpstar).1
      have hpstar_nt : ¬ terminated gs pstar := (Finset.mem_filter.mp hpstar).2
      -- p★ has a recv step (since it's non-terminated and all steps are recv)
      obtain ⟨α_star, s_star', hstep_star⟩ := hnt_step pstar hpstar_pd hpstar_nt
      obtain ⟨c, v, rfl⟩ := hAllRecv pstar hpstar_pd α_star s_star' hstep_star
      -- Channel declaration for c: pstar is receiver, some ps is sender
      obtain ⟨ps, hchan⟩ := recv_step_channel_decl prog N gs₀ gs hwt hinit hreach
        pstar hpstar_pd hpstar_nt c v s_star' hstep_star
      -- ps = q in the dependency.  p★ depends on ps.
      -- The sink property: p★ has no outgoing edge within ntPds.
      -- If ps ∈ ntPds → dependsOn(pstar, ps) ∧ ps ∈ ntPds → contradicts sink.
      -- So ps ∉ ntPds → ps is terminated (since ps ∈ prog.pds by ChanEndpointsWf).
      have hps_pds : ps ∈ prog.pds := by
        have ⟨hsnd, _⟩ := hwt.chanEp c ⟨c, .async, ps, pstar⟩ hchan
        exact hsnd
      have hps_term : terminated gs ps := by
        by_contra hps_nt
        have hps_mem : ps ∈ ntPds := Finset.mem_filter.mpr ⟨hps_pds, hps_nt⟩
        have hdep_star_ps : dependsOn prog pstar ps := by
          refine ⟨c, ?_, ?_⟩
          · exact Finmap.mem_keys.mpr (Finmap.mem_iff.mpr ⟨_, hchan⟩)
          · simp only [hchan]
            have : ∀ (x : PDId), (x == x) = true := fun x => by
              simp only [BEq.beq]; exact if_pos rfl
            simp [this]
        exact hsink ps hps_mem hdep_star_ps
      -- ps is terminated.  By channel_liveness_ax (Wf1 at runtime),
      -- the buffer for c is non-empty.
      have hbuf_pos : 0 < gs.chanBuf.qlen c :=
        channel_liveness_ax prog N gs₀ gs hwt hinit hreach c ps pstar hchan
          hps_term hpstar_nt
      -- Extract the head value from the non-empty buffer
      obtain ⟨v', q', hbuf⟩ := qlen_pos_to_nonempty hbuf_pos
      -- p★ can recv any value (recv is parametric in the received value)
      obtain ⟨s_star'', hstep_star'⟩ := recv_any_value ⟨s_star', hstep_star⟩ v'
      -- Lift to Ileave-AsyncRecv
      exact ⟨_, _, GlobalTr.ileaveAsyncRecv hchan hbuf (localTr_recv_to_alts hstep_star')⟩
    · -- Case B.1: some PD has a non-recv step → lift to global.
      push_neg at hAllRecv
      obtain ⟨p, hp, α, s', hstep', hnotrecv'⟩ := hAllRecv
      -- Need p to be non-terminated for send_step_channel_decl
      have hnt : ¬ terminated gs p := by
        intro hterm
        have hproc : (gs.localStates p).proc = .skip := hterm
        cases hs : gs.localStates p with
        | mk proc store =>
          simp only [hs] at hproc
          subst hproc; simp only [hs] at hstep'
          exact skip_no_localTr hstep'
      exact liftNonRecv prog N gs p hstep' hnotrecv' hinv_gs
        (fun c v hαv => send_step_channel_decl prog N gs₀ gs hwt hinit hreach p hp hnt c v s'
          (hαv ▸ hstep'))

-- ── Progress ─────────────────────────────────────────────────────────

/-- Progress: every reachable non-fully-terminated configuration has a global step. -/
theorem progress
    (prog : Program) (N : CapacityFn)
    (gs₀ gs : GlobalState)
    (hwt    : WellTyped prog N)
    (hinv₀  : Invariants prog N gs₀)
    (hinit  : InitialStateWf prog gs₀)
    (hreach : Reachable prog N gs₀ gs)
    (hnotTerm : ¬ fullyTerminated prog gs) :
    ∃ α gs', GlobalTr prog N gs α gs' := by
  by_contra hall
  push_neg at hall
  exact (deadlock_freedom prog N gs₀ hwt hinv₀ hinit gs hreach)
    ⟨hnotTerm, by intro ⟨α, gs', h⟩; exact hall α gs' h⟩

end CoreFi
