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
Single-processor system with pure interleaving.  Each PD's loop body is an
**external choice of recv-headed branches** (Wf4):

    μX. (c₁?x₁ → body₁ → X) ⊓ (c₂?x₂ → body₂ → X) ⊓ …

The external choice resolves when one channel has data (recv fires as a visible
label via extChoiceL/R).  After the choice resolves, the PD enters body phase
(no recvs → only τ/comp/send steps → never blocks).

## Local step classification
At any reachable state, a non-terminated PD has at least one local step.
That step is either:
  (a) **non-recv** (τ, comp, or send) — always lifts to a global transition
      (G-Tau for τ/comp; Ileave-AsyncSend/Loss for send).
  (b) **recv** — lifts to a global transition only if the channel buffer is
      non-empty (Ileave-AsyncRecv).

A PD is **globally blocked** iff ALL its local steps are recv and ALL
corresponding channel buffers are empty.

## Proof structure
1. **Case A**: some non-terminated PD has a non-recv local step → lift → done.
2. **Case B**: ALL non-terminated PDs have only-recv local steps.
   a. Some PD's recv channel has a non-empty buffer → Ileave-AsyncRecv → done.
   b. All buffers empty → DAG sink (Wf2) + non-termination → contradiction:
      sink p★ depends on sender s★ ∉ stuck set → s★ non-terminated
      → s★ should be in stuck set → contradiction.

## Sorry'd obligations
- `has_local_step`: every non-terminated PD has a local step (closedness +
  noStandaloneGuard + Wf3 exhaustiveness subject-reduction)
- `body_or_recv_step`: in recv-choice phase, either a non-recv step exists
  (guard evaluation) or ALL steps are recv (guards already resolved)
- `recv_step_channel_decl`: recv steps correspond to declared channels
- `non_termination`: μ-structured PDs never reach .skip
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
    its declared init process.  This ties the runtime state to the static
    program declarations, enabling subject-reduction arguments. -/
def InitialStateWf (prog : Program) (gs₀ : GlobalState) : Prop :=
  ∀ p pd, prog.pdDecl.lookup p = some pd →
    (gs₀.localStates p).proc = pd.init

-- ── Core stepping lemma (by induction on Proc) ─────────────────────

set_option maxHeartbeats 400000 in
/-- Core stepping lemma: a closed, non-skip process satisfying `noStandaloneGuard`
    always has an enabled `LocalTr` step, regardless of the store σ. -/
private theorem lp_implies_step (ρ : Proc) (σ : LocalStore)
    (hclosed : ρ.closed) (hnsg : noStandaloneGuard ρ) (hns : ρ ≠ .skip) :
    ∃ α s', LocalTr ⟨ρ, σ⟩ α s' := by
  induction ρ with
  | skip => exact absurd rfl hns
  | div => exact ⟨.tau, _, LocalTr.divStep⟩
  | seq ρ₁ ρ₂ ih₁ _ =>
    have hc1 : ρ₁.closed := hclosed.1
    have hg1 : noStandaloneGuard ρ₁ := hnsg.1
    have step₁ := ih₁ hc1 hg1
    match ρ₁ with
    | .skip    => exact ⟨.tau, _, LocalTr.seqSkip⟩
    | .rvar  _ => exact absurd hc1 (by simp [Proc.closed])
    | .guard _ _ => exact absurd hg1 (by simp [noStandaloneGuard])
    | .div | .seq _ _ | .evtPfx _ _ | .extChoice _ _ | .extChoiceDefault _ _ _ | .mu _ _ =>
      obtain ⟨α, s', hs⟩ := step₁ (by simp)
      exact ⟨α, ⟨.seq s'.proc ρ₂, s'.store⟩, LocalTr.seqStep hs⟩
  | evtPfx e _ _ =>
    match e with
    | .comp α     => exact ⟨.comp α, _, LocalTr.evtPfxComp⟩
    | .send c expr => exact ⟨.send c (eval expr σ), _, LocalTr.evtPfxSend⟩
    | .recv c _   => exact ⟨.recv c "", _, LocalTr.evtPfxRecv⟩
  | guard _ _ _ => exact absurd hnsg (by simp [noStandaloneGuard])
  | extChoice ρ₁ ρ₂ ih₁ ih₂ =>
    -- At least one branch has a step (from Wf3 or direct case analysis).
    -- Each branch is either skip or has a step (by IH, if closed + nsg + non-skip).
    -- For recv branches: evtPfx (.recv ..) always steps.
    -- For guard branches: need Wf3 exhaustiveness.
    -- We use the fact that in a non-skip extChoice, at least one branch is non-skip.
    sorry  -- Wf3 exhaustiveness needed
  | extChoiceDefault _ _ _ _ _ _ =>
    exact ⟨.tau, _, LocalTr.extDefaultFall⟩
  | mu _ _ _ => exact ⟨.tau, _, LocalTr.muUnfold⟩
  | rvar _ => exact absurd hclosed (by simp [Proc.closed])

-- ── Subject-reduction lemmas ────────────────────────────────────────

/-- Closedness is preserved through reachability.
    Uses `reachable_preserves_allClosed` from SubjectReduction. -/
private theorem closedness_preserved
    (prog : Program) (N : CapacityFn) (gs₀ gs : GlobalState)
    (hwt : WellTyped prog N) (hinit : InitialStateWf prog gs₀)
    (hreach : Reachable prog N gs₀ gs) (p : PDId) :
    (gs.localStates p).proc.closed := by
  have h₀ : AllClosed gs₀ := fun p' => by
    by_cases hlook : ∃ pd, prog.pdDecl.lookup p' = some pd
    · obtain ⟨pd, hlook⟩ := hlook
      have hproc := hinit p' pd hlook
      have hclosed := hwt.initClosed p' pd hlook
      rw [show (gs₀.localStates p').proc = pd.init from hproc]
      exact hclosed
    · push_neg at hlook
      -- p' not a declared PD; its process depends on InitialStateWf
      -- but InitialStateWf only constrains declared PDs
      sorry
  exact (reachable_preserves_allClosed h₀ hreach) p

/-- noStandaloneGuard is preserved through reachability. -/
private theorem nsg_preserved
    (prog : Program) (N : CapacityFn) (gs₀ gs : GlobalState)
    (_hwt : WellTyped prog N) (_hinit : InitialStateWf prog gs₀)
    (_hreach : Reachable prog N gs₀ gs) (p : PDId) :
    noStandaloneGuard (gs.localStates p).proc := by
  sorry

/-- Every non-terminated PD in a reachable state has at least one local step.
    Combines `lp_implies_step` with the subject-reduction lemmas. -/
private theorem has_local_step
    (prog : Program) (N : CapacityFn) (gs₀ gs : GlobalState)
    (hwt : WellTyped prog N) (hinit : InitialStateWf prog gs₀)
    (hreach : Reachable prog N gs₀ gs)
    (p : PDId)
    (hnt : ¬ terminated gs p) :
    ∃ α s', LocalTr (gs.localStates p) α s' := by
  have hclosed := closedness_preserved prog N gs₀ gs hwt hinit hreach p
  have hnsg := nsg_preserved prog N gs₀ gs hwt hinit hreach p
  exact lp_implies_step _ _ hclosed hnsg hnt

/-- In any reachable state, a non-terminated PD either has a non-recv local step
    or ALL its local steps are recvs.

    - If the PD is at μX.ρ: mu-unfold → τ (non-recv).
    - If the PD is in body phase (noRecv process): all steps are non-recv.
    - If the PD is at an extChoice of recv branches and some guard evaluates to true:
      guardTrue fires τ via extTauL/R (non-recv).
    - If all guards are already resolved and only bare recvs remain:
      all steps are recv (extChoiceL/R with recv labels).

    The first three cases give a non-recv step. The last is the "globally blocked"
    case — resolved by the DAG argument if ALL PDs are in this state. -/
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

/-- **Channel safety at runtime**: in any reachable state, PD p only sends
    on channels where it is the declared sender, and only receives on channels
    where it is the declared receiver.

    Follows from ChanUsageWf (initial processes respect channel ownership)
    + subject reduction (LocalTr preserves channel mentions — subterms of a
    well-typed process are well-typed, and substProc preserves channel usage
    since the substituted μ-body has the same channel set). -/
private theorem chanSafe_reachable
    (prog : Program) (N : CapacityFn) (gs₀ gs : GlobalState)
    (_hwt : WellTyped prog N) (_hinit : InitialStateWf prog gs₀)
    (_hreach : Reachable prog N gs₀ gs)
    (p : PDId) :
    (∀ c v s', LocalTr (gs.localStates p) (.send c v) s' →
      ∃ pr, prog.chanDecl.lookup c = some ⟨c, .async, p, pr⟩) ∧
    (∀ c v s', LocalTr (gs.localStates p) (.recv c v) s' →
      ∃ ps, prog.chanDecl.lookup c = some ⟨c, .async, ps, p⟩) := by
  sorry

/-- Recv steps match channel declarations (projection of `chanSafe_reachable`). -/
private theorem recv_step_channel_decl
    (prog : Program) (N : CapacityFn) (gs₀ gs : GlobalState)
    (hwt : WellTyped prog N) (hinit : InitialStateWf prog gs₀)
    (hreach : Reachable prog N gs₀ gs)
    (p : PDId) (c : ChanId) (v : Val) (s' : LocalState)
    (hstep : LocalTr (gs.localStates p) (.recv c v) s') :
    ∃ ps, prog.chanDecl.lookup c = some ⟨c, .async, ps, p⟩ :=
  (chanSafe_reachable prog N gs₀ gs hwt hinit hreach p).2 c v s' hstep

/-- Send steps match channel declarations (projection of `chanSafe_reachable`). -/
private theorem send_step_channel_decl
    (prog : Program) (N : CapacityFn) (gs₀ gs : GlobalState)
    (hwt : WellTyped prog N) (hinit : InitialStateWf prog gs₀)
    (hreach : Reachable prog N gs₀ gs)
    (p : PDId) (c : ChanId) (v : Val) (s' : LocalState)
    (hstep : LocalTr (gs.localStates p) (.send c v) s') :
    ∃ pr, prog.chanDecl.lookup c = some ⟨c, .async, p, pr⟩ :=
  (chanSafe_reachable prog N gs₀ gs hwt hinit hreach p).1 c v s' hstep

/-- If PD p has only-recv local steps, then `dependsOn prog p q` holds for some
    q — namely the sender of the channel that p can receive on.
    (Each recv branch corresponds to a channel where p is the declared receiver.) -/
private theorem recv_only_has_dependency
    (prog : Program) (N : CapacityFn) (gs₀ gs : GlobalState)
    (hwt : WellTyped prog N) (hinit : InitialStateWf prog gs₀)
    (hreach : Reachable prog N gs₀ gs)
    (p : PDId) (_hp : p ∈ prog.pds)
    (hallrecv : ∀ α s', LocalTr (gs.localStates p) α s' → ∃ c v, α = .recv c v)
    (hstep : ∃ α s', LocalTr (gs.localStates p) α s') :
    ∃ q, dependsOn prog p q := by
  -- Extract a concrete recv step
  obtain ⟨α, s', hstep'⟩ := hstep
  obtain ⟨c, v, rfl⟩ := hallrecv α s' hstep'
  -- Get the channel declaration
  obtain ⟨ps, hchan⟩ := recv_step_channel_decl prog N gs₀ gs hwt hinit hreach p c v s' hstep'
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

/-- `noSkip` implies the process is not `.skip`. -/
private theorem noSkip_not_skip {ρ : Proc} (h : noSkip ρ) : ρ ≠ .skip := by
  cases ρ <;> simp [noSkip] at h ⊢

/-- `noSkip` is preserved through reachability: if the initial process
    satisfies `noSkip`, then the process in any reachable state also does.

    Proof sketch: LocalTr produces subterms (which inherit noSkip) or
    substProc results. substProc x (μ x ρ) ρ replaces rvar x with μ x ρ;
    since μ x ρ satisfies noSkip (by InitNonTerminating), and ρ satisfies
    noSkip, the result also satisfies noSkip. -/
private theorem noSkip_preserved
    (prog : Program) (N : CapacityFn) (gs₀ gs : GlobalState)
    (_hwt : WellTyped prog N) (_hinit : InitialStateWf prog gs₀)
    (_hreach : Reachable prog N gs₀ gs)
    (p : PDId) (hp : p ∈ prog.pds) :
    noSkip (gs.localStates p).proc := by
  sorry

/-- No PD terminates in any reachable state (all PDs are infinite loops).
    Combines `InitNonTerminating` → `noSkip` at init → `noSkip_preserved`
    → `noSkip_not_skip`. -/
private theorem non_termination
    (prog : Program) (N : CapacityFn) (gs₀ gs : GlobalState)
    (hwt : WellTyped prog N) (hinit : InitialStateWf prog gs₀)
    (hreach : Reachable prog N gs₀ gs)
    (p : PDId) (hp : p ∈ prog.pds) :
    ¬ terminated gs p := by
  intro hterm
  have hns := noSkip_preserved prog N gs₀ gs hwt hinit hreach p hp
  exact noSkip_not_skip hns hterm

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

-- ── Deadlock Freedom ─────────────────────────────────────────────────

/-- **thm:deadlock-freedom**: a well-typed program is deadlock-free.

    Every reachable non-terminal configuration has an enabled global transition.

    **No external assumptions** — both `hSendChan` and `hRecvChan` from the
    original formulation are eliminated.  Channel safety (send/recv match
    declarations) follows from `ChanUsageWf` + subject reduction
    (`chanSafe_reachable`). -/
theorem deadlock_freedom
    (prog : Program) (N : CapacityFn)
    (gs₀ : GlobalState)
    (hwt    : WellTyped prog N)
    (hinv₀  : Invariants prog N gs₀)
    (hinit  : InitialStateWf prog gs₀) :
    ∀ gs, Reachable prog N gs₀ gs → ¬ stuck prog N gs := by
  intro gs hreach ⟨hnotTerm, hnostep⟩
  apply hnostep
  have hinv_gs := invariants_reachable prog N gs₀ gs hinv₀ hreach
  -- Step 1: find a non-terminated PD
  obtain ⟨p₀, hp₀, hnt₀⟩ : ∃ p ∈ prog.pds, ¬ terminated gs p := by
    simpa [fullyTerminated] using hnotTerm
  -- Step 2: p₀ has a local step
  obtain ⟨α₀, s₀', hstep₀⟩ := has_local_step prog N gs₀ gs hwt hinit hreach p₀ hnt₀
  -- Step 3: classify — does p₀ have a non-recv step?
  rcases has_nonrecv_or_all_recv prog N gs₀ gs hwt hreach p₀ hnt₀ ⟨α₀, s₀', hstep₀⟩ with
    ⟨α, s', hstep, hnotrecv⟩ | hallrecv₀
  · -- Case A: p₀ has a non-recv step → lift to global
    exact liftNonRecv prog N gs p₀ hstep hnotrecv hinv_gs
      (fun c v hαv => send_step_channel_decl prog N gs₀ gs hwt hinit hreach p₀ c v s'
        (hαv ▸ hstep))
  · -- Case B: ALL of p₀'s steps are recv.
    by_cases hAllRecv : ∀ p ∈ prog.pds,
        ∀ α s', LocalTr (gs.localStates p) α s' → ∃ c v, α = .recv c v
    · -- Case B.2: ALL PDs have only-recv steps → DAG contradiction.
      exfalso
      have hnt_all : ∀ p ∈ prog.pds, ¬ terminated gs p :=
        fun p hp => non_termination prog N gs₀ gs hwt hinit hreach p hp
      have hstep_all : ∀ p ∈ prog.pds, ∃ α s', LocalTr (gs.localStates p) α s' :=
        fun p hp => has_local_step prog N gs₀ gs hwt hinit hreach p (hnt_all p hp)
      have hdep_all : ∀ p ∈ prog.pds, ∃ q, dependsOn prog p q :=
        fun p hp => recv_only_has_dependency prog N gs₀ gs hwt hinit hreach p hp
          (hAllRecv p hp) (hstep_all p hp)
      have hne : prog.pds.Nonempty := ⟨p₀, hp₀⟩
      obtain ⟨pstar, hpstar, hsink⟩ := dag_has_sink prog.pds hne hwt.wf2
      obtain ⟨q, hdep⟩ := hdep_all pstar hpstar
      have hq : q ∈ prog.pds := dep_target_in_pds prog hwt pstar q hdep
      exact hsink q hq hdep
    · -- Case B.1: some PD has a non-recv step → lift to global.
      push_neg at hAllRecv
      obtain ⟨p, _, α, s', hstep', hnotrecv'⟩ := hAllRecv
      exact liftNonRecv prog N gs p hstep' hnotrecv' hinv_gs
        (fun c v hαv => send_step_channel_decl prog N gs₀ gs hwt hinit hreach p c v s'
          (hαv ▸ hstep'))

-- ── Progress ─────────────────────────────────────────────────────────

/-- Progress: every reachable non-terminal configuration has a global step. -/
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
