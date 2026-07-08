# Syntax/Llts paper-alignment audit

Rule-by-rule comparison of `CoreFi/Syntax.lean` and `CoreFi/Llts.lean` against the paper
(§4 Abstract Syntax, §5.3 Local Labelled Transition System), at manuscripts `main`
(post PR #13/#14, 2026-06-12). Drives the work in this PR; tracked by manuscripts#11.

Legend: 🔴 semantic gap (changes provable statements) · 🟡 fidelity gap (same theorems,
different formulation) · 🟢 faithful / acceptable simplification.

## A. Local state and evaluation

| # | Paper | Lean today | Verdict |
|---|-------|------------|---------|
| A1 | Local state is the triple `⟨ρ, σ, γ⟩` (def:local-store); `γ_p : C_p ⇀ Val*` is the channel-buffer view | `LocalState = ⟨ρ, σ⟩` — no γ; buffers live only in `Glts.ChanState` | 🔴 The llts is not the paper's llts: locally, recv never blocks and send never observes fullness. Theorem 5.8 (`p ⊑_T A_p`) and the abstraction rules are stated over the 3-tuple. |
| A2 | Evaluation `⟦e⟧_{σ,γ}` — expressions may read buffer contents (read-in-place); guards likewise `⟦b⟧_{σ,γ}` | `Expr := LocalStore → Val`; `evalBool` over σ only | 🔴 Follows from A1. Guards over buffer state (e.g. the drain loop's `[γ(c)=ε]` exit) are inexpressible. |
| A3 | `σ : ℕ ⇀ Val` partial, `dom(σ) = { paddr(m,i) \| m ∈ M^{p,l}, i ∈ dom(m) }` | `LocalStore := ℕ → Val` total, default `""` | 🟡 Total-with-default is a standard mechanisation move; domain discipline is recoverable via Context/Declaration invariants. Document the correspondence in the module header. |
| A4 | Expressions are syntax; the paper's labels and Wf3 quantify over guard *formulas* | `Expr` is a shallow function `LocalStore → Val` — no `DecidableEq`, no syntactic inspection | 🔴 Root enabler. Shallow `Expr` is why `Evt` has no `DecidableEq`, why guarded labels were dropped, and why Wf3 disjointness is stated semantically. **Recommendation: deep-embed `Expr`/`BExpr` as inductives with `eval : Expr → LocalStore → ChanView → Val`.** |

## B. Labels

| # | Paper | Lean today | Verdict |
|---|-------|------------|---------|
| B1 | `Λ^p = Σ^p ∪ { [b]ℓ }` — guarded labels, with guard merge `[b]·([b']ℓ) = [b∧b']ℓ` | `LocalLabel` has no guarded form; `guardTrue` passes the inner label through unannotated | 🔴 Guard-T's conclusion label is wrong. Determinism (thm:determinism) leans on Wf3 disjointness *of guarded labels*; the alts Seq-G rule consumes `[b]τ`/`[b]ℓ`. Needs A4 first. |
| B2 | `✓ ∈ Σ^p`; rule Skip: `⟨SKIP,σ,γ⟩ —✓→ ⟨STOP,σ,γ⟩`; `STOP` is an operational-only term | No `✓` label, no `Stop` constructor; skip is silently terminal | 🟡 Today nothing distinguishes "terminated" from "stuck". Deadlock Freedom's "non-terminated PD" case split wants the explicit `✓`/`STOP`. Add both; Seq keeps its `ℓ ≠ ✓` side-condition (currently vacuous). |
| B3 | `τ ∉ Σ^p` — by definition of the alphabet | `LocalLabel.tau` exists but no rule produces it (kept for cslib `HasTau`/alts reuse) | 🟢 Acceptable: the *relation* never emits τ. Keep the "no rule produces τ" invariant as a proved lemma (`LocalTr` never steps with `.tau`) rather than a comment. |

## C. Transition rules (paper Table 2 ↔ `LocalTr`)

| # | Paper rule | Lean today | Verdict |
|---|-----------|------------|---------|
| C1 | **Send**: `v=⟦e⟧_{σ,γ}`, `\|γ(c)\| < N` → enqueue on γ | `evtPfxSend` fires unconditionally, no buffer touch; room-check done globally (`Ileave-AsyncSend`) | 🔴 The Send/Loss split is a *local* design in the paper (Loss is local sender progress); Glts merely lifts it via Ileave. Restructure: local rules own γ; Glts lifts and re-synchronises γ with Γ (G-Coh). |
| C2 | **Loss**: `v=⟦e⟧_{σ,γ}`, `\|γ(c)\| = N` → label `c!v`, γ unchanged | Only as global `Ileave-AsyncLoss` | 🔴 Same as C1. |
| C3 | **Recv**: `γ(c) = v·q'` → dequeue, `σ[x↦v]`; **blocks when empty** | `evtPfxRecv` fires for *arbitrary* v with no buffer premise | 🔴 Locally the Lean llts is an open semantics (any value, never blocks). Paper-faithful Recv needs γ. Deadlock Freedom Case B ("blocked at recv with empty buffer") is currently not statable locally. |
| C4 | **Guard-T**: recursive, label `[b]·ℓ`, guard merge flattens nesting | `guardTrue`: recursive ✓, premise `evalBool b σ` ✓, label unannotated ✗ | 🔴 = B1. Structure of the rule is right; only the label (and γ in evaluation) is missing. |
| C5 | **Ext-Default** (fallthrough): negative premises — `ρ₁`, `ρ₂` both stuck | `extDefaultFall` has **no negative premises** ("enforced externally by Wf3") | 🔴 The Lean rule admits firing `ρ_d` while a branch is enabled — spurious transitions that break determinism and falsify the paper's LTS. Negative premises are unproblematic in Lean (`¬∃ ℓ s', LocalTr ⟨ρᵢ,…⟩ ℓ s'`); the Bol–Groote stratification worry is a paper-side SOS-format concern, not a mechanisation obstacle. Fix outright. |
| C6 | **Skip**: emits ✓ → `STOP` | absent | 🟡 = B2. |
| C7 | **Div**: `Ω —hang→ Ω`, `hang ∈ Σ_α` | `divStep` emits `.comp "hang"` | 🟢 Faithful. (Magic string; fine while `comp` names are `String`.) |
| C8 | **Evt**: `effect(α,σ,γ) = σ'` — computation events *update the store* (Evt-Assign/Call/Seq, Table 1) | `evtPfxComp`: `⟨α→k, σ⟩ —α→ ⟨k, σ⟩` — **σ unchanged**; `comp` is just a name | 🔴 Computation events are currently pure no-ops, so guards can never observe the result of computation — Wf3 exhaustiveness/disjointness arguments quantify over stores that can never arise. Minimal fix without mechanising Table 1: give `Evt.comp` an opaque `effect : LocalStore → LocalStore` (Evt-Call is already axiomatised as an opaque `⟦g⟧` in the paper). Table 1's Assign/Seq structure can layer on top later. |
| C9 | **Seq / Seq-Skip / Rec / ExtL / ExtR / ExtDefault-L/R** | `seqStep`/`seqSkip`/`muUnfold`/`extChoiceL/R`/`extDefaultL/R` | 🟢 Structurally faithful (modulo γ threading through every rule once A1 lands, and `ℓ ≠ ✓` on Seq once B2 lands). |
| C10 | Sync channels have **no local rule** (deferred to G-Sync, which matches process terms directly) | local send/recv rules serve both kinds; Glts distinguishes | 🟡 Once C1–C3 make the local rules async-only (they consult γ, and `dom(γ) ⊆ C_async`), sync events need an explicit decision: either term-level matching in G-Sync (paper's formulation, per the OOPSLA rebuttal) or sync-labelled local offers. Decide when the Glts PR lands; record here. |

## D. Syntax-level items

| # | Paper | Lean today | Verdict |
|---|-------|------------|---------|
| D1 | `ρ ::= … \| Stop` (operational-only, not user-writable) | no `.stop` | 🟡 = B2. Add with a `closed`/Wf-side condition that user programs don't contain it, mirroring `rvar`'s treatment. |
| D2 | Guarded recursion required grammatically (every `X` under an event prefix; `Ω` the sole exception) | no guardedness predicate anywhere (`closedIn`/`closedUnder` track freeness only) | 🔴 Load-bearing: guardedness is what stratifies Ext-Default's negative premises (paper cites Bol–Groote) and what makes `muUnfold` terminate productively. Add `Proc.guardedIn` and require it in well-typedness. |
| D3 | Channel decl carries buffer bound `N_c` (and Wf1 requires `N_c ≥ 1`) | `Chan` has no capacity; `N` is a free-floating `CapacityFn` parameter of `GlobalTr` | 🟡 Fold `capacity : ℕ` into `Chan` (single source of truth; llts rules need it locally per C1–C3). |
| D4 | `evt ::= α \| c?x \| c!e`; `Proc` prefixing uniform over `evt` | `Evt`/`evtPfx` | 🟢 Faithful (the 2026-03 unification is in). |
| D5 | PD decl `(pri, irq, β, δ)`; β, δ explicitly unused by the formalism | `PDDecl` has `priority`, no irq/β/δ | 🟢 Acceptable: the paper itself declares β/δ reserved for the timing extension; irq is an ordinary channel-shaped event in the process language. Note it in the header. |
| D6 | Mapping `μ = (m, vaddr, ω, slotsize)`; rights ω | `memMappings : List RegionId`, rights kernel-enforced | 🟢 Matches the paper's separation-of-concerns stance (capabilities checked by seL4, not CoreFi) — also the OOPSLA rebuttal's position. |
| D7 | docstring of `Proc.guard`: "fires τ when b evaluates to true" | — | 🟡 Stale comment contradicting the τ-free design (DD-2). Fix wording. |
| D8 | Wf set is **Wf1–Wf3** | Lean adds **Wf4 (receive-choice)** | 🟡 Wf4 is a Lean-only strengthening not present in the paper. Either derive the paper's theorems without it, or surface it: anything the mechanisation *needs* beyond Wf1–Wf3 is a finding the paper must state. Flag at proof-repair time, not in this PR. |

## Recommended sequencing (this PR = steps 1–4)

1. **Deep-embed expressions** (`Expr`, `BExpr` inductives; `eval` over `(σ, γ)`) — unblocks A2, A4, B1.
2. **Add γ to `LocalState`**; thread through every rule; rewrite Send/Loss/Recv as the paper's local rules (A1, C1–C3).
3. **Guarded labels + guard merge** on `LocalLabel`; fix Guard-T's conclusion (B1, C4). Add `✓`/`Stop`/Skip-rule (B2, C6, D1) and the `comp` effect function (C8).
4. **Fix Ext-Default with real negative premises** (C5); add `Proc.guardedIn` (D2); fold `capacity` into `Chan` (D3); fix the stale guard docstring (D7).
5. *Later PRs:* re-align Glts to lift (not own) Send/Loss/Recv; decide C10 (sync local offers vs term-matching G-Sync); repair Alts/metatheory on top; revisit D8 (Wf4).

Breakage budget: steps 1–2 rewrite the state type, so `Alts/Glts/WellTyped/…` will not
compile until step 5. This PR keeps them compiling via a temporary shim only if cheap;
otherwise they are explicitly excluded from `lakefile` targets until their own PRs —
no silently `sorry`-ed adapters.

## Addendum (2026-06-12): ✓ removed as well — termination is a predicate

Decided by Yan after reviewing Q1: rather than adding a ✓-consuming Seq rule,
**remove ✓ from the alphabet entirely** ("no unobservable events"), restoring the
original design intent. This supersedes B2, C6, D1 (no ✓, no `Stop`, no Skip rule)
and dissolves Q1 and Q2 (no ✓ label → no literal-Skip mismatch, no `[b]✓`):

- Σ^p = Σ_α ∪ Σ_c only; `Skip` is a terminal term; `Stop` deleted from the BNF.
- Termination is the structural, state-dependent predicate `terminated(ρ, σ, γ)`
  (mutually stratified with `canStep`): `Skip` ✓; `[b]ρ` when b holds and ρ
  terminated; `ρ₁;ρ₂` when both; `(ρ₁ □ ρ₂) default ρ_d` when both branches are
  stuck and ρ_d terminated (stratified default — the "nothing enabled → done"
  exit idiom; plain `□` never terminates). Disjointness `terminated → ¬canStep`
  is proved (`terminated_not_canStep`).
- Seq has no side-condition; Seq-Skip generalises to Seq-Term (left `terminated`).
- A terminated top-level process is **not** stuck: Deadlock Freedom quantifies
  over non-terminated configurations; locally quiet states split three ways —
  can-step / terminated (success) / blocked (awaiting communication).

**Paper changes required** (tracked as a manuscripts issue): drop `Stop` from the
§4 BNF and ✓ from Σ^p (def:local-automaton, §5.3.2 Events); delete the Skip rule;
define *terminated* (a short definition, mirroring the stratification remark
already present for Ext-Default); replace Seq-Skip with Seq-Term and drop Seq's
`ℓ ≠ ✓` side-condition; re-word thm:deadlock-freedom's "non-terminated" via the
predicate; note that `default Skip` is the termination idiom.

**Lifecycle (grammar-enforced, Yan's preference, 2026-06-12):** the top-level
notified loop is part of the *syntax*, not a Wf condition — the developer writes
the notified *body*; the handler is the wrapper `handler^p ≜ μX. (ρ_notified; X)`
(`PDDecl.handler` derives it from `PDDecl.notifiedBody`). PD retirement is
impossible by construction; `default Skip` ends an invocation (Seq-Term recurs);
an idle body blocks the loop top — MicroKit's wait-for-notification. The wrapper
is exempt from `recGuarded` (not user syntax; a zero-event iteration leaves
(σ, γ) unchanged, so the loop blocks rather than spins; `canStep`'s mu-descent
stays sound for it). When the scheduler model lands, the wrapper migrates into a
kernel-level G-Restart keyed on `terminated` (manuscripts#16 comments).

## Side note: no STG layer between syntax and llts

Considered and rejected (matches the paper's settled stance from manuscripts PR #7):
the STG is a *presentation* device — figures only; the llts is the semantic object the
STGs generate, and the term→STG construction is cited (Hennessy–Lin '95, Lin '96), not
contributed. Mechanising an STG layer would add a translation plus an adequacy proof
(STG-generates-llts) for zero theorem content — every result (Preservation, DF,
Determinism, 5.8 refinement) is stated on llts/alts/glts directly. `Proc` terms already
*are* the finite control skeleton: Table 2's rules carry exactly the guard/event/update
edge shape, and `LocalTr` encodes them directly. If the XTA translation (#3) ever needs
a finite location graph, derive it as a function on `Proc` (reachable-subterm graph),
not as a new semantic layer with its own metatheory.

---

# Phase 2: Alts vs paper §5.4.2 (tab:hide-collapse)

Audited 2026-06-13 against manuscripts `main` (post PR #17), on top of the
reconstructed local layer. The paper's seven rules were written when guarded
labels existed only sparsely; checking them against the full
`Λ^p = Σ^p ∪ {[b]ℓ}` surfaces three gaps:

| # | Finding | Severity |
|---|---------|----------|
| A1 | **Guarded channel events `[b]ℓ` are not producible as alts transitions.** Seq-Pre/Seq-Post require `ℓ ∈ Σ_c` (unguarded); Seq-G requires a *preceding* `[b]τ`. But Guard-T on a channel prefix emits `[b]ℓ` directly (e.g. a guarded recv branch in a choice) — no rule turns it into a big-step. Fix: let the Seq rules range over possibly-guarded channel labels `λ ∈ Λ_c = {ℓ, [b]ℓ}`; Seq-G concludes `[b]·λ` via the guard merge. | 🔴 |
| A2 | **Bare `[b]τ` has no big-step form.** Hide-G produces small-step `[b]τ`; Collapse-G demands a *non-empty* trailing τ⁺ (its two premises total ≥2 steps). A guarded computation branch whose continuation immediately blocks or offers a channel event leaves an unconvertible `[b]τ`. Fix: Collapse-G with τ\* (zero-or-more). | 🔴 |
| A3 | **Leading and trailing absorption don't compose in one transition.** Seq-Pre gives `τ*·λ ⇒ λ`, Seq-Post gives `λ·τ* ⇒ λ`, but `τ*·λ·τ*` as a *single* big-step is not derivable (each rule's premises are small-steps; neither consumes the other's output). Trace-equivalent — τ̂-steps are unobservable — so this only affects how aggressively states collapse in figures, not the semantics. Either note it as intentional or merge Pre/Post into one rule `τ*·λ·τ* ⇒ λ`. | 🟡 |

Non-findings worth recording: the ✓-removal does not touch this table (✓ was never
in Σ_c; refinement is over Σ_c-traces); `terminated` is orthogonal (no abstraction
rule mentions it — a terminated state simply has no outgoing big-steps); IRQ events
stay observable automatically (they are channel events, and Hide touches only
Σ_α); the conclusions' γ→Γ replacement via (G-Coh) is presentation — the per-PD
mechanisation keeps `LocalState` and the glts equates γ_p = Γ|_{C_p} at
composition, as before.

**Mechanisation choices (this PR):** `AltsLabel` = {τ, [b]τ, ℓ, [b]ℓ} as the
paper's alts label set; Hide/Hide-G as a total label translation `hideLabel`
(comp → τ, guard preserved); the big-step relation `AltsTr` implements
Collapse/Collapse-G/Seq-Pre/Seq-Post/Seq-G with the A1/A2 generalisations
(channel labels possibly guarded; Collapse-G with τ\*). A3 is mirrored as-is
(separate Pre/Post). The paper-side fixes are filed as a manuscripts issue.

---

# Phase 3: Refinement (§5.4 thm:refinement + lem:alts-completeness)

Done 2026-06-13 (`CoreFi/Refinement.lean`), on the Alts substrate. The llts and
alts now carry **different label types** (`Λ^p` vs `AltsLabel`), so refinement is
stated on the shared Σ_c-projection `obsC : · → Option PrimEvent` (guards erased
per the §5.4.2 trace remark; computation events dropped).

- `refinement` (thm:refinement, `p ⊑_T A_p`): `altsObsTraces ⊆ llObsTraces`.
  Kernel `altsTr_to_localMTr` — each `AltsTr` big-step unfolds to an llts run
  with matching projection (per-constructor; τ̂-chains are `.comp` steps via
  `tauChain_to_localMTr`, channel labels preserved by `hideLabel_obsC`).
- `alts_completeness` (lem:alts-completeness, paper PR #21 / issue #19):
  `llObsTraces ⊆ altsObsTraces` — multi-step lift of `localTr_to_alts`.
- `refinement_trace_eq`: the two Σ_c-trace sets coincide.

Not yet done (needs Glts/interleaving): `cor:composition-refinement`.
Build green, zero sorries, standard axioms.

---

# Phase 4: Glts async fragment (§5.4.3, tab:sos-compose)

Done 2026-06-18 (`CoreFi/Glts.lean`), stacked on the Alts/Refinement work.
Global LTS ζ = |||ₚ A_p over a shared Γ; **asynchronous fragment** (G-Sync deferred).

Key realisations from the reconstruction:
- **Γ-as-view**: GlobalState stores `⟨(ρ_p,σ_p)_p, Γ⟩` (no per-PD γ); a PD's alts
  step runs on `⟨ρ_p,σ_p,Γ⟩`. Sound because γ_p = Γ|_{C_p} and steps touch only
  endpoint channels ⇒ **G-Coh by construction**, and `AltsTr` is reused verbatim.
- **One gIleave** (not three): the Send/Loss capacity split lives in the local
  rule over the view.
- **Sync needs no buffer logic here**: sync ∉ dom(Γ) (`GammaWf`) ⇒ local
  send/recv can't fire (no buffer entry) ⇒ left to deferred G-Sync. The paper's
  "sync has no local rule" becomes a consequence.
- **No G-Restart**; init runs `pd.handler` (the grammar loop), not `pd.init`.

Rules: gTau (silent alts step → global τ), gIleave (channel alts step → glabel,
guards erased). Plus globalLTS wrapper + HasTau, reachability (Cslib MTr),
GammaWf invariant.

Deferred: G-Sync + SyncSendReady/SyncRecvReady; GammaWf/G-Coh preservation (§6);
cor:composition-refinement (parameterise composition over the per-PD relation).
Build green, zero sorries, standard axioms.

---

# Phase 5: Metatheory foundation + wellness conditions (§6 def:well-typed, §5.1/§5.2, ΓBufWf)

Done 2026-06-18. The wellness conditions and invariant infrastructure; the §6
theorems stay excluded (focused proofs PR).

**WellTyped** = paper Wf1–Wf3 + by-construction structural facts, stated on
`notifiedBody`, guards `BExpr` over `(σ,γ)`. **Wf4 dropped** — its
single-recv/recv-free-body shape contradicts the drain idiom (μ-loop of
receives) central to DD-1, and is absent from the paper; DeadlockFree must derive
"stuck ⟹ blocked at recv" from Wf3 + send-always-enabled + open-system irq.
`handlerLocalProgress` dropped as a stated condition (→ DF obligation).

**Declaration** (§5.2) and **Context** (§5.1) build unchanged (region-level).

**Invariants**: ΓBufWf (capacity bound + sync∉dom) re-expressed over
`Finmap.insert`; send/loss/recv buffer-update preservation lemmas.

# Phase 6: the §6 theorems (done 2026-07-08, PR #13 — closes the re-alignment)

All four metatheory theorems rebuilt on the reconstructed layers; every module
wired into the root build; zero sorries; the key theorems depend only on the
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). As
planned, the shared entry point was the **AltsTr/LocalTr view-change inversion
lemmas** (`localTr_view_cases`, `altsSilent_view`, `altsChan_view`):

- **Preservation**: gTau preserves Γ (silent ⇒ view unchanged); gIleave
  preserves the reconciled `GammaBufWf` (domain `isSome ↔ async` + capacity)
  via the send/loss/recv buffer lemmas; `invariants_reachable`.
- **Determinism**: `local_det` — observable-label determinism via Wf3 branch
  disjointness (⊤-guard convention, event-headed branches per issue #23).
- **SubjectReduction**: the `LocalWf` bundle (closed ∧ allMuGuarded ∧
  musClosed ∧ choicesWf) preserved by every local step; `recGuarded` *derived*
  at reachable states (`recGuarded_of_closed_allMuGuarded`).
- **DeadlockFree** (per the manuscripts issue #23 decision): statement is
  *enabled global transition ∨ some PD waits on an environment channel*
  (`WaitsOnEnv`); no environment transition rule. Ingredients: `waitsOn`
  frontier offers + blocked trichotomy (canStep ∨ terminated ∨ waitsOn, with
  Wf3 exhaustiveness and Send/Loss); `HandlerShaped` runtime invariant — the
  wrapper is recGuarded-exempt, so the *shape*, not the `LocalWf` bundle, is
  what holds of a runtime process, and it yields "handler PDs never
  terminate"; `MentionsBounded` mention invariant; single-step lift to
  G-Tau/G-Ileave; Wf2 DAG argument. Drainers are handled by the trichotomy (a
  drain loop's exit is `terminated`, falling through to the receive-headed
  loop head); local progress is proved, not assumed; corollaries
  `deadlock_freedom_init` and closed-system `progress`.

`WellTyped` gained the by-construction fields `notifiedGuarded` /
`notifiedMusClosed` (grammar facts the handler-shape invariant threads).
Paper-side counterpart: manuscripts PR #24 (§4 receive-headed/receive-free
entry-point contracts, Wf3 event-headed branches, repaired DF proof).
