import CoreFi.AltsGlts
import CoreFi.Invariants
import CoreFi.Refinement

/-!
# Preservation (thm:preservation)

Every global transition preserves the channel-buffer invariant `GammaBufWf`.

The proof rests on **view-change inversion** (`localTr_view_cases`):
characterising how a local step transforms the channel-buffer view. A
computation step leaves the view unchanged; a channel step is a send
(`insert (q ++ [v])` with room), a loss (unchanged), or a recv (`insert q'`).
`Ileave` writes the resulting view back as `Γ`, so the `Invariants` buffer
lemmas apply directly; `G-Sync` is bufferless and leaves `Γ` untouched.

The same theorem over the alts-composed glts (`AltsGlobalTr`) is kept as
`alts_preservation`: the alts big-step rules compose the local view changes
through τ-chains that preserve the view.
-/

namespace CoreFi

open Cslib

-- ── Label algebra ────────────────────────────────────────────────────

theorem not_silent_chan {lab : AltsLabel} (hsil : lab.silent) (hchan : lab.isChan) :
    False := by
  cases lab <;> simp_all [AltsLabel.silent, AltsLabel.isChan]

theorem agmerge_isChan {b : BExpr} {lab : AltsLabel} (h : lab.isChan) :
    (agmerge b lab).isChan := by
  cases lab with
  | tau => simp [AltsLabel.isChan] at h
  | gtau _ => simp [AltsLabel.isChan] at h
  | ev ℓ => cases ℓ <;> simp_all [agmerge, AltsLabel.isChan]
  | gev b' ℓ => cases ℓ <;> simp_all [agmerge, AltsLabel.isChan]

/-- A `gtau`-producing hidden label is backed by a computation event. -/
theorem hideLabel_gtau_comp {b : BExpr} {l : LocalLabel}
    (h : AltsLabel.gtau b = hideLabel l) : ∃ a, l.base = .comp a := by
  rcases l with ℓ | ⟨b', ℓ⟩ <;> rcases ℓ with a | c | c <;>
    simp_all [hideLabel, LocalLabel.base]

-- ── LocalTr view-change inversion ────────────────────────────────────

variable {env : FnEnv} {N : ChanId → ℕ}

/-- A computation-labelled local step leaves the channel view unchanged. -/
theorem localTr_comp_view {s l s'} (h : LocalTr env N s l s') :
    (∃ a, l.base = .comp a) → s'.view = s.view := by
  induction h with
  | divStep => intro _; rfl
  | evtComp => intro _; rfl
  | evtSend => intro hc; obtain ⟨a, ha⟩ := hc; simp [LocalLabel.base] at ha
  | evtLoss => intro hc; obtain ⟨a, ha⟩ := hc; simp [LocalLabel.base] at ha
  | evtRecv => intro hc; obtain ⟨a, ha⟩ := hc; simp [LocalLabel.base] at ha
  | guardT _ _ ih => intro hc; exact ih (by rw [gmerge_base] at hc; exact hc)
  | extL _ ih => intro hc; exact ih hc
  | extR _ ih => intro hc; exact ih hc
  | extDefaultL _ ih => intro hc; exact ih hc
  | extDefaultR _ ih => intro hc; exact ih hc
  | extDefault _ _ _ ih => intro hc; exact ih hc
  | seqStep _ ih => intro hc; exact ih hc
  | seqTerm _ _ ih => intro hc; exact ih hc
  | muUnfold _ ih => intro hc; exact ih hc

/-- The three ways a local step changes the channel view: unchanged (computation
    or loss), a bounded send-`insert`, or a recv-`insert` of the tail. -/
theorem localTr_view_cases {s l s'} (h : LocalTr env N s l s') :
    s'.view = s.view
    ∨ (∃ c v q, s.view.lookup c = some q ∧ q.length < N c ∧
        s'.view = s.view.insert c (q ++ [v]))
    ∨ (∃ c v q', s.view.lookup c = some (v :: q') ∧ s'.view = s.view.insert c q') := by
  induction h with
  | divStep => exact Or.inl rfl
  | evtComp => exact Or.inl rfl
  | @evtSend c e k σ γ q hq hlt => exact Or.inr (Or.inl ⟨c, e.eval σ γ, q, hq, hlt, rfl⟩)
  | evtLoss => exact Or.inl rfl
  | @evtRecv c x k σ γ v q' hq => exact Or.inr (Or.inr ⟨c, v, q', hq, rfl⟩)
  | guardT _ _ ih => exact ih
  | extL _ ih => exact ih
  | extR _ ih => exact ih
  | extDefaultL _ ih => exact ih
  | extDefaultR _ ih => exact ih
  | extDefault _ _ _ ih => exact ih
  | seqStep _ ih => exact ih
  | seqTerm _ _ ih => exact ih
  | muUnfold _ ih => exact ih

-- ── τ-chains preserve the view ───────────────────────────────────────

theorem tauStep_view {s s'} (h : TauStep env N s s') : s'.view = s.view := by
  obtain ⟨a, hstep⟩ := tauStep_to_localTr h
  exact localTr_comp_view hstep ⟨a, rfl⟩

theorem tauChain_view {s s'} (h : Relation.ReflTransGen (TauStep env N) s s') :
    s'.view = s.view := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => rw [tauStep_view hbc]; exact ih

-- ── Alts view-change lifting ─────────────────────────────────────────

/-- A silent alts step (`τ̂` / `[b]τ̂`) leaves the channel view unchanged. -/
theorem altsSilent_view {s lab s'} (h : AltsTr env N s lab s') (hsil : lab.silent) :
    s'.view = s.view := by
  cases h with
  | collapse chain => exact tauChain_view chain.to_reflTransGen
  | collapseG head chain =>
      obtain ⟨l, hl, heq⟩ := head
      rw [tauChain_view chain, localTr_comp_view hl (hideLabel_gtau_comp heq)]
  | seqPre _ _ hchan => exact (not_silent_chan hsil hchan).elim
  | seqG _ _ _ hchan => exact (not_silent_chan hsil (agmerge_isChan hchan)).elim

/-- A channel alts step changes the view by loss (unchanged), a bounded send, or
    a recv — the same three cases as the underlying local step. -/
theorem altsChan_view {s lab s'} (h : AltsTr env N s lab s') (hchan : lab.isChan) :
    s'.view = s.view
    ∨ (∃ c v q, s.view.lookup c = some q ∧ q.length < N c ∧
        s'.view = s.view.insert c (q ++ [v]))
    ∨ (∃ c v q', s.view.lookup c = some (v :: q') ∧ s'.view = s.view.insert c q') := by
  cases h with
  | collapse _ => exact (not_silent_chan (by simp [AltsLabel.silent]) hchan).elim
  | collapseG _ _ => exact (not_silent_chan (by simp [AltsLabel.silent]) hchan).elim
  | seqPre chain step _ =>
      obtain ⟨l, hl, _⟩ := step
      have hpre := tauChain_view (chain.mono fun _ _ h => h.1)
      have hc := localTr_view_cases hl
      rw [hpre] at hc; exact hc
  | seqG head _ step _ =>
      obtain ⟨lh, hlh, heqh⟩ := head
      have hpre := localTr_comp_view hlh (hideLabel_gtau_comp heqh)
      obtain ⟨l, hl, _⟩ := step
      have hc := localTr_view_cases hl
      rw [hpre] at hc; exact hc

-- ── Preservation over the direct composition ─────────────────────────

/-- **thm:preservation**: `GammaBufWf` is preserved by every global transition.
    `Ileave` writes back the stepping PD's result view, which differs from `Γ`
    by at most one bounded send or one recv on a buffered channel; `G-Sync`
    leaves `Γ` unchanged. -/
theorem preservation {prog : Program} {env : FnEnv} {gs gs' : GlobalState} {α : GlobalLabel}
    (hinv : Invariants prog prog.capacity gs)
    (htr  : GlobalTr prog env gs α gs') :
    Invariants prog prog.capacity gs' := by
  cases htr with
  | @ileave p l sp' gs h =>
      refine ⟨?_⟩
      show GammaBufWf prog prog.capacity (gs.setLocalFrom p sp').chan
      rw [show (gs.setLocalFrom p sp').chan = sp'.view from rfl]
      rcases localTr_view_cases h with heq | ⟨c, v, q, hlk, hroom, hins⟩ | ⟨c, v, q', hlk, hins⟩
      · rw [heq]; exact hinv.gamWf
      · rw [hins]; exact gammaBufWf_send hinv.gamWf hlk hroom
      · rw [hins]; exact gammaBufWf_recv hinv.gamWf hlk
  | @gSync c ch v ss' sr' gs hch hkind hΓ hne hs hr =>
      refine ⟨?_⟩
      show GammaBufWf prog prog.capacity
        (((gs.setLocalFrom ch.sender ss').setLocalFrom ch.receiver sr').chan)
      rw [show ((gs.setLocalFrom ch.sender ss').setLocalFrom ch.receiver sr').chan
            = sr'.view from rfl, hr.view_eq]
      exact hinv.gamWf

/-- All reachable configurations satisfy the invariant. -/
theorem invariants_reachable {prog : Program} {env : FnEnv} {gs₀ gs : GlobalState}
    (hinv₀  : Invariants prog prog.capacity gs₀)
    (hreach : Reachable prog env gs₀ gs) :
    Invariants prog prog.capacity gs := by
  obtain ⟨μs, hsteps⟩ := hreach
  revert hinv₀
  induction hsteps with
  | refl => exact id
  | stepL hstep _ ih => exact fun h => ih (preservation h hstep)

-- ── Preservation over the alts composition ───────────────────────────

/-- `thm:preservation` over the alts-composed glts (`AltsGlobalTr`). -/
theorem alts_preservation {prog : Program} {env : FnEnv} {gs gs' : GlobalState} {α : GlobalLabel}
    (hinv : Invariants prog prog.capacity gs)
    (htr  : AltsGlobalTr prog env gs α gs') :
    Invariants prog prog.capacity gs' := by
  cases htr with
  | @gTau p lab sp' gs hsil h =>
      refine ⟨?_⟩
      have hv : sp'.view = gs.chan := altsSilent_view h hsil
      show GammaBufWf prog prog.capacity (gs.setLocalFrom p sp').chan
      rw [show (gs.setLocalFrom p sp').chan = sp'.view from rfl, hv]
      exact hinv.gamWf
  | @gIleave p lab sp' gs hchan h =>
      refine ⟨?_⟩
      show GammaBufWf prog prog.capacity (gs.setLocalFrom p sp').chan
      rw [show (gs.setLocalFrom p sp').chan = sp'.view from rfl]
      rcases altsChan_view h hchan with heq | ⟨c, v, q, hlk, hroom, hins⟩ | ⟨c, v, q', hlk, hins⟩
      · rw [heq]; exact hinv.gamWf
      · rw [hins]; exact gammaBufWf_send hinv.gamWf hlk hroom
      · rw [hins]; exact gammaBufWf_recv hinv.gamWf hlk
  | @gSync c ch v ss' sr' gs hch hkind hΓ hne hs hr =>
      -- G-Sync is bufferless: both offers preserve the view, so Γ is
      -- unchanged and the invariant transports directly.
      refine ⟨?_⟩
      show GammaBufWf prog prog.capacity
        (((gs.setLocalFrom ch.sender ss').setLocalFrom ch.receiver sr').chan)
      rw [show ((gs.setLocalFrom ch.sender ss').setLocalFrom ch.receiver sr').chan
            = sr'.view from rfl, hr.view_eq]
      exact hinv.gamWf

/-- All `AltsReachable` configurations satisfy the invariant. -/
theorem alts_invariants_reachable {prog : Program} {env : FnEnv} {gs₀ gs : GlobalState}
    (hinv₀  : Invariants prog prog.capacity gs₀)
    (hreach : AltsReachable prog env gs₀ gs) :
    Invariants prog prog.capacity gs := by
  obtain ⟨μs, hsteps⟩ := hreach
  revert hinv₀
  induction hsteps with
  | refl => exact id
  | stepL hstep _ ih => exact fun h => ih (alts_preservation h hstep)

end CoreFi
