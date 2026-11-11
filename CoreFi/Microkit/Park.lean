import CoreFi.Metatheory.DeadlockFree

/-!
# MK-Park and MK-Wake: the glts with MicroKit's notifications

The glts lets a quiet PD step as soon as a receive at its frontier has a
value. On MicroKit a PD that has returned to the kernel steps again only when
a notification is delivered. This module adds that to the glts and shows that
no wake-up is lost: a parked PD that can step has a notification pending.

## The state

A `GlobalState`, and per PD `awake` (it runs; `false` when it has returned to
the kernel), per channel `signalled` (`false`: the receiver requests a
signal) and `pend` (MicroKit's pending notification). The names are those of
`Ring/Ends.lean`, which are sDDF's.

## The rules

| Rule | Step | What it does |
|---|---|---|
| Ileave | the glts's | for a PD that is awake; a send that goes in finds whether a signal is required, and if so sets `signalled` and raises `pend` |
| G-Sync | the glts's | the kernel's rendezvous, whatever `awake` says; both ends run on |
| **MK-Park** | `τ` | an awake PD with no step enabled returns to the kernel, and requests a signal on every channel it waits on |
| **MK-Wake** | `τ` | a parked PD with a notification pending on a channel it is the receiver of runs again; the notification is cleared |

Which PD runs next is not decided: the steps interleave freely, as in the
glts.

## Results

* `ParkTr.forget`: without the three fields, a visible step is a step of the
  glts and a `τ` step changes nothing.
* `NoLostWakeup`, `ParkTr.noLostWakeup`: the invariant, and every step keeps
  it, given `ParkWf`.
* `NoLostWakeup.wake`: so a parked PD that can step can be woken.
* `noLostWakeup_run`: along a run on which `ParkWf` holds.

## What it asks: `ParkWf`

* `ParkStable`: a parked PD is enabled only by a value arriving on a channel
  it waits on, and comes to wait on nothing new. A guard at a parking point
  that reads a buffer breaks it: the guard can turn true with nobody
  notified.
* A PD waits only on channels it is the receiver of.

Not here: the weak bisimulation with the glts, which this invariant is for;
the boot with notification state (the machine may start with every PD awake);
and the rings under this machine (`Ring/`).
-/

namespace CoreFi

open Cslib

-- ───────────────────────────────────────────────────────────────────
-- The state and the labels
-- ───────────────────────────────────────────────────────────────────

/-- The glts's configuration with MicroKit's notification state. -/
structure ParkState where
  gs : GlobalState
  /-- The PD runs; `false` when it has returned to the kernel. -/
  awake : PDId → Bool
  /-- `false`: the channel's receiver requests a signal. -/
  signalled : ChanId → Bool
  /-- MicroKit's pending notification on the channel. -/
  pend : ChanId → Bool

/-- A label of the glts, or the internal step of a park or a wake. -/
inductive ParkLabel : Type where
  | vis (α : GlobalLabel)
  | τ

instance : HasTau ParkLabel := ⟨.τ⟩

/-- The buffer of `c` holds a value. -/
def hasValue (Γ : ChanState) (c : ChanId) : Prop :=
  ∃ v q', Γ.lookup c = some (v :: q')

/-- PD `p` has no local step enabled. -/
def GlobalState.quiet (prog : Program) (gs : GlobalState) (p : PDId) : Prop :=
  ¬ canStep prog.capacity (gs.store p) gs.chan (gs.invocation prog p)

/-- PD `p` offers a receive on `c` at its frontier. -/
def GlobalState.waits (prog : Program) (gs : GlobalState) (p : PDId) (c : ChanId) : Prop :=
  waitsOn prog.capacity (gs.store p) gs.chan (gs.invocation prog p) c

/-- The configuration with other buffers. -/
def GlobalState.withChan (gs : GlobalState) (Γ : ChanState) : GlobalState :=
  { gs with chan := Γ }

-- ───────────────────────────────────────────────────────────────────
-- A send that goes in
-- ───────────────────────────────────────────────────────────────────

/-- The channel an event sends into, when there is room (Send, not Loss). -/
def sendsIn (N : ChanId → ℕ) (Γ : ChanState) : PrimEvent → Option ChanId
  | .send c _ =>
    match Γ.lookup c with
    | some q => if q.length < N c then some c else none
    | none => none
  | _ => none

/-- The signal word after a step: a send that went in has set it. -/
def signalledAfter (signalled : ChanId → Bool) : Option ChanId → ChanId → Bool
  | none => signalled
  | some c => Function.update signalled c true

/-- The pending notifications after a step: a send that went in notifies if
    a signal was required. -/
def pendAfter (signalled pend : ChanId → Bool) : Option ChanId → ChanId → Bool
  | none => pend
  | some c => if signalled c = false then Function.update pend c true else pend

theorem pendAfter_of_pend {signalled pend : ChanId → Bool} {o : Option ChanId} {c : ChanId}
    (h : pend c = true) : pendAfter signalled pend o c = true := by
  rcases o with _ | c₀
  · exact h
  · show (if signalled c₀ = false then Function.update pend c₀ true else pend) c = true
    by_cases hs : signalled c₀ = false
    · rw [if_pos hs]
      by_cases hc : c = c₀
      · subst hc; simp
      · rw [Function.update_of_ne hc]; exact h
    · rw [if_neg hs]; exact h

/-- How a local step changes the buffers, by whether it is a send that goes
    in. -/
theorem localTr_sendsIn_cases {env : FnEnv} {N : ChanId → ℕ} {s s' : LocalState} {l : LocalLabel}
    (h : LocalTr env N s l s') :
    (sendsIn N s.view l.base = none ∧
      (s'.view = s.view ∨
        ∃ c v q', s.view.lookup c = some (v :: q') ∧ s'.view = s.view.insert c q')) ∨
    (∃ c v q, sendsIn N s.view l.base = some c ∧ s.view.lookup c = some q ∧
      s'.view = s.view.insert c (q ++ [v])) := by
  induction h with
  | divStep => exact .inl ⟨rfl, .inl rfl⟩
  | evtComp => exact .inl ⟨rfl, .inl rfl⟩
  | @evtSend c e k σ γ q hq hlt =>
    exact .inr ⟨c, e.eval σ γ, q, by simp [sendsIn, LocalLabel.base, hq, hlt], hq, rfl⟩
  | @evtLoss c e k σ γ q hq hfull =>
    exact .inl ⟨by simp [sendsIn, LocalLabel.base, hq, hfull], .inl rfl⟩
  | @evtRecv c x k σ γ v q' hq => exact .inl ⟨rfl, .inr ⟨c, v, q', hq, rfl⟩⟩
  | guardT _ _ ih => rw [gmerge_base]; exact ih
  | extL _ ih => exact ih
  | extR _ ih => exact ih
  | extDefaultL _ ih => exact ih
  | extDefaultR _ ih => exact ih
  | extDefault _ _ _ ih => exact ih
  | seqStep _ ih => exact ih
  | seqTerm _ _ ih => exact ih
  | muUnfold _ ih => exact ih

/-- A send that goes in leaves a value in the buffer. -/
theorem localTr_sendsIn_hasValue {env : FnEnv} {N : ChanId → ℕ} {s s' : LocalState}
    {l : LocalLabel} {c : ChanId} (h : LocalTr env N s l s')
    (hin : sendsIn N s.view l.base = some c) : hasValue s'.view c := by
  rcases localTr_sendsIn_cases h with ⟨hnone, _⟩ | ⟨c₀, v, q, hsome, _, hview⟩
  · rw [hnone] at hin; cases hin
  · rw [hsome] at hin
    obtain rfl : c₀ = c := Option.some.inj hin
    rw [hview]
    cases q with
    | nil => exact ⟨v, [], by simp⟩
    | cons a t => exact ⟨a, t ++ [v], by simp⟩

/-- A buffer gets its first value only by a send that goes in. -/
theorem localTr_fills {env : FnEnv} {N : ChanId → ℕ} {s s' : LocalState} {l : LocalLabel}
    {c : ChanId} (h : LocalTr env N s l s') (hno : ¬ hasValue s.view c)
    (hyes : hasValue s'.view c) : sendsIn N s.view l.base = some c := by
  rcases localTr_sendsIn_cases h with ⟨_, hview | ⟨c₀, v, q', hq, hview⟩⟩ |
    ⟨c₀, v, q, hsome, _, hview⟩
  · rw [hview] at hyes; exact absurd hyes hno
  · by_cases hc : c = c₀
    · subst hc; exact absurd ⟨v, q', hq⟩ hno
    · rw [hview] at hyes
      obtain ⟨v', q'', h'⟩ := hyes
      rw [Finmap.lookup_insert_of_ne _ hc] at h'
      exact absurd ⟨v', q'', h'⟩ hno
  · by_cases hc : c = c₀
    · subst hc; exact hsome
    · rw [hview] at hyes
      obtain ⟨v', q'', h'⟩ := hyes
      rw [Finmap.lookup_insert_of_ne _ hc] at h'
      exact absurd ⟨v', q'', h'⟩ hno

-- ───────────────────────────────────────────────────────────────────
-- The rules
-- ───────────────────────────────────────────────────────────────────

/-- The glts with MicroKit's notifications. -/
inductive ParkTr (prog : Program) (env : FnEnv) : ParkState → ParkLabel → ParkState → Prop where
  /-- **Ileave**, for a PD that is awake. A send that goes in finds whether a
      signal is required (`net_require_signal`): it sets the signal word, and
      notifies if the receiver had requested one. -/
  | ileave {m : ParkState} {p : PDId} {l : LocalLabel} {sp' : LocalState}
      (hawake : m.awake p = true)
      (h : LocalTr env prog.capacity (m.gs.invocationState prog p) l sp') :
      ParkTr prog env m (.vis (liftLabel p l))
        { m with
          gs := m.gs.setLocalFrom p sp'
          signalled := signalledAfter m.signalled (sendsIn prog.capacity m.gs.chan l.base)
          pend := pendAfter m.signalled m.pend (sendsIn prog.capacity m.gs.chan l.base) }
  /-- **G-Sync**: the kernel's rendezvous, whatever `awake` says of its two
      ends. Both run on. -/
  | gSync {m : ParkState} {c : ChanId} {ch : Chan} {v : Val} {ss' sr' : LocalState}
      (hch : prog.channels.lookup c = some ch) (hkind : ch.kind = .sync)
      (hΓ : m.gs.chan.lookup c = none)
      (hne : ch.sender ≠ ch.receiver)
      (hs : SendOffer env prog.capacity (m.gs.invocationState prog ch.sender) c v ss')
      (hr : RecvOffer env prog.capacity (m.gs.invocationState prog ch.receiver) c v sr') :
      ParkTr prog env m (.vis (.sync c v))
        { m with
          gs := (m.gs.setLocalFrom ch.sender ss').setLocalFrom ch.receiver sr'
          awake := Function.update (Function.update m.awake ch.sender true) ch.receiver true }
  /-- **MK-Park.** An awake PD with no step enabled returns to the kernel,
      and requests a signal on every channel it waits on
      (`net_request_signal`). -/
  | park {m : ParkState} {p : PDId} {signalled' : ChanId → Bool}
      (hawake : m.awake p = true)
      (hquiet : m.gs.quiet prog p)
      (hreq : ∀ c, m.gs.waits prog p c → signalled' c = false)
      (hkeep : ∀ c, ¬ m.gs.waits prog p c → signalled' c = m.signalled c) :
      ParkTr prog env m .τ
        { m with awake := Function.update m.awake p false, signalled := signalled' }
  /-- **MK-Wake.** A parked PD with a notification pending on a channel it is
      the receiver of runs again; the notification is cleared. -/
  | wake {m : ParkState} {p : PDId} {c : ChanId} {ch : Chan}
      (hawake : m.awake p = false) (hpend : m.pend c = true)
      (hch : prog.channels.lookup c = some ch) (hrecv : ch.receiver = p) :
      ParkTr prog env m .τ
        { m with awake := Function.update m.awake p true, pend := Function.update m.pend c false }

/-- The machine as an LTS. -/
def parkLTS (prog : Program) (env : FnEnv) : LTS ParkState ParkLabel :=
  ⟨ParkTr prog env⟩

/-- **Forgetting the notifications.** A visible step is a step of the glts,
    and a `τ` step changes nothing of the glts's configuration. -/
theorem ParkTr.forget {prog : Program} {env : FnEnv} {m m' : ParkState} {μ : ParkLabel}
    (h : ParkTr prog env m μ m') :
    (∃ α, μ = .vis α ∧ GlobalTr prog env m.gs α m'.gs) ∨ (μ = .τ ∧ m'.gs = m.gs) := by
  cases h with
  | ileave _ h => exact .inl ⟨_, rfl, .ileave h⟩
  | gSync hch hkind hΓ hne hs hr => exact .inl ⟨_, rfl, .gSync hch hkind hΓ hne hs hr⟩
  | park => exact .inr ⟨rfl, rfl⟩
  | wake => exact .inr ⟨rfl, rfl⟩

-- ───────────────────────────────────────────────────────────────────
-- What the machine asks of a configuration
-- ───────────────────────────────────────────────────────────────────

/-- **Park-stable.** With `p`'s process and store as they are and any other
    buffers `Γ'`: a quiet `p` is enabled only by a value arriving on a channel
    it waits on, and while quiet it comes to wait on nothing new. -/
def ParkStable (prog : Program) (gs : GlobalState) (p : PDId) : Prop :=
  ∀ Γ', gs.quiet prog p →
    (¬ (gs.withChan Γ').quiet prog p →
      ∃ c, gs.waits prog p c ∧ ¬ hasValue gs.chan c ∧ hasValue Γ' c) ∧
    ((gs.withChan Γ').quiet prog p →
      ∀ c, (gs.withChan Γ').waits prog p c → gs.waits prog p c)

/-- What the machine asks of a configuration: its parked PDs are park-stable
    and wait only on channels they are the receivers of. -/
structure ParkWf (prog : Program) (m : ParkState) : Prop where
  stable : ∀ p, m.awake p = false → ParkStable prog m.gs p
  receives : ∀ p c, m.awake p = false → m.gs.waits prog p c →
    ∃ ch, prog.channels.lookup c = some ch ∧ ch.receiver = p

/-- The invocation reads `p`'s process and store, and the buffers. -/
theorem GlobalState.invocation_congr {prog : Program} {gs gs' : GlobalState} {p : PDId}
    (hp : gs'.proc p = gs.proc p) (hs : gs'.store p = gs.store p) (hc : gs'.chan = gs.chan) :
    gs'.invocation prog p = gs.invocation prog p := by
  by_cases ht : terminated prog.capacity (gs.store p) gs.chan (gs.proc p)
  · have ht' : terminated prog.capacity (gs'.store p) gs'.chan (gs'.proc p) := by
      rw [hp, hs, hc]; exact ht
    rw [gs.invocation_of_terminated ht, gs'.invocation_of_terminated ht']
  · have ht' : ¬ terminated prog.capacity (gs'.store p) gs'.chan (gs'.proc p) := by
      rw [hp, hs, hc]; exact ht
    rw [gs.invocation_of_not_terminated ht, gs'.invocation_of_not_terminated ht', hp]

/-- `quiet` reads `p`'s process and store, and the buffers. -/
theorem GlobalState.quiet_congr {prog : Program} {gs gs' : GlobalState} {p : PDId}
    (hp : gs'.proc p = gs.proc p) (hs : gs'.store p = gs.store p) (hc : gs'.chan = gs.chan) :
    gs'.quiet prog p ↔ gs.quiet prog p := by
  unfold GlobalState.quiet
  rw [GlobalState.invocation_congr hp hs hc, hs, hc]

/-- `waits` reads `p`'s process and store, and the buffers. -/
theorem GlobalState.waits_congr {prog : Program} {gs gs' : GlobalState} {p : PDId} {c : ChanId}
    (hp : gs'.proc p = gs.proc p) (hs : gs'.store p = gs.store p) (hc : gs'.chan = gs.chan) :
    gs'.waits prog p c ↔ gs.waits prog p c := by
  unfold GlobalState.waits
  rw [GlobalState.invocation_congr hp hs hc, hs, hc]

theorem GlobalState.setLocalFrom_store_ne (gs : GlobalState) {p q : PDId}
    (sp' : LocalState) (hqp : q ≠ p) : (gs.setLocalFrom p sp').store q = gs.store q := by
  simp [GlobalState.setLocalFrom, hqp]

-- ───────────────────────────────────────────────────────────────────
-- No lost wake-up
-- ───────────────────────────────────────────────────────────────────

/-- **No lost wake-up.** A parked PD has a notification pending on a channel
    it is the receiver of, or it is quiet and its request stands on every
    channel it waits on. -/
def NoLostWakeup (prog : Program) (m : ParkState) : Prop :=
  ∀ p, m.awake p = false →
    (∃ c ch, m.pend c = true ∧ prog.channels.lookup c = some ch ∧ ch.receiver = p) ∨
    (m.gs.quiet prog p ∧ ∀ c, m.gs.waits prog p c → m.signalled c = false)

/-- With every PD awake there is nothing to show. -/
theorem NoLostWakeup.of_awake {prog : Program} {m : ParkState} (h : ∀ p, m.awake p = true) :
    NoLostWakeup prog m := by
  intro p hp
  rw [h p] at hp
  cases hp

/-- **A parked PD that can step can be woken.** -/
theorem NoLostWakeup.wake {prog : Program} {env : FnEnv} {m : ParkState} {p : PDId}
    (inv : NoLostWakeup prog m) (hpark : m.awake p = false) (hcan : ¬ m.gs.quiet prog p) :
    ∃ m', ParkTr prog env m .τ m' ∧ m'.awake p = true ∧ m'.gs = m.gs := by
  rcases inv p hpark with ⟨c, ch, hpend, hch, hrecv⟩ | ⟨hq, _⟩
  · exact ⟨_, .wake hpark hpend hch hrecv, by simp, rfl⟩
  · exact absurd hq hcan

/-- **Every step keeps the invariant.** -/
theorem ParkTr.noLostWakeup {prog : Program} {env : FnEnv} {m m' : ParkState} {μ : ParkLabel}
    (h : ParkTr prog env m μ m') (hwf : ParkWf prog m) (inv : NoLostWakeup prog m) :
    NoLostWakeup prog m' := by
  cases h with
  | @ileave p₀ l sp' hawake hstep =>
    intro p hp
    have hp' : m.awake p = false := hp
    have hne : p ≠ p₀ := by rintro rfl; rw [hawake] at hp'; cases hp'
    -- `p`'s process and store are as they were; the buffers are the step's.
    have hq : ∀ {gs₁ : GlobalState}, gs₁ = m.gs.setLocalFrom p₀ sp' →
        (gs₁.quiet prog p ↔ (m.gs.withChan sp'.view).quiet prog p) := by
      rintro _ rfl
      exact GlobalState.quiet_congr (by rw [GlobalState.setLocalFrom_proc_ne _ _ hne]; rfl)
        (by rw [GlobalState.setLocalFrom_store_ne _ _ hne]; rfl) rfl
    have hw : ∀ c, (m.gs.setLocalFrom p₀ sp').waits prog p c ↔
        (m.gs.withChan sp'.view).waits prog p c := fun c =>
      GlobalState.waits_congr (by rw [GlobalState.setLocalFrom_proc_ne _ _ hne]; rfl)
        (by rw [GlobalState.setLocalFrom_store_ne _ _ hne]; rfl) rfl
    rcases inv p hp' with ⟨c, ch, hpend, hch, hrecv⟩ | ⟨hquiet, hsig⟩
    · exact .inl ⟨c, ch, pendAfter_of_pend hpend, hch, hrecv⟩
    · obtain ⟨hen, hkeep⟩ := hwf.stable p hp' sp'.view hquiet
      by_cases hq' : (m.gs.withChan sp'.view).quiet prog p
      · -- Still quiet: it waits on nothing new, and no request of its was claimed.
        refine .inr ⟨(hq rfl).mpr hq', fun c hc => ?_⟩
        have hc' := (hw c).mp hc
        have hold := hsig c (hkeep hq' c hc')
        show signalledAfter m.signalled (sendsIn prog.capacity m.gs.chan l.base) c = false
        rcases hin : sendsIn prog.capacity m.gs.chan l.base with _ | c₀
        · exact hold
        · by_cases hcc : c = c₀
          · subst hcc
            have hval : hasValue sp'.view c := localTr_sendsIn_hasValue hstep hin
            exact absurd (canStep_of_waitsOn _ c hc' hval) hq'
          · show Function.update m.signalled c₀ true c = false
            rw [Function.update_of_ne hcc]; exact hold
      · -- Enabled: by a value on a channel it waits on, whose request the send claimed.
        obtain ⟨c, hc, hno, hyes⟩ := hen hq'
        obtain ⟨ch, hch, hrecv⟩ := hwf.receives p c hp' hc
        have hin : sendsIn prog.capacity m.gs.chan l.base = some c := localTr_fills hstep hno hyes
        refine .inl ⟨c, ch, ?_, hch, hrecv⟩
        show pendAfter m.signalled m.pend (sendsIn prog.capacity m.gs.chan l.base) c = true
        rw [hin]
        show (if m.signalled c = false then Function.update m.pend c true else m.pend) c = true
        rw [if_pos (hsig c hc)]; simp
  | @gSync c ch v ss' sr' hch hkind hΓ hne hs hr =>
    intro p hp
    have hpr : p ≠ ch.receiver := by
      rintro rfl
      simp at hp
    have hps : p ≠ ch.sender := by
      rintro rfl
      simp [Function.update_of_ne hne] at hp
    have hp' : m.awake p = false := by
      simpa [Function.update_of_ne hpr, Function.update_of_ne hps] using hp
    have hchan : sr'.view = m.gs.chan := RecvOffer.view_eq hr
    have hproc : ((m.gs.setLocalFrom ch.sender ss').setLocalFrom ch.receiver sr').proc p =
        m.gs.proc p := by
      rw [GlobalState.setLocalFrom_proc_ne _ _ hpr, GlobalState.setLocalFrom_proc_ne _ _ hps]
    have hstore : ((m.gs.setLocalFrom ch.sender ss').setLocalFrom ch.receiver sr').store p =
        m.gs.store p := by
      rw [GlobalState.setLocalFrom_store_ne _ _ hpr, GlobalState.setLocalFrom_store_ne _ _ hps]
    rcases inv p hp' with hpend | ⟨hquiet, hsig⟩
    · exact .inl hpend
    · exact .inr ⟨(GlobalState.quiet_congr hproc hstore hchan).mpr hquiet, fun c' hc' =>
        hsig c' ((GlobalState.waits_congr hproc hstore hchan).mp hc')⟩
  | @park p₀ signalled' hawake hquiet hreq hkeep =>
    intro p hp
    by_cases hpp : p = p₀
    · subst hpp
      exact .inr ⟨hquiet, hreq⟩
    · have hp' : m.awake p = false := by simpa [Function.update_of_ne hpp] using hp
      rcases inv p hp' with hpend | ⟨hq, hsig⟩
      · exact .inl hpend
      · refine .inr ⟨hq, fun c hc => ?_⟩
        by_cases hc₀ : m.gs.waits prog p₀ c
        · exact hreq c hc₀
        · exact (hkeep c hc₀).trans (hsig c hc)
  | @wake p₀ c₀ ch₀ hawake hpend hch hrecv =>
    intro p hp
    have hpp : p ≠ p₀ := by
      rintro rfl
      simp at hp
    have hp' : m.awake p = false := by simpa [Function.update_of_ne hpp] using hp
    rcases inv p hp' with ⟨c, ch, hpc, hchc, hrc⟩ | hright
    · have hcc : c ≠ c₀ := by
        rintro rfl
        rw [hch] at hchc
        obtain rfl := Option.some.inj hchc
        exact hpp (hrc.symm.trans hrecv)
      exact .inl ⟨c, ch, by simpa [Function.update_of_ne hcc] using hpc, hchc, hrc⟩
    · exact .inr hright

/-- **No lost wake-up along a run**, on which `ParkWf` holds: `P` is any
    property the steps keep that gives it. -/
theorem noLostWakeup_run {prog : Program} {env : FnEnv} {P : ParkState → Prop}
    (hstep : ∀ m μ m', P m → ParkTr prog env m μ m' → P m')
    (hwf : ∀ m, P m → ParkWf prog m) {m₀ m : ParkState} {μs : List ParkLabel}
    (hrun : (parkLTS prog env).MTr m₀ μs m) (h₀ : P m₀) (inv₀ : NoLostWakeup prog m₀) :
    NoLostWakeup prog m := by
  induction hrun with
  | refl => exact inv₀
  | stepL htr _ ih =>
    exact ih (hstep _ _ _ h₀ htr) (ParkTr.noLostWakeup htr (hwf _ h₀) inv₀)

-- ───────────────────────────────────────────────────────────────────
-- `ParkWf` is met
-- ───────────────────────────────────────────────────────────────────

/-- A choice of unguarded receives: a notified head with no guard and no
    `default`. -/
def recvChoice : Proc → Prop
  | .evtPfx (.recv _ _) _ => True
  | .extChoice ρ₁ ρ₂ => recvChoice ρ₁ ∧ recvChoice ρ₂
  | _ => False

/-- A choice of unguarded receives can step exactly when a channel it waits
    on has a value. -/
theorem recvChoice_canStep_iff {N : ChanId → ℕ} {σ : LocalStore} {γ : ChanView} :
    ∀ ρ : Proc, recvChoice ρ → (canStep N σ γ ρ ↔ ∃ c, waitsOn N σ γ ρ c ∧ hasValue γ c)
  | .evtPfx (.recv c' x) k, _ => by simp [canStep, waitsOn, hasValue]
  | .extChoice ρ₁ ρ₂, h => by
    simp only [canStep, waitsOn]
    rw [recvChoice_canStep_iff ρ₁ h.1, recvChoice_canStep_iff ρ₂ h.2]
    constructor
    · rintro (⟨c, hw, hv⟩ | ⟨c, hw, hv⟩)
      · exact ⟨c, .inl hw, hv⟩
      · exact ⟨c, .inr hw, hv⟩
    · rintro ⟨c, hw | hw, hv⟩
      · exact .inl ⟨c, hw, hv⟩
      · exact .inr ⟨c, hw, hv⟩
  | .skip, h | .div, h | .rvar _, h | .seq _ _, h | .guard _ _, h | .mu _ _, h
  | .extChoiceDefault _ _ _, h | .evtPfx (.comp _ _) _, h | .evtPfx (.send _ _) _, h => h.elim

/-- What a choice of unguarded receives waits on does not depend on the store
    or the buffers. -/
theorem recvChoice_waitsOn_iff {N : ChanId → ℕ} {σ σ' : LocalStore} {γ γ' : ChanView} :
    ∀ ρ : Proc, recvChoice ρ → ∀ c, (waitsOn N σ γ ρ c ↔ waitsOn N σ' γ' ρ c)
  | .evtPfx (.recv c' x) k, _, c => by simp [waitsOn]
  | .extChoice ρ₁ ρ₂, h, c => by
    simp only [waitsOn]
    rw [recvChoice_waitsOn_iff ρ₁ h.1 c, recvChoice_waitsOn_iff ρ₂ h.2 c]
  | .skip, h, _ | .div, h, _ | .rvar _, h, _ | .seq _ _, h, _ | .guard _ _, h, _
  | .mu _ _, h, _ | .extChoiceDefault _ _ _, h, _ | .evtPfx (.comp _ _) _, h, _
  | .evtPfx (.send _ _) _, h, _ => h.elim

/-- **`ParkStable` at the head.** A PD whose invocation has ended, parked at
    a body that is a choice of unguarded receives, is park-stable. -/
theorem parkStable_of_skip {prog : Program} {gs : GlobalState} {p : PDId}
    (hproc : gs.proc p = .skip) (hbody : recvChoice (bodyOf prog p)) : ParkStable prog gs p := by
  have hinv : ∀ Γ, (gs.withChan Γ).invocation prog p = bodyOf prog p := fun Γ =>
    GlobalState.invocation_of_terminated (by
      show terminated prog.capacity (gs.store p) Γ (gs.proc p)
      rw [hproc]; trivial)
  have hinv₀ : gs.invocation prog p = bodyOf prog p :=
    GlobalState.invocation_of_terminated (by rw [hproc]; trivial)
  intro Γ' hquiet
  have hq : ¬ canStep prog.capacity (gs.store p) gs.chan (bodyOf prog p) := by
    have := hquiet
    unfold GlobalState.quiet at this
    rwa [hinv₀] at this
  constructor
  · intro hnq
    have hcan : canStep prog.capacity (gs.store p) Γ' (bodyOf prog p) := by
      by_contra hno
      apply hnq
      show ¬ canStep prog.capacity (gs.store p) Γ' ((gs.withChan Γ').invocation prog p)
      rwa [hinv Γ']
    obtain ⟨c, hw, hv⟩ := (recvChoice_canStep_iff _ hbody).mp hcan
    have hw₀ : waitsOn prog.capacity (gs.store p) gs.chan (bodyOf prog p) c :=
      (recvChoice_waitsOn_iff _ hbody c).mp hw
    refine ⟨c, ?_, fun hv₀ => hq ((recvChoice_canStep_iff _ hbody).mpr ⟨c, hw₀, hv₀⟩), hv⟩
    show waitsOn prog.capacity (gs.store p) gs.chan (gs.invocation prog p) c
    rwa [hinv₀]
  · intro _ c hw
    have hw' : waitsOn prog.capacity (gs.store p) Γ' (bodyOf prog p) c := by
      have : waitsOn prog.capacity (gs.store p) Γ' ((gs.withChan Γ').invocation prog p) c := hw
      rwa [hinv Γ'] at this
    show waitsOn prog.capacity (gs.store p) gs.chan (gs.invocation prog p) c
    rw [hinv₀]
    exact (recvChoice_waitsOn_iff _ hbody c).mp hw'

/-- **A declared PD waits only on channels it is the receiver of**, in a
    well-formed system (`ChanUsageWf`, through the mentions' bound). -/
theorem waits_receiver {prog : Program} {gs : GlobalState} {p : PDId} {c : ChanId}
    (hwf : WellFormed prog) (hdf : DFInv prog gs) (hp : p ∈ prog.pds)
    (hw : gs.waits prog p c) : ∃ ch, prog.channels.lookup c = some ch ∧ ch.receiver = p := by
  have hb := (hdf.invocation_mentionsBounded hp).2 c (waitsOn_mentionsRecv _ c hw)
  obtain ⟨pd, hpd⟩ := exists_orchestration_of_mem_pds hp
  rw [bodyOf_eq hpd] at hb
  exact (hwf.chanUsage p pd hpd).2 c hb

end CoreFi
