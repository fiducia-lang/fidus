module

public import CoreFi.Glts

/-!
# MicroKit's notifications

A send on an async channel puts its value in the channel's buffer. Whether it
also notifies the receiver (`microkit_notify`) is the receiver's choice: it
requests a signal before it returns to the kernel, as fic's runtime ring
does. Per channel, the park machine (`Scheduler.lean`) holds:

* `signalled`: the signal word, `false` when the receiver requests a signal.
  The names are those of `Ring/Ends.lean`, which are sDDF's.
* `pend`: MicroKit's pending notification on the channel.

A send that goes in on `c` (`sendsIn`: Send, not Loss) sets the signal word
(`signalledAfter`), and notifies if a signal was requested (`pendAfter`).
The kernel delivers a pending notification by invoking the receiver's
`notified`: that is MK-Wake, and the request is made at MK-Park, both rules
of the park machine.

What a local step does to the buffers, by whether it is a send that goes in
(`localTr_sendsIn_cases`): such a send leaves a value
(`localTr_sendsIn_hasValue`), and only such a send gives an empty buffer a
value (`localTr_fills`).
-/

@[expose] public section

namespace CoreFi

/-- The buffer of `c` holds a value. -/
def hasValue (Γ : ChanState) (c : ChanId) : Prop :=
  ∃ v q', Γ.lookup c = some (v :: q')

/-- The buffer of `c` holds a value, as a Boolean. -/
def chanReady (Γ : ChanState) (c : ChanId) : Bool :=
  match Γ.lookup c with
  | some (_ :: _) => true
  | _ => false

/-- `chanReady` decides `hasValue`. -/
theorem chanReady_iff {Γ : ChanState} {c : ChanId} : chanReady Γ c = true ↔ hasValue Γ c := by
  unfold chanReady hasValue
  rcases Γ.lookup c with _ | (_ | ⟨v, q⟩) <;> simp

/-- The channel an event sends into, when there is room (Send, not Loss). -/
def sendsIn (N : ChanId → ℕ) (Γ : ChanState) : PrimEvent → Option ChanId
  | .send c _ =>
    match Γ.lookup c with
    | some q => if q.length < N c then some c else none
    | none => none
  | _ => none

/-- The signal word after a step: a send that went in on `c` has set it
    (`net_require_signal`, `net_cancel_signal`). -/
def signalledAfter (signalled : ChanId → Bool) (sent : Option ChanId) (c : ChanId) : Bool :=
  signalled c || decide (sent = some c)

/-- The pending notifications after a step: a send that went in on `c`
    notifies if a signal was requested. -/
def pendAfter (signalled pend : ChanId → Bool) (sent : Option ChanId) (c : ChanId) : Bool :=
  pend c || (decide (sent = some c) && !signalled c)

-- ───────────────────────────────────────────────────────────────────
-- A local step and the buffers
-- ───────────────────────────────────────────────────────────────────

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
  | extL _ ih | extR _ ih | extDefaultL _ ih | extDefaultR _ ih | extDefault _ _ _ ih
  | seqStep _ ih | seqTerm _ _ ih | muUnfold _ ih => exact ih

/-- A send that goes in leaves a value in the buffer. -/
theorem localTr_sendsIn_hasValue {env : FnEnv} {N : ChanId → ℕ} {s s' : LocalState}
    {l : LocalLabel} {c : ChanId} (h : LocalTr env N s l s')
    (hin : sendsIn N s.view l.base = some c) : hasValue s'.view c := by
  rcases localTr_sendsIn_cases h with ⟨hnone, _⟩ | ⟨c₀, v, q, hsome, _, hview⟩
  · rw [hnone] at hin; cases hin
  · obtain rfl : c₀ = c := Option.some.inj (hsome.symm.trans hin)
    rw [hview]
    cases q <;> simp [hasValue]

/-- A buffer gets its first value only by a send that goes in. -/
theorem localTr_fills {env : FnEnv} {N : ChanId → ℕ} {s s' : LocalState} {l : LocalLabel}
    {c : ChanId} (h : LocalTr env N s l s') (hno : ¬ hasValue s.view c)
    (hyes : hasValue s'.view c) : sendsIn N s.view l.base = some c := by
  have keep : ∀ {c₀ : ChanId} {q : List Val}, c ≠ c₀ → s'.view = s.view.insert c₀ q → False :=
    fun hc hview => by
      rw [hview] at hyes
      obtain ⟨v, q', h'⟩ := hyes
      exact hno ⟨v, q', by rwa [Finmap.lookup_insert_of_ne _ hc] at h'⟩
  rcases localTr_sendsIn_cases h with ⟨_, hview | ⟨c₀, v, q', hq, hview⟩⟩ |
    ⟨c₀, v, q, hsome, _, hview⟩
  · rw [hview] at hyes; exact absurd hyes hno
  · by_cases hc : c = c₀
    · subst hc; exact absurd ⟨v, q', hq⟩ hno
    · exact (keep hc hview).elim
  · by_cases hc : c = c₀
    · subst hc; exact hsome
    · exact (keep hc hview).elim

end CoreFi
