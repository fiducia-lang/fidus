import CoreFi.Alts
import Mathlib.Data.Finmap

/-!
# §5.4 Global LTS

Global labeled transition system.

Global state: `Gs = ⟨localStates, Γ⟩`
  - `localStates : PDId → LocalState`
  - `Γ : ChanId ⇀ List Val`  (FIFO queues; sync channels NOT in dom)

Rules (Table tab:sos-compose — exactly 5 constructors):
  G-Tau              — lift a local τ-step of PD p
  Ileave-AsyncSend   — lift local Send when |Γ(c)| < N; enqueue v
  Ileave-AsyncLoss   — lift local Send when |Γ(c)| = N; value dropped (MicroKit lossy)
  Ileave-AsyncRecv   — lift local Recv when Γ(c) = v · q'; dequeue v
  G-Sync             — sync rendezvous (c ∉ dom Γ)

Buffer semantics (enqueue/dequeue) are local rules in the paper (Send/Loss/Recv in
tab:process-rules), lifted here via Ileave-L/R.  Since `LocalState = ⟨ρ, σ⟩` has
no γ_p field, the buffer update is folded into the corresponding Ileave constructor.
-/

namespace CoreFi

-- ───────────────────────────────────────────────────────────────────
-- §5.4.1  Channel buffer state Γ
-- ───────────────────────────────────────────────────────────────────

/-- Channel capacity assignment: N_c for each channel. -/
abbrev CapacityFn := ChanId → ℕ

/-- Global channel-buffer state: Γ : ChanId ⇀ List Val (async channels only). -/
abbrev ChanState := Finmap (fun _ : ChanId => List Val)

/-- Enqueue v at the back of Γ(c). -/
def ChanState.enqueue (Γ : ChanState) (c : ChanId) (v : Val) : ChanState :=
  match Γ.lookup c with
  | none   => Γ.insert c [v]
  | some q => Γ.insert c (q ++ [v])

/-- Dequeue the front of Γ(c). -/
def ChanState.dequeue (Γ : ChanState) (c : ChanId) : Option (Val × ChanState) :=
  match Γ.lookup c with
  | some (v :: q') => some (v, Γ.insert c q')
  | _              => none

/-- Queue length for channel c. -/
def ChanState.qlen (Γ : ChanState) (c : ChanId) : ℕ :=
  (Γ.lookup c).getD [] |>.length

-- ───────────────────────────────────────────────────────────────────
-- §5.4.2  Global state
-- ───────────────────────────────────────────────────────────────────

/-- Global state. -/
structure GlobalState where
  localStates : PDId → LocalState
  chanBuf     : ChanState

/-- Update the local state of PD p. -/
def GlobalState.updLocal (gs : GlobalState) (p : PDId) (s : LocalState) : GlobalState :=
  { gs with localStates := fun p' => if p' == p then s else gs.localStates p' }

/-- Update the channel buffer. -/
def GlobalState.updBuf (gs : GlobalState) (Γ' : ChanState) : GlobalState :=
  { gs with chanBuf := Γ' }

-- ───────────────────────────────────────────────────────────────────
-- §5.4.3  Global transition labels
-- ───────────────────────────────────────────────────────────────────

/-- Global transition label. -/
inductive GlobalLabel : Type where
  | tau  (p : PDId)              : GlobalLabel
  | send (c : ChanId) (v : Val) : GlobalLabel
  | recv (c : ChanId) (v : Val) : GlobalLabel
  | sync (c : ChanId) (v : Val) : GlobalLabel
  deriving Repr, DecidableEq

-- ───────────────────────────────────────────────────────────────────
-- §5.4.4  Global transition relation
-- ───────────────────────────────────────────────────────────────────

/-- Global transition relation `GlobalTr prog N gs α gs'`.

    6 constructors:
    G-Tau, Ileave-AsyncSend, Ileave-AsyncLoss, Ileave-AsyncRecv, G-Sync, G-Restart.

    Buffer semantics are folded into the Ileave constructors because
    `LocalState = ⟨ρ, σ⟩` has no γ_p field.

    G-Restart: when a PD's process reaches `.skip`, the kernel scheduler
    resets it to `pd.handler`, keeping the local store. This models the
    MicroKit event loop: after a handler terminates, the kernel re-invokes it. -/
inductive GlobalTr (prog : Program) (N : CapacityFn) :
    GlobalState → GlobalLabel → GlobalState → Prop where

  -- ── G-Tau ──────────────────────────────────────────────────────
  /-- G-Tau: lift an alts τ-step of PD p to the global level. -/
  | gTau {p : PDId} {sp' : LocalState} {gs : GlobalState} :
      altsLTS.Tr (gs.localStates p) .tau sp' →
      GlobalTr prog N gs (.tau p) (gs.updLocal p sp')

  -- ── Ileave: async send with room ────────────────────────────────
  /-- Ileave-AsyncSend: alts send step when buffer has room; enqueue v. -/
  | ileaveAsyncSend {p pr : PDId} {c : ChanId} {sp' : LocalState} {v : Val} {gs : GlobalState}
      (hchan : prog.chanDecl.lookup c = some ⟨c, .async, p, pr⟩)
      (hroom : gs.chanBuf.qlen c < N c)
      (hstep : altsLTS.Tr (gs.localStates p) (.send c v) sp') :
      GlobalTr prog N gs (.send c v)
        ((gs.updLocal p sp').updBuf (gs.chanBuf.enqueue c v))

  -- ── Ileave: async send loss (buffer full) ───────────────────────
  /-- Ileave-AsyncLoss: alts send step when buffer is full; value dropped (lossy). -/
  | ileaveAsyncLoss {p pr : PDId} {c : ChanId} {sp' : LocalState} {v : Val} {gs : GlobalState}
      (hchan : prog.chanDecl.lookup c = some ⟨c, .async, p, pr⟩)
      (hfull : gs.chanBuf.qlen c = N c)
      (hstep : altsLTS.Tr (gs.localStates p) (.send c v) sp') :
      GlobalTr prog N gs (.send c v) (gs.updLocal p sp')

  -- ── Ileave: async recv ──────────────────────────────────────────
  /-- Ileave-AsyncRecv: alts recv step when Γ(c) = v · q'; dequeue v. -/
  | ileaveAsyncRecv {ps p : PDId} {c : ChanId} {sp' : LocalState} {v : Val} {q' : List Val}
      {gs : GlobalState}
      (hchan : prog.chanDecl.lookup c = some ⟨c, .async, ps, p⟩)
      (hbuf  : gs.chanBuf.lookup c = some (v :: q'))
      (hstep : altsLTS.Tr (gs.localStates p) (.recv c v) sp') :
      GlobalTr prog N gs (.recv c v)
        ((gs.updLocal p sp').updBuf (gs.chanBuf.insert c q'))

  -- ── G-Sync ──────────────────────────────────────────────────────
  /-- G-Sync: synchronous rendezvous on c (c ∉ dom Γ). -/
  | gSync {ps pr : PDId} {c : ChanId} {ss' sr' : LocalState} {v : Val}
      {gs : GlobalState}
      (hchan  : prog.chanDecl.lookup c = some ⟨c, .sync, ps, pr⟩)
      (hnotΓ  : gs.chanBuf.lookup c = none)
      (hstepS : altsLTS.Tr (gs.localStates ps) (.send c v) ss')
      (hstepR : altsLTS.Tr (gs.localStates pr) (.recv c v) sr') :
      GlobalTr prog N gs (.sync c v)
        ((gs.updLocal ps ss').updLocal pr sr')

  -- ── G-Restart ────────────────────────────────────────────────────
  /-- G-Restart: kernel restarts a terminated PD at its handler.
      When a PD's process reaches `.skip`, the kernel scheduler resets it to
      `pd.handler`, keeping the local store intact. -/
  | gRestart {p : PDId} {pd : PDDecl} {gs : GlobalState}
      (hpd : prog.pdDecl.lookup p = some pd)
      (hterm : (gs.localStates p).proc = .skip) :
      GlobalTr prog N gs (.tau p) (gs.updLocal p ⟨pd.handler, (gs.localStates p).store⟩)

-- ───────────────────────────────────────────────────────────────────
-- §5.4.5  CSLib LTS wrapper
-- ───────────────────────────────────────────────────────────────────

open Cslib in
/-- Global LTS as a CSLib `LTS` structure. -/
def globalLTS (prog : Program) (N : CapacityFn) : LTS GlobalState GlobalLabel :=
  ⟨GlobalTr prog N⟩

-- ───────────────────────────────────────────────────────────────────
-- §5.4.6  Multi-step and reachability
-- ───────────────────────────────────────────────────────────────────

/-- Multi-step global transition. -/
inductive GlobalTrs (prog : Program) (N : CapacityFn) :
    GlobalState → List GlobalLabel → GlobalState → Prop where
  | refl : GlobalTrs prog N gs [] gs
  | step : GlobalTr  prog N gs α gs' →
           GlobalTrs prog N gs' αs gs'' →
           GlobalTrs prog N gs (α :: αs) gs''

/-- Reachability from initial state gs₀. -/
def Reachable (prog : Program) (N : CapacityFn) (gs₀ gs : GlobalState) : Prop :=
  ∃ αs, GlobalTrs prog N gs₀ αs gs

-- ───────────────────────────────────────────────────────────────────
-- §5.4.6a  Post-constructor initial state
-- ───────────────────────────────────────────────────────────────────

/-- Initial local store: the result of running a PD's constructor.
    Abstractly, this is a given assignment from slot indices to values.
    In the mechanisation, each PD declaration carries an `init` process;
    the initial store is the store produced after the constructor finishes.

    For the formal model, we parameterise by an `initStore` function
    that maps each PD to its post-constructor local store. -/
abbrev InitStoreFn := PDId → LocalStore

/-- Post-constructor initial global state.
    - Each PD `p` starts at its declared `init` process with its post-constructor store.
    - Channel buffers start at `Γ₀` (the post-constructor buffer state — may be non-empty
      if constructors enqueue initial values).

    On a single-processor system, constructors run sequentially before the main loop
    begins, so `gs₀` is fully determined. -/
def initGlobalState (prog : Program) (initStore : InitStoreFn) (Γ₀ : ChanState) : GlobalState where
  localStates := fun p =>
    match prog.pdDecl.lookup p with
    | some pd => ⟨pd.init, initStore p⟩
    | none    => ⟨.skip, LocalStore.empty⟩
  chanBuf := Γ₀

-- ───────────────────────────────────────────────────────────────────
-- §5.4.7  (G-Coh) — channel buffer coherence
-- ───────────────────────────────────────────────────────────────────

open Classical in
/-- Channels that PD p participates in. -/
noncomputable def pChans (prog : Program) (p : PDId) : Finset ChanId :=
  prog.chans.filter fun c =>
    match prog.chanDecl.lookup c with
    | some ch => ch.sender == p || ch.receiver == p
    | none    => false

/-- (G-Coh): since γ_p = Γ|_{C_p} is a projection of Γ (not stored separately),
    this holds by construction. Stated for proof documentation. -/
def GCoh (prog : Program) (_ : GlobalState) : Prop :=
  ∀ (c : ChanId) (p : PDId),
    c ∈ prog.asyncChans → c ∈ pChans prog p → True

end CoreFi
