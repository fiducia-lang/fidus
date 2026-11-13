module

public import CoreFi.WellFormed
public import CoreFi.Microkit.ParkInv

/-!
# A well-formed program with a protected procedure call

Well-formedness admits sync channels: `prog` declares one and is `WellFormed`
(`wellFormed`, `call_sync`, `not_asyncOnly`). The theorems that assume
`WellFormed` therefore speak of programs with protected procedure calls,
and not of the async fragment alone. This file is the check: it stops
compiling if a condition of `WellFormed` comes to exclude sync channels, as
Wf2 once did by giving a sync channel an edge each way.

The program: a client and a server. An interrupt wakes the client, which
calls the server; a timer notifies the server.

* `client`: `notified` is `irq?x → call!x → Skip`; no `protected`.
* `server`: `notified` is `tick?x → Skip`; `protected` is `call?y → Skip`.
* `irq`, `tick`: async channels from the environment (`device`, no PD).
* `call`: a sync channel from the client to the server.

Wf2 holds by a rank: the client waits on the server and on the device, the
server on the device, and nothing waits on the client.
-/

@[expose] public section

namespace CoreFi.Examples.Call


/-- The environment: no PD of the program. -/
def device : PDId := ⟨9⟩
def client : PDId := ⟨0⟩
def server : PDId := ⟨1⟩

def irq : ChanId := ⟨0⟩
def tick : ChanId := ⟨1⟩
def call : ChanId := ⟨2⟩

def irqCh : Chan := ⟨irq, .async, device, client, 1⟩
def tickCh : Chan := ⟨tick, .async, device, server, 1⟩
def callCh : Chan := ⟨call, .sync, client, server, 0⟩

/-- `notified`: `irq?x → call!x → Skip`. -/
def clientPd : Orchestration where
  pd := client
  priority := 1
  procs := ∅
  init := .skip
  notifiedBody := .evtPfx (.recv irq 0) (.evtPfx (.send call (.var 0)) .skip)
  protectedBody := .skip
  memMappings := []

/-- `notified`: `tick?x → Skip`; `protected`: `call?y → Skip`. -/
def serverPd : Orchestration where
  pd := server
  priority := 2
  procs := ∅
  init := .skip
  notifiedBody := .evtPfx (.recv tick 0) .skip
  protectedBody := .evtPfx (.recv call 1) .skip
  memMappings := []

def prog : Program where
  channels := (((∅ : Finmap fun _ : ChanId => Chan).insert irq irqCh).insert tick tickCh).insert
    call callCh
  orchestrations := ((∅ : Finmap fun _ : PDId => Orchestration).insert client clientPd).insert
    server serverPd

theorem lookup_call : prog.channels.lookup call = some callCh := by
  simp [prog]

theorem lookup_tick : prog.channels.lookup tick = some tickCh := by
  simp [prog, Finmap.lookup_insert_of_ne, tick, call]

theorem lookup_irq : prog.channels.lookup irq = some irqCh := by
  simp [prog, Finmap.lookup_insert_of_ne, tick, call, irq]

theorem chan_cases {c : ChanId} {ch : Chan} (h : prog.channels.lookup c = some ch) :
    (c = irq ∧ ch = irqCh) ∨ (c = tick ∧ ch = tickCh) ∨ (c = call ∧ ch = callCh) := by
  by_cases h1 : c = call
  · subst h1; rw [lookup_call] at h; exact .inr (.inr ⟨rfl, (Option.some.inj h).symm⟩)
  by_cases h2 : c = tick
  · subst h2; rw [lookup_tick] at h; exact .inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)
  by_cases h3 : c = irq
  · subst h3; rw [lookup_irq] at h; exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  simp [prog, Finmap.lookup_insert_of_ne, h1, h2, h3] at h

theorem lookup_client : prog.orchestrations.lookup client = some clientPd := by
  simp [prog, Finmap.lookup_insert_of_ne, client, server]

theorem lookup_server : prog.orchestrations.lookup server = some serverPd := by
  simp [prog]

theorem pd_cases {p : PDId} {pd : Orchestration} (h : prog.orchestrations.lookup p = some pd) :
    (p = client ∧ pd = clientPd) ∨ (p = server ∧ pd = serverPd) := by
  by_cases h1 : p = server
  · subst h1; rw [lookup_server] at h; exact .inr ⟨rfl, (Option.some.inj h).symm⟩
  by_cases h2 : p = client
  · subst h2; rw [lookup_client] at h; exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  simp [prog, Finmap.lookup_insert_of_ne, h1, h2] at h

theorem client_mem : client ∈ prog.pds :=
  Finmap.mem_keys.mpr (Finmap.mem_iff.mpr ⟨_, lookup_client⟩)

theorem server_mem : server ∈ prog.pds :=
  Finmap.mem_keys.mpr (Finmap.mem_iff.mpr ⟨_, lookup_server⟩)

theorem device_not_mem : device ∉ prog.pds := by
  intro h
  obtain ⟨pd, hpd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp h)
  rcases pd_cases hpd with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [device, client, server] at h

/-- The wait relation goes down a rank: the client waits on the server and
    on the device, the server on the device. -/
def rank (p : PDId) : ℕ := if p = client then 2 else if p = server then 1 else 0

theorem rank_lt {a b : PDId} (h : dependsOn prog a b) : rank b < rank a := by
  obtain ⟨c, -, h⟩ := h
  cases hl : prog.channels.lookup c with
  | none => simp [hl] at h
  | some ch =>
    simp only [hl] at h
    rcases chan_cases hl with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      rcases h with ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩ <;>
      simp [irqCh, tickCh, callCh] at hk <;>
      simp [rank, irqCh, tickCh, callCh, client, server, device]

theorem wf2 : Wf2 prog := by
  intro p hp
  have key : ∀ a b, Relation.TransGen (dependsOn prog) a b → rank b < rank a := by
    intro a b h
    induction h with
    | single h => exact rank_lt h
    | tail _ h ih => exact lt_trans (rank_lt h) ih
  exact lt_irrefl _ (key p p hp)

theorem call_sync : call ∈ prog.syncChans :=
  Program.mem_syncChans_of_lookup lookup_call rfl

/-- **A well-formed program with a sync channel.** -/
theorem wellFormed : WellFormed prog where
  wf1 := by
    intro c ch h
    rcases chan_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨fun hs => absurd hs device_not_mem, fun _ => ?_, fun hk => by simp [irqCh] at hk,
        fun _ => ?_⟩
      · simp [irqCh, bodyOf, lookup_client, clientPd, mentionsRecv, mentions, Evt.recvsOn]
      · simp [Program.capacity, lookup_irq, irqCh]
    · refine ⟨fun hs => absurd hs device_not_mem, fun _ => ?_, fun hk => by simp [tickCh] at hk,
        fun _ => ?_⟩
      · simp [tickCh, bodyOf, lookup_server, serverPd, mentionsRecv, mentions, Evt.recvsOn]
      · simp [Program.capacity, lookup_tick, tickCh]
    · refine ⟨fun _ => .inl ?_, fun hk => by simp [callCh] at hk, fun _ => ?_,
        fun ha => (Program.not_mem_asyncChans_of_sync lookup_call rfl ha).elim⟩
      · simp [callCh, bodyOf, lookup_client, clientPd, mentionsSend, mentions, Evt.sendsOn]
      · simp [callCh, protectedOf, lookup_server, serverPd, mentionsRecv, mentions, Evt.recvsOn]
  wf2 := wf2
  wf3 := by
    intro p pd h
    rcases pd_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [clientPd, serverPd, choicesWf, Proc.choicesLead]
  notifiedGrammatical := by
    intro p pd h
    rcases pd_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [clientPd, serverPd, Proc.grammatical, Proc.closed, Proc.allMuGuarded,
        Proc.musClosed, Proc.tailRec]
  chanUsage := by
    intro p pd h
    rcases pd_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · obtain rfl : call = c := by
          simpa [clientPd, mentionsSend, mentions, Evt.sendsOn, Evt.recvsOn] using hc
        exact ⟨_, lookup_call, rfl⟩
      · obtain rfl : irq = c := by
          simpa [clientPd, mentionsRecv, mentions, Evt.sendsOn, Evt.recvsOn] using hc
        exact ⟨_, lookup_irq, rfl⟩
    · refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · simp [serverPd, mentionsSend, mentions, Evt.sendsOn] at hc
      · obtain rfl : tick = c := by
          simpa [serverPd, mentionsRecv, mentions, Evt.recvsOn] using hc
        exact ⟨_, lookup_tick, rfl⟩
  notifiedHeaded := by
    intro p pd h
    rcases pd_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [clientPd, serverPd, recvAtHead, mentionsRecv, mentions, Evt.recvsOn]
  chanEp := by
    intro c ch h
    rcases chan_cases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact client_mem
    · exact server_mem
    · exact server_mem
  protectedWf :=
    { grammatical := by
        intro p pd h
        rcases pd_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [clientPd, serverPd, Proc.grammatical, Proc.closed, Proc.allMuGuarded,
            Proc.musClosed, Proc.tailRec]
      wf3 := by
        intro p pd h
        rcases pd_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [clientPd, serverPd, choicesWf, Proc.choicesLead]
      chanUsage := by
        intro p pd h
        rcases pd_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun c hc => by simp [clientPd, mentionsSend, mentions] at hc,
            fun c hc => by simp [clientPd, mentionsRecv, mentions] at hc⟩
        · refine ⟨fun c hc => ?_, fun c hc => ?_⟩
          · simp [serverPd, mentionsSend, mentions, Evt.sendsOn] at hc
          · obtain rfl : call = c := by
              simpa [serverPd, mentionsRecv, mentions, Evt.recvsOn] using hc
            exact ⟨_, lookup_call, rfl, rfl⟩
      headed := by
        intro p pd h
        rcases pd_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl rfl
        · exact .inr (by simp [serverPd, recvAtHead, mentionsRecv, mentions])
      notifiedAsync := by
        intro p pd h c hc hs
        have hne : c ≠ call := by
          rcases pd_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · obtain rfl : irq = c := by
              simpa [clientPd, mentionsRecv, mentions, Evt.sendsOn, Evt.recvsOn] using hc
            simp [irq, call]
          · obtain rfl : tick = c := by
              simpa [serverPd, mentionsRecv, mentions, Evt.recvsOn] using hc
            simp [tick, call]
        simp only [Program.syncChans, Finset.mem_filter] at hs
        obtain ⟨ch, hch⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hs.1)
        rcases chan_cases hch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, -⟩
        · simp [syncFilter, lookup_irq, irqCh] at hs
        · simp [syncFilter, lookup_tick, tickCh] at hs
        · exact hne rfl }

/-- So well-formedness does not confine a program to async channels. -/
theorem not_asyncOnly : ¬ prog.asyncOnly := fun h => by
  have := h call callCh lookup_call
  simp [callCh] at this

end CoreFi.Examples.Call
