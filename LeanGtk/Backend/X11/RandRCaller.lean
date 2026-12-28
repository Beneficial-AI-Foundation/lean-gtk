import LeanGtk.Backend.X11.Multi

/-! # Production RandR reply reception (Plan.md §4.10 B-1, B-3, review/PLAN.md §8a)

The FIFO selects the decoder. The reply does not carry the request opcode.
A malformed reply has no successor, unlike a correlated X11 error packet,
which follows the client's recovery policy. The session can still refuse
a well-formed reply while processing the resulting message.
-/

namespace LeanGtk.X11.RandR
open Bytes Wire

variable {lim : Limits} {r next : Reader} {p : Packet}

/-- The first outstanding non-void operation identifies the expected reply.
The absolute serial includes every skipped void request. -/
def pending (q : Sequence.State) : Option (Nat × ReplyKind) := do
  let waits := fun e : Sequence.Pending => e.reply.isSome
  let entry ← q.pending.find? waits
  return (q.acknowledged + q.pending.findIdx waits + 1,← entry.reply)

private theorem pending_match {q u : Sequence.State} {seq : UInt16}
    {entry : Sequence.Pending} {kind : ReplyKind} (matchSeq : Sequence.Matched q seq entry u)
    (reply : entry.reply = some kind) : pending q = some (u.acknowledged,kind) := by
  obtain ⟨_,_,_,pre,items,void,serial⟩ := matchSeq
  have empty : ∀ e ∈ pre, e.reply.isSome = false := by
    intro e mem
    simpa using (List.all_eq_true.mp void e mem)
  have missed : pre.find? (fun e => e.reply.isSome) = none :=
    List.find?_eq_none.mpr fun e mem => by simp [empty e mem]
  have index := List.findIdx_eq_length.mpr empty
  simp [pending,items,List.find?_append,missed,List.findIdx_append,index,reply,serial,List.findIdx_cons]

/-- What a complete response contributes to the sequence table and decoder.
Use the retired absolute serial for downstream ticket lookup. -/
def Received (lim : Limits) (q : Sequence.State) (r next : Reader)
    (kind : Expected) (serial : Nat) (d : Sequence.Delivery) : Prop :=
  q.read lim r = .ok (d,next) ∧ d.entry.reply = some (.randr kind) ∧
  d.state.acknowledged = serial ∧ Sequence.Matched q serial.toUInt16 d.entry d.state ∧
  ∃ data, d.response = .reply ⟨serial.toUInt16,.randr data⟩ ∧
    read lim serial.toUInt16 kind r = .ok (data,next) ∧
    Consumed lim serial.toUInt16 kind r next data

private theorem from_sequence {q : Sequence.State} {kind : Expected} {serial : Nat}
    {d : Sequence.Delivery} {t : Reader}
    (frame : Packet.read lim r = .ok (p,next)) (tag : p.kind = .reply)
    (waiting : pending q = some (serial,.randr kind)) (ok : q.read lim r = .ok (d,t)) :
    t = next ∧ Received lim q r t kind serial d := by
  obtain ⟨matched,valid⟩ := Sequence.State.read_ok ok
  unfold Sequence.Delivery.Valid at valid
  cases res : d.response with
  | error err =>
    rw [res] at valid
    obtain ⟨_,_,bad⟩ := valid
    simp [ServerError.read,frame,tag] at bad
  | reply x =>
    rw [res] at valid
    obtain ⟨k,reply,decoded⟩ := valid
    have same := (pending_match matched reply).symm.trans waiting
    obtain ⟨id,rfl⟩ := Prod.mk.inj (Option.some.inj same)
    rw [res] at matched
    have seq : serial.toUInt16 = x.sequence := id ▸ matched.1
    obtain ⟨data,value,parsed⟩ := (wire_iff frame tag kind x t).mp decoded
    obtain ⟨_,_,_,_,_,_,again,_⟩ := read_consumed parsed
    rw [frame] at again
    refine ⟨(Prod.mk.inj (Except.ok.inj again)).2.symm,ok,reply,id,?_,data,?_,?_,?_⟩
    · rw [seq]; exact matched
    · rw [res,seq,← value]
    · rw [seq]; exact parsed
    · rw [seq]; exact read_consumed parsed

/-- Neither session path returns a state, cursor, event batch or pacing
notice for a packet that failed to decode. -/
def Rejected (s : MultiSession.State lim) (r : Reader) : Prop :=
  ∃ err, s.receiveBatches r = .error err ∧ s.receivePaced r = .error err

private theorem rejected {s : MultiSession.State lim} {err : Error}
    (failure : s.client.receive r = .error err) : Rejected s r := by
  have bad : s.receiveBatches r = .error err := by
    simp only [MultiSession.State.receiveBatches,Client.State.receiveKeyed,Client.State.receivePeers,
      Client.State.receiveShared,Client.State.receiveSettings,failure,bind,Except.bind]
  exact ⟨err,bad,by simp only [MultiSession.State.receivePaced,bad,bind,Except.bind]⟩

/-- Any framing error, including an oversized announcement, reaches both
session receivers before they can publish a successor. -/
theorem framing_error (s : MultiSession.State lim) {err : Error}
    (failure : Packet.inspect lim r = .error err) : Rejected s r := by
  cases closed : s.client.closed
  · exact rejected (err := err) (by simp [Client.State.receive,closed,failure,bind,Except.bind])
  · exact rejected (err := .protocol "X11" "closed connection") (by simp [Client.State.receive,closed,bind,Except.bind,throw,throwThe,MonadExceptOf.throw])

/-- Both paths propagate the precise framing deficit without any successor. -/
theorem need (s : MultiSession.State lim) (live : s.client.closed = false) {n : Nat}
    (short : Packet.inspect lim r = .ok (.need n)) :
    s.receiveBatches r = .ok (.need n) ∧ s.receivePaced r = .ok (.need n,none) := by
  have more : s.receiveBatches r = .ok (.need n) := by
    simp [MultiSession.State.receiveBatches,Client.State.receiveKeyed,Client.State.receivePeers,
      Client.State.receiveShared,Client.State.receiveSettings,Client.State.receive,live,short,bind,Except.bind,pure,Except.pure]
  exact ⟨more,by simp [MultiSession.State.receivePaced,more,bind,Except.bind,pure,Except.pure]⟩

private theorem client_reply {s : Client.State lim} {out : Client.Progress lim}
    (frame : Packet.read lim r = .ok (p,next)) (tag : p.kind = .reply)
    (ok : s.receive r = .ok out) :
    ∃ d t u, s.seq.read lim r = .ok (d,t) ∧ out = .ready u (.response d) t := by
  simp only [Client.State.receive,Packet.read_ok frame,tag,PacketKind.eventHeader?,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  cases ok
  exact ⟨_,_,_,by assumption,rfl⟩

private theorem batch_reply {s : MultiSession.State lim} {t : Client.State lim}
    {msg : Client.Message} {out : MultiSession.Batched lim} {d : Sequence.Delivery} {x : Reply}
    (received : s.client.receiveKeyed r = .ok (.ready t msg next))
    (event : msg = .response d ∨ msg = .ignored) (data : d.response = .reply x)
    (ok : s.receiveBatches r = .ok out) :
    ∃ u events, out = .ready u msg events next := by
  rcases event with rfl | rfl
  · simp only [MultiSession.State.receiveBatches,received,data,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals cases ok; exact ⟨_,_,rfl⟩
  · simp only [MultiSession.State.receiveBatches,received,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals cases ok; exact ⟨_,_,rfl⟩

private theorem checked_caller (s : MultiSession.State lim) {kind : Expected} {serial : Nat}
    (frame : Packet.read lim r = .ok (p,next)) (tag : p.kind = .reply)
    (waiting : pending s.client.seq = some (serial,.randr kind)) :
    Rejected s r ∨ ∃ d t events raw client,
      Received lim s.client.seq r next kind serial d ∧
      s.client.receive r = .ok (.ready raw (.response d) next) ∧
      s.client.receiveKeyed r = .ok (.ready client (.response d) next) ∧
      client.closed = false ∧ client.monitors = raw.monitors ∧
      s.receiveBatches r = .ok (.ready t (.response d) events next) ∧
      s.receivePaced r = .ok (.ready t (.response d) events next,none) := by
  cases single : s.client.receive r with
  | error err => exact .inl (rejected single)
  | ok out =>
    obtain ⟨d,t,u,read,rfl⟩ := client_reply frame tag single
    obtain ⟨rfl,cert⟩ := from_sequence frame tag waiting read
    obtain ⟨_,reply,_⟩ := cert.2.2.2.2
    obtain ⟨v,keyed,live,kept⟩ := Client.State.keyed_randr single cert.2.1 reply
    cases batch : s.receiveBatches r with
    | error err =>
      exact .inl ⟨err,batch,by simp only [MultiSession.State.receivePaced,batch,bind,Except.bind]⟩
    | ok progress =>
      obtain ⟨state,events,rfl⟩ := batch_reply keyed (.inl rfl) reply batch
      refine .inr ⟨d,state,events,u,v,cert,rfl,keyed,live,kept,rfl,?_⟩
      simp only [MultiSession.State.receivePaced,batch,bind,Except.bind,pure,Except.pure,
        Client.State.unpaced,reply]
      rfl

/-- Either both session receivers reject the reply, or the same packet is
consumed at the matched serial on both paths. A client wrapper cannot substitute
another delivery or a different cursor. -/
theorem caller (s : MultiSession.State lim) {kind : Expected} {serial : Nat}
    (frame : Packet.read lim r = .ok (p,next)) (tag : p.kind = .reply)
    (waiting : pending s.client.seq = some (serial,.randr kind)) :
    Rejected s r ∨ ∃ d t msg events,
      Received lim s.client.seq r next kind serial d ∧
      (msg = .response d ∨ msg = .ignored) ∧
      s.receiveBatches r = .ok (.ready t msg events next) ∧
      s.receivePaced r = .ok (.ready t msg events next,none) := by
  rcases checked_caller s frame tag waiting with bad | ⟨d,t,events,_,_,cert,_,_,_,_,batch,pace⟩
  · exact .inl bad
  · exact .inr ⟨d,t,.response d,events,cert,.inl rfl,batch,pace⟩

/-- A wrong sequence or a malformed body in the expected packet cannot
commit a client update, even if further bytes follow the bad frame. -/
theorem malformed (s : MultiSession.State lim) {kind : Expected} {serial : Nat}
    (frame : Packet.read lim r = .ok (p,next)) (tag : p.kind = .reply)
    (waiting : pending s.client.seq = some (serial,.randr kind))
    (bad : p.sequence ≠ serial.toUInt16 ∨
      (∃ e, read lim serial.toUInt16 kind r = .error e) ∨
      (∀ data, ¬ Consumed lim serial.toUInt16 kind r next data)) : Rejected s r := by
  rcases caller s frame tag waiting with failed | ⟨d,_,_,_,checked,_⟩
  · exact failed
  obtain ⟨data,_,ok,valid⟩ := checked.2.2.2.2
  rcases bad with mismatch | ⟨err,failure⟩ | invalid
  · obtain ⟨_,_,_,_,_,_,again,_,seq,_⟩ := valid
    rw [frame] at again
    cases again
    exact absurd seq mismatch
  · rw [ok] at failure
    contradiction
  · exact absurd valid (invalid data)

/-- The backend chooses its receiver by pacing status. Its cursor-error
recovery branch never converts a malformed packet into a successful read. -/
theorem pointed_rejected {σ μ ε ρ : Type} (m : Multi.State σ μ ε ρ lim)
    {s : MultiSession.State lim} (bad : Rejected s r) :
    ∃ err, m.receivePointed s r = .error err := by
  obtain ⟨err,batch,pace⟩ := bad
  refine ⟨err,?_⟩
  cases hv : m.vsync.isSome <;>
    simp [Multi.State.receivePointed,Multi.State.receive,hv,batch,pace,bind,Except.bind,Functor.map,Except.map]

/-- The backend requests the same precise byte deficit before processing
the next message. -/
theorem pointed_need {σ μ ε ρ : Type} (m : Multi.State σ μ ε ρ lim)
    (s : MultiSession.State lim) (live : s.client.closed = false) {n : Nat}
    (short : Packet.inspect lim r = .ok (.need n)) :
    m.receivePointed s r = .ok (.need n,none) := by
  obtain ⟨batch,pace⟩ := need s live short
  cases hv : m.vsync.isSome <;>
    simp [Multi.State.receivePointed,Multi.State.receive,hv,batch,pace,bind,Except.bind,Functor.map,Except.map,
      pure,Except.pure]

/-- The cursor wrapper cannot hide a malformed RandR reply or substitute
a different packet position on success. -/
theorem pointed {σ μ ε ρ : Type} (m : Multi.State σ μ ε ρ lim)
    (s : MultiSession.State lim) {kind : Expected} {serial : Nat}
    (frame : Packet.read lim r = .ok (p,next)) (tag : p.kind = .reply)
    (waiting : pending s.client.seq = some (serial,.randr kind)) :
    (∃ err, m.receivePointed s r = .error err) ∨
    ∃ d t msg events, Received lim s.client.seq r next kind serial d ∧
      (msg = .response d ∨ msg = .ignored) ∧
      m.receivePointed s r = .ok (.ready t msg events next,none) := by
  rcases caller s frame tag waiting with bad | ⟨d,t,msg,events,cert,event,batch,pace⟩
  · exact .inl (pointed_rejected m bad)
  obtain ⟨_,reply,_⟩ := cert.2.2.2.2
  refine .inr ⟨d,t,msg,events,cert,event,?_⟩
  have noError : Pointer.refusal? msg = none := by
    rcases event with rfl | rfl
    · simp [Pointer.refusal?,reply]
    · rfl
  cases hv : m.vsync.isSome <;>
    simp [Multi.State.receivePointed,Multi.State.receive,hv,batch,pace,bind,Except.bind,Functor.map,Except.map,
      pure,Except.pure,noError]

/-- The version carried by a matched QueryVersion reply reaches the client
handling that delivery. No watch can intercept a typed RandR reply. -/
theorem version_caller (s : MultiSession.State lim) {serial : Nat}
    (frame : Packet.read lim r = .ok (p,next)) (tag : p.kind = .reply)
    (waiting : pending s.client.seq = some (serial,.randr .version)) :
    Rejected s r ∨ ∃ d v client,
      Received lim s.client.seq r next .version serial d ∧
      d.response = .reply ⟨serial.toUInt16,.randr (.version v)⟩ ∧
      s.client.receiveKeyed r = .ok (.ready client (.response d) next) ∧
      client.monitors = {s.client.monitors with version := some v} := by
  rcases checked_caller s frame tag waiting with bad | ⟨d,_,_,_,client,cert,single,keyed,_,same,_⟩
  · exact .inl bad
  obtain ⟨data,reply,_,_,_,_,_,_,_,_,_,_,_,_,_,fields,_⟩ := cert.2.2.2.2
  cases data with
  | monitors snap => exact False.elim fields
  | version v =>
    exact .inr ⟨d,v,client,cert,reply,keyed,same.trans (Client.State.randr_version single reply).2⟩

/-- The real byte-stream receiver cannot install data on a stale serial.
The same session ticket decision survives pacing and cursor recovery. -/
theorem installation {σ μ ε ρ : Type} (m : Multi.State σ μ ε ρ lim)
    (s : MultiSession.State lim) {serial : Nat}
    (frame : Packet.read lim r = .ok (p,next)) (tag : p.kind = .reply)
    (waiting : pending s.client.seq = some (serial,.randr .monitors)) :
    Rejected s r ∨ ∃ d t events snap,
      Received lim s.client.seq r next .monitors serial d ∧
      d.response = .reply ⟨serial.toUInt16,.randr (.monitors snap)⟩ ∧
      s.receiveBatches r = .ok (.ready t (.response d) events next) ∧
      s.receivePaced r = .ok (.ready t (.response d) events next,none) ∧
      m.receivePointed s r = .ok (.ready t (.response d) events next,none) ∧
      MultiSession.MonitorOutcome s t serial snap := by
  rcases checked_caller s frame tag waiting with bad | ⟨d,t,events,_,_,cert,_,keyed,live,_,batch,pace⟩
  · exact .inl bad
  obtain ⟨data,reply,_,_,_,_,_,_,_,_,_,_,_,_,_,fields,_⟩ := cert.2.2.2.2
  cases data with
  | version v => exact False.elim fields
  | monitors snap =>
    refine .inr ⟨d,t,events,snap,cert,reply,batch,pace,?_,?_⟩
    · cases hv : m.vsync.isSome <;>
        simp [Multi.State.receivePointed,Multi.State.receive,hv,batch,pace,bind,Except.bind,
          Functor.map,Except.map,pure,Except.pure,Pointer.refusal?,reply]
    · rw [← cert.2.2.1]
      exact MultiSession.State.receive_monitor keyed live reply batch

/-- Invert actual receipt, including both pacing policies and cursor
recovery. A monitor event is never an answer to the frame clock. -/
theorem invalidation {σ μ ε ρ : Type} (m : Multi.State σ μ ε ρ lim)
    (s : MultiSession.State lim) {t : MultiSession.State lim} {n : Nat} {k : Change}
    {events notice} (ok : m.receivePointed s r = .ok (.ready t (.monitor n k) events next,notice)) :
    Client.MonitorEvent s.client r next n k ∧ events = [] ∧ notice = none ∧
      s.receiveBatches r = .ok (.ready t (.monitor n k) events next) ∧ s.RefreshEffect t := by
  have receipt : m.receive s r = .ok (.ready t (.monitor n k) events next,notice) := by
    simp only [Multi.State.receivePointed,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i got read
    split at ok
    · split at ok
      · rename_i refused
        cases ok
        simp [Pointer.refusal?] at refused
      · cases ok; exact read
    · cases ok; exact read
  unfold Multi.State.receive at receipt
  have batch : s.receiveBatches r = .ok (.ready t (.monitor n k) events next) := by
    split at receipt
    · rcases (s.receivePaced_ok _ _ _ receipt).1 with raw | ⟨_,_,_,_,_,_,_,_,_,_,bad⟩
      · exact raw
      · cases bad
    · simp only [Functor.map,Except.map] at receipt
      split at receipt <;> try contradiction
      cases receipt
      assumption
  obtain ⟨checked,empty,effect⟩ := MultiSession.State.monitor_invalidation batch
  refine ⟨checked,empty,?_,batch,effect⟩
  split at receipt <;>
    simp [MultiSession.State.receivePaced,batch,Functor.map,Except.map,bind,Except.bind,
      pure,Except.pure] at receipt <;> exact receipt.symm

/-- The production decoder choice identifies the exact position in the
two-list FIFO. Earlier void entries count toward the absolute serial. -/
theorem pending_outstanding {q : Sequence.State} {n : Nat} {kind : ReplyKind}
    (h : pending q = some (n,kind)) :
    ∃ entry, Client.Outstanding q n entry ∧ entry.reply = some kind := by
  let waits := fun e : Sequence.Pending => e.reply.isSome
  cases hit : q.pending.find? waits with
  | none =>
    unfold waits at hit
    simp [pending,hit] at h
  | some entry =>
    cases tag : entry.reply with
    | none => exact absurd (List.find?_some hit) (by simp [waits,tag])
    | some k =>
      simp only [pending,show (fun e : Sequence.Pending => e.reply.isSome) = waits from rfl,
        hit,tag,bind,Option.bind,pure,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      rw [List.find?_eq_getElem?_findIdx] at hit
      have len : q.pending.length = q.count := by simp [Sequence.State.pending,q.size]
      have lt := (List.getElem?_eq_some_iff.mp hit).choose
      refine ⟨entry,⟨by omega,by unfold Sequence.State.next; omega,?_⟩,tag⟩
      rw [show q.acknowledged + q.pending.findIdx waits + 1 - (q.acknowledged + 1) =
        q.pending.findIdx waits by omega]
      exact hit

/-- In a consistent session the next typed monitor reply cannot lack a
ticket, even when a notification has superseded the request. -/
theorem pending_ticket {s : MultiSession.State lim} {root : UInt32} {log} {serial : Nat}
    (valid : s.MonitorConsistent root log)
    (waiting : pending s.client.seq = some (serial,.randr .monitors)) :
    ∃ stale, s.monitorTicket? serial = some stale := by
  obtain ⟨_,out,kind⟩ := pending_outstanding waiting
  exact valid.pending out kind

end LeanGtk.X11.RandR
