import LeanGtk.Backend.X11.Multi
import LeanGtk.Backend.X11.History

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


/-! ## Connection to the production admission path (review/PLAN.md §8a) -/

namespace Link
open Multi Multi.Admission MultiSession

variable {σ μ ε ρ : Type} {s t : Multi.State σ μ ε ρ lim} {old wire : MultiSession.State lim}
  {msg : Client.Message} {events : List MultiSession.Batch} {answer : Option Vsync.Notice}
  {stopped : Bool} {root : UInt32} {log : List Client.DiscoveryRecord}

/-- Pacing and cursor recovery are actual packet transitions. No arbitrary
replacement of the packet state is admitted by the outer receiver. -/
theorem pointed_step
    (ok : s.receivePointed old r = .ok (.ready wire msg events next,answer)) :
    PacketStep old wire := by
  have path {wire msg events answer}
      (ok : s.receive old r = .ok (.ready wire msg events next,answer)) :
      PacketStep old wire ∧ ((Pointer.refusal? msg).isSome → PacketStep old (old.spared wire.client)) := by
    unfold Multi.State.receive at ok
    split at ok
    · exact ⟨.paced ok,.sparedPaced ok⟩
    cases batch : old.receiveBatches r with
    | error => rw [batch] at ok; contradiction
    | ok got =>
      rw [batch] at ok
      cases ok
      exact ⟨.batch batch,.spared batch⟩
  cases source : s.receive old r with
  | error => simp [Multi.State.receivePointed,source,bind,Except.bind] at ok
  | ok pair =>
    obtain ⟨got,notice⟩ := pair
    cases got with
    | need => simp [Multi.State.receivePointed,source,bind,Except.bind,pure,Except.pure] at ok
    | ready =>
      simp only [Multi.State.receivePointed,source,bind,Except.bind,pure,Except.pure] at ok
      split at ok
      · cases ok; exact (path source).2 (by assumption)
      · cases ok; exact (path source).1

/-- Successful setup starts the history with an empty discovery log,
before the first extension request. The applied sharing and pacing
choices and both ticks occur in the packet-level trace. -/
theorem linked (s : Multi.State σ μ ε ρ lim)
    (ok : MultiSession.connect lim s.cfg.startup s.incoming = .ok (.ready wire next)) :
    let installed := s.linked wire
    installed.MonitorInitial ∧ installed.StartupConsistent installed.client.choice.screen.root [] ∧
    PacketReachable installed ∧
    ∃ info client, Setup.read lim s.incoming = .ok (.success info,next) ∧
      Client.start lim info s.cfg.startup.screen = .ok client ∧
      MultiSession.start s.cfg.startup client = .ok wire := by
  obtain ⟨shared,eq⟩ := s.linked_choices wire
  obtain ⟨first,witness⟩ := connect_initial ok
  rw [eq]
  refine ⟨first.install shared s.vsync.isSome s.now,connect_installed ok shared s.vsync.isSome s.now,?_,witness⟩
  refine .step (.step ?_ (.selectionTick _)) (.xdndTick _)
  have h : PacketReachable (if shared then wire.allowSharing else wire) := by
    split
    · exact .step (.setup ok) .allowSharing
    · exact .setup ok
  split
  · exact .step h .allowPacing
  · exact h

/-- The live part of a driver state can only refer to a connection
built from a setup reply. A stopped driver retains a closed record. -/
def Active (m : Multi.State σ μ ε ρ lim) : Prop :=
  m.halted = false → ∀ wire, m.session = some wire → PacketReachable wire

theorem opened {profile : Option Windows.Restricted.Profile} {p : Program σ μ ε ρ}
    {cfg : Backend.Config μ lim} {name data : ByteArray} {mode : Runtime.Mode μ} {now : Instant}
    {ime : Bool} {out : Multi.Output μ ε}
    (ok : Multi.Opened p cfg name data mode now profile ime s out)
    (requested available paced latched : Bool) :
    let shared := if profile.isSome then false else requested && available
    let m := ((s.share shared).pace paced).latch latched
    m.session = none ∧ Active m := by
  have empty := (ok.host requested available paced latched).wire
  refine ⟨empty,fun _ _ session => ?_⟩
  rw [empty] at session
  contradiction

theorem display {bytes} (active : Active s) (ok : Multi.Admitted s (.display bytes) t) : Active t := by
  obtain ⟨running,session,_⟩ := display_link ok
  intro _ wire live
  exact active running wire (session.symm.trans live)

/-- No session is created by an incomplete setup. A complete setup
stores the decoder tail and establishes startup consistency with an
empty log, even for a disabled extension or optional scheduling features. -/
theorem setup (path : Read s t stopped) (empty : s.session = none) :
    stopped = false ∧
    ((∃ n, Waiting s t n ∧
      MultiSession.connect lim s.cfg.startup s.incoming = .ok (.need n)) ∨
    ∃ raw rest info client,
      Setup.read lim s.incoming = .ok (.success info,rest) ∧
      Client.start lim info s.cfg.startup.screen = .ok client ∧
      MultiSession.start s.cfg.startup client = .ok raw ∧
      Stored s t (s.linked raw) rest ∧ (s.linked raw).MonitorInitial ∧
      (s.linked raw).StartupConsistent (s.linked raw).client.choice.screen.root [] ∧
      PacketReachable (s.linked raw)) := by
  cases path.link with
  | more wait source =>
    rcases source with ⟨_,need⟩ | ⟨_,_,present,_⟩
    · exact ⟨rfl,.inl ⟨_,wait,need⟩⟩
    · rw [empty] at present; contradiction
  | connected _ ok kept =>
    obtain ⟨initial,consistent,reachable,_,_,raw,fresh,start⟩ := linked s ok
    exact ⟨rfl,.inr ⟨_,_,_,_,raw,fresh,start,kept,initial,consistent,reachable⟩⟩
  | events present | terminal present => rw [empty] at present; contradiction

theorem step (active : Active s) (path : Read s t stopped) : Active t := by
  intro live wire session
  cases path.link with
  | more wait =>
    exact active (wait.halted.symm.trans live) wire (wait.session.symm.trans session)
  | connected _ ok kept =>
    obtain rfl := Option.some.inj (session.symm.trans kept.session)
    exact (linked s ok).2.2.1
  | events prior read _ kept =>
    obtain rfl := Option.some.inj (session.symm.trans kept.session)
    exact .step (active (kept.halted.symm.trans live) _ prior) (pointed_step read)
  | terminal _ _ _ _ stop => rw [stop.halted] at live; contradiction

theorem deferred (active : Active s) (path : Deferred s t stopped) : Active t := by
  rcases path.link with ⟨_,same,_,halted⟩ | ⟨_,read,_⟩
  · exact fun live wire session => active (halted.symm.trans live) wire (same.symm.trans session)
  · exact step active read

/-- On a terminal read the last decoded packet state is reachable.
The record kept by stop is closed, with no live monitor invariant. -/
theorem terminal (active : Active s) (running : s.halted = false) (path : Read s t true) :
    ∃ old wire msg events rest answer, s.session = some old ∧
      s.receivePointed old s.incoming = .ok (.ready wire msg events rest,answer) ∧
      PacketReachable wire ∧ wire.client.closed = true ∧ Discarded t wire := by
  cases path.link with
  | terminal session read closed _ stop =>
    exact ⟨_,_,_,_,_,_,session,read,.step (active running _ session) (pointed_step read),closed,stop⟩

/-- A partial packet preserves the same live session and the entire
startup invariant, not just the current monitor list. -/
theorem partial_packet {n : Nat} (session : s.session = some old)
    (valid : old.StartupConsistent root log)
    (short : Packet.inspect lim s.incoming = .ok (.need n))
    (path : Read s t stopped) :
    stopped = false ∧ Waiting s t n ∧ t.session = some old ∧ old.StartupConsistent root log := by
  have need := pointed_need s old valid.1.2.1 short
  cases path.link with
  | more wait source =>
    rcases source with ⟨empty,_⟩ | ⟨_,_,present,packet⟩
    · rw [empty] at session; contradiction
    cases Option.some.inj (present.symm.trans session)
    rw [need] at packet
    cases packet
    exact ⟨rfl,wait,wait.session.trans session,valid⟩
  | connected empty => rw [empty] at session; contradiction
  | terminal present packet | events present packet =>
    cases Option.some.inj (present.symm.trans session)
    rw [need] at packet
    cases packet

theorem live (session : s.session = some old)
    (packet : s.receivePointed old s.incoming = .ok (.ready wire msg events next,answer))
    (running : wire.client.closed = false) (path : Read s t stopped) :
    stopped = false ∧ Stored s t wire next := by
  cases path.link with
  | more _ source =>
    rcases source with ⟨empty,_⟩ | ⟨_,_,present,received⟩
    · rw [empty] at session; contradiction
    cases Option.some.inj (present.symm.trans session)
    rw [packet] at received
    cases received
  | connected empty => rw [empty] at session; contradiction
  | terminal present received closed =>
    cases Option.some.inj (present.symm.trans session)
    rw [packet] at received
    cases received
    rw [running] at closed
    contradiction
  | events present received _ stored =>
    cases Option.some.inj (present.symm.trans session)
    rw [packet] at received
    cases received
    exact ⟨rfl,stored⟩

private theorem reply_pointed {d : Sequence.Delivery}
    (batch : old.receiveBatches s.incoming = .ok (.ready wire (.response d) events next))
    (pace : old.receivePaced s.incoming = .ok (.ready wire (.response d) events next,none))
    (clear : Pointer.refusal? (.response d) = none) :
    s.receivePointed old s.incoming = .ok (.ready wire (.response d) events next,none) := by
  cases hv : s.vsync.isSome <;>
    simp [Multi.State.receivePointed,Multi.State.receive,hv,batch,pace,bind,Except.bind,
      Functor.map,Except.map,pure,Except.pure,clear]

variable {d : Sequence.Delivery}

/-- A rejected packet cannot explain even the weaker Read relation,
which omits some admission-time checks on terminal packet errors. -/
theorem rejected_read (session : s.session = some old) (bad : Rejected old s.incoming) :
    ReadError s ∧ ∀ t stopped, ¬ Read s t stopped := by
  obtain ⟨_,failure⟩ := pointed_rejected s bad
  refine ⟨receive_error session failure,?_⟩
  intro t stopped path
  cases path.link with
  | more _ source =>
    rcases source with ⟨empty,_⟩ | ⟨_,_,present,packet⟩
    · rw [empty] at session; contradiction
    cases Option.some.inj (present.symm.trans session)
    rw [failure] at packet
    contradiction
  | connected empty => rw [empty] at session; contradiction
  | terminal present packet | events present packet =>
    cases Option.some.inj (present.symm.trans session)
    rw [failure] at packet
    contradiction

/-- A successful discovery reply either fails in the session reader or
extends the original log. Every admission of that reply stores precisely
the returned session and decoder tail, including the fallback cases. -/
theorem discovery (session : s.session = some old) (valid : old.StartupConsistent root log)
    (waiting : old.discoveryPending d.state.acknowledged)
    (read : old.client.seq.read lim s.incoming = .ok (d,next))
    {x : Reply} (reply : d.response = .reply x) :
    (ReadError s ∧ ∀ t stopped, ¬ Read s t stopped) ∨
    ∃ wire op, s.receivePointed old s.incoming = .ok (.ready wire (.response d) [] next,none) ∧
      d.entry = op.pending 0 ∧ wire.StartupConsistent root (log ++ [.answered d.state.acknowledged op x.data]) ∧
      ∀ t stopped, Read s t stopped → stopped = false ∧ Stored s t wire next := by
  rcases valid.route_discovery waiting read reply with ⟨err,batch,pace⟩ | ⟨wire,op,batch,pace,entry,good⟩
  · exact .inl (rejected_read session ⟨err,batch,pace⟩)
  have packet := reply_pointed batch pace (by simp [Pointer.refusal?,reply])
  exact .inr ⟨wire,op,packet,entry,good,fun _ _ path => live session packet good.1.2.1 path⟩

/-- Neither a conflicting extension opcode nor cursor recovery can
resurrect a failed discovery request. The setup-derived opcode invariant
and the zero-tag request establish both exclusions. -/
theorem discovery_error (active : Active s) (running : s.halted = false)
    (session : s.session = some old) (valid : old.StartupConsistent root log)
    (waiting : old.discoveryPending d.state.acknowledged)
    (read : old.client.seq.read lim s.incoming = .ok (d,next))
    {err : ServerError} (failure : d.response = .error err) : ReadError s := by
  rcases (active running old session).discovery_failure valid waiting read failure with
    ⟨e,batch,pace⟩ | ⟨_,batch,pace,closed,_⟩
  · obtain ⟨_,failed⟩ := pointed_rejected s (s := old) (r := s.incoming) ⟨e,batch,pace⟩
    exact receive_error session failed
  have clear : Pointer.refusal? (.response d) = none := by
    simp [Pointer.refusal?,failure,valid.discovery_tag waiting read,Pointer.Subject.ofTag_zero]
  exact terminal_error session (reply_pointed batch pace clear) closed failure


/-- In particular a committed discovery answer on an active driver
retains a reachable connection with the same root and the extended
monitor proof. No equality of the stored session is assumed. -/
theorem discovery_link (active : Active s) (running : s.halted = false)
    (session : s.session = some old) (valid : old.StartupConsistent root log)
    (waiting : old.discoveryPending d.state.acknowledged)
    (read : old.client.seq.read lim s.incoming = .ok (d,next))
    {x : Reply} (reply : d.response = .reply x) (path : Read s t stopped) :
    stopped = false ∧ t.halted = false ∧
    ∃ wire op, d.entry = op.pending 0 ∧ Stored s t wire next ∧ PacketReachable wire ∧
      wire.StartupConsistent root (log ++ [.answered d.state.acknowledged op x.data]) := by
  rcases discovery session valid waiting read reply with ⟨_,impossible⟩ | ⟨wire,op,_,entry,good,accepted⟩
  · exact False.elim (impossible t stopped path)
  obtain ⟨live,stored⟩ := accepted t stopped path
  have nextLive := stored.halted.trans running
  exact ⟨live,nextLive,wire,op,entry,stored,step active path nextLive wire stored.session,good⟩

/-- The admitted reply belongs to the exact outstanding monitor request.
Even a stale or closing reply preserves discovery and the unique refresh
protocol through all deferred batches. -/
theorem monitor_link (active : Active s) (running : s.halted = false)
    (session : s.session = some old) (valid : old.StartupConsistent root log)
    {serial : Nat} (frame : Packet.read lim s.incoming = .ok (p,next)) (tag : p.kind = .reply)
    (waiting : pending old.client.seq = some (serial,.randr .monitors))
    (path : Read s t stopped) :
    stopped = false ∧ t.halted = false ∧
    ∃ d wire data stale, Received lim old.client.seq s.incoming next .monitors serial d ∧
      d.response = .reply ⟨serial.toUInt16,.randr (.monitors data)⟩ ∧
      old.monitorTicket? serial = some stale ∧ MonitorOutcome old wire serial data ∧
      Stored s t wire next ∧ PacketReachable wire ∧ wire.StartupConsistent root log := by
  rcases installation s old frame tag waiting with bad | ⟨d,wire,_,data,cert,reply,batch,_,packet,outcome⟩
  · exact False.elim ((rejected_read session bad).2 t stopped path)
  have good := (valid.monitor_reply batch reply).2
  obtain ⟨stale,ticket⟩ := pending_ticket valid.1 waiting
  obtain ⟨live,stored⟩ := live session packet good.1.2.1 path
  have nextLive := stored.halted.trans running
  exact ⟨live,nextLive,d,wire,data,stale,cert,reply,ticket,outcome,stored,
    step active path nextLive wire stored.session,good⟩

/-- A monitor notification reaches the real reader as a checked event,
with no window input or frame notice. The stored session has exactly the
refresh effect specified by the phase of the previous request. -/
theorem refresh_link (active : Active s) (running : s.halted = false)
    (session : s.session = some old) (valid : old.StartupConsistent root log)
    {n : Nat} {k : Change}
    (packet : s.receivePointed old s.incoming = .ok (.ready wire (.monitor n k) events next,answer))
    (path : Read s t stopped) :
    stopped = false ∧ t.halted = false ∧
      Client.MonitorEvent old.client s.incoming next n k ∧ events = [] ∧ answer = none ∧
      old.RefreshEffect wire ∧ Stored s t wire next ∧ PacketReachable wire ∧
      wire.StartupConsistent root log := by
  obtain ⟨event,empty,no,batch,effect⟩ := invalidation s old packet
  have good := (valid.monitor_notification batch).2
  obtain ⟨live,stored⟩ := live session packet good.1.2.1 path
  have nextLive := stored.halted.trans running
  exact ⟨live,nextLive,event,empty,no,effect,stored,step active path nextLive wire stored.session,good⟩

/-- An error on a pending monitor request is fatal, including when the
ticket was already superseded by a new notification. -/
theorem monitor_error (active : Active s) (running : s.halted = false)
    (session : s.session = some old) (valid : old.StartupConsistent root log)
    {stale} (waiting : old.monitorTicket? d.state.acknowledged = some stale)
    (read : old.client.seq.read lim s.incoming = .ok (d,next))
    {err : ServerError} (failure : d.response = .error err) : ReadError s := by
  rcases (active running old session).monitor_failure valid waiting read failure with
    ⟨e,batch,pace⟩ | ⟨_,_,batch,pace,closed,_,_,_,_,_,_,tag⟩
  · exact (rejected_read session ⟨e,batch,pace⟩).1
  have clear : Pointer.refusal? (.response d) = none := by
    simp [Pointer.refusal?,failure,tag,Pointer.Subject.ofTag_zero]
  exact terminal_error session (reply_pointed batch pace clear) closed failure

/-- The outer reader chooses pacing first and then handles a cursor
refusal. Both decisions use the very same decoded packet and tail. -/
theorem pointed_history (path : PacketReachable old) (valid : old.StartupConsistent root log)
    (ok : s.receivePointed old r = .ok (.ready wire msg events next,answer))
    (alive : wire.client.closed = false) : old.ReadHistory wire root log r msg next := by
  have source {t msg events answer}
      (ok : s.receive old r = .ok (.ready t msg events next,answer)) :
      old.receiveBatches r = .ok (.ready t msg events next) ∨
      ∃ a, old.receivePaced r = .ok (.ready t msg events next,a) := by
    unfold Multi.State.receive at ok
    split at ok
    · exact .inr ⟨_,ok⟩
    cases batch : old.receiveBatches r with
    | error => rw [batch] at ok; contradiction
    | ok got => rw [batch] at ok; cases ok; exact .inl rfl
  cases read : s.receive old r with
  | error => simp [Multi.State.receivePointed,read,bind,Except.bind] at ok
  | ok pair =>
    obtain ⟨got,notice⟩ := pair
    cases got with
    | need => simp [Multi.State.receivePointed,read,bind,Except.bind,pure,Except.pure] at ok
    | ready =>
      simp only [Multi.State.receivePointed,read,bind,Except.bind,pure,Except.pure] at ok
      split at ok
      · cases ok
        exact .inl (path.spared_consistent valid (source read) (by assumption))
      cases ok
      rcases source read with batch | ⟨_,paced⟩
      · exact path.batch_consistent valid batch alive
      exact path.paced_consistent valid paced alive

/-- For an established connection, preserve the exact read branch.
A partial packet leaves the session and reader untouched. A terminal
read retains only a closed connection record. -/
def ReadOutcome (s t : Multi.State σ μ ε ρ lim) (stopped : Bool)
    (old : MultiSession.State lim) (root : UInt32) (log : List Client.DiscoveryRecord) : Prop :=
  (stopped = false ∧ t.session = some old ∧ old.StartupConsistent root log ∧
    ∃ n a, Waiting s t n ∧ s.receivePointed old s.incoming = .ok (.need n,a)) ∨
  ∃ wire msg events rest answer,
    s.receivePointed old s.incoming = .ok (.ready wire msg events rest,answer) ∧
    PacketReachable wire ∧
    ((stopped = false ∧ Stored s t wire rest ∧ old.ReadHistory wire root log s.incoming msg rest) ∨
     (stopped = true ∧ wire.client.closed = true ∧ Discarded t wire))

theorem read_outcome (before : PacketReachable old) (session : s.session = some old)
    (valid : old.StartupConsistent root log) (path : Read s t stopped) :
    ReadOutcome s t stopped old root log := by
  cases path.link with
  | more wait source =>
    rcases source with ⟨empty,_⟩ | ⟨_,_,present,packet⟩
    · rw [empty] at session; contradiction
    cases Option.some.inj (present.symm.trans session)
    exact .inl ⟨rfl,wait.session.trans session,valid,_,_,wait,packet⟩
  | connected empty => rw [empty] at session; contradiction
  | terminal present read closed _ stop =>
    cases Option.some.inj (present.symm.trans session)
    exact .inr ⟨_,_,_,_,_,read,.step before (pointed_step read),.inr ⟨rfl,closed,stop⟩⟩
  | events present read live stored =>
    cases Option.some.inj (present.symm.trans session)
    exact .inr ⟨_,_,_,_,_,read,.step before (pointed_step read),
      .inl ⟨rfl,stored,pointed_history before valid read live⟩⟩

/-- The next live packet has both an initialized connection trace and a
consistent chronological discovery history for its own setup root. -/
def Consistent (m : Multi.State σ μ ε ρ lim) : Prop :=
  m.halted = false → ∀ wire, m.session = some wire → PacketReachable wire ∧
    ∃ history, wire.StartupConsistent wire.client.choice.screen.root history

theorem read_consistent (before : Consistent s) (path : Read s t stopped) : Consistent t := by
  intro running wire stored
  cases path.link with
  | more wait => exact before (wait.halted.symm.trans running) wire (wait.session.symm.trans stored)
  | connected _ ok kept =>
    obtain rfl := Option.some.inj (stored.symm.trans kept.session)
    obtain ⟨_,good,reachable,_⟩ := linked s ok
    exact ⟨reachable,_,good⟩
  | events prior read live kept =>
    obtain rfl := Option.some.inj (stored.symm.trans kept.session)
    obtain ⟨reachable,_,good⟩ := before (kept.halted.symm.trans running) _ prior
    refine ⟨.step reachable (pointed_step read),?_⟩
    rcases pointed_history reachable good read live with same | ⟨_,_,_,_,_,_,_,_,after⟩
    · rw [same.1.1]; exact ⟨_,same⟩
    rw [after.1.1]; exact ⟨_,after⟩
  | terminal _ _ _ _ stop => rw [stop.halted] at running; contradiction

theorem deferred_consistent (before : Consistent s) (path : Deferred s t stopped) :
    Consistent t := by
  rcases path.link with ⟨_,same,_,halted⟩ | ⟨_,read,_⟩
  · exact fun live wire stored => before (halted.symm.trans live) wire (same.symm.trans stored)
  exact read_consistent before read

theorem display_consistent {bytes} (before : Consistent s)
    (ok : Multi.Admitted s (.display bytes) t) : Consistent t := by
  obtain ⟨running,same,_⟩ := display_link ok
  exact fun _ wire stored => before running wire (same.symm.trans stored)

/-! ## Initialized transport histories -/

variable {prior : Bool} {i : Multi.Input μ ρ} {reports : List (Windows.Output μ ε)}
  {b : Multi.Batch σ μ ε ρ lim} {result : ForInStep (Multi.Batch σ μ ε ρ lim)}
  {edges : List (Multi.Edge σ μ ε ρ lim)} {edge : Multi.Edge σ μ ε ρ lim}

theorem Consistent.active (h : Consistent s) : Active s :=
  fun live w found => (h live w found).1

private theorem packets (h : Consistent s) : s.Packets s.halted := by
  intro live
  refine ⟨live,?_⟩
  intro w found
  obtain ⟨path,_,good⟩ := h live w found
  exact ⟨path,good.1.2.1⟩

/-- Recover the full chronological startup witness from reachability
and liveness, independently of any assumed discovery phase. -/
theorem of_packets (h : s.Packets prior) : Consistent s := by
  intro live w found
  obtain ⟨path,alive⟩ := (h live).2 w found
  exact ⟨path,path.consistent alive⟩

private theorem receive_packets (h : s.Packets prior) (path : Read s t stopped) :
    t.Packets prior := by
  intro live
  have old : s.halted = false := by
    cases path.link with
    | more wait => exact wait.halted.symm.trans live
    | connected _ _ kept | events _ _ _ kept => exact kept.halted.symm.trans live
    | terminal _ _ _ _ stop => rw [stop.halted] at live; contradiction
  exact ⟨(h old).1,(packets (read_consistent (of_packets h) path) live).2⟩

theorem iteration_consistent (h : Consistent b.1) (ok : iteration b = .ok result) :
    Consistent result.value.1 :=
  of_packets ((packets h).advance (receive_packets (packets h)) ok)

private theorem many (h : s.Packets prior) (run : Turns s reports t) : t.Packets prior := by
  induction run with
  | refl => exact h
  | step _ ok ih => exact ih.turn receive_packets ok

/-- A disconnected driver can drain local callbacks, but even subsequent
inputs and successful turns cannot restart it with a different setup. -/
theorem halted_forever (stop : s.halted = true) (run : Turns s reports t) :
    t.halted = true := by
  have h : s.Packets true := by intro live; rw [stop] at live; contradiction
  cases live : t.halted
  · have bad := (many h run live).1
    contradiction
  rfl

theorem turns_consistent (h : Consistent s) (run : Turns s reports t) : Consistent t :=
  of_packets (many (packets h) run)

/-- Includes a prefix of a failed or interrupted turn. A failed iteration
provides no new state for later transport operations. -/
theorem before_consistent (h : Consistent s) (pre : Before s i b) : Consistent b.1 := by
  induction pre with
  | start got => exact of_packets ((packets h).admitted got)
  | more _ call ih => exact iteration_consistent ih call

/-- Both ends of every committed edge, including an early done result. -/
theorem member_consistent (h : Consistent s) (run : Installation.Execution s reports edges t)
    (mem : edge ∈ edges) :
    iteration edge.1 = .ok edge.2 ∧ Consistent edge.1.1 ∧ Consistent edge.2.value.1 := by
  induction run with
  | empty => simp at mem
  | more earlier trace ih =>
    rcases List.mem_append.mp mem with old | recent
    · exact ih old
    obtain ⟨_,_,got,_,loop,_⟩ := trace
    have ok := (loop.member recent).1
    have pre := before_consistent (turns_consistent h earlier.turns) (loop.before (.start got) recent)
    exact ⟨ok,pre,iteration_consistent pre ok⟩

/-- Ordinary, input method and restricted starts, with every host switch.
On a fresh start there is no inherited wire or pending reply. -/
theorem initialized {profile : Option Windows.Restricted.Profile} {p : Program σ μ ε ρ}
    {cfg : Backend.Config μ lim} {name data : ByteArray} {mode : Runtime.Mode μ} {now : Instant}
    {ime : Bool} {out : Multi.Output μ ε}
    (ok : Multi.Opened p cfg name data mode now profile ime s out)
    (requested available paced latched : Bool) :
    let shared := if profile.isSome then false else requested && available
    let m := ((s.share shared).pace paced).latch latched
    Consistent m ∧ ∀ {seen t}, Turns m seen t → Consistent t := by
  intro shared m
  have empty : m.session = none := (opened ok requested available paced latched).1
  have h : Consistent m := by
    intro live w present
    rw [empty] at present
    contradiction
  exact ⟨h,fun run => turns_consistent h run⟩

/-- Consequences of discovery at one live driver state. Serial numbers
are absolute FIFO positions. Claims from other clients of the same FIFO
cannot identify a monitor ticket, even after invalidation. -/
structure MonitorQueue (s : Multi.State σ μ ε ρ lim) (old : MultiSession.State lim)
    (log : List Client.DiscoveryRecord) : Prop where
  reachable : PacketReachable old
  startup : old.StartupConsistent old.client.choice.screen.root log
  ticket : ∀ n,
    (∃ stale, old.monitorTicket? n = some stale) ↔
      ∃ p, Client.Outstanding old.client.seq n p ∧ p.reply = some (.randr .monitors)
  separate : ∀ n stale, old.monitorTicket? n = some stale →
    ¬ old.client.peers.Claims n ∧ ¬ old.client.xdnd.Claims n ∧
    (∀ watch, old.client.settings = some watch → ¬ watch.Claims n) ∧
    ¬ old.selections.Claims n ∧ ¬ old.drops.Claims n
  poll : ∀ w, old.poll = .ok (some w) →
    w.state.StartupConsistent old.client.choice.screen.root (log ++ old.discoveryWrites w) ∧
    (w.retry = true ↔ Sequence.needsBarrier old.client.seq lim) ∧
    (w.retry = true → old.BarrierKept w)
  rejected : Rejected old s.incoming → ReadError s ∧ ∀ t stopped, ¬ Read s t stopped
  failure : ∀ (d : Sequence.Delivery) stale next err,
    old.monitorTicket? d.state.acknowledged = some stale →
    old.client.seq.read lim s.incoming = .ok (d,next) → d.response = .error err →
    ReadError s ∧ ∀ t stopped, Deferred s t stopped →
      stopped = false ∧ t.session = s.session ∧ t.incoming = s.incoming ∧ t.halted = s.halted
  read : ∀ t stopped, Read s t stopped →
    ReadOutcome s t stopped old old.client.choice.screen.root log
  reply : ∀ p next n t stopped, Packet.read lim s.incoming = .ok (p,next) → p.kind = .reply →
    pending old.client.seq = some (n,.randr .monitors) → Read s t stopped →
    stopped = false ∧ t.halted = false ∧
    ∃ d wire data stale, Received lim old.client.seq s.incoming next .monitors n d ∧
      d.response = .reply ⟨n.toUInt16,.randr (.monitors data)⟩ ∧
      old.monitorTicket? n = some stale ∧ MonitorOutcome old wire n data ∧
      Stored s t wire next ∧ PacketReachable wire ∧
      wire.StartupConsistent old.client.choice.screen.root log
  refresh : ∀ wire n k events next answer t stopped,
    s.receivePointed old s.incoming = .ok (.ready wire (.monitor n k) events next,answer) →
    Read s t stopped → stopped = false ∧ t.halted = false ∧
      Client.MonitorEvent old.client s.incoming next n k ∧ events = [] ∧ answer = none ∧
      old.RefreshEffect wire ∧ Stored s t wire next ∧ PacketReachable wire ∧
      wire.StartupConsistent old.client.choice.screen.root log

/-- No history premise is required of the caller. Halting can retain
a closed record, which the scheduler never uses for another read. -/
def Monitored (s : Multi.State σ μ ε ρ lim) : Prop :=
  s.halted = false → ∀ wire, s.session = some wire → ∃ log, MonitorQueue s wire log

theorem Consistent.monitored (h : Consistent s) : Monitored s := by
  intro live old present
  obtain ⟨path,log,good⟩ := h live old present
  refine ⟨log,path,good,?_,fun _ _ => path.monitor_separate good.1,?_,rejected_read present,?_,
    fun _ _ => read_outcome path present good,
    fun _ _ _ _ _ => monitor_link h.active live present good,
    fun _ _ _ _ _ _ _ _ => refresh_link h.active live present good⟩
  · intro n
    constructor
    · rintro ⟨_,hit⟩
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,out⟩ := good.1.ticket hit
      exact ⟨_,out,rfl⟩
    rintro ⟨_,out,kind⟩
    exact good.1.pending out kind
  · intro w ok
    obtain ⟨retry,kept,_⟩ := MultiSession.State.poll_pressure ok
    exact ⟨good.poll ok,retry,kept⟩
  intro d stale next err waiting got failed
  have bad := monitor_error h.active live present good waiting got failed
  refine ⟨bad,?_⟩
  intro t stopped step
  cases step with
  | packet _ call _ => exact False.elim (bad.no_commit _ call)
  | wait | pump => exact ⟨rfl,rfl,rfl,rfl⟩
  | filter _ _ path =>
    obtain ⟨_,_,_,_,_,update⟩ := path
    repeat' split at update
    all_goals cases update; exact ⟨rfl,rfl,rfl,rfl⟩

end Link

end LeanGtk.X11.RandR
