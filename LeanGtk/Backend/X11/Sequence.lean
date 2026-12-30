import LeanGtk.Backend.X11.RandR
import LeanGtk.Backend.X11.Wire.Error
import LeanGtk.Backend.X11.Wire.Shm
import LeanGtk.Backend.X11.Wire.PresentRequest

/-! # X11 sequence numbers (Plan.md §3.4, §4.10 B-3)

The [core protocol](https://www.x.org/releases/X11R7.7/doc/xproto/x11protocol.html)
numbers requests from one and returns the low sixteen bits in ordered responses.
Keep even void requests until a later response rules out errors. Events never
consume a request. Reserve the final slot for a GetInputFocus round trip.
-/

namespace LeanGtk.X11.Sequence

open Bytes Wire

/-- One supported request, before encoding. -/
inductive Operation where
  | window (op : WindowRequest)
  | graphics (op : GraphicsRequest)
  | randr (ext : RandR.Extension) (root : UInt32) (version : Option RandR.Version)
      (op : RandR.Operation)
  | shm (ext : Shm.Extension) (op : Shm.Operation)
  | present (ext : PresentExt.Extension) (op : PresentExt.Operation)
  | xkb (ext : Xkb.Extension) (op : Xkb.Operation)
  /-- `XkbGetMap` for the symbols of all keys. `first` and `last` are the keycodes of the setup, which
  bound the answer. The request itself does not hold them. -/
  | keySymbols (ext : Xkb.Extension) (first last : UInt8)

/-- Bytes of the texts, properties and pixels that a request carries. Its other fields have a fixed size. -/
def Operation.payload : Operation → Nat
  | .window op => match op with
    | .createWindow _ _ _ _ _ _ _ _ _ _ v | .changeWindowAttributes _ v => v.words.size
    | .configureWindow _ _ b | .internAtom _ b | .changeProperty _ _ _ _ _ b | .sendEvent _ _ _ b => b.size
    | _ => 0
  | .graphics op => match op with
    | .createGC _ _ v | .changeGC _ v => v.words.size
    | .openFont _ b | .setDashes _ _ b | .setClipRectangles _ _ _ _ b | .queryExtension b => b.size
    | .putImage _ _ _ _ _ _ _ _ _ b => b.size
    | _ => 0
  | _ => 0

/-- Only the expected response and correlation metadata survive transmission. -/
structure Pending where
  opcode : UInt8
  reply : Option ReplyKind
  tag : Nat
  sync : Bool
  minor : UInt16 := 0
  /-- The window that the request named, where an error can be about another program's window. -/
  subject : Option UInt32 := none
  deriving DecidableEq, Repr

/-- The window named by one of the four requests that a clipboard or drag transfer sends to a
window of another program. That window can go away at any time. -/
def Operation.subject : Operation → Option UInt32
  | .window (.changeWindowAttributes w _) => some w
  | .window (.changeProperty _ w ..) => some w
  | .window (.getProperty _ w ..) => some w
  | .window (.sendEvent _ w ..) => some w
  | _ => none

/-- Only `UseExtension` has a reply. -/
def _root_.LeanGtk.X11.Xkb.Operation.reply : Xkb.Operation → Option ReplyKind
  | .useExtension .. => some .xkbVersion
  | .selectEvents _ => none

/-- The caller's tag is opaque. Internal barriers have a distinct sync flag. -/
def Operation.pending (op : Operation) (tag : Nat) : Pending :=
  match op with
  | .window x => ⟨x.opcode,x.reply,tag,false,0,(Operation.window x).subject⟩
  | .graphics x => ⟨x.opcode,x.reply,tag,false,0,none⟩
  | .randr e _ _ x => ⟨e.opcode,x.expected.map ReplyKind.randr,tag,false,x.minor.toUInt16,none⟩
  | .shm e x => ⟨e.opcode,if x = .queryVersion then some .shmVersion else none,tag,false,x.minor.toUInt16,none⟩
  | .present e x => ⟨e.opcode,if x = .queryVersion then some .presentVersion else none,tag,false,x.minor.toUInt16,none⟩
  | .xkb e x => ⟨e.opcode,x.reply,tag,false,x.minor.toUInt16,none⟩
  | .keySymbols e first last => ⟨e.opcode,some (.keySymbols first last),tag,false,8,none⟩

/-- Two-list FIFO. The acknowledged serial is inclusive and never wraps. -/
structure State where
  acknowledged : Nat := 0
  front : List Pending := []
  back : List Pending := []
  count : Nat := 0
  locked : Bool := false
  size : front.length + back.length = count := by decide
  bound : count < 65536 := by decide

/-- Absolute serial for the next emitted request. -/
def State.next (s : State) : Nat := s.acknowledged + s.count + 1

/-- Outstanding requests in wire order, starting at acknowledged + 1. -/
def State.pending (s : State) : List Pending := s.front ++ s.back.reverse

/-- The forced round trip has no effect on input focus. -/
def barrier : Pending := ⟨43,some .getInputFocus,0,true,0,none⟩

/-- Commit this transition when the encoded bytes enter the output queue.
If sync is set, resubmit the original operation after receiving the barrier. -/
structure Sent where
  serial : Nat
  bytes : ByteArray
  entry : Pending
  state : State

private def enqueue (s : State) (h : s.count < 65535) (p : Pending) (bytes : ByteArray) : Sent :=
  ⟨s.next,bytes,p,⟨s.acknowledged,s.front,p :: s.back,s.count+1,p.sync,
    by simp [← Nat.add_assoc,s.size],by omega⟩⟩

/-- Use the configured queue limit, capped below the wire sequence space. -/
def capacity (lim : Limits) : Nat := min lim.eventQueue 65535

/-- A single slot accommodates a request with its own reply but cannot
guarantee progress for a void request. -/
def needsBarrier (s : State) (lim : Limits) : Prop :=
  s.count + 1 = capacity lim ∧ 1 < capacity lim

/-- Compare the reserved slot with the configured queue size. -/
instance (s : State) (lim : Limits) : Decidable (needsBarrier s lim) := by
  unfold needsBarrier; infer_instance

/-- None means blocked awaiting a response. Use fixed limits per connection.
An encoding error consumes no serial. -/
def State.issue (s : State) (lim : Limits) (caps : Request.Caps) (op : Operation)
    (tag : Nat) : Result (Option Sent) :=
  if s.locked then .ok none
  else if capacity lim = 0 then .error (.limitExceeded .eventQueue 1 lim.eventQueue)
  else if h : s.count < capacity lim then
    have room : s.count < 65535 := Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)
    if needsBarrier s lim then
      match WindowRequest.getInputFocus.encode lim caps with
      | .error e => .error e
      | .ok b => .ok (some (enqueue s room barrier b))
    else if capacity lim = 1 && (op.pending tag).reply.isNone then
      .error (.limitExceeded .eventQueue 2 lim.eventQueue)
    else
      match (match op with
        | .window x => x.encode lim caps
        | .graphics x => x.encode lim caps
        | .randr e root v x => RandR.encode lim caps e root v x
        | .shm e x => x.encode lim caps e
        | .present e x => x.encode lim caps e
        | .xkb e x => x.encode lim caps e
        | .keySymbols e .. => XkbMap.encode lim caps e.opcode) with
      | .error e => .error e
      | .ok b => .ok (some (enqueue s room (op.pending tag) b))
  else .ok none

private structure Head (s : State) where
  entry : Pending
  rest : State
  items : s.pending = entry :: rest.pending
  advance : rest.acknowledged = s.acknowledged + 1
  smaller : s.count = rest.count + 1

private def pop (s : State) (front back : List Pending)
    (items : s.pending = front ++ back.reverse) : Option (Head s) :=
  match front with
  | [] => none
  | e :: tail =>
    have len : s.count = tail.length + back.length + 1 := by
      simpa [State.pending,s.size] using congrArg List.length items
    some ⟨e,⟨s.acknowledged+1,tail,back,s.count-1,s.locked && s.count != 1,
      by omega,by have := s.bound; omega⟩,items,rfl,by simp; omega⟩

private def first (s : State) : Option (Head s) :=
  if h : s.front = [] then pop s s.back.reverse [] (by simp [State.pending,h])
  else pop s s.front s.back rfl

/-- A match retires only earlier void requests followed by the named entry. -/
def Matched (s : State) (seq : UInt16) (p : Pending) (t : State) : Prop :=
  t.acknowledged.toUInt16 = seq ∧ s.acknowledged < t.acknowledged ∧ t.next = s.next ∧
  ∃ before : List Pending, s.pending = before ++ p :: t.pending ∧
    before.all (fun x => x.reply.isNone) ∧ t.acknowledged = s.acknowledged + before.length + 1

private structure Found (s : State) (seq : UInt16) where
  entry : Pending
  state : State
  valid : Matched s seq entry state

private def seek (start s : State) (seq : UInt16)
    (liftMatch : ∀ p t, Matched s seq p t → Matched start seq p t) : Option (Found start seq) :=
  match first s with
  | none => none
  | some x =>
    have a := x.advance
    have b := x.smaller
    have n : x.rest.next = s.next := by unfold State.next; omega
    if h : x.rest.acknowledged.toUInt16 = seq then
      some ⟨x.entry,x.rest,liftMatch _ _ ⟨h,by omega,n,[],x.items,rfl,a⟩⟩
    else if k : x.entry.reply.isNone then
      seek start x.rest seq (by
        intro p t matched
        obtain ⟨w,l,r,pre,items,v,c⟩ := matched
        exact liftMatch p t ⟨w,by omega,r.trans n,x.entry :: pre,by rw [x.items,items]; rfl,
          by simp [k,v],by simp; omega⟩)
    else none
termination_by s.count
decreasing_by omega

/-- A valid server error resolves the same request as a successful response. -/
inductive Response where
  | reply (value : Reply)
  | error (value : ServerError)

/-- The sequence field of the actual decoded packet. -/
def Response.sequence : Response → UInt16
  | .reply x => x.sequence
  | .error x => x.sequence

/-- The server says that the window named by the request does not exist. -/
def Response.gone : Response → Bool
  | .error e => e.code == .window
  | .reply _ => false

/-- The retired entry and new state. Its acknowledged serial identifies the request. -/
structure Delivery where
  entry : Pending
  state : State
  response : Response

/-- Match a complete reply or error, including the extension minor opcode.
Dispatch events separately. -/
def State.read (s : State) (lim : Limits) : Decoder Delivery := fun r =>
  let bad := Except.error (.malformed r.source r.pos "unexpected X11 response")
  match Packet.read lim r with
  | .error e => .error e
  | .ok (p,_) =>
    match seek s s p.sequence (fun _ _ h => h) with
    | none => bad
    | some y =>
      match p.kind,y.entry.reply with
      | .reply,some k =>
        match Reply.read lim k r with
        | .error e => .error e
        | .ok (x,t) =>
          if x.sequence = p.sequence then .ok (⟨y.entry,y.state,.reply x⟩,t) else bad
      | .error,_ =>
        match ServerError.read lim r with
        | .error e => .error e
        | .ok (x,t) =>
          if x.sequence = p.sequence ∧ x.major = y.entry.opcode ∧
              (x.major < 128 ∨ x.minor = y.entry.minor) then .ok (⟨y.entry,y.state,.error x⟩,t)
          else bad
      | _,_ => bad

/-- The entry determines the reply decoder or the expected error opcode. -/
def Delivery.Valid (d : Delivery) (lim : Limits) (r t : Reader) : Prop :=
  match d.response with
  | .reply x => ∃ k, d.entry.reply = some k ∧ Reply.read lim k r = .ok (x,t)
  | .error x => d.entry.opcode = x.major ∧ (x.major < 128 ∨ x.minor = d.entry.minor) ∧
      ServerError.read lim r = .ok (x,t)

/-- Successful reads certify the queue position and decoder used. -/
theorem State.read_ok {s : State} {lim : Limits} {r t : Reader} {d : Delivery}
    (h : s.read lim r = .ok (d,t)) :
    Matched s d.response.sequence d.entry d.state ∧ d.Valid lim r t := by
  unfold read at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i y _
  split at h <;> try contradiction
  · rename_i k _ kind
    split at h <;> try contradiction
    rename_i x tail decoded
    split at h <;> try contradiction
    rename_i eq
    cases h
    exact ⟨by simp only [Response.sequence,eq]; exact y.valid,k,kind,decoded⟩
  · split at h <;> try contradiction
    rename_i x tail decoded
    split at h <;> try contradiction
    rename_i eq
    cases h
    exact ⟨by simp only [Response.sequence,eq.1]; exact y.valid,eq.2.1.symm,eq.2.2,decoded⟩

/-- Issuance appends exactly one entry, reserving the last slot for a barrier. -/
theorem State.issue_ok {s : State} {lim : Limits} {caps : Request.Caps} {op : Operation}
    {tag : Nat} {x : Sent} (h : s.issue lim caps op tag = .ok (some x)) :
    x.serial = s.next ∧ x.state.pending = s.pending ++ [x.entry] ∧
    x.state.acknowledged = s.acknowledged ∧ x.state.count = s.count + 1 ∧
    x.state.count ≤ lim.eventQueue ∧ x.state.locked = x.entry.sync ∧
    x.entry = (if needsBarrier s lim then barrier else op.pending tag) ∧
    (x.entry.sync → WindowRequest.getInputFocus.encode lim caps = .ok x.bytes) := by
  unfold issue at h
  split at h <;> try solve | cases h
  split at h <;> try solve | cases h
  split at h <;> try solve | cases h
  rename_i room
  have bound : s.count + 1 ≤ lim.eventQueue := Nat.le_trans room (Nat.min_le_left _ _)
  split at h
  · rename_i limit
    split at h <;> try contradiction
    cases h
    simp [enqueue,State.pending,limit,bound]
    intro _; assumption
  · rename_i limit
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    simp [enqueue,State.pending,limit,bound]
    cases op <;> simp [Operation.pending]

/-- One additional pending request with no intervening acknowledgement. -/
structure Push (q t : State) (p : Pending) : Prop where
  acknowledged : t.acknowledged = q.acknowledged
  next : t.next = q.next + 1
  pending : t.pending = q.pending ++ [p]

/-- Every actual write, including a forced synchronization, appends to the
same FIFO and advances exactly one absolute serial. -/
theorem State.issue_push {s : State} {lim : Limits} {caps : Request.Caps} {op : Operation}
    {tag : Nat} {x : Sent} (h : s.issue lim caps op tag = .ok (some x)) :
    Push s x.state x.entry ∧
      (x.entry.sync = true → x.entry = barrier) ∧
      (x.entry.sync = false → x.entry = op.pending tag) := by
  obtain ⟨_,items,ack,count,_,_,entry,_⟩ := State.issue_ok h
  refine ⟨⟨ack,by simp [next,ack,count,Nat.add_assoc],items⟩,?_⟩
  split at entry
  · simp [entry,barrier]
  · rw [entry]
    cases op <;> simp [Operation.pending]

/-! ## Requests that take no selection (review/PLAN.md §3c) -/

/-- The operation asks for the ownership of a selection. -/
def Operation.claims : Operation → Bool
  | .window (.setSelectionOwner ..) => true
  | _ => false

/-- These bytes are one whole request, and it is not SetSelectionOwner. -/
def Plain (b : ByteArray) : Prop :=
  ∃ op detail l, Request.readHeader b = .ok ⟨op,detail,l⟩ ∧ b.size = 4*l.units ∧ op ≠ 22

/-- These bytes are whole requests, one after the other as the server reads them by their length
fields. None of them is SetSelectionOwner. -/
inductive Unclaiming : ByteArray → Prop where
  | none : Unclaiming .empty
  | more {front b : ByteArray} (before : Unclaiming front) (last : Plain b) : Unclaiming (front ++ b)

theorem Plain.alone {b : ByteArray} (h : Plain b) : Unclaiming b := by
  simpa using Unclaiming.none.more h

theorem Unclaiming.append {a b : ByteArray} (first : Unclaiming a) (rest : Unclaiming b) :
    Unclaiming (a ++ b) := by
  induction rest with
  | none => simpa using first
  | more _ last ih => rw [← ByteArray.append_assoc]; exact ih.more last

private theorem Plain.law {lim : Limits} {caps : Request.Caps} {f : Fields} {b : ByteArray}
    (h : f.WireLaw lim caps b) (other : f.opcode ≠ 22) : Plain b := by
  obtain ⟨l,header,_,_,_,size,_⟩ := h
  exact ⟨_,_,l,header,size,other⟩

private theorem Plain.payload {lim : Limits} {caps : Request.Caps} {op detail : UInt8}
    {data b : ByteArray} (h : Request.encodePayload lim caps op detail data = .ok b)
    (other : op ≠ 22) : Plain b := by
  rw [Request.encodePayload_eq] at h
  obtain ⟨l,plan,rfl,size⟩ := Request.encoded _ _ _ _ h
  exact ⟨_,_,l,Request.read_header _ _ _ _ caps (Request.plan_ok _ _ _ _ _ plan).2.1,size,other⟩

/-- A request without a body is whole. -/
theorem Plain.encoded {lim : Limits} {caps : Request.Caps} {r : Request} {b : ByteArray}
    (h : r.encode lim caps = .ok b) (other : r.opcode ≠ 22) : Plain b := by
  obtain ⟨l,plan,rfl,size⟩ := Request.encoded _ _ _ _ h
  exact ⟨_,_,l,Request.read_header _ _ _ _ caps (Request.plan_ok _ _ _ _ _ plan).2.1,size,other⟩

private theorem high {n : UInt8} (h : 128 ≤ n) : n ≠ 22 := by
  rintro rfl; exact absurd h (by decide)

/-- Every other request of a window is a whole request with another number. -/
theorem Plain.window {lim : Limits} {caps : Request.Caps} {op : WindowRequest} {b : ByteArray}
    (h : op.encode lim caps = .ok b) (other : (Operation.window op).claims = false) : Plain b := by
  refine .law (WindowRequest.wire _ _ _ _ h).2 ?_
  rw [WindowRequest.opcode_eq]
  cases op <;> first
    | (simp [WindowRequest.opcode]; done)
    | (simp [Operation.claims] at other)

private theorem Plain.symbols {lim : Limits} {caps : Request.Caps} {major : UInt8} {b : ByteArray}
    (h : XkbMap.encode lim caps major = .ok b) : Plain b := by
  have valid := (XkbMap.encode_wire h).1
  unfold XkbMap.encode at h
  split at h
  · contradiction
  exact Plain.encoded (r := XkbMap.request major) h (high valid)

/-- The queue sends the operation that it was given, or the round trip that goes before it. So it
sends SetSelectionOwner only if it was asked to. -/
theorem State.issue_plain {s : State} {lim : Limits} {caps : Request.Caps} {op : Operation}
    {tag : Nat} {x : Sent} (h : s.issue lim caps op tag = .ok (some x)) (other : op.claims = false) :
    Plain x.bytes := by
  unfold issue at h
  split at h <;> try solve | cases h
  split at h <;> try solve | cases h
  split at h <;> try solve | cases h
  split at h
  · split at h <;> try contradiction
    rename_i encoded
    cases h
    exact .window encoded rfl
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i encoded
  cases h
  cases op with
  | window x => exact .window encoded other
  | graphics x =>
    obtain ⟨valid,law⟩ := GraphicsRequest.wire _ _ _ _ encoded
    refine .law law ?_
    rw [GraphicsRequest.opcode_eq]
    cases x <;> first
      | (simp [GraphicsRequest.opcode]; done)
      | exact high (of_decide_eq_true valid)
  | randr e root v x =>
    obtain ⟨valid,_,_,law,_⟩ := RandR.encode_wire encoded
    simp only [RandR.Extension.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
    exact .law law (high valid.1.1)
  | shm e x =>
    obtain ⟨valid,_,law⟩ := Shm.Operation.wire encoded
    simp only [Shm.Extension.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
    exact .law law (high valid.1.1.1)
  | present e x =>
    obtain ⟨valid,_,law⟩ := PresentExt.Operation.wire encoded
    exact .law law (high (of_decide_eq_true valid))
  | xkb e x =>
    obtain ⟨valid,_,raw⟩ := Xkb.Operation.encode_ok encoded
    simp only [Xkb.Extension.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
    exact .payload raw (high valid.1.1)
  | keySymbols e _ _ =>
    exact .symbols encoded

/-- The number that the queue keeps for a packet decides. A packet that is kept under another number
than that of SetSelectionOwner is another request. -/
theorem State.issue_other {s : State} {lim : Limits} {caps : Request.Caps} {op : Operation}
    {tag : Nat} {x : Sent} (h : s.issue lim caps op tag = .ok (some x)) (other : x.entry.opcode ≠ 22) :
    Plain x.bytes := by
  cases claims : op.claims with
  | false => exact issue_plain h claims
  | true =>
    obtain ⟨_,_,_,_,_,_,entry,round⟩ := issue_ok h
    split at entry
    · exact .window (round (by rw [entry]; rfl)) rfl
    · refine absurd ?_ other
      rw [entry]
      unfold Operation.claims at claims
      split at claims
      · rfl
      · contradiction

end LeanGtk.X11.Sequence
