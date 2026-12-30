import LeanGtk.Backend.X11.Wire.GraphicsRequest
import LeanGtk.Backend.X11.Wire.Event

/-!
# RandR 1.5 discovery and monitor invalidation (Plan.md §4.10)

X.Org xorgproto randrproto.txt §§5.6, 6, 7 and Appendix A, and
include/X11/extensions/{randr,randrproto}.h. The old appendix omits
get_active from RRGetMonitors. Use the twelve-byte xRRGetMonitorsReq
with get_active set as specified in the request description.

The connection must associate QueryExtension and QueryVersion responses
with its own requests before using the returned opcode and event base.
Only the connection's setup root is a valid target for this subscription.
-/

namespace LeanGtk.X11.RandR
open Bytes Wire

/-- Use the normal core reply decoder for the initial extension query. -/
def query : GraphicsRequest := .queryExtension "RANDR".toUTF8

/-- Connection-local extension identifiers from QueryExtension. -/
structure Extension where
  opcode : UInt8
  firstEvent : UInt8
  deriving DecidableEq, Repr

/-- Both fixed event codes must fit below the synthetic bit and be
outside the core event range. -/
def Extension.valid (e : Extension) : Bool :=
  e.opcode ≥ 128 && e.firstEvent ≥ 64 && e.firstEvent ≤ 126

/-- Absence of the extension is normal and selects the fallback scale. -/
def discover : ReplyData → Result (Option Extension)
  | .extension false .. => .ok none
  | .extension true op first _ =>
    let e : Extension := ⟨op,first⟩
    if e.valid then .ok (some e) else .error (.protocol "RandR" "invalid extension codes")
  | _ => .error (.protocol "RandR" "expected QueryExtension reply")

/-- Only QueryVersion is legal before the version reply. -/
inductive Operation where
  | queryVersion
  | selectInput (enable : Bool)
  | getMonitors
  deriving DecidableEq, Repr

/-- Protocol minor opcode used for error correlation. -/
def Operation.minor : Operation → UInt8
  | .queryVersion => 0
  | .selectInput _ => 4
  | .getMonitors => 42

/-- For the outstanding sequence table. -/
def Operation.expected : Operation → Option Expected
  | .queryVersion => some .version
  | .getMonitors => some .monitors
  | .selectInput _ => none

/-- Screen, CRTC, output and resource changes, matching change? below. -/
def changeMask : UInt16 := 0x47

private def packet (e : Extension) (root : UInt32) (op : Operation) : Request :=
  let w := Writer.empty 8
  match op with
  | .queryVersion => ⟨e.opcode,op.minor,((w.u32le 1).u32le 5).bytes⟩
  | .selectInput on =>
    ⟨e.opcode,op.minor,(((w.u32le root).u16le (if on then changeMask else 0)).u16le 0).bytes⟩
  | .getMonitors => ⟨e.opcode,op.minor,(((w.u32le root).u8 1).zeros 3).bytes⟩

/-- Emit exactly one request with the negotiated major opcode and root. -/
def encode (lim : Limits) (caps : Request.Caps) (e : Extension) (root : UInt32)
    (v : Option Version) (op : Operation) : Result ByteArray :=
  if !e.valid || root == 0 || caps.standard < 3 then
    .error (.invalidArgument "invalid RandR extension, root or request limit")
  else if op != .queryVersion && !v.any Version.supported then
    .error (.unsupported "RandR 1.5 required")
  else (packet e root op).encode lim caps

/-- The model decoder reads back the negotiated opcode, minor and payload. -/
theorem encode_request {lim : Limits} {caps : Request.Caps} {e : Extension}
    {root : UInt32} {v : Option Version} {op : Operation} {b : ByteArray}
    (ok : encode lim caps e root v op = .ok b) :
    decodeRequest lim caps b = .ok (packet e root op) := by
  unfold encode at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  exact decodeRequest_encode _ _ _ _ ok

/-- The root window that the operation names on the wire. QueryVersion names none. -/
def Operation.target (root : UInt32) : Operation → Option UInt32
  | .queryVersion => none
  | .selectInput _ | .getMonitors => some root

/-- The same request as separate fields in protocol order, for the wire laws. We speak version
1.5, and ask for active monitors only. -/
def Operation.fields (major : UInt8) (root : UInt32) (op : Operation) : Fields :=
  ⟨major,op.minor,match op with
    | .queryVersion => Fields.w32 1 ++ Fields.w32 5
    | .selectInput on =>
      Fields.w32 root ++ Fields.w16 (if on then changeMask else 0) ++ Fields.w16 0
    | .getMonitors =>
      Fields.w32 root ++ Fields.w8 1 ++ Fields.w8 0 ++ Fields.w8 0 ++ Fields.w8 0,.empty⟩

private theorem packet_fields (e : Extension) (root : UInt32) (op : Operation) :
    packet e root op = (op.fields e.opcode root).packet := by
  have pad : Request.pad .empty = .empty := by rfl
  have empty (n : Nat) : (ByteArray.emptyWithCapacity n).data = #[] := rfl
  cases op <;>
    simp only [packet,Operation.fields,Fields.packet,Operation.minor,pad,Request.mk.injEq,
      true_and] <;>
    apply ByteArray.ext <;>
    simp [Writer.u32le,Writer.u16le,Writer.u8,Writer.zeros,Writer.empty,Fields.w32,Fields.w16,
      Fields.w8,empty,Fold.range]

private def parse (r : Request) : Option (Option UInt32 × Operation) := do
  let b := r.body
  match r.detail with
  | 0 => return (none,.queryVersion)
  | 4 =>
    let (root,b) ← Fields.r32 b
    let (mask,_) ← Fields.r16 b
    return (some root,.selectInput (mask != 0))
  | 42 =>
    let (root,_) ← Fields.r32 b
    return (some root,.getMonitors)
  | _ => none

/-- Model of the server's decoder: the named root window, if any, and the operation. Reject
another major opcode and constant or unused fields that differ from ours. -/
def decodeOperation (lim : Limits) (caps : Request.Caps) (e : Extension) (b : ByteArray) :
    Result (Option UInt32 × Operation) := do
  let r ← decodeRequest lim caps b
  let some (root,op) := parse r | throw (.malformed "X11 request" 0 "invalid RandR request")
  if (op.fields e.opcode (root.getD 0)).packet = r then return (root,op)
  else throw (.malformed "X11 request" 0 "invalid RandR request")

private theorem parse_fields (major : UInt8) (root : UInt32) (op : Operation) :
    parse (op.fields major root).packet = some (op.target root,op) := by
  have pad : Request.pad .empty = .empty := by rfl
  cases op with
  | queryVersion => rfl
  | selectInput on =>
    simp only [parse,Operation.fields,Fields.packet,Operation.minor,pad,ByteArray.append_assoc]
    simp only [Fields.read32,Fields.read16,bind,Option.bind,pure,Operation.target]
    cases on <;> rfl
  | getMonitors =>
    simp only [parse,Operation.fields,Fields.packet,Operation.minor,pad,ByteArray.append_assoc]
    simp only [Fields.read32,bind,Option.bind,pure,Operation.target]

/-- Accepted requests have the exact frame, opcode, minor opcode and size, and the model of the
server's decoder recovers the root window and the operation. -/
theorem encode_wire {lim : Limits} {caps : Request.Caps} {e : Extension}
    {root : UInt32} {v : Option Version} {op : Operation} {b : ByteArray}
    (ok : encode lim caps e root v op = .ok b) :
    e.valid ∧ root ≠ 0 ∧ (op ≠ .queryVersion → v.any Version.supported) ∧
    (op.fields e.opcode root).WireLaw lim caps b ∧
      decodeOperation lim caps e b = .ok (op.target root,op) := by
  have back := encode_request ok
  unfold encode at ok
  split at ok
  · contradiction
  rename_i good
  split at ok
  · contradiction
  rename_i version
  rw [packet_fields] at ok back
  have same : (op.fields e.opcode ((op.target root).getD 0)).packet =
      (op.fields e.opcode root).packet := by cases op <;> rfl
  simp only [Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,decide_eq_true_eq,not_or,
    Bool.not_eq_false] at good
  refine ⟨good.1.1,good.1.2,?_,Fields.wire _ _ _ _ ((Fields.encode_eq ..).trans ok),?_⟩
  · intro other
    simpa [other] using version
  · simp only [decodeOperation,back,bind,Except.bind,parse_fields,same,↓reduceIte,pure,Except.pure]

private def skip (n : Nat) : Decoder Unit := fun r => r.skip n

private def body (lim : Limits) (kind : Expected) : Decoder Response := do
  skip 8
  replyBody lim kind

/-- Read a matched request's complete reply from a stream. Counts cannot
consume the next packet. Unknown or absent versions use the fallback path. -/
def read (lim : Limits) (sequence : UInt16) (kind : Expected) : Decoder Response := fun r =>
  match Packet.read lim r with
  | .error err => .error err
  | .ok (p,next) =>
    if p.kind != .reply || p.sequence != sequence then
      .error (.malformed r.source r.pos "unexpected RandR reply")
    else match body lim kind p.window with
      | .error err => .error err
      | .ok (data,tail) =>
        if tail.atEnd then .ok (data,next)
        else .error (.malformed r.source tail.pos "extra RandR data")

/-- A reply advances the input by exactly one bounded X11 packet. -/
theorem read_progress {lim : Limits} {sequence : UInt16} {kind : Expected}
    {r s : Reader} {reply : Response} (ok : read lim sequence kind r = .ok (reply,s)) :
    ∃ n, r.Step n s ∧ 32 ≤ n ∧ n ≤ lim.displayReply ∧ s.remaining < r.remaining := by
  unfold read at ok
  split at ok
  · contradiction
  rename_i p t h
  have valid := Packet.inspect_ok (Packet.read_ok h)
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · cases ok
    exact ⟨_,valid.1,valid.2.2.2.2.2⟩
  · contradiction

/-- Reject trailing bytes after a single matched reply. -/
def decode (lim : Limits) (sequence : UInt16) (kind : Expected) (b : ByteArray) : Result Response :=
  Packet.exactBuffer (read lim sequence kind) b

/-- One packet from the current cursor. Its expected kind, sequence, bounded
size and fixed fields all refer to that packet's own window. -/
def Consumed (lim : Limits) (sequence : UInt16) (kind : Expected) (r s : Reader)
    (reply : Response) : Prop :=
  r.Step reply.bytes s ∧ 32 ≤ reply.bytes ∧ reply.bytes ≤ lim.displayReply ∧
  ∃ p a t, Packet.read lim r = .ok (p,s) ∧ p.kind = .reply ∧ p.sequence = sequence ∧
    p.size = reply.bytes ∧ p.window.skip 8 = .ok ((),a) ∧
    replyBody lim kind a = .ok (reply,t) ∧ BodyFields lim a t kind reply ∧
    a.Step a.remaining t ∧ t.pos = t.stop

/-- The expected reply fills one bounded packet, leaving any next packet untouched. -/
theorem read_consumed {lim : Limits} {sequence : UInt16} {kind : Expected}
    {r s : Reader} {reply : Response} (ok : read lim sequence kind r = .ok (reply,s)) :
    Consumed lim sequence kind r s reply := by
  unfold read at ok
  split at ok
  · contradiction
  rename_i p next frame
  split at ok
  · contradiction
  rename_i matchesHeader
  split at ok
  · contradiction
  rename_i data tail parsed
  split at ok
  · rename_i done
    cases ok
    simp [Bool.or_eq_true] at matchesHeader
    have valid := Packet.inspect_ok (Packet.read_ok frame)
    obtain ⟨packet,_,_,_,window,minSize,maxSize,_⟩ := valid
    have inner : ∃ a, p.window.skip 8 = .ok ((),a) ∧
        replyBody lim kind a = .ok (reply,tail) := by
      change (p.window.skip 8).bind (fun q => replyBody lim kind q.2) = _ at parsed
      rcases h : p.window.skip 8 with e | ⟨⟨⟩,a⟩ <;> rw [h] at parsed
      · contradiction
      exact ⟨a,rfl,parsed⟩
    obtain ⟨a,head,bodyOk⟩ := inner
    obtain ⟨fields,step⟩ := replyBody_fields bodyOk
    have eof := Nat.le_antisymm tail.pos_le_stop (of_decide_eq_true done)
    have empty : tail.remaining = 0 := by simp [Reader.remaining,eof]
    have first := (Reader.skip_step head).remaining
    have last := step.remaining
    have lower : 32 ≤ reply.bytes := by cases reply <;> simp [Response.bytes] <;> omega
    have size : p.size = reply.bytes := by omega
    refine ⟨size ▸ packet,lower,size ▸ maxSize,p,a,tail,frame,matchesHeader.1,
      matchesHeader.2,size,head,bodyOk,fields,?_,eof⟩
    rw [show a.remaining = reply.bytes - 8 by omega]
    exact step
  · contradiction

/-- The standalone decoder also excludes any bytes after the matched packet. -/
theorem decode_consumed {lim : Limits} {sequence : UInt16} {kind : Expected}
    {b : ByteArray} {reply : Response} (ok : decode lim sequence kind b = .ok reply) :
    b.size = reply.bytes ∧ ∃ s, Consumed lim sequence kind (.ofBytes b "X11") s reply := by
  obtain ⟨s,h,endPos⟩ := Packet.exact_ok ok
  have consumed := read_consumed h
  refine ⟨?_,s,consumed⟩
  have pos := consumed.1.pos
  have stop := consumed.1.stop
  simp only [Reader.ofBytes,Nat.zero_add] at pos stop
  exact stop.symm.trans (endPos.symm.trans pos)

private theorem monitor_size (ms : List Monitor) (n k : Nat) :
    ms.foldl (fun acc m => acc + 24 + 4*m.outputs.size) n + 4*k =
      n + 24*ms.length + 4*ms.foldl (fun acc m => acc + m.outputs.size) k := by
  induction ms generalizing n k with
  | nil => simp
  | cons m ms ih =>
    simp only [List.foldl_cons,List.length_cons]
    have next := ih (n + 24 + 4*m.outputs.size) (k + m.outputs.size)
    omega

/-- The production size fold and the count-based wire footprint agree,
including variable-length monitor records. -/
theorem wire_size (seq : UInt16) (data : Response) :
    (Reply.mk seq (.randr data)).size = data.bytes := by
  cases data with
  | version _ => rfl
  | monitors snap =>
    simpa only [Reply.size,Response.bytes,outputCount,Array.foldl_toList,Array.length_toList,
      Nat.mul_zero,Nat.add_zero] using monitor_size snap.monitors.toList 32 0

/-- For a complete reply, the decoder selected by the sequence table and
the standalone stream reader agree on success, payload and next cursor. -/
theorem wire_iff {lim : Limits} {r s : Reader} {p : Packet}
    (frame : Packet.read lim r = .ok (p,s)) (tag : p.kind = .reply)
    (kind : Expected) (x : Reply) (t : Reader) :
    Reply.read lim (.randr kind) r = .ok (x,t) ↔
      ∃ data, x.data = .randr data ∧ read lim x.sequence kind r = .ok (data,t) := by
  rw [Reply.read_randr_iff frame tag]
  constructor
  · rintro ⟨a,data,tail,head,parsed,done,rfl,_,rfl⟩
    refine ⟨data,rfl,?_⟩
    simp [read,frame,tag,body,skip,bind,StateT.bind,Except.bind,head,parsed,done]
  · rintro ⟨data,value,ok⟩
    obtain ⟨_,_,_,q,a,tail,matchPacket,_,seq,size,head,parsed,_,_,eof⟩ := read_consumed ok
    rw [frame] at matchPacket
    cases matchPacket
    have same : x = ⟨p.sequence,.randr data⟩ := by rw [seq,← value]
    exact ⟨a,data,tail,head,parsed,by simp [Reader.atEnd,eof],same,by rw [same,wire_size,size],rfl⟩

/-- Invalidation signals contain no trusted scale values. Refresh with
GetMonitors and recompute once the matched snapshot arrives. -/
inductive Change where
  | screen | crtc | output | resource
  deriving DecidableEq, Repr

private def targets (root : UInt32) (kind : Change) : Decoder Bool := do
  skip 4
  match kind with
  | .screen =>
    skip 4
    let screen ← Reader.u32le
    let request ← Reader.u32le
    return screen == root && request == root
  | .output => skip 4; return (← Reader.u32le) == root
  | .crtc | .resource => return (← Reader.u32le) == root

/-- Recognize only the subscribed real server events targeting this root.
The core event decoder has already removed the first four bytes. -/
def change? (e : Extension) (root : UInt32) (event : ServerEvent) : Option Change := do
  guard (e.valid && root != 0 && !event.sent && event.sequence.isSome)
  let .unknown detail data := event.data | none
  guard (data.size == 28)
  let kind ← if event.code == e.firstEvent then some Change.screen
    else if event.code == e.firstEvent+1 then
      match detail with
      | 0 => some .crtc
      | 1 => some .output
      | 5 => some .resource
      | _ => none
    else none
  let (matched,_) ← (targets root kind (.ofBytes data "RandR")).toOption
  guard matched
  return kind

/-- The root words follow the change timestamp and, for screen or output
changes, the configuration timestamp. Screen changes carry both the root
and the window that selected the events. -/
def RootFields (root : UInt32) (kind : Change) (data : ByteArray) : Prop :=
  ∃ a, (Reader.ofBytes data "RandR").skip 4 = .ok ((),a) ∧
    match kind with
    | .screen => ∃ b c d, a.skip 4 = .ok ((),b) ∧ b.u32le = .ok (root,c) ∧ c.u32le = .ok (root,d)
    | .output => ∃ b c, a.skip 4 = .ok ((),b) ∧ b.u32le = .ok (root,c)
    | .crtc | .resource => ∃ b, a.u32le = .ok (root,b)

/-- A fixed, nonsynthetic notification on the extension's negotiated codes.
The screen event has a rotation byte. The second code carries the subtype. -/
def Notification (ext : Extension) (root : UInt32) (event : ServerEvent) (kind : Change) : Prop :=
  ext.valid = true ∧ root ≠ 0 ∧ event.sent = false ∧ event.sequence.isSome = true ∧
  ∃ detail data, event.data = .unknown detail data ∧ data.size = 28 ∧
    RootFields root kind data ∧
    match kind with
    | .screen => event.code = ext.firstEvent
    | .crtc => event.code = ext.firstEvent + 1 ∧ detail = 0
    | .output => event.code = ext.firstEvent + 1 ∧ detail = 1
    | .resource => event.code = ext.firstEvent + 1 ∧ detail = 5

private theorem targets_ok {root : UInt32} {kind : Change} {data : ByteArray} {tail : Reader}
    (ok : targets root kind (.ofBytes data "RandR") = .ok (true,tail)) :
    RootFields root kind data := by
  cases kind <;>
    simp only [targets,skip,bind,StateT.bind,Except.bind,pure,StateT.pure,Except.pure] at ok
  all_goals
    repeat' split at ok <;> try contradiction
    simp only [Except.ok.injEq,Prod.mk.injEq,Bool.and_eq_true,beq_iff_eq] at ok
    simp only [RootFields]
    grind

/-- A recognized change has the exact subtype and root fields from this
notification. It carries no replacement monitor snapshot. -/
theorem change_checked {ext : Extension} {root : UInt32} {event : ServerEvent} {kind : Change}
    (ok : change? ext root event = some kind) : Notification ext root event kind := by
  simp only [change?,guard,bind,Option.bind,pure,failure] at ok
  split at ok <;> try contradiction
  rename_i valid
  simp at valid
  split at ok <;> try contradiction
  rename_i detail data shape
  split at ok <;> try contradiction
  rename_i size
  split at size <;> try contradiction
  rename_i width
  simp only [beq_iff_eq] at width
  refine ⟨valid.1,valid.2.1,valid.2.2.1,Option.isSome_iff_ne_none.mpr valid.2.2.2,detail,data,shape,width,?_⟩
  repeat' split at ok <;> try contradiction
  all_goals
    rename_i pair found
    obtain ⟨matched,tail⟩ := pair
    cases matched <;> try contradiction
    cases ok
    constructor
    · unfold Except.toOption at found
      split at found <;> try contradiction
      cases found
      exact targets_ok (by assumption)
    · simp_all

/-- Both negotiated codes lie above the core range and below the sent bit. -/
theorem Notification.high {ext : Extension} {root : UInt32} {e : ServerEvent} {k : Change}
    (h : Notification ext root e k) : 64 ≤ e.code := by
  obtain ⟨valid,_,_,_,_,_,_,_,_,code⟩ := h
  simp [Extension.valid] at valid
  have low : 64 ≤ ext.firstEvent.toNat := valid.1.2
  have top : ext.firstEvent.toNat ≤ 126 := valid.2
  have high : 64 ≤ ext.firstEvent + 1 := by
    change 64 ≤ (ext.firstEvent + 1).toNat
    rw [UInt8.toNat_add]
    change 64 ≤ (ext.firstEvent.toNat + 1) % 256
    omega
  cases k <;> simp only at code <;> first | rw [code]; exact valid.1.2 | rw [code.1]; exact high

namespace Work

/-- The standalone reader checks the request sequence before attempting a
body. The same fixed frame allowance as the session path covers this branch. -/
def readW (lim : Limits) (seq : UInt16) (kind : Expected) (r : Reader) :
    Result (Response × Reader) × Nat :=
  match Packet.read lim r with
  | .error err => (.error err,40)
  | .ok (p,next) =>
    if p.kind != .reply || p.sequence != seq then
      (.error (.malformed r.source r.pos "unexpected RandR reply"),40)
    else
      let parsed := framed lim kind p.window
      match parsed.1 with
      | .error err => (.error err,40 + parsed.2)
      | .ok (data,tail) =>
        let result := if tail.atEnd then .ok (data,next)
          else .error (.malformed r.source tail.pos "extra RandR data")
        (result,40 + parsed.2)

/-- A rejected frame also has a bounded cost. -/
theorem readW_spec (lim : Limits) (seq : UInt16) (kind : Expected) (r : Reader) :
    (readW lim seq kind r).1 = read lim seq kind r ∧
    (readW lim seq kind r).2 ≤ 60 + lim.children * fee lim.children := by
  simp only [readW,read]
  split
  · exact ⟨rfl,by omega⟩
  rename_i p next _
  split
  · exact ⟨rfl,by omega⟩
  obtain ⟨eq,cost,_⟩ := framed_spec lim kind p.window
  change (framed lim kind p.window).1 = body lim kind p.window at eq
  rw [← eq]
  split <;> exact ⟨rfl,by omega⟩

/-- The exact-buffer wrapper creates a reader and checks the final cursor.
It neither copies nor scans trailing bytes. -/
def exactW {α : Type} (parser : Reader → Result (α × Reader) × Nat) (input : ByteArray) :
    Result α × Nat :=
  let parsed := parser (Reader.ofBytes input "X11")
  let result := match parsed.1 with
    | .error e => .error e
    | .ok (x,r) =>
      if r.atEnd then .ok x else .error (.malformed r.source r.pos "trailing X11 bytes")
  (result,parsed.2 + 4)

/-- Transfer the counted stream guarantee through the final cursor check. -/
theorem exactW_spec {α : Type} {parser : Reader → Result (α × Reader) × Nat}
    {d : Decoder α} {cap : Nat}
    (ok : ∀ r, (parser r).1 = d r ∧ (parser r).2 ≤ cap) (input : ByteArray) :
    (exactW parser input).1 = Packet.exactBuffer d input ∧
    (exactW parser input).2 ≤ cap + 4 := by
  obtain ⟨eq,cost⟩ := ok (Reader.ofBytes input "X11")
  simp only [exactW,Packet.exactBuffer,eq]
  exact ⟨rfl,Nat.add_le_add_right cost 4⟩

end Work

end LeanGtk.X11.RandR
