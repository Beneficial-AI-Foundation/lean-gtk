import LeanGtk.Backend.X11.Wire.GraphicsRequest
import LeanGtk.Backend.X11.Wire.Event
import Std.Data.TreeSet.Basic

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

/-- Server's negotiated version of the extension. -/
structure Version where
  major : UInt32
  minor : UInt32
  deriving DecidableEq, Repr

/-- GetMonitors requires 1.5. A major version change can be incompatible. -/
def Version.supported (v : Version) : Bool := v.major == 1 && v.minor ≥ 5

/-- Only QueryVersion is legal before the version reply. -/
inductive Operation where
  | queryVersion
  | selectInput (enable : Bool)
  | getMonitors
  deriving DecidableEq, Repr

/-- Expected replies. SelectInput is a void operation. -/
inductive Expected where
  | version
  | monitors
  deriving DecidableEq, Repr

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
  | .queryVersion => ⟨e.opcode,0,((w.u32le 1).u32le 5).bytes⟩
  | .selectInput on =>
    ⟨e.opcode,4,(((w.u32le root).u16le (if on then changeMask else 0)).u16le 0).bytes⟩
  | .getMonitors => ⟨e.opcode,42,(((w.u32le root).u8 1).zeros 3).bytes⟩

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

/-- Root-relative geometry in device pixels. Millimeter information may
be unavailable even when the pixel dimensions are valid. -/
structure Monitor where
  name : UInt32
  primary : Bool
  automatic : Bool
  x : Int16
  y : Int16
  width : UInt16
  height : UInt16
  widthMM : UInt32
  heightMM : UInt32
  outputs : Array UInt32 := #[]
  deriving DecidableEq, Repr

/-- One complete active-monitor snapshot. -/
structure Snapshot where
  timestamp : UInt32
  monitors : Array Monitor
  deriving DecidableEq, Repr

/-- Typed reply data, associated with a sequence by the caller. -/
inductive Response where
  | version (v : Version)
  | monitors (snapshot : Snapshot)
  deriving DecidableEq, Repr

private def check (b : Bool) (msg : String) : Decoder Unit := fun r =>
  if b then .ok ((),r) else .error (.malformed r.source r.pos msg)

private def skip (n : Nat) : Decoder Unit := fun r => r.skip n

private def flag : Decoder Bool := do
  let value ← Reader.u8
  check (value ≤ 1) "invalid RandR boolean"
  return value == 1

private def monitor (left : Nat) : Decoder Monitor := do
  let name ← Reader.u32le
  check (name != 0) "empty monitor atom"
  let primary ← flag
  let automatic ← flag
  let count := (← Reader.u16le).toNat
  check (count ≤ left) "RandR output count exceeds reply"
  let x ← Reader.i16le
  let y ← Reader.i16le
  let width ← Reader.u16le
  let height ← Reader.u16le
  check (width > 0 && height > 0) "inactive RandR monitor"
  let mmX ← Reader.u32le
  let mmY ← Reader.u32le
  let mut outputs := #[]
  for _ in [:count] do
    let id ← Reader.u32le
    check (id != 0) "invalid RandR output"
    outputs := outputs.push id
  return ⟨name,primary,automatic,x,y,width,height,mmX,mmY,outputs⟩

private def snapshot (lim : Limits) : Decoder Snapshot := do
  let timestamp ← Reader.u32le
  let n := (← Reader.u32le).toNat
  let total := (← Reader.u32le).toNat
  skip 12
  let r ← get
  check (24*n+4*total == r.remaining) "inconsistent RandR reply counts"
  check (n+total ≤ lim.children) "RandR collection limit exceeded"
  let mut monitors := #[]
  let mut names : Std.TreeSet UInt32 := {}
  let mut left := total
  let mut primary := false
  for _ in [:n] do
    let m ← monitor left
    check (!(names.contains m.name)) "duplicate RandR monitor"
    check (!(primary && m.primary)) "multiple primary monitors"
    names := names.insert m.name
    primary := primary || m.primary
    left := left-m.outputs.size
    monitors := monitors.push m
  check (left == 0) "unused RandR output count"
  return ⟨timestamp,monitors⟩

private def body (lim : Limits) (kind : Expected) : Decoder Response := do
  skip 8
  match kind with
  | .version =>
    let v := Version.mk (← Reader.u32le) (← Reader.u32le)
    skip 16
    return .version v
  | .monitors => return .monitors (← snapshot lim)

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

end LeanGtk.X11.RandR
