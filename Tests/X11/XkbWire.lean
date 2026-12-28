import LeanGtk.Backend.X11.Wire.Event
import LeanGtk.Backend.X11.Wire.Xkb
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # XKB messages: exact bytes, hostile replies and events (Plan.md §4.10 B-1, B-2)

The bytes are written by hand from XKBproto.h. The requests are those of
`scripts/xkb-notify-probe.py`, which a real server accepts. The client always selects
little-endian order, so there is no other order to test.
-/

namespace Tests.X11.XkbWire
open LeanGtk LeanGtk.Bytes LeanGtk.X11 LeanGtk.X11.Wire LeanGtk.X11.Xkb

private def ext : Extension := ⟨135,85⟩
private def caps : Request.Caps := ⟨4096,none⟩
private def lim : Limits := .default

private def requests : Bool := Id.run do
  let cases : List (Operation × Array UInt8) := [
    (.useExtension,#[135,0,2,0,1,0,0,0]),
    (.selectEvents,#[135,1,4,0,0,1,3,0,0,0,3,0,255,0,255,0]),
    (.useExtension 0x0102 0x0304,#[135,0,2,0,2,1,4,3]),
    (.selectEvents ⟨0x0203,0x0f07,0x0304,0x0c01,0x31,0x21⟩,
      #[135,1,4,0,3,2,7,15,4,3,1,12,0x31,0,0x21,0])]
  for (op,bytes) in cases do
    let .ok b := op.encode lim caps ext | return false
    if b.data != bytes then return false
    if (Operation.decode lim caps ext b).toOption != some op then return false
    for i in [:b.size] do
      if (Operation.decode lim caps ext (b.extract 0 i)).isOk then return false
    if (Operation.decode lim caps ext (b ++ Request.zeros 4)).isOk then return false
    -- Another extension's opcode and an unknown minor opcode.
    if (Operation.decode lim caps ext (b.set! 0 136)).isOk then return false
    if (Operation.decode lim caps ext (b.set! 1 2)).isOk then return false
  return true

private def refused : Bool :=
  let bad : List Selection := [
    {affectWhich := 7},              -- StateNotify would need detail fields
    {clear := 1},                    -- cleared and selected
    {affectWhich := 1},              -- selects what it does not affect
    {affectWhich := 0x1003,selectAll := 0x1003},{affectMap := 1},{affectMap := 0x1ff}]
  bad.all (fun s => !((Operation.selectEvents s).encode lim caps ext).isOk) &&
    [Extension.mk 127 85,⟨135,63⟩,⟨135,128⟩].all fun e =>
      !((Operation.useExtension).encode lim caps e).isOk

/-- A reply with sequence number 0x0107 and version 1.0. The unused bytes are not zero. -/
private def reply (supported : UInt8) : ByteArray :=
  ⟨#[1,supported,7,1,0,0,0,0,1,0,0,0] ++ Array.replicate 20 0xaa⟩

private def read (b : ByteArray) (n : UInt16 := 0x0107) : Option Version :=
  (decodeVersion n b).toOption

private def replies : Bool := Id.run do
  let b := reply 1
  if read b != some ⟨true,1,0⟩ || read (reply 0) != some ⟨false,1,0⟩ then return false
  if read ((b.set! 9 2).set! 11 3) != some ⟨true,0x0201,0x0300⟩ then return false
  for i in [:32] do
    if (read (b.extract 0 i)).isSome then return false
  -- Too long, with and without a length that says so.
  if (read (b.push 0)).isSome || (read (b ++ Request.zeros 4)).isSome then return false
  for i in [4,5,6,7] do
    if (read (b.set! i 1)).isSome || (read (b.set! i 1 ++ Request.zeros 4)).isSome then return false
  -- An error, an event, no boolean, another request's reply.
  if [(0,0),(0,85),(0,129),(1,2),(1,255)].any fun (i,x) => (read (b.set! i x)).isSome then
    return false
  if (read b 0x0108).isSome then return false
  -- In a stream the following bytes stay.
  let .ok (v,s) := readVersion 0x0107 (.ofBytes (b ++ b)) | return false
  return v == ⟨true,1,0⟩ && s.pos == 32 && s.remaining == 32

/-- The body decoder behind the framer of the core protocol reads the same version. -/
private def framed : Bool := [0,1].all fun answer =>
  let b := reply answer
  match Packet.read lim (.ofBytes b "X11") with
  | .error _ => false
  | .ok (p,_) => p.kind == .reply && p.extraWords == 0 &&
    match (p.window.skip 8).bind fun (_,r) => replyBody p.detail r with
    | .error _ => false
    | .ok (v,s) => s.atEnd && read b == some v

/-- An event as the server writes it, with other bytes that must not matter. -/
private def event (tag kind : UInt8) (fill : UInt8 := 0x5a) : ByteArray :=
  ⟨#[tag,kind] ++ Array.replicate 30 fill⟩

/-- The answer by way of the core event decoder. -/
private def viaCore (b : ByteArray) : Option Notice :=
  match (ServerEvent.decode lim b).toOption with
  | some ⟨code,sent,_,.unknown kind _⟩ => notice? ext code sent kind
  | _ => none

private def events : Bool := Id.run do
  for fill in [0,0x5a,0xff] do
    if decodeNotice ext (event 85 0 fill) != some .newKeyboard then return false
    if decodeNotice ext (event 85 1 fill) != some .map then return false
  for kind in [:256] do
    let b := event 85 kind.toUInt8
    if kind > 1 && (decodeNotice ext b).isSome then return false
    if viaCore b != decodeNotice ext b then return false
  for tag in [:256] do
    for kind in [0,1] do
      let b := event tag.toUInt8 kind
      -- 213 is 85 with the bit of SendEvent.
      if tag != 85 && (decodeNotice ext b).isSome then return false
      if viaCore b != decodeNotice ext b then return false
  for i in [:32] do
    if (decodeNotice ext ((event 85 0).extract 0 i)).isSome then return false
  return (decodeNotice ext ((event 85 0).push 0)).isNone &&
    (decodeNotice ⟨135,213⟩ (event 213 0)).isNone && (decodeNotice ⟨135,0⟩ (event 0 0)).isNone

/-- Any 32 bytes are read as a reply only if they are one. -/
private def noise (xs : List Nat) : Bool :=
  let b := ByteArray.mk (xs.map Nat.toUInt8).toArray
  let valid := (((b.set! 0 1).set! 1 (b.get! 1 &&& 1)).set! 4 0 |>.set! 5 0).set! 6 0 |>.set! 7 0
  let n := (b.get! 2).toUInt16 + (b.get! 3).toUInt16 * 256
  let same := fun b => match read b n with
    | none => false
    | some v => (v.reply n).bytes.extract 0 12 == b.extract 0 12
  same valid && ((read b n).isNone || same b)

/-- Exact requests, refusals, and replies and events that are cut, too long or foreign. -/
def suite : Suite where
  name := "x11.xkbWire"
  run := do
    let a ← expect "exact requests, truncation and foreign opcodes" requests
    let b ← expect "inconsistent masks and invalid codes are refused" refused
    let c ← expect "reply: supported, refused, truncated, too long, foreign" replies
    let d ← expect "reply body behind the core framer" framed
    let e ← expect "events: both kinds, others, sent, wrong code, truncated" events
    let f ← Kit.check "arbitrary replies" (.vector 32 (.nat 255)) noise 300
    return a+b+c+d+e+f

end Tests.X11.XkbWire
