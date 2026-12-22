import LeanGtk.Backend.X11.Wire.Error
import Tests.Kit.Suite

/-! # Synthetic X11 server traffic (Plan.md §3.4, §4.10 B-1) -/

namespace Tests.X11.Decode

open LeanGtk LeanGtk.Bytes LeanGtk.X11.Wire

private def budget (n : Nat) := { Limits.default with displayReply := n }

private def pad (bytes : Array UInt8) (n : Nat) : ByteArray :=
  ⟨bytes ++ Array.replicate (n - bytes.size) 0⟩

-- Fixtures fit a one-byte word count. Sequence number is always 0x1234.
private def reply (d : UInt8 := 0) (body tail : Array UInt8 := #[]) : ByteArray :=
  pad (#[1,d,52,18,(tail.size / 4).toUInt8,0,0,0] ++ body) 32 ++ ⟨tail⟩

private def errorPacket (code : UInt8) : ByteArray :=
  pad #[0,code,255,255,255,255,255,255,52,18,201] 32

private def generic : ByteArray := pad #[163,130,255,0,2,0,0,0,6,0] 40
private def fixed : ByteArray := pad #[130,12,9,0,255,255,255,255] 32

private def incremental : Bool := Id.run do
  for bytes in [generic,fixed,errorPacket 3,reply 0 #[] #[1,2,3,4]] do
    for i in [0:bytes.size] do
      let r := Reader.ofBytes (bytes.extract 0 i)
      let .ok (.need n) := Packet.inspect (budget 40) r | return false
      if n != (if i < 8 then 8 - i else bytes.size - i) then return false
      if (Packet.read (budget 40) r).isOk then return false
  let stream := fixed ++ generic ++ pad #[11,0,255,255] 32 ++ errorPacket 2
  let .ok (.ready a s) := Packet.inspect (budget 40) (Reader.ofBytes stream) | return false
  let .ok (.ready b t) := Packet.inspect (budget 40) s | return false
  let .ok (c,u) := Packet.read (budget 40) t | return false
  let .ok (err,v) := ServerError.read (budget 32) u | return false
  return a.kind == .event 2 true && a.size == 32 && a.sequence? == some 9 &&
    b.kind == .generic true && b.detail == 130 && b.sequence? == some 255 &&
    b.window.pos == 32 && b.window.stop == 72 && t.pos == 72 &&
    c.kind == .event 11 false && c.sequence?.isNone && err.code == .value && v.atEnd

@[noinline] private def largestReply : Nat := 17179869212

private def limits : Bool := Id.run do
  for tag in [1,35,163] do
    let r := Reader.ofBytes ⟨#[tag,0,0,0,255,255,255,255]⟩
    let .error (.limitExceeded .displayReply actual 40) := Packet.inspect (budget 40) r
      | return false
    if actual != largestReply then return false
  let .error (.limitExceeded .displayReply 40 39) :=
    Packet.inspect (budget 39) (Reader.ofBytes (generic.extract 0 8)) | return false
  let .error (.limitExceeded .displayReply 32 31) :=
    Packet.inspect (budget 31) (Reader.ofBytes .empty) | return false
  for tag in [128,129] do
    if (Packet.inspect .default (Reader.ofBytes (pad #[tag] 32))).isOk then return false
  return true

private def errors : Bool := Id.run do
  let bytes := errorPacket 3
  let .ok err := ServerError.decode (budget 32) bytes | return false
  let .ok ext := ServerError.decode .default (errorPacket 150) | return false
  return err == ⟨65535,.window,0xffffffff,0x1234,201⟩ && ext.code == .extension 150 &&
    !(ServerError.decode .default (errorPacket 0)).isOk &&
    !(ServerError.decode .default (bytes ++ fixed)).isOk &&
    !(ServerError.decode .default fixed).isOk && !(ServerError.decode .default (reply)).isOk &&
    !(Reply.decode .default .getInputFocus bytes).isOk

private def prop : ByteArray := reply 16 #[7,0,0,0,12,0,0,0,3] #[1,2,3,4,5,6,77,88]

private def properties : Bool := Id.run do
  let stream := prop ++ reply 0 #[9]
  let .ok (⟨0x1234,.property 16 7 12 value⟩,s) :=
    Reply.read (budget 40) .getProperty (Reader.ofBytes stream) | return false
  let .ok (⟨_,.atom 9⟩,t) := Reply.read (budget 32) .internAtom s | return false
  if value != ⟨#[1,2,3,4,5,6]⟩ || !t.atEnd then return false
  let .ok ⟨_,.atomName name⟩ :=
    Reply.decode .default .getAtomName (reply 0 #[3] #[88,0,89,7]) | return false
  let .ok ⟨_,.properties ids⟩ :=
    Reply.decode .default .listProperties (reply 0 #[2] #[4,0,0,0,0,2,0,0]) | return false
  let .ok ⟨_,.property 0 0 0 absent⟩ := Reply.decode .default .getProperty (reply)
    | return false
  let .ok ⟨_,.selectionOwner 7⟩ := Reply.decode .default .getSelectionOwner (reply 0 #[7])
    | return false
  return name == ⟨#[88,0,89]⟩ && ids == #[4,512] && absent.isEmpty &&
    !(Reply.decode .default .getProperty stream).isOk

private def malformed : Bool := Id.run do
  for i in [0:prop.size] do
    if (Reply.decode .default .getProperty (prop.extract 0 i)).isOk then return false
  for b in [reply 7 #[1], reply 0 #[1], reply 16 #[0], reply 32 #[1,0,0,0,0,0,0,0,255,255,255,255],
      reply 8 #[1,0,0,0,0,0,0,0,1], reply 8 #[1] #[0,0,0,0]] do
    if (Reply.decode .default .getProperty b).isOk then return false
  let short := reply 8 #[1,0,0,0,0,0,0,0,4] ++ fixed
  return !(Reply.read .default .getProperty (Reader.ofBytes short)).isOk &&
    !(Reply.decode .default .getAtomName (reply 0 #[5] #[1,2,3,4])).isOk &&
    !(Reply.decode .default .getInputFocus (reply 0 #[] #[0,0,0,0])).isOk &&
    !(Reply.decode .default .queryExtension (reply 0 #[3])).isOk &&
    !(Reply.decode .default .queryTree (reply 0 #[1,0,0,0,0,0,0,0,255,255])).isOk

private def devices : Bool := Id.run do
  let km := reply 2 #[] #[65,0,0,0,97,0,0,0,80,255,0,0,0,0,0,0]
  let .ok ⟨_,.keyboardMapping 2 keys⟩ := Reply.decode .default (.getKeyboardMapping 2) km
    | return false
  let .ok ⟨_,.modifierMapping 1 mods⟩ :=
    Reply.decode .default .getModifierMapping (reply 1 #[] #[1,2,3,4,5,6,7,8]) | return false
  let .ok ⟨_,.keymap map⟩ :=
    Reply.decode .default .queryKeymap (reply 0 #[99] #[0,1,2,3,4,5,6,7]) | return false
  let .ok ⟨_,.inputFocus 2 99⟩ := Reply.decode .default .getInputFocus (reply 2 #[99])
    | return false
  let .ok ⟨_,.pointer true 2 3 (-1) 5 6 7 8⟩ := Reply.decode .default .queryPointer
    (reply 1 #[2,0,0,0,3,0,0,0,255,255,5,0,6,0,7,0,8]) | return false
  let .ok ⟨_,.pointerGrab 0⟩ := Reply.decode .default .grabPointer (reply) | return false
  let .ok ⟨_,.keyboardGrab 2⟩ := Reply.decode .default .grabKeyboard (reply 2) | return false
  return keys == #[65,97,0xff50,0] && mods.size == 8 && map.size == 32 &&
    !(Reply.decode .default (.getKeyboardMapping 3) km).isOk &&
    !(Reply.decode .default .getModifierMapping (reply 255)).isOk

private def windows : Bool := Id.run do
  let .ok ⟨_,.windowAttributes a⟩ := Reply.decode .default .getWindowAttributes
    (reply 1 #[3,0,0,0,1,0,1,2,7,0,0,0,8,0,0,0,1,0,2,1,9] #[4,0,0,0,5,0,0,0,6,0,0,0])
    | return false
  let .ok ⟨_,.geometry 24 1 (-1) 4 10 11 2⟩ := Reply.decode .default .getGeometry
    (reply 24 #[1,0,0,0,255,255,4,0,10,0,11,0,2]) | return false
  let .ok ⟨_,.tree 42 7 kids⟩ := Reply.decode .default .queryTree
    (reply 0 #[42,0,0,0,7,0,0,0,1] #[15,0,0,0]) | return false
  let .ok ⟨_,.translated false 0 1 2⟩ := Reply.decode .default .translateCoordinates
    (reply 0 #[0,0,0,0,1,0,2]) | return false
  return a.visual == 3 && a.classTag == 1 && a.overrideRedirect && a.saveUnder &&
    a.mapState == 2 && a.colormap == 9 && a.allEventMasks == 4 && a.yourEventMask == 5 &&
    a.doNotPropagate == 6 && kids == #[15]

private def extensions : Bool := Id.run do
  let .ok ⟨_,.extension true 131 71 150⟩ :=
    Reply.decode .default .queryExtension (reply 0 #[1,131,71,150]) | return false
  let .ok ⟨_,.bigRequests 0x100000⟩ :=
    Reply.decode .default .bigRequestsEnable (reply 0 #[0,0,16,0]) | return false
  let .ok ⟨_,.bestSize 64 32⟩ := Reply.decode .default .queryBestSize (reply 0 #[64,0,32])
    | return false
  let .ok ⟨_,.image 24 53 image⟩ :=
    Reply.decode .default .getImage (reply 24 #[53] #[1,2,3,4]) | return false
  return image == ⟨#[1,2,3,4]⟩

/-- Fragmentation, oversize headers, field layouts, packet boundaries and all reply families. -/
def suite : Suite where
  name := "x11.decode"
  run := do
    let a ← expect "incremental boundaries and synthetic event tags" incremental
    let b ← expect "reject impossible lengths from the prefix" limits
    let c ← expect "fixed server error fields and sequence" errors
    let d ← expect "opaque properties, selection and atoms" properties
    let e ← expect "reject mismatched inner counts" malformed
    let f ← expect "keyboard, focus and pointer replies" devices
    let g ← expect "window attributes and geometry" windows
    let h ← expect "extension negotiation and image replies" extensions
    return a + b + c + d + e + f + g + h

end Tests.X11.Decode
