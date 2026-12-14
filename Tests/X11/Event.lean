import LeanGtk.Backend.X11.Wire.Event
import Tests.Kit.Suite

/-! # Synthetic X11 core and generic event packets (Plan.md §4.10 B-1) -/

namespace Tests.X11.Event

open LeanGtk LeanGtk.Bytes LeanGtk.X11.Wire

private def budget (n : Nat) := { Limits.default with displayReply := n }

-- Trailing unused bytes deliberately contain nonzero data.
private def packet (tag d : UInt8) (fields : Array UInt8 := #[]) : ByteArray :=
  ⟨#[tag,d,0xcd,0xab] ++ fields ++ Array.replicate (28 - fields.size) 0x77⟩

private def read (tag d : UInt8) (fields : Array UInt8 := #[]) : Result EventData := do
  return (← ServerEvent.decode (budget 32) (packet tag d fields)).data

private def location : Array UInt8 :=
  #[255,255,255,255, 2,0,0,0, 3,0,0,0, 4,0,0,0,
    0,128, 255,127, 255,255, 12,0, 1,4]

private def input : Bool := Id.run do
  let b := location ++ #[1]
  let .ok ⟨2,true,some 0xabcd,.key true 38 l true⟩ :=
    ServerEvent.decode .default (packet 130 38 b) | return false
  if l != ⟨0xffffffff,2,3,4,-32768,32767,-1,12,0x401⟩ then return false
  let .ok (.key false 38 _ false) := read 3 38 (location ++ #[0]) | return false
  let .ok (.button true 1 _ true) := read 4 1 b | return false
  let .ok (.button false 4 _ true) := read 5 4 b | return false
  let .ok (.motion true m true) := read 6 1 b | return false
  let .ok (.crossing true 3 1 c true false) := read 7 3 (location ++ #[1,2]) | return false
  let .ok (.crossing false 4 2 _ false true) := read 8 4 (location ++ #[2,1]) | return false
  let .ok (.focus true 5 7 3) := read 9 7 #[5,0,0,0,3] | return false
  let .ok (.focus false 6 2 1) := read 10 2 #[6,0,0,0,1] | return false
  let .ok ⟨11,false,none,.keymap keys⟩ :=
    ServerEvent.decode .default (packet 11 85) | return false
  return l == m && l == c && keys.size == 31 && keys[0]? == some 85 &&
    keys[1]? == some 0xcd && keys[2]? == some 0xab

private def expose : Bool := Id.run do
  let fields : Array UInt8 := #[2,0,0,0, 255,255, 2,0, 3,0, 4,0, 5,0, 6,0, 7]
  let .ok (.expose 2 a 5) := read 12 99 fields | return false
  let .ok (.graphicsExposure 2 b 5 6 7) := read 13 0 fields | return false
  let .ok (.noExposure 2 65535 2) := read 14 0 fields | return false
  let .ok (.visibility 2 2) := read 15 0 #[2,0,0,0,2] | return false
  return a == b && b == ⟨65535,2,3,4⟩

private def pair : Array UInt8 := #[1,0,0,0,2,0,0,0]
private def triple : Array UInt8 := pair ++ #[3,0,0,0]

private def windows : Bool := Id.run do
  let g : Array UInt8 := #[255,255,2,0, 3,0,4,0, 5,0]
  let .ok (.create 1 2 a true) := read 16 0 (pair ++ g ++ #[1]) | return false
  let .ok (.destroy 1 2) := read 17 0 pair | return false
  let .ok (.unmap 1 2 true) := read 18 0 (pair ++ #[1]) | return false
  let .ok (.map 1 2 false) := read 19 0 (pair ++ #[0]) | return false
  let .ok (.mapRequest 1 2) := read 20 0 pair | return false
  let .ok (.reparent 1 2 3 (-1) 2 true) := read 21 0 (triple ++ #[255,255,2,0,1]) | return false
  let .ok (.configure 1 2 3 b false) := read 22 0 (triple ++ g ++ #[0]) | return false
  let .ok (.configureRequest 1 2 3 c 4 0x41) := read 23 4 (triple ++ g ++ #[65,0]) | return false
  let .ok (.gravity 1 2 3 0) := read 24 0 triple | return false
  let .ok (.resizeRequest 1 2 0) := read 25 0 pair | return false
  let .ok (.circulate false 1 2 true) := read 26 0 (triple ++ #[1]) | return false
  let .ok (.circulate true 1 2 false) := read 27 0 (triple ++ #[0]) | return false
  return a == b && b == c && c == ⟨-1,2,3,4,5⟩

private def messages : Bool := Id.run do
  let ids := triple ++ #[4,0,0,0, 5,0,0,0, 6,0,0,0, 7,0,0,0]
  let .ok (.property 1 2 3 true) := read 28 0 (triple ++ #[1]) | return false
  let .ok (.selectionClear 1 2 3) := read 29 0 ids | return false
  let .ok (.selectionRequest 1 2 3 4 5 6) := read 30 0 ids | return false
  let .ok (.selectionNotify 1 2 3 4 5) := read 31 0 ids | return false
  let .ok (.colormap 1 2 true false) := read 32 0 (pair ++ #[1,0]) | return false
  let .ok ⟨33,true,some 0xabcd,.clientMessage 1 2 (.words 3 4 5 6 7)⟩ :=
    ServerEvent.decode .default (packet 161 32 ids) | return false
  let .ok (.clientMessage 1 2 (.shorts shorts)) := read 33 16 ids | return false
  let .ok (.clientMessage 1 2 (.bytes raw)) := read 33 8 ids | return false
  let .ok (.mapping 1 8 248) := read 34 99 #[1,8,248] | return false
  return shorts == #[3,0,4,0,5,0,6,0,7,0] && raw.data == ids.extract 8 28

private def generic : ByteArray :=
  packet 163 134 #[2,0,0,0, 0x56,0x34, 0xab] ++ ⟨#[1,2,3,4,5,6,7,8]⟩

private def extensions : Bool := Id.run do
  let unknown := packet 77 99 #[255,255,255,255]
  let zero := packet 35 135 #[0,0,0,0,0,0]
  let stream := Reader.ofBytes (unknown ++ generic ++ zero ++ packet 17 0 pair)
  let .ok (⟨77,false,_,.unknown 99 rest⟩,a) := ServerEvent.read (budget 40) stream | return false
  let .ok (⟨35,true,some 0xabcd,.generic 134 0x3456 fields⟩,b) :=
    ServerEvent.read (budget 40) a | return false
  let .ok (⟨35,false,_,.generic 135 0 z⟩,c) := ServerEvent.read (budget 32) b | return false
  let .ok (⟨17,_,_,.destroy 1 2⟩,d) := ServerEvent.read (budget 32) c | return false
  return a.pos == 32 && b.pos == 72 && c.pos == 104 && d.atEnd &&
    rest == unknown.extract 4 32 && fields == generic.extract 10 40 && z.size == 22

private def invalid : Bool := Id.run do
  for n in [0:generic.size] do
    if (ServerEvent.decode .default (generic.extract 0 n)).isOk then return false
  let .error (.limitExceeded .displayReply 40 39) :=
    ServerEvent.decode (budget 39) (generic.extract 0 8) | return false
  return !(ServerEvent.decode .default (generic ++ generic)).isOk &&
    !(read 0 1).isOk && !(read 1 0 #[0,0,0,0]).isOk &&
    !(read 33 24).isOk && !(read 34 0 #[3]).isOk && !(read 10 8 #[0,0,0,0,0]).isOk &&
    !(read 6 2 (location ++ #[1])).isOk && !(read 4 1 (location ++ #[2])).isOk &&
    !(read 7 0 (location ++ #[3,0])).isOk && !(read 2 7 (location ++ #[1])).isOk

/-- All core tags, format-sensitive messages, generic extensions and malformed inputs. -/
def suite : Suite where
  name := "x11.event"
  run := do
    let a ← expect "input fields, crossing flags and sequence exception" input
    let b ← expect "exposure and visibility" expose
    let c ← expect "window lifecycle, configure and map" windows
    let d ← expect "properties, selections, client formats and mapping" messages
    let e ← expect "unknown and generic events retain framing" extensions
    let f ← expect "invalid events and limits" invalid
    return a + b + c + d + e + f

end Tests.X11.Event
