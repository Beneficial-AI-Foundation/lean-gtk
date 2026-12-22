import LeanGtk.Backend.X11.Wire.Setup
import Tests.Kit.Suite

/-! # Literal setup packets and nested framing (Plan.md §4.10 B-1)

All data below are synthetic, including the opaque setup request fields.
-/

namespace Tests.X11.Setup

open LeanGtk LeanGtk.Bytes LeanGtk.X11.Wire.Setup

private def budget (n : Nat) := { Limits.default with displayReply := n }

private def requests : Bool := Id.run do
  let name : ByteArray := ⟨#[1,2,3]⟩
  let data : ByteArray := ⟨#[4,0,5,6,7]⟩
  let .ok bytes := request (budget 24) name data | return false
  let expected : ByteArray := ⟨#[108,0,11,0,0,0,3,0,5,0,0,0,1,2,3,0,4,0,5,6,7,0,0,0]⟩
  let .ok empty := request (budget 12) .empty .empty | return false
  let .error (.limitExceeded .displayReply 24 23) := request (budget 23) name data | return false
  let huge := ((Writer.empty 65536).zeros 65536).bytes
  return bytes == expected && empty == ⟨#[108,0,11,0,0,0,0,0,0,0,0,0]⟩ &&
    !(request .default huge .empty).isOk && !(request .default .empty huge).isOk

private def failed : ByteArray := ⟨#[0,3,11,0,0,0,1,0,65,0,66,99]⟩
private def challenge : ByteArray := ⟨#[2,0,0,0,0,0,1,0,8,9,0,0]⟩

private def framing : Bool := Id.run do
  let bytes := failed ++ challenge
  let .ok (.failed 11 0 msg,s) := read (budget 12) (Reader.ofBytes bytes) | return false
  let .ok (.authenticate extra,t) := read (budget 12) s | return false
  let .error (.limitExceeded .displayReply 12 11) := decode (budget 11) failed | return false
  return msg == ⟨#[65,0,66]⟩ && extra == ⟨#[8,9,0,0]⟩ && s.pos == 12 && t.atEnd &&
    !(decode .default bytes).isOk && !(decode .default ⟨#[0,5,11,0,0,0,0,0]⟩).isOk &&
    !(decode .default ⟨#[3,0,11,0,0,0,0,0]⟩).isOk

private def packet : ByteArray :=
  ⟨#[1,0,11,0,0,0,29,0,
     7,0,0,0, 0,0,32,0, 255,255,31,0, 0,0,0,0,
     3,0,255,255, 1,1,0,1, 32,32,8,255, 0,0,0,0,
     88,89,90,0,
     24,32,32,0,0,0,0,0,
     42,0,0,0, 44,0,0,0, 255,255,255,0, 0,0,0,0, 0,0,0,0,
     0,4,0,3, 16,1,204,0, 1,0,1,0, 53,0,0,0, 0,1,24,1,
     24,0,1,0,0,0,0,0,
     53,0,0,0, 4,8,0,1, 0,0,255,0, 0,255,0,0, 255,0,0,0, 0,0,0,0]⟩

private def edit (b : ByteArray) (i : Nat) (v : UInt8) : ByteArray :=
  if h : i < b.size then b.set i v else b

private def accepted : Bool := Id.run do
  let .ok (.success info) := decode (budget 124) packet | return false
  let .ok c := choose info | return false
  let .ok (.success msb) := decode .default (edit packet 30 1) | return false
  let .ok x := choose msb | return false
  return info.vendor == ⟨#[88,89,90]⟩ && info.release == 7 && info.resourceBase == 0x200000 &&
    info.resourceMask == 0x1fffff && info.maxRequestLength == 65535 && info.bitmapMSB &&
    info.minKeycode == 8 && info.maxKeycode == 255 && c.defaultColormap? == some 44 &&
    c.screen.root == 42 && c.screen.width == 1024 && c.screen.height == 768 &&
    c.screen.saveUnders && c.visual.id == 53 && c.visual.entries == 256 &&
    c.visual.greenMask == 0xff00 && c.pixels == .bgrx && x.pixels == .xrgb &&
    !(choose info 1).isOk

private def alternatives : Bool := Id.run do
  let .ok (.success pseudo) := decode .default (edit packet 104 3) | return false
  if (choose pseudo).isOk then return false
  let second := edit (packet.extract 100 124) 0 54
  let pair := edit (edit packet 94 2) 6 35 ++ second
  let .ok (.success alt) := decode .default (edit pair 104 3) | return false
  let .ok c := choose alt | return false
  let .ok (.success both) := decode .default (edit pair 84 54) | return false
  let .ok preferred := choose both | return false
  let screen2 := edit (packet.extract 52 124) 0 43
  let .ok (.success multi) := decode .default (edit (edit packet 28 2) 6 47 ++ screen2)
    | return false
  let .ok other := choose multi 1 | return false
  let argb := edit (edit (edit packet 44 32) 90 32) 92 32
  let .ok (.success alpha) := decode .default argb | return false
  let .ok a := choose alpha | return false
  return c.visual.id == 54 && c.defaultColormap?.isNone && preferred.visual.id == 54 &&
    preferred.defaultColormap? == some 44 && other.screen.root == 43 && a.pixels == .bgra

private def malformed : Bool := Id.run do
  for n in [0:packet.size] do
    if (decode .default (packet.extract 0 n)).isOk then return false
  for (i,b) in [(2,12),(6,28),(24,255),(28,255),(29,255),(30,2),(33,7),(34,1),
      (44,33),(46,7),(84,54),(88,3),(89,2),(91,255),(94,255),(95,255),(104,6)] do
    if (decode .default (edit packet i b)).isOk then return false
  let .error (.limitExceeded .displayReply 124 123) := decode (budget 123) packet | return false
  let .error (.limitExceeded .displayReply 262148 124) :=
    decode (budget 124) ⟨#[1,0,11,0,0,0,255,255]⟩ | return false
  let .ok (.success unusual) := decode .default (edit packet 110 240) | return false
  return !(choose unusual).isOk && !(decode .default (edit packet 6 30 ++ ⟨#[0,0,0,0]⟩)).isOk

/-- Exact request bytes, all response statuses, selection and hostile lengths. -/
def suite : Suite where
  name := "x11.setup"
  run := do
    let a ← expect "request counts, budget and distinct padding" requests
    let b ← expect "framing across setup responses" framing
    let c ← expect "setup fields and image byte order" accepted
    let d ← expect "TrueColor preference, fallback and multiple screens" alternatives
    let e ← expect "nested bounds and all truncations" malformed
    return a + b + c + d + e

end Tests.X11.Setup
