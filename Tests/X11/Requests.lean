import LeanGtk.Backend.X11.Wire.RequestModel
import Tests.Kit.Suite

/-! # Synthetic X11 request fixtures (Plan.md §4.10 B-2) -/

namespace Tests.X11.Requests

open LeanGtk LeanGtk.X11.Wire

private def core : Request.Caps := ⟨65535,none⟩
private def negotiated : Request.Caps := ⟨65535,some 65537⟩

private def ordinary : Bool := Id.run do
  let .ok nop := Request.encodePayload .default core 127 0 .empty | return false
  let data : ByteArray := ⟨#[3,0,0,0,65,66,67]⟩
  let .ok query := Request.encodePayload .default core 98 0 data | return false
  let .ok r := decodeRequest .default core query | return false
  let .ok mapping := Request.encodePayload .default core 101 0 ⟨#[8,1]⟩ | return false
  return nop == ⟨#[127,0,1,0]⟩ && query == ⟨#[98,0,3,0,3,0,0,0,65,66,67,0]⟩ &&
    mapping == ⟨#[101,0,2,0,8,1,0,0]⟩ && r.opcode == 98 && r.detail == 0 &&
    r.payload? 7 == some data && (r.payload? 6).isNone && (r.payload? 9).isNone

private def boundaries : Bool := Id.run do
  let largest := Request.zeros (65534*4)
  let .ok short := Request.encode .default negotiated ⟨127,0,largest⟩ | return false
  let data := largest.push 1
  let .ok extended := Request.encodePayload .default negotiated 127 0 data | return false
  let .ok r := decodeRequest .default negotiated extended | return false
  let tooLarge := Request.zeros (65536*4)
  return short.size == 262140 && short.extract 0 4 == ⟨#[127,0,255,255]⟩ &&
    extended.size == 262148 && extended.extract 0 8 == ⟨#[127,0,0,0,1,0,1,0]⟩ &&
    r.payload? data.size == some data && !(decodeRequest .default core extended).isOk &&
    !(Request.encodePayload .default core 127 0 data).isOk &&
    !(Request.encode .default negotiated ⟨127,0,tooLarge⟩).isOk &&
    !(Request.plan .default negotiated 127 (2^64)).isOk

private def rejected : Bool := Id.run do
  let malformed : List ByteArray :=
    [⟨#[]⟩,⟨#[127,0,1]⟩,⟨#[0,0,1,0]⟩,⟨#[127,0,2,0]⟩,⟨#[127,0,1,0,0]⟩,
     ⟨#[127,0,0,0]⟩,⟨#[127,0,0,0,1,0,0,0]⟩,⟨#[127,0,0,0,255,255,255,255]⟩]
  let small := {Limits.default with displayReply := 7}
  let badPadding : ByteArray := ⟨#[101,0,2,0,8,1,0,1]⟩
  let .ok r := decodeRequest .default core badPadding | return false
  return malformed.all (fun b => !(decodeRequest .default negotiated b).isOk) &&
    !(decodeRequest small core badPadding).isOk && (r.payload? 2).isNone &&
    !(Request.encode .default core ⟨1,0,⟨#[1]⟩⟩).isOk &&
    !(Request.encodePayload .default core 0 1 .empty).isOk &&
    !(Request.encodePayload small core 101 0 ⟨#[8,1]⟩).isOk

private def padding : Bool :=
  (List.range 40).all fun n => Id.run do
    let data := Request.zeros n
    let .ok b := Request.encodePayload .default core 144 17 data | return false
    let .ok r := decodeRequest .default core b | return false
    return r.opcode == 144 && r.detail == 17 && r.payload? n == some data &&
      b.size == 4 + n + pad4 n && b.size % 4 == 0

/-- Ordinary protocol examples, actual CARD16 boundary, malformed frames and padding residues. -/
def suite : Suite where
  name := "x11.requests"
  run := do
    let a ← expect "normal request bytes" ordinary
    let b ← expect "maximum short length and BIG-REQUESTS extra word" boundaries
    let c ← expect "truncation, excess, count, opcode, padding and limit failures" rejected
    let d ← expect "opaque payloads ending in zero bytes" padding
    return a+b+c+d

end Tests.X11.Requests
