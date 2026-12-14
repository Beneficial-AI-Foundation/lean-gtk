import LeanGtk.Backend.X11.Wire.Xauth
import Tests.Kit.Suite

/-! # Synthetic wire examples (Plan.md §4.10 B-1)

Fixtures are literal bytes, independent of the writer. No host data is read.
-/

namespace Tests.X11.Wire

open LeanGtk LeanGtk.Bytes LeanGtk.X11.Wire

private def budget (n : Nat) := { Limits.default with displayReply := n }

private def cards : Bool := Id.run do
  let bytes : ByteArray := ⟨#[171, 0x34,0x12, 0x78,0x56,0x34,0x12]⟩
  let w := put32 (put16 (put8 (Writer.empty 0) 171) 0x1234) 0x12345678
  if w.bytes != bytes then return false
  let r := Reader.ofBytes bytes "X11"
  if (card8 (budget 6) r).isOk then return false
  let .ok (171,s) := card8 (budget 7) r | return false
  let .ok (0x1234,t) := card16 (budget 6) s | return false
  let .ok (0x12345678,u) := card32 (budget 4) t | return false
  return u.atEnd && !(card8 .default u).isOk && !(card32 .default (Reader.ofBytesAt bytes 4)).isOk

private def strings : Bool := Id.run do
  let bytes : ByteArray := ⟨#[0,3,255,0,7]⟩
  let payload : ByteArray := ⟨#[255,0,7]⟩
  let .ok (empty,r) := str .default (Reader.ofBytes bytes) | return false
  let .ok (value,s) := str .default r | return false
  if empty.size != 0 || r.pos != 1 || value != payload || !s.atEnd then return false
  let .ok w := putStr ((Writer.empty 0).u8 0) payload | return false
  if w.bytes != bytes || (putStr w ((Writer.empty 0).zeros 256).bytes).isOk then return false
  return !(str .default (Reader.ofBytes ⟨#[3,1,2]⟩)).isOk &&
    !(str (budget 3) r).isOk

private def padding : Bool := Id.run do
  let src : ByteArray := ⟨#[90,1,2,3,77]⟩
  let r := Reader.ofBytesAt src 1
  let .ok (b,s) := paddedField (budget 4) 3 r | return false
  if b != ⟨#[1,2,3]⟩ || !s.atEnd then return false
  let w := putPadded ((Writer.empty 0).u8 90) b
  if w.bytes != ⟨#[90,1,2,3,0]⟩ then return false
  let .ok (empty,u) := paddedField (budget 0) 0 s | return false
  return u.atEnd && empty.size == 0 && (List.range 9).map pad4 == [0,3,2,1,0,3,2,1,0] &&
    !(paddedField .default 3 (Reader.ofBytes ⟨#[1,2,3]⟩)).isOk &&
    !(paddedField .default (2^100) r).isOk

private def fixture : ByteArray :=
  ⟨#[0x12,0x34, 0,2,11,12, 0,1,13, 0,3,14,15,16, 0,2,17,18]⟩

private def blank : ByteArray := ⟨#[0,7,0,0,0,0,0,0,0,0]⟩

private def records : Bool := Id.run do
  let bytes := fixture ++ blank
  let lim := budget bytes.size
  let .ok (a,s) := Xauth.read lim (Reader.ofBytes bytes) | return false
  if a.family != 0x1234 || a.address != ⟨#[11,12]⟩ || a.number != ⟨#[13]⟩ ||
      a.name != ⟨#[14,15,16]⟩ || a.data != ⟨#[17,18]⟩ || s.pos != 18 then return false
  let .ok (b,t) := Xauth.read lim s | return false
  if b.family != 7 || b.payload != 0 || !t.atEnd then return false
  let .ok families := Xauth.fold lim bytes #[] fun acc x => acc.push x.family | return false
  let .ok n := Xauth.fold (budget 0) .empty 0 fun count _ => count + 1 | return false
  return families == #[0x1234,7] && n == 0 && !(Xauth.read lim t).isOk

private def malformed : Bool := Id.run do
  let count := fun n (_ : Xauth.Record) => n + 1
  for i in [0:fixture.size] do
    let short := fixture.extract 0 i
    if (Xauth.read .default (Reader.ofBytes short)).isOk then return false
    if i > 0 && (Xauth.fold .default (blank ++ short) 0 count).isOk then return false
  let .error (.limitExceeded .displayReply 18 17) := Xauth.fold (budget 17) fixture 0 count
    | return false
  let .error (.malformed "Xauthority" 14 _) :=
    Xauth.fold .default (blank ++ ⟨#[0,1,255,255]⟩) 0 count | return false
  return true

/-- Byte order, count limits, alignment, streaming, truncation and exact errors. -/
def suite : Suite where
  name := "x11.wire"
  run := do
    let a ← expect "little-endian cards" cards
    let b ← expect "counted opaque octets" strings
    let c ← expect "four-byte field padding" padding
    let d ← expect "synthetic big-endian records" records
    let e ← expect "all truncations and bounds" malformed
    return a + b + c + d + e

end Tests.X11.Wire
