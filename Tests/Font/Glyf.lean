import LeanGtk.Text.Font.Glyf
import LeanGtk.Core.Bytes.Writer
import Tests.Kit.Suite

/-! # Simple and composite record decoding tests (Plan.md §4.4 T-5) -/

namespace Tests.Font.Glyf

open LeanGtk LeanGtk.Bytes LeanGtk.Sfnt.Glyf

private def simple : ByteArray :=
  ((Writer.empty 20).u16be 1 |>.zeros 8 |>.u16be 2 |>.u16be 0
    |>.u8 0x31 |>.u8 0x32 |>.u8 0x27 |>.u8 10 |>.u8 5 |>.u8 9).bytes

private def compound (gid : UInt16) : ByteArray :=
  ((Writer.empty 30).i16be (-1) |>.zeros 8
    |>.u16be 0x2A |>.u16be 0 |>.i8 (-1) |>.i8 2 |>.i16be 8192
    |>.u16be 0x101 |>.u16be gid |>.u16be 1 |>.u16be 2 |>.u16be 2 |>.u16be 0).bytes

private def locations (long : Bool) (ends : List Nat) : ByteArray :=
  (ends.foldl (fun (w : Writer) k =>
    if long then w.u32be k.toUInt32 else w.u16be (k / 2).toUInt16) (Writer.empty 16)).bytes

private def checkFace (long : Bool) : Bool := Id.run do
  let offsets := locations long [0,20,20,50]
  let .ok f := readGlyphs Limits.default (simple ++ compound 1) offsets long 3 | return false
  let .ok first := f.glyph 0 | return false
  let .ok blank := f.glyph 1 | return false
  let .ok last := f.glyph 2 | return false
  let .simple cs := first.shape | return false
  let .empty := blank.shape | return false
  let .composite parts := last.shape | return false
  let some a := parts[0]? | return false
  let some b := parts[1]? | return false
  return cs == #[#[⟨0,0,true⟩,⟨10,0,false⟩,⟨5,9,true⟩]] &&
    parts.size == 2 && a.glyph == 0 && a.a == 8192 && a.d == 8192 && a.arg1 == -1 &&
    a.arg2 == 2 && b.glyph == 1 && b.arg1 == 1 && b.arg2 == 2 && !(f.glyph 3).isOk

private def rejected (d : ByteArray) : Bool := !(validateGlyph Limits.default d 3).isOk

/-- Exercise the location index, point bound, compression and composite field checks. -/
def suite : Suite where
  name := "font.glyf"
  run := do
    let mut fails := 0
    fails := fails + (← expect "short and long offsets, empty glyph, signed deltas and point attachment"
      (checkFace false && checkFace true))
    fails := fails + (← expect "reject decreasing, truncated or oversized locations"
      ([[0,20,8], [0,20], [0,20,22], [2,4,6]].all fun ends =>
        !(readGlyphs Limits.default simple (locations true ends) true 2).isOk))
    let repeatFlags := fun r => simple.extract 0 14 ++ (⟨#[0x39,r]⟩ : ByteArray)
    fails := fails + (← expect "three repeated flags accepted, four rejected"
      ((validateGlyph Limits.default (repeatFlags 2) 1).isOk && rejected (repeatFlags 3)))
    fails := fails + (← expect "point limit checked before reading flags"
      (match validateGlyph {Limits.default with glyphPoints := 2} (simple.extract 0 14) 1 with
       | .error (.limitExceeded .glyphPoints 3 2) => true
       | _ => false))
    fails := fails + (← expect "reject bad component index, truncated instructions and incomplete coordinates"
      (rejected (compound 3) && rejected ((compound 1).extract 0 29) &&
       (List.range 19).all (fun i => rejected (simple.extract 0 (i + 1)))))
    return fails

end Tests.Font.Glyf
