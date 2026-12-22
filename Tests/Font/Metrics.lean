import LeanGtk.Text.Font.Metrics
import LeanGtk.Text.Font.Name
import LeanGtk.Core.Bytes.Writer
import Tests.Kit.Suite

/-! # Compressed metrics and naming table checks (Plan.md §4.4 T-5) -/

namespace Tests.Font.Metrics

open LeanGtk LeanGtk.Sfnt LeanGtk.Bytes

private def hhea (n : UInt16) : ByteArray :=
  ((Writer.empty 36).u32be 0x10000 |>.i16be 800 |>.i16be (-200) |>.i16be 100
    |>.u16be 600 |>.zeros 22 |>.u16be n).bytes

private def hmtx : ByteArray :=
  ((Writer.empty 12).u16be 500 |>.i16be 30 |>.u16be 600 |>.i16be (-12)
    |>.i16be 4 |>.i16be (-300)).bytes

private def os2 (v : UInt16) : ByteArray :=
  ((Writer.empty 100).u16be v |>.i16be 400 |>.u16be 700 |>.u16be 5 |>.zeros 54
    |>.u16be 128 |>.zeros 4 |>.i16be 850 |>.i16be (-250) |>.i16be 20
    |>.u16be 900 |>.u16be 260 |>.zeros 8 |>.i16be 510 |>.i16be 705 |>.zeros 10).bytes

private def checkMetrics : Bool := Id.run do
  let .ok o := parseOS2 (os2 5) | return false
  let .ok m := parseMetrics (hhea 2) hmtx 4 (some o) | return false
  return m.advances == #[500,600] && m.bearings == #[30,-12,4,-300] &&
    m.advanceOfGlyph 0 == some 500 && m.advanceOfGlyph 3 == some 600 &&
    m.advanceOfGlyph 4 == none && o.capHeight == some 705 && o.xHeight == some 510 &&
    o.weightClass == 700 && o.winDescent == 260 && m.line == ⟨850,-250,20⟩ &&
    m.header.line == ⟨800,-200,100⟩

private def names : ByteArray :=
  -- Format 1, two records and a single UTF-16BE language tag. Storage at 36.
  ((Writer.empty 52).u16be 1 |>.u16be 2 |>.u16be 36
    |>.u16be 3 |>.u16be 10 |>.u16be 0x8000 |>.u16be 1 |>.u16be 6 |>.u16be 0
    |>.u16be 1 |>.u16be 0 |>.u16be 0 |>.u16be 6 |>.u16be 2 |>.u16be 6
    |>.u16be 1 |>.u16be 4 |>.u16be 8
    |>.u16be 65 |>.u16be 0xD83D |>.u16be 0xDE00 |>.u8 65 |>.u8 66
    |>.u16be 101 |>.u16be 110).bytes

private def checkNames : Bool := Id.run do
  let .ok t := parseName names | return false
  return t.lookup 1 == some "A😀" && t.postScriptName == some "AB" &&
    t.languageTag 0x8000 == some "en" && (t.lookup 2).isNone &&
    (nameUtf16 ⟨#[0xD8, 0, 0, 65]⟩).isNone && (nameUtf16 ⟨#[0xDC, 0]⟩).isNone

/-- Test complete metrics, malformed counts and ranges, and shared string storage. -/
def suite : Suite where
  name := "font.metrics"
  run := do
    let mut fails := 0
    fails := fails + (← expect "compressed hmtx, signed bearings and OS/2 line selection" checkMetrics)
    fails := fails + (← expect "reject invalid metric counts and truncated records"
      ((parseMetrics (hhea 0) hmtx 4).toOption.isNone &&
       (parseMetrics (hhea 5) hmtx 4).toOption.isNone &&
       (parseMetrics (hhea 2) (hmtx.extract 0 11) 4).toOption.isNone &&
       (parseHhea ((hhea 2).extract 0 35)).toOption.isNone))
    fails := fails + (← expect "versioned OS/2 length checks"
      ((parseOS2 ((os2 0).extract 0 78)).toOption.isSome &&
       (parseOS2 ((os2 2).extract 0 95)).toOption.isNone &&
       (parseOS2 (os2 6)).toOption.isNone))
    fails := fails + (← expect "format 1 language tags, supplementary Unicode and PostScript" checkNames)
    let patch := fun (i : Nat) (v : UInt8) => (⟨names.data.setIfInBounds i v⟩ : ByteArray)
    fails := fails + (← expect "reject all truncated names, directory overlaps and invalid references"
      ((List.range names.size).all (fun i => (parseName (names.extract 0 i)).toOption.isNone) &&
       (parseName (patch 5 35)).toOption.isNone && (parseName (patch 11 1)).toOption.isNone &&
       (parseName (patch 17 12)).toOption.isNone && (parseName (patch 15 5)).toOption.isNone))
    return fails

end Tests.Font.Metrics
