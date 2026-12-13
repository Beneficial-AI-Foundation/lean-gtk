import LeanGtk.Text.Font.Tables
import LeanGtk.Core.Bytes.Writer
import Tests.Kit.Suite

/-! # Combined TrueType table and PostScript tests (Plan.md §4.4 T-5, §9) -/

namespace Tests.Font.Tables

open LeanGtk LeanGtk.Sfnt LeanGtk.Bytes

private def header (v : UInt32) : Writer :=
  (Writer.empty 48).u32be v |>.i32be (-786432) |>.i16be (-100) |>.i16be 60 |>.u32be 1 |>.zeros 16

private def post2 : ByteArray :=
  ((header 0x20000).u16be 3 |>.u16be 0 |>.u16be 36 |>.u16be 258 |>.u8 3
    |>.append "A.1".toUTF8).bytes

private def checkPost : Bool := Id.run do
  let .ok p1 := parsePost (header 0x10000).bytes 258 | return false
  let .ok p2 := parsePost post2 3 | return false
  let .ok p25 := parsePost ((header 0x25000).u16be 2 |>.u8 36 |>.i8 (-1)).bytes 2 | return false
  let .ok p3 := parsePost (header 0x30000).bytes 3 | return false
  return p1.glyphName? 36 == some "A" && p2.glyphOfName ".notdef" == none &&
    p2.glyphOfName "A.1" == some 2 && p2.glyphName? 3 == none && p2.fixedPitch &&
    p2.italicAngle == -12 && p2.underlinePosition == -100 && p2.underlineThickness == 60 &&
    p25.names == #["A",".notdef"] && p3.names.isEmpty

private def fixture (post : ByteArray) (n : UInt16 := 3) : ByteArray := Id.run do
  let head := ((Writer.empty 54).u32be 0x10000 |>.zeros 8 |>.u32be 0x5F0F3CF5
    |>.zeros 2 |>.u16be 2048 |>.zeros 34).bytes
  let maxp := ((Writer.empty 32).u32be 0x10000 |>.u16be n |>.zeros 26).bytes
  let hhea := ((Writer.empty 36).u32be 0x10000 |>.zeros 30 |>.u16be 1).bytes
  let hmtx := ((Writer.empty 8).u16be 750 |>.zeros 6).bytes
  let name := ((Writer.empty 20).u16be 0 |>.u16be 1 |>.u16be 18 |>.u16be 3 |>.u16be 1
    |>.u16be 0x409 |>.u16be 1 |>.u16be 2 |>.u16be 0 |>.u16be 70).bytes
  let cmap := ((Writer.empty 26).u16be 0 |>.u16be 1 |>.u16be 3 |>.u16be 1 |>.u32be 12
    |>.u16be 6 |>.u16be 14 |>.u16be 0 |>.u16be 65 |>.u16be 2 |>.u16be 1 |>.u16be 2).bytes
  let ts := [("cmap",cmap), ("head",head), ("hhea",hhea), ("hmtx",hmtx),
    ("maxp",maxp), ("name",name), ("post",post)]
  let mut dir := (Writer.empty 124).u32be 0x10000 |>.u16be 7 |>.u16be 64 |>.u16be 2 |>.u16be 48
  let mut payload := Writer.empty 256
  for (key,t) in ts do
    dir := dir.u32be (tagOf key).toUInt32 |>.u32be 0 |>.u32be (124 + payload.size).toUInt32
      |>.u32be t.size.toUInt32
    payload := (payload.append t).align 4
  return dir.bytes ++ payload.bytes

private def checkTables : Bool := Id.run do
  let .ok t := parseTables Limits.default (fixture post2) | return false
  return t.unitsPerEm == 2048 && t.numGlyphs == 3 && t.metrics.os2.isNone &&
    t.names.lookup 1 == some "F" && t.glyphOfUnicode 65 == some 1 &&
    t.glyphOfUnicode 66 == t.glyphOfName "A.1" && t.glyphOfName "A.1" == some 2 &&
    t.advanceOfGlyph 2 == some 750 && t.advanceOfGlyph 3 == none

/-- Exercise PostScript formats, malformed offsets and the combined face boundary. -/
def suite : Suite where
  name := "font.tables"
  run := do
    let mut fails := 0
    fails := fails + (← expect "post 1, 2, 2.5, 3 and signed fixed-point metrics" checkPost)
    fails := fails + (← expect "reject truncated post, invalid version, bad count and negative index"
      ((List.range post2.size).all (fun i => !(parsePost (post2.extract 0 i) 3).isOk) &&
       !(parsePost (header 0x40000).bytes 3).isOk && !(parsePost post2 4).isOk &&
       !(parsePost ((header 0x25000).u16be 1 |>.i8 (-1)).bytes 1).isOk))
    fails := fails + (← expect "combined lookup and compressed advance" checkTables)
    let file := fixture post2
    fails := fails + (← expect "combined parser rejects small limits and inconsistent profiles"
      (!(parseTables {Limits.default with fontBytes := file.size - 1} file).isOk &&
       !(parseTables Limits.default (fixture post2 2)).isOk &&
       !(parseTables Limits.default (fixture (post2.extract 0 43))).isOk))
    return fails

end Tests.Font.Tables
