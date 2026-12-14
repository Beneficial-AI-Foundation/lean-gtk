import LeanGtk.Text.Font.GposMarks
import LeanGtk.Core.Bytes.Writer
import Tests.Kit.Suite

/-! # GPOS attachment fixtures and bundled marks (Plan.md §4.4 T-5, T-6) -/

namespace Tests.Font.GposMarks
open LeanGtk LeanGtk.Bytes LeanGtk.Sfnt
open LeanGtk.Sfnt.GposMarks

private def words (values : List UInt16) : ByteArray :=
  (values.foldl Writer.u16be (Writer.empty 128)).bytes

-- DFLT, default language, one mark feature, one selected lookup.
private def header : List UInt16 :=
  [1,0,10,30,44, 1,0x4446,0x4c54,8, 4,0, 0,0xffff,1,0,
   1,0x6d61,0x726b,8, 0,1,0, 1,4]

-- Mark glyph 3 at (-3,10) attaches to glyph 2.
private def sub : List UInt16 :=
  [1,12,18,1,24,36, 1,1,3, 1,1,2, 1,0,6,1,0xfffd,10]

private def base : List UInt16 := [1,4,1,17,0xfffc]

private def parse (bytes : ByteArray) (gdef : ByteArray := {}) (lim := Limits.default) :
    Result (Plan lim 8) := do
  let d ← OpenTypeLayout.parse lim .gpos bytes 8
  compile (← d.select {features := ["mark"]}) gdef

private def fixture (parent : List UInt16) (kind : UInt16 := 4) : ByteArray :=
  words (header ++ [kind,0,1,8] ++ sub ++ parent)

private def attachments : Bool := Id.run do
  let .ok plan := parse (fixture base) | return false
  let .ok (some a) := plan.attach .base 2 3 | return false
  let .ok none := plan.attach .base 0 3 | return false
  let .ok none := plan.attach .mark 2 3 | return false
  let .ok nullAnchor := parse (fixture [1,0]) | return false
  let .ok none := nullAnchor.attach .base 2 3 | return false
  let .ok lig := parse (fixture [1,4,2,6,12,1,17,0xfffc,1,57,9] 5) | return false
  let .ok (some left) := lig.attach (.ligature 0) 2 3 | return false
  let .ok (some right) := lig.attach (.ligature 1) 2 3 | return false
  let extensionTable := words (header ++ [9,0,1,8,1,6,0,8] ++ sub ++ base)
  let .ok ext := parse extensionTable | return false
  let .ok (some m) := ext.attach .mark 2 3 | return false
  return plan.size == 1 && a.markClass == 0 && a.dx == 20 && a.dy == -14 &&
    a == left && a == m && right.dx == 60 && right.dy == -1 &&
    !(lig.attach (.ligature 2) 2 3).isOk && !(plan.attach .base 8 3).isOk &&
    !(plan.attach .base 2 8).isOk

private def filters : Bool := Id.run do
  let data := words (header ++ [6,16,1,10,0] ++ sub ++ base)
  let set := fun tail => words ([1,2,0,0,0,0,14,1,1,0,8] ++ tail)
  let .ok both := parse data (set [2,1,2,3,0]) | return false
  let .ok (some _) := both.attach .mark 2 3 | return false
  let .ok one := parse data (set [1,1,3]) | return false
  let .ok none := one.attach .mark 2 3 | return false
  return !(parse data).isOk && !(parse data (set [1,2,2])).isOk &&
    !(parse data (set [1,2,2,2])).isOk && !(parse data (set [2,1,2,8,0])).isOk &&
    !(parse data (set [2,1,2,3,1])).isOk

private def anchors : Bool := Id.run do
  let point := fixture [1,4,2,17,0xfffc,8]
  let device := fixture [1,4,3,17,0xfffc,10,0,12,12,1,0]
  let .ok p := parse point | return false
  let .ok d := parse device | return false
  let .ok (some a) := p.attach .base 2 3 | return false
  let .ok (some b) := d.attach .base 2 3 | return false
  return a == b && !(parse point {} {Limits.default with glyphPoints := 8}).isOk &&
    !(parse (device.extract 0 (device.size-1))).isOk &&
    !(parse (fixture [1,4,3,17,0xfffc,10,0,12,11,1,0])).isOk &&
    !(parse (fixture [1,4,3,17,0xfffc,10,0,12,12,0x8000])).isOk

private def malformed : Bool := Id.run do
  let data := fixture base
  for i in [:data.size] do
    if (parse (data.extract 0 i)).isOk then return false
  let prefixWords := header ++ [4,0,1,8]
  -- Exhaust the aggregate record budget via repeated valid offsets.
  let aliases := words (header ++ [4,0,40] ++ List.replicate 40 86 ++ sub ++ base)
  if (parse aliases).isOk then return false
  for (index,value) in [(1,0),(3,0),(3,65535),(8,8),(12,2),(13,1),(14,0),(15,4)] do
    if (parse (words (prefixWords ++ sub.set index value ++ base))).isOk then return false
  return !(parse data {} {Limits.default with fontBytes := data.size-1}).isOk &&
    !(parse (fixture [2,4,1,17,0xfffc])).isOk &&
    !(parse (fixture [1,0xffff])).isOk && !(parse (fixture [1,4,0] 5)).isOk &&
    !(parse (fixture [1,4,2,6,0xffff,1,17,9] 5)).isOk &&
    !(parse (words (header ++ [4,8,1,8] ++ sub ++ base))).isOk

-- Design-unit anchors from the bundled GPOS records, independent of shaping.
private def real (bytes : ByteArray) (x y : Int) : Bool := Id.run do
  let .ok t := parseTables .default bytes | return false
  let .ok plan := GposMarks.load .default t | return false
  let some a := t.glyphOfUnicode 65 | return false
  let some acute := t.glyphOfUnicode 0x301 | return false
  let .ok (some attachment) := plan.attach .base a acute | return false
  let .ok (some next) := plan.attach .mark acute acute | return false
  return attachment.dx == x && attachment.dy == y && next.lookup != attachment.lookup

/-- Base, ligature, mark, filtering, checked anchors, aggregate work and six faces. -/
def suite : Suite where
  name := "font.gposMarks"
  run := do
    let mut failures ← expect "class and component attachment, null anchor, extension" attachments
    failures := failures + (← expect "GDEF filters and coverage bounds" filters)
    failures := failures + (← expect "unhinted format 2 and 3 points and limits" anchors)
    failures := failures + (← expect "all proper prefixes and malformed indices" malformed)
    for (name,x,y) in [("Inter-Regular",459,372),("Inter-Italic",641,372),
        ("Inter-Medium",468,372),("Inter-SemiBold",475,372),("Inter-Bold",484,372),
        ("JetBrainsMono-Regular",610,180)] do
      let bytes ← IO.FS.readBinFile s!"assets/fonts/{name}.ttf"
      failures := failures + (← expect s!"{name} base and stacked acute" (real bytes x y))
    return failures

end Tests.Font.GposMarks
