import LeanGtk.Text.Font.OpenTypeLayout
import LeanGtk.Core.Bytes.Writer
import Tests.Kit.Suite

/-! # Shared OpenType layout readers (Plan.md §4.4 T-5, T-6, §9) -/

namespace Tests.Font.OpenTypeLayout
open LeanGtk LeanGtk.Bytes LeanGtk.Sfnt
namespace Fixtures
open LeanGtk.Sfnt.OpenTypeLayout

private def words (values : List UInt16) : ByteArray :=
  (values.foldl Writer.u16be (Writer.empty 128)).bytes

-- DFLT has a default language system and TRK . Only TRK requires
-- ccmp. The optional liga feature lists the two lookups in reverse.
private def header (refs : List UInt16) : List UInt16 :=
  [1,0,10,44,(68+2*refs.length).toUInt16,
   1,0x4446,0x4c54,8, 10,1,0x5452,0x4b20,18,
   0,0xffff,1,1, 0,0,1,1,
   2,0x6363,0x6d70,14,0x6c69,0x6761,20, 0,1,1,
   0,refs.length.toUInt16] ++ refs

-- Minimal payloads. The second lookup has a mark filter and one
-- ExtensionSubst with its coverage offset relative to byte 108.
private def fixture (inner : UInt16) : ByteArray :=
  words (header [1,0] ++ [2,6,18, 1,0,1,8,1,0,
    7,16,1,10,3, 1,inner,0,8, 1,4, 1,2,0,7])

private def selection : Bool := Id.run do
  let .ok d := parse .default .gsub (fixture 4) 8 | return false
  let .ok fallback := d.select {script := "arab",language := some "ENG "} | return false
  let .ok required := d.select {language := some "TRK "} | return false
  let .ok all := d.select {language := some "TRK ",features := ["liga","liga"]} | return false
  let #[a,b] := all.lookups | return false
  let .ok pos := d.subtable b 0 4 | return false
  let .ok map := d.coverageAt pos (pos+2) | return false
  let .ok (some last) := map.index? 7 | return false
  return fallback.script == some "DFLT" && fallback.language.isNone && fallback.lookups.isEmpty &&
    required.language == some "TRK " && required.features.any (·.required) &&
    required.lookups.map (·.index) == #[1] && all.features.map (·.tag) == #["ccmp","liga"] &&
    all.features[1]?.any (·.lookups == #[1,0]) && a.index == 0 && a.lookupType == 1 &&
    !a.extension && b.index == 1 && b.extension && b.lookupType == 4 && b.flags == 16 &&
    b.markFilteringSet == some 3 && pos == 108 && last.val == 1 &&
    (map.index? 3).toOption == some none && !(map.index? 8).isOk &&
    !(d.subtable b 1).isOk && !(d.lookup 2).isOk && (d.lookup 0).isOk &&
    !(d.select {script := "latin"}).isOk && !all.pairs.isOk

private def coverage (tail : List UInt16) : Option (Coverage 8) := do
  let d ← (parse .default .gpos (words ([1,0,10,12,14,0,0,0] ++ tail)) 8).toOption
  (d.coverage 16).toOption

private def ranges : Bool := Id.run do
  let some c := coverage [2,2,0,2,0,5,7,3] | return false
  let index := fun gid => (c.index? gid).toOption.join.map Fin.val
  return c.ranges && c.count == 6 && c.entries.count == 2 && index 0 == some 0 &&
    index 2 == some 2 && index 3 == none && index 5 == some 3 && index 7 == some 5 &&
    [[1,2,0],[1,2,2,2],[1,1,8],[2,1,2,1,0],[2,2,0,2,0,2,4,3],
     [2,2,0,2,0,4,5,4],[2,1,0,8,0],[2,1,3,4],[3,0]].all fun bad =>
      (coverage bad).isNone

private def accepted (data : ByteArray) : Bool :=
  (do
    let d ← parse .default .gsub data 8
    let _ ← d.select {features := ["liga"]}
    pure () : Result Unit).isOk

private def malformed : Bool := Id.run do
  let d := fixture 4
  for i in [:110] do
    if accepted (d.extract 0 i) then return false
  let aliasing := words (header ((List.range 12).map Nat.toUInt16) ++ [12] ++
    List.replicate 12 26 ++ [1,0,16] ++ List.replicate 16 38 ++ [1])
  let variations := words [1,1,14,16,18,0,20,0,0,0,1,0,0,0]
  let .ok v := parse .default .gpos variations 8 | return false
  return !accepted aliasing && !accepted (fixture 7) && !accepted (fixture 0) &&
    !accepted (words (header [2] ++ [2,6,18,1,0,1,8,1,0,1,0,1,8,1])) &&
    !(parse {Limits.default with fontBytes := 20} .gsub d 8).isOk &&
    !(parse .default .gsub d 0).isOk && v.variations == some 20 &&
    !(parse .default .gpos (variations.extract 0 27) 8).isOk

private def real (bytes : ByteArray) : Bool := Id.run do
  let .ok t := parseTables .default bytes | return false
  let .ok sub := load .default .gsub t | return false
  if let some d := sub then
    let .ok plan := d.select {features := ["liga","ccmp","calt"]} | return false
    for l in plan.lookups do
      if !(d.subtable l 0).isOk then return false
  let .ok pos := load .default .gpos t | return false
  if let some d := pos then
    let .ok plan := d.select {features := ["kern"]} | return false
    let .ok pairs := plan.pairs | return false
    let .ok old := Gpos.parse d.bytes t.numGlyphs | return false
    let some a := t.glyphOfUnicode 65 | return false
    let some v := t.glyphOfUnicode 86 | return false
    let .ok current := pairs.pair a v | return false
    let .ok prior := old.pair a v | return false
    if prior != current || old.lookups.size != pairs.lookups.size then return false
  return sub.isSome || pos.isSome

private def run : IO Nat := do
  let mut failed ← expect "script, language, required feature and extension" selection
  failed := failed + (← expect "compact coverage and malformed ranges" ranges)
  failed := failed + (← expect "truncation, alias budget, recursion and version" malformed)
  for name in ["Inter-Regular","Inter-Italic","Inter-Medium","Inter-SemiBold",
      "Inter-Bold","JetBrainsMono-Regular"] do
    let bytes ← IO.FS.readBinFile s!"assets/fonts/{name}.ttf"
    failed := failed + (← expect s!"{name} layout and pair compatibility" (real bytes))
  return failed

end Fixtures

/-- Check both table kinds, malformed inputs and all six bundled fonts. -/
def suite : Suite := ⟨"font.openTypeLayout", Fixtures.run⟩

end Tests.Font.OpenTypeLayout
