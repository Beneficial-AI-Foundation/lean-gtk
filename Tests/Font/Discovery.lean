import LeanGtk.Text.Font.Discovery
import LeanGtk.Text.Shape
import LeanGtk.Driver.Assets
import LeanGtk.Core.Bytes.Writer
import Tests.Kit.Suite

/-! # Granted font discovery and real shaping (Plan.md §4.4 T-5/T-6, §9) -/

namespace Tests.Font.Discovery
open LeanGtk LeanGtk.Driver LeanGtk.FontDiscovery

private def prefs : Preferences := {
  prefer := [{name := "Inter"}]
  rules := [
    {script := "Greek",tag := "grek",prefer := [{name := "Inter",style := some "Bold"}]},
    {script := "Latin",tag := "latn",prefer := [{name := "Absent"}, {name := "JetBrains Mono"},
      {name := "Inter-Regular"},{name := "JetBrainsMono-Regular"}]}] }

private def names (cat : Catalog .default) : Bool := Id.run do
  let lookup := fun q => (cat.find? q).map (·.id)
  let cases := [("Regular","Inter-Regular.ttf"),("Bold","Inter-Bold.ttf"),
    ("Italic","Inter-Italic.ttf"),("Medium","Inter-Medium.ttf"),("SemiBold","Inter-SemiBold.ttf")]
  for (style,id) in cases do
    if lookup ⟨"  iNTER ",some style⟩ != some id then return false
  return lookup ⟨"Inter",none⟩ == some "Inter-Regular.ttf" &&
    lookup ⟨"Inter SemiBold",some "regular"⟩ == some "Inter-SemiBold.ttf" &&
    lookup ⟨"Inter-Bold",none⟩ == some "Inter-Bold.ttf" &&
    lookup ⟨"JetBrains Mono Regular",none⟩ == some "JetBrainsMono-Regular.ttf" &&
    (lookup ⟨"JetBrains",none⟩).isNone && (lookup ⟨"Inter",some "Thin"⟩).isNone

private def shaping (cat : Catalog .default) : Bool := Id.run do
  let .ok latin := cat.forChar prefs 'A' | return false
  let .ok greek := cat.forChar prefs 'α' | return false
  let .ok cyr := cat.forChar prefs 'Ж' | return false
  if latin.others.size != 5 || latin.primary.script != "latn" ||
    latin.primary.tables.names.postScriptName != some "JetBrainsMono-Regular" ||
    greek.primary.script != "grek" || greek.primary.tables.names.postScriptName != some "Inter-Bold" ||
    !greek.others.all (·.script == "grek") || cyr.primary.script != "cyrl" ||
    cyr.primary.tables.names.postScriptName != some "Inter-Regular" then return false
  let .ok run := shape latin 16 (String.ofList ['A','Ĳ',Char.ofNat 0x10FFFF]) | return false
  let [a,b,c] := run.glyphs | return false
  return a.faceIndex == 0 && !a.missing && b.faceIndex == 1 && !b.missing && c.missing &&
    !(cat.forScript {rules := [⟨"Greek","invalid",[]⟩]} "Greek").isOk

private def malformedName (v : UInt16) : Bool := Id.run do
  let record := fun (w : Bytes.Writer) (id offset : UInt16) =>
    w.u16be 3 |>.u16be 1 |>.u16be 0x409 |>.u16be id |>.u16be 2 |>.u16be offset
  let header := (Bytes.Writer.empty 34).u16be 0 |>.u16be 2 |>.u16be 30
  let data := ((record (record header 1 0) 2 2).u16be v |>.u16be 82).bytes
  let .ok table := Sfnt.parseName data | return false
  return !(Names.fromTable table).isOk

private def invalid : Bool := Id.run do
  let g : Grant := ⟨"one",⟨#[1,2,3]⟩⟩
  let .ok noneValid := load .default #[g] | return false
  let small := {Limits.default with fontBytes := 5}
  let .error (.limitExceeded .fontBytes 6 5) := load small #[g,{g with id := "two"}] | return false
  return noneValid.rejected.size == 1 && !(noneValid.forChar prefs 'A').isOk &&
    !(load .default #[g,g]).isOk && !(load .default #[{g with id := ""}]).isOk &&
    malformedName 0 && malformedName 0xd800 && malformedName 32

private def order (grants : Array Grant) (cat : Catalog .default) : Bool := Id.run do
  let .ok other := load .default grants.reverse | return false
  let ids := fun (c : Catalog .default) => (c.order prefs "Latin").2.map (·.id)
  return cat.entries.size == 6 && cat.rejected.map Prod.fst == #["broken"] &&
    ids cat == ids other && ids cat == #["JetBrainsMono-Regular.ttf","Inter-Regular.ttf",
      "Inter-Bold.ttf","Inter-Italic.ttf","Inter-Medium.ttf","Inter-SemiBold.ttf"]

/-- Verify names from the actual six linked fonts, script selection, deduplication,
the shaper's fallback glyphs and exact diagnostics on malformed grants. -/
def suite : Suite where
  name := "font.discovery"
  run := do
    let mut grants : Array Grant := #[⟨"broken",.empty⟩]
    for f in FontAsset.all do grants := grants.push ⟨f.fileName,f.bytes⟩
    let .ok cat := load .default grants | return ← expect "granted font catalog" false
    let a ← expect "family, typographic style, full and PostScript names" (names cat)
    let b ← expect "script-specific shaping, fallback and missing glyph" (shaping cat)
    let c ← expect "invalid names and bounded input" invalid
    let d ← expect "grant permutation and deduplicated fallback order" (order grants cat)
    return a+b+c+d

end Tests.Font.Discovery
