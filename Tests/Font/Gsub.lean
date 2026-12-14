import LeanGtk.Text.Font.Gsub
import LeanGtk.Core.Bytes.Writer
import Tests.Kit.Suite

/-! # GSUB selection, matching and source intervals (Plan.md §4.4 T-6) -/

namespace Tests.Font.Gsub
open LeanGtk LeanGtk.Bytes LeanGtk.Sfnt LeanGtk.Sfnt.OpenTypeLayout

-- DFLT default language with liga, one top-level lookup and one nested.
private def table (kind : UInt16) (sub : List UInt16) (action : List UInt16 := [])
    (flags : UInt16 := 0) : ByteArray :=
  let values : List UInt16 :=
    [1,0,10,30,44, 1,0x4446,0x4c54,8, 4,0, 0,0xffff,1,0,
     1,0x6c69,0x6761,8, 0,1,0, 2,6,(14+2*sub.length).toUInt16,
     kind,flags,1,8] ++ sub ++ action
  (values.foldl Writer.u16be (Writer.empty 128)).bytes

private def substitute (bytes : ByteArray) (xs : Array Nat) (budget : Nat := 10000) :
    Result (Array (Nat × Nat × Nat)) := do
  let d ← parse .default .gsub bytes 8
  let plan ← d.select {features := ["liga"]}
  let result ← Gsub.apply plan xs budget
  return result.glyphs.map fun x => (x.gid,x.first,x.stop)

-- Prefer 2+3+4 → 6 before 2+3 → 5. Both share one coverage record.
private def lig : List UInt16 :=
  [1,8,1,14, 1,1,2, 2,6,14, 6,3,3,4, 5,2,3]

private def ligatures : Bool := Id.run do
  let data := table 4 lig
  let .ok out := substitute data #[2,3,4,1,2,3,2] | return false
  for i in [:data.size] do
    if (substitute (data.extract 0 i) #[2,3]).isOk then return false
  return out == #[(6,0,3),(1,3,4),(5,4,6),(2,6,7)] &&
    (substitute data #[]).toOption == some #[] &&
    !(substitute data #[2,3] 1).isOk && !(substitute data #[8]).isOk &&
    !(substitute (table 4 lig [] 8) #[2,3]).isOk

private def contextual : Bool := Id.run do
  -- Apply negative delta -2 to the second position, only following 2.
  let sequence := [3,2,1,14,20,1,1, 1,1,2, 1,1,3]
  let action := [1,0,1,8, 1,6,65534, 1,1,3]
  let .ok out := substitute (table 5 sequence action) #[3,2,3,2,1] | return false
  if out != #[(3,0,1),(2,1,2),(1,2,3),(2,3,4),(1,4,5)] then return false
  -- Backtrack is nearest-first. Lookahead stays available for the next match.
  let chain := [3,2,22,28,1,34,1,40,1,0,1, 1,1,2, 1,1,1, 1,1,3, 1,1,4]
  let .ok ch := substitute (table 6 chain action) #[1,2,3,4] | return false
  if ch.map Prod.fst != #[1,2,1,4] then return false
  let nested := [4,0,1,8] ++ lig
  let .ok merge := substitute (table 5 (sequence.set 5 0) nested) #[2,3,4] | return false
  return merge == #[(5,0,2),(4,2,3)] &&
    !(substitute (table 5 (sequence.set 5 2) action) #[2,3]).isOk &&
    !(substitute (table 5 (sequence.set 6 0) action) #[2,3]).isOk &&
    !(substitute (table 5 (sequence.set 6 2) action) #[2,3]).isOk

private def corrupt : Bool := Id.run do
  for sub in [lig.set 1 0, lig.set 2 2, lig.set 3 0, lig.set 8 0, lig.set 10 8,
      lig.set 11 1, lig.set 11 65535, lig.set 12 8] do
    if (substitute (table 4 sub) #[2,3,4]).isOk then return false
  return !(substitute (table 1 [2,8,1,8, 1,1,2]) #[2]).isOk &&
    !(substitute (table 1 [1,6,7, 1,1,2]) #[2]).isOk

private def bundled (bytes : ByteArray) (mono : Bool) : Bool := Id.run do
  let .ok t := parseTables .default bytes | return false
  let .ok (some d) := load .default .gsub t | return false
  let .ok plan := d.select {features := ["calt"]} | return false
  let some dash := t.glyphOfUnicode 45 | return false
  let some arrow := t.glyphOfUnicode 62 | return false
  let input := if mono then #[dash,arrow] else #[dash,dash,dash,arrow]
  let .ok result := Gsub.apply plan input | return false
  let .ok plain := d.select {} | return false
  let .ok unchanged := Gsub.apply plain input | return false
  if unchanged.glyphs.map (·.gid) != input then return false
  if mono then
    return result.glyphs.size == 2 && result.glyphs.map (·.gid) != input
  let #[slot] := result.glyphs | return false
  return slot.first == 0 && slot.stop == 4 && (dash != 1459 || slot.gid == 1807)

private def run : IO Nat := do
  let mut failed ← expect "ligature order, truncation, nonexpansion and budget" ligatures
  failed := failed + (← expect "context, chain order and nested lookup records" contextual)
  failed := failed + (← expect "bad counts, glyphs and relative offsets" corrupt)
  for name in ["Inter-Regular","Inter-Italic","Inter-Medium","Inter-SemiBold",
      "Inter-Bold","JetBrainsMono-Regular"] do
    let bytes ← IO.FS.readBinFile s!"assets/fonts/{name}.ttf"
    failed := failed + (← expect s!"{name} contextual arrow" (bundled bytes (name.startsWith "Jet")))
  return failed

/-- Real calt substitution, synthetic contextual action and malformed input. -/
def suite : Suite := ⟨"font.gsub", run⟩

end Tests.Font.Gsub
