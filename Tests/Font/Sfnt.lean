import LeanGtk.Text.Font.Sfnt
import LeanGtk.Core.Bytes.Writer
import Tests.Kit.Suite

/-! # TrueType directory and header tests (Plan.md §4.4 T-5, task 3.4a) -/

namespace Tests.Font.Sfnt

open LeanGtk LeanGtk.Sfnt LeanGtk.Bytes

private def record (w : Writer) (tag : String) (offset len : UInt32) : Writer :=
  w |>.u32be (tagOf tag).toUInt32 |>.u32be 0 |>.u32be offset |>.u32be len

/-- Two mandatory tables followed by a one-byte test table at the very end. -/
private def fixture (dir : Nat := 0) : ByteArray :=
  let w := (Writer.empty 160).zeros dir |>.u32be 0x00010000 |>.u16be 3 |>.zeros 6
  let w := record w "head" (dir.toUInt32 + 60) 54
  let w := record w "maxp" (dir.toUInt32 + 116) 32
  let w := record w "test" (dir.toUInt32 + 148) 1
  let w := w.u32be 0x00010000 |>.zeros 8 |>.u32be 0x5F0F3CF5 |>.zeros 2 |>.u16be 2048
    |>.zeros 16 |>.i16be (-300) |>.i16be (-128) |>.i16be 1400 |>.i16be 2000 |>.zeros 6
    |>.u16be 1 |>.zeros 4
  (w.u32be 0x00010000 |>.u16be 5 |>.zeros 26 |>.u8 42).bytes

private def checkFixture (dir : Nat) : Bool :=
  let b := fixture dir
  match parseAt {Limits.default with fontBytes := b.size} b dir with
  | .error _ => false
  | .ok d =>
    d.numGlyphs == 5 && d.head.unitsPerEm == 2048 && d.head.longLoca &&
    d.head.xMin == -300 && d.head.yMax == 2000 && d.records.length == 3 &&
    d.table "test" == some ⟨#[42]⟩ && (d.table "cmap").isNone &&
    ((d.table "head").bind fun t => u16At t 53).isNone

private def rejected (b : ByteArray) : Bool := (parse Limits.default b).toOption.isNone

/-- Read boundary cases and exercise declared lengths, record ranges and header checks. -/
def suite : Suite where
  name := "font.sfnt"
  run := do
    let mut fails := 0
    let b := fixture 0
    fails := fails + (← expect "signed fields, absolute offsets and exact slice lengths"
      (checkFixture 0 && checkFixture 20))
    fails := fails + (← expect "font byte limit takes precedence over malformed input"
      (match parse {Limits.default with fontBytes := 1} (b.extract 0 2) with
       | .error (.limitExceeded .fontBytes 2 1) => true
       | _ => false))
    fails := fails + (← expect "every proper prefix fails including the unused last table"
      ((List.range b.size).all fun i => rejected (b.extract 0 i)))
    let patch := fun (i : Nat) (x : UInt8) => (⟨b.data.setIfInBounds i x⟩ : ByteArray)
    fails := fails + (← expect "directory count cap and out-of-range offset or length"
      (rejected (patch 4 1) && rejected (patch 52 255) && rejected (patch 59 2)))
    fails := fails + (← expect "truncated head, bad magic, zero em, bad loca, short maxp, zero glyphs"
      (rejected (patch 27 53) && rejected (patch 72 0) && rejected (patch 78 0) &&
       rejected (patch 111 2) && rejected (patch 43 31) && rejected (patch 121 0)))
    fails := fails + (← expect "reads at and beyond final byte"
      (u8At b 148 == some 42 && u16At b 148 == none && u32At b 146 == none &&
       (readRecAt b 0 (2^64)).isNone && (parseAt Limits.default b (2^64)).toOption.isNone))
    return fails

end Tests.Font.Sfnt
