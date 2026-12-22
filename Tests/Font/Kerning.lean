import LeanGtk.Text.Font.Gpos
import LeanGtk.Core.Bytes.Writer
import Tests.Kit.Suite

/-! # Legacy and OpenType kerning fixtures (Plan.md §4.4 T-5, §9) -/

namespace Tests.Font.Kerning

open LeanGtk LeanGtk.Bytes LeanGtk.Sfnt

@[noinline] private def pastU32 : Nat := 2^32

private def words (values : List UInt16) : ByteArray :=
  (values.foldl Writer.u16be (Writer.empty 64)).bytes

private def legacy (flags : UInt16) :=
  words [0,2, 0,20,1,1,6,0,0,1,2,65526, 0,20,flags,1,6,0,0,1,2,3]

private def first : ByteArray :=
  -- PairPos 1 with one pair. First glyph gets xAdvance, second gets x/y placement.
  words [1,22,4,3,1,12, 1,2,65526,4,5, 1,1,1]

private def second (cls : UInt16) : ByteArray :=
  -- PairPos 2 with range coverage, class definition 1 for the first glyph and 2
  -- for the second. The 2×2 adjustments are 0,1,2,-6 in row-major order.
  words [2,24,4,0,34,42,2,2, 0,1,2,65530, 2,1,1,1,0, 1,1,1,1, 2,1,2,2,cls]

private def realPair (name : String) (expected : Int) : IO Bool := do
  let bytes ← IO.FS.readBinFile s!"assets/fonts/{name}.ttf"
  let .ok t := parseTables .default bytes | return false
  let some a := t.glyphOfUnicode 65 | return false
  let some v := t.glyphOfUnicode 86 | return false
  let .ok k := t.kerning | return false
  return (k.kern a v).toOption == some expected && !(k.kern t.numGlyphs v).isOk

private def kernValue (flags : UInt16) (a b : Nat) : Option Int := do
  let k ← (Kern.parse (legacy flags) 4).toOption
  (k.lookup a b).toOption

private def adjustment (d : ByteArray) (a b : Nat) : Option PairAdjustment :=
  (Gpos.pairAt d 0 4 a b).toOption.join

/-- Test direct, class, extension and legacy-adjustment paths, including invalid references. -/
def suite : Suite where
  name := "font.kerning"
  run := do
    let mut n := 0
    n := n + (← expect "legacy add, override, no match and glyph check"
      (kernValue 1 1 2 == some (-7) && kernValue 9 1 2 == some 3 &&
       kernValue 1 2 1 == some 0 && (kernValue 1 1 4).isNone))
    n := n + (← expect "legacy truncated array and invalid pair glyph"
      (!(Kern.parse ((legacy 1).extract 0 43) 4).isOk && !(Kern.parse (legacy 1) 2).isOk))
    n := n + (← expect "format 1 signed values for both glyphs"
      (adjustment first 1 2 == some ⟨{ xAdvance := -10 }, { xPlacement := 4, yPlacement := 5 }⟩ &&
        (adjustment first 1 3).isNone && (adjustment first 2 2).isNone))
    n := n + (← expect "format 2, class zero fallback, coverage and invalid class"
      ((adjustment (second 1) 1 2).map (·.first.xAdvance) == some (-6) &&
       (adjustment (second 1) 1 3).map (·.first.xAdvance) == some 2 &&
       (adjustment (second 1) 3 2).isNone && !(Gpos.pairAt (second 2) 0 4 1 2).isOk))
    n := n + (← expect "bad pair glyphs, offsets and truncated records"
      (!(Gpos.pairAt first 0 4 4 2).isOk && !(Gpos.pairAt first 0 4 1 4).isOk &&
       !(Gpos.pairAt first pastU32 4 1 2).isOk &&
       [first,second 1].all fun d => (List.range d.size).all fun stop =>
         !(Gpos.pairAt (d.extract 0 stop) 0 4 1 2).isOk))
    for (name, value) in [("Inter-Regular", -140), ("Inter-Medium", -147),
        ("Inter-SemiBold", -154), ("Inter-Bold", -162), ("Inter-Italic", -140),
        ("JetBrainsMono-Regular", 0)] do
      n := n + (← expect s!"{name} A/V design-unit adjustment" (← realPair name value))
    return n

end Tests.Font.Kerning
