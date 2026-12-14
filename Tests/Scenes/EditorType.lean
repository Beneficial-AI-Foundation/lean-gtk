import LeanGtk.Core.Bytes.Writer
import LeanGtk.Text.Font.Face

/-!
# Five hand-drawn letters for the print studio demo (Plan.md §4.4 T-5, T-8)

The bundled Latin faces lack the letters of שלום עולם. Make a tiny in-memory
TrueType fixture from original straight-edged type, in 1000 units per em.
This is a demo subset for LeanGtk's reader, not a distributable system font.
The unused directory checksums and optional naming data are left empty.
-/

namespace Tests.Scenes.Editor
open LeanGtk LeanGtk.Bytes

private abbrev Contour := List (Int × Int)

-- Ascending code points. Outer contours run clockwise, counters in reverse.
private def sorts : List (Char × Nat × List Contour) := [
  ('ו',295,[[(95,0),(95,590),(200,590),(200,0)]]),
  ('ל',555,[[(158,0),(348,500),(60,500),(60,763),(159,763),(159,590),
             (471,590),(471,505),(267,0)]]),
  ('ם',659,[[(80,0),(80,590),(495,590),(578,507),(578,0)],
            [(180,90),(478,90),(478,464),(442,500),(180,500)]]),
  ('ע',632,[[(37,-64),(37,32),(220,79),(75,590),(185,590),(310,105),
             (417,177),(454,590),(561,590),(519,147),(466,80),(348,23)]]),
  ('ש',793,[[(58,590),(161,590),(186,309),(284,342),(327,393),(340,590),
             (441,590),(423,364),(366,285),(196,224),(207,90),(467,90),
             (591,179),(628,590),(734,590),(692,141),(529,0),(112,0)]])]

private def glyph (cs : List Contour) : ByteArray := Id.run do
  let pts := cs.flatten
  let mut w := (Writer.empty 128).u16be cs.length.toUInt16
  for f in [Prod.fst,Prod.snd] do
    w := w.i16be ((pts.map f).min?.getD 0).toInt16
  for f in [Prod.fst,Prod.snd] do
    w := w.i16be ((pts.map f).max?.getD 0).toInt16
  let mut n := 0
  for c in cs do
    n := n+c.length
    w := w.u16be (n-1).toUInt16
  w := w.u16be 0
  for _ in pts do w := w.u8 1
  for f in [Prod.fst,Prod.snd] do
    let mut last := 0
    for p in pts do
      w := w.i16be (f p - last).toInt16
      last := f p
  return (w.align 4).bytes

private def fixture : ByteArray := Id.run do
  let count := (sorts.length+1).toUInt16
  let head := (Writer.empty 54).u32be 65536 |>.zeros 8 |>.u32be 0x5f0f3cf5
    |>.zeros 2 |>.u16be 1000 |>.zeros 16 |>.i16be 0 |>.i16be (-64) |>.u16be 734
    |>.u16be 763 |>.zeros 6 |>.u16be 1 |>.zeros 2
  let maxp := (Writer.empty 32).u32be 65536 |>.u16be count |>.u16be 32 |>.u16be 2 |>.zeros 22
  let hhea := (Writer.empty 36).u32be 65536 |>.i16be 800 |>.i16be (-200) |>.zeros 26 |>.u16be count
  let mut cmap := (Writer.empty 96).u16be 0 |>.u16be 1 |>.u16be 3 |>.u16be 10 |>.u32be 12
    |>.u16be 12 |>.u16be 0 |>.u32be (16+12*sorts.length).toUInt32 |>.zeros 4
    |>.u32be sorts.length.toUInt32
  let mut loc := (Writer.empty 28).zeros 8
  let mut glyf := Writer.empty 400
  let mut metrics := (Writer.empty 24).u16be 600 |>.u16be 0
  for (c,advance,cs) in sorts, i in [:sorts.length] do
    cmap := cmap.u32be c.val |>.u32be c.val |>.u32be (i+1).toUInt32
    glyf := glyf.append (glyph cs)
    loc := loc.u32be glyf.size.toUInt32
    let left := (cs.flatten.map Prod.fst).min?.getD 0
    metrics := metrics.u16be advance.toUInt16 |>.i16be left.toInt16
  let tables := [("cmap",cmap),("glyf",glyf),("head",head),("hhea",hhea),
    ("hmtx",metrics),("loca",loc),("maxp",maxp),("name",(Writer.empty 6).zeros 4 |>.u16be 6),
    ("post",(Writer.empty 32).u32be 196608 |>.zeros 28)]
  let mut dir := (Writer.empty 156).u32be 65536 |>.u16be tables.length.toUInt16
    |>.u16be 128 |>.u16be 3 |>.u16be 16
  let mut data := Writer.empty 800
  for (tag,t) in tables do
    dir := dir.append tag.toUTF8 |>.zeros 4 |>.u32be (12+16*tables.length+data.size).toUInt32
      |>.u32be t.size.toUInt32
    data := data.append t.bytes |>.align 4
  return dir.bytes ++ data.bytes

/-- Checked fallback for the Hebrew greeting on the proof sheet. -/
def greetingFace := Face.parse .default fixture "hebr"

end Tests.Scenes.Editor
