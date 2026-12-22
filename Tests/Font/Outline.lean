import LeanGtk.Text.Font.Outline
import LeanGtk.Core.Bytes.Writer
import Tests.Kit.Suite

/-! # Composite expansion, budgets and implied quadratic points (Plan.md §4.4 T-5) -/

namespace Tests.Font.Outline

open LeanGtk LeanGtk.Bytes LeanGtk.Sfnt.Glyf

private def face (lim : Limits) (records : Array ByteArray) : Result (Font lim records.size) :=
  let (loca,data) := records.foldl (fun (w, d) r =>
    let next := d ++ r
    (w.u32be next.size.toUInt32, next)) ((Writer.empty 32).u32be 0, ByteArray.empty)
  readGlyphs lim data loca.bytes true records.size

private def simple : ByteArray :=
  ((Writer.empty 20).u16be 1 |>.zeros 8 |>.u16be 2 |>.u16be 0
    |>.u8 0x31 |>.u8 0x32 |>.u8 0x27 |>.u8 10 |>.u8 5 |>.u8 9).bytes

private def repeatGlyph (gid count : Nat) : ByteArray :=
  ((List.range count).foldl (fun (w : Writer) i =>
    (w.u16be (if i+1 == count then 2 else 34)).u16be gid.toUInt16 |>.zeros 2)
      ((Writer.empty 32).i16be (-1) |>.zeros 8)).bytes

private def attached (index : UInt8) : ByteArray :=
  ((Writer.empty 24).i16be (-1) |>.zeros 8
    |>.u16be 0x82A |>.u16be 0 |>.i8 (-2) |>.i8 4 |>.i16be 8192
    |>.u16be 0 |>.u16be 0 |>.u8 index |>.u8 0).bytes

private def placement : Bool := Id.run do
  let .ok f := face Limits.default #[simple, attached 1, attached 3] | return false
  let .ok o := f.outline 1 | return false
  return o.work.calls == 3 && o.work.bytes == 64 && o.work.points == 6 &&
    o.contours == #[#[⟨-1,2,true⟩,⟨4,2,false⟩,⟨2,7,true⟩],
                    #[⟨4,2,true⟩,⟨14,2,false⟩,⟨9,11,true⟩]] &&
    !(f.outline 2).isOk && !(f.outline 3).isOk

private def budget : Bool := Id.run do
  let records := #[simple, repeatGlyph 0 2, repeatGlyph 1 1]
  let .ok f := face {Limits.default with glyphDepth := 1} records | return false
  let .ok p := face {Limits.default with glyphPoints := 5} records | return false
  let .ok b := face {Limits.default with fontBytes := 58} records | return false
  let .ok v := face Limits.default #[ByteArray.empty, repeatGlyph 0 64, repeatGlyph 1 64] | return false
  let .ok o := v.outline 1 | return false
  return (f.glyphOutline 1).isOk && !(f.outline 2).isOk &&
    !(p.outline 1).isOk && !(b.outline 1).isOk &&
    o.work.calls == 65 && o.contours.isEmpty && !(v.outline 2).isOk

/-- Test actual glyph records through the path API, including adversarial graphs. -/
def suite : Suite where
  name := "font.outline"
  run := do
    let mut fails := 0
    fails := fails + (← expect "scaled offsets, attachment and invalid index" placement)
    fails := fails + (← expect "depth, points, bytes, repeated empty leaves" budget)
    fails := fails + (← expect "direct and indirect cycles"
      (match face Limits.default #[repeatGlyph 0 1, repeatGlyph 2 1, repeatGlyph 1 1] with
       | .ok f => !(f.outline 0).isOk && !(f.outline 1).isOk
       | _ => false))
    fails := fails + (← expect "all controls imply half-unit on-curve points"
      (contourSegs #[⟨0,0,false⟩,⟨1,1,false⟩] ==
        #[.moveTo ⟨1/2,1/2⟩, .quadTo ⟨1,1⟩ ⟨1/2,1/2⟩,
          .quadTo ⟨0,0⟩ ⟨1/2,1/2⟩, .close]))
    return fails

end Tests.Font.Outline
