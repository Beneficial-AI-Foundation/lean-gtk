import LeanGtk.Text.Markdown
import Tests.Kit.Suite

/-! # Attributed text and inline Markdown (Plan.md §3.7, §4.4 T-2, T-4, T-6, T-7) -/

namespace Tests.Text.Attributed
open LeanGtk

private def blue := Rgba.ofRgb 0 70 170

private def parsing : Bool := Id.run do
  let .ok a := Markdown.parse .default
      "**A** *B* ***C*** ~~D~~ `*E*` [é](https://example.org/A?b=2#C) \\*"
      {linkColor := some blue} | return false
  let some link := a.styleAt 12 | return false
  return a.text == "A B C D *E* é *" && a.clusters.size == 15 &&
    (a.styleAt 0).any (·.font.weight == .bold) && (a.styleAt 2).any (·.font.italic) &&
    (a.styleAt 4).any (fun s => s.font.italic && s.font.weight == .bold) &&
    (a.styleAt 6).any (·.strike) && (a.styleAt 8).any (·.font.family == .monospaced) &&
    link.underline && link.color == some blue &&
    link.link.any (·.target == "https://example.org/A?b=2#C") &&
    (a.styleAt 13).all (·.link.isNone) && (a.styleAt 15).isNone

private def literal : Bool := Id.run do
  for s in ["", "a *missing", "~~strike", "[bad](", "![**a**](https://a.org)",
      "[x](javascript:alert(1))", "[x](file:///etc/passwd)", "[x](https://a.b@b.c/)",
      "[x](https://host/\nfragment)", "[x](https://host/(part))", "[x](https:///empty)",
      "[](https://a.org)", "<strong>literal</strong>"] do
    let .ok a := Markdown.parse .default s | return false
    if a.text != s || a.spans.any (·.style.link.isSome) then return false
  return true

private def bounds : Bool := Id.run do
  let style : LeanGtk.Attributed.Style := {strike := true}
  let .ok a := LeanGtk.Attributed.ofSpans .default "a👩‍💻z" #[⟨1,2,style⟩] | return false
  let .ok dest := LeanGtk.Attributed.Link.parse .default "#text" | return false
  let small := {Limits.default with paragraphBytes := 5}
  let one := {Limits.default with children := 1}
  return a.clusters.size == 3 && a.spans.size == 3 && a.styleAt 1 == some style &&
    !(LeanGtk.Attributed.ofSpans .default "ab" #[⟨0,2,style⟩,⟨1,2,style⟩]).isOk &&
    !(LeanGtk.Attributed.ofSpans .default "é" #[⟨0,2,style⟩]).isOk &&
    !(LeanGtk.Attributed.ofSpans .default "é" #[⟨0,0,style⟩]).isOk &&
    !(LeanGtk.Attributed.ofSpans small "a" #[] {link := some dest}).isOk &&
    !(Markdown.parse small "ééé").isOk && !(Markdown.parse one "x*y*").isOk &&
    !(Markdown.parse .default "**e**́").isOk && !(Markdown.parse .default "*\r*\n").isOk

private def shapeAndPaint (sans mono : Face .default) : Bool := Id.run do
  let .ok a := LeanGtk.Attributed.ofSpans .default "AV" #[⟨1,2,
    {color := some blue,underline := true,strike := true}⟩] | return false
  let .ok plain := shape {primary := sans} 20 "AV" | return false
  let .ok l := a.layout (fun _ => {primary := sans}) 20 | return false
  let .ok (.container [.glyphRun gs _,.glyphRun hs (.solid ink),
      .roundedRect u _ (.solid uc),.roundedRect s _ (.solid sc)]) :=
      l.paint (.ofRgb 0 0 0) ⟨7,4⟩ | return false
  let .ok tagged := Markdown.parse .default "A`V`" | return false
  let .ok mixed := tagged.layout
    (fun f => {primary := if f.family == .monospaced then mono else sans}) 20 | return false
  let .ok m := shape {primary := mono} 20 "V" | return false
  let .ok n := shape {primary := sans} 20 "A" | return false
  return l.paragraph.run.advance == plain.advance && gs.size == 1 && hs.size == 1 &&
    ink == blue && uc == blue && sc == blue && s.y0 < u.y0 && s.x0 == u.x0 &&
    u.x1 == 7 + l.paragraph.size.w && mixed.paragraph.run.advance == n.advance + m.advance

private def wrap (f : Face .default) : Bool := Id.run do
  let .ok a := Markdown.parse .default "[AA BB](#details)\nZ" | return false
  let .ok l := a.layout (fun _ => {primary := f}) 20 {width := some 40, alignment := .trailing}
    | return false
  let #[first,second,_,last] := l.fragments | return false
  let hit := fun (r : Rect) => (l.linkAt ⟨r.x0,r.y0⟩).map (·.target)
  return first.range.start == 0 && second.range.start == 3 && second.range.stop == 5 &&
    first.box.y1 == second.box.y0 && hit first.box == some "#details" &&
    hit second.box == some "#details" && (hit last.box).isNone &&
    (l.linkAt ⟨second.box.x1,second.box.y0⟩).isNone && (l.paragraph.caretAt 7).isSome

/-- Validate span boundaries, text preservation, layout, link geometry and retained paint. -/
def suite : Suite where
  name := "text.attributed"
  run := do
    let .ok sans := Face.parse .default (← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf")
      | return ← expect "sans" false
    let .ok mono := Face.parse .default (← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf")
      | return ← expect "mono" false
    let a ← expect "inline styles and exact targets" parsing
    let b ← expect "malformed and unsupported markup" literal
    let c ← expect "grapheme and resource bounds" bounds
    let d ← expect "cross-color kerning, face selection and decorations" (shapeAndPaint sans mono)
    let e ← expect "soft wrap, newline and link endpoints" (wrap mono)
    return a+b+c+d+e

end Tests.Text.Attributed
