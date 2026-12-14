import Tests.Scenes.Scene
import LeanGtk.Driver.Assets
import LeanGtk.Text.Caret
import LeanGtk.Text.Render
import LeanGtk.Text.Truncate

/-! # Paragraph specimens (Plan.md §4.4 T-4 to T-9, §4.3 R-9, §9)

Each specimen shapes and paints the bundled faces through the public paragraph API.
Headings use a separate fixed-pitch run so that the name stays visible even when
a body is deliberately clipped. No host fonts or platform text APIs participate.
-/

namespace Tests.Scenes.Text

open LeanGtk LeanGtk.Driver

private structure Palette where
  paper : Rgba
  ink : Rgba
  accent : Rgba

private def linen : Palette := ⟨.ofRgb 255 247 228, .ofRgb 42 35 31, .ofRgb 163 58 28⟩
private def night : Palette := ⟨.ofRgb 22 35 59, .ofRgb 249 246 235, .ofRgb 132 205 255⟩
private def mint : Palette := ⟨.ofRgb 225 246 233, .ofRgb 10 66 55, .ofRgb 14 108 89⟩
private def plum : Palette := ⟨.ofRgb 67 28 64, .ofRgb 255 237 209, .ofRgb 255 159 161⟩

private inductive Feature where
  | normal
  | truncate
  | caret (index : Nat) (side : Affinity)
  | gradient
  | clip
  | fallback

private structure Sample where
  name : String
  heading : String
  text : String
  face : FontAsset
  size : Len
  palette : Palette
  rows : Nat
  alignment : TextAlignment := .leading
  lineHeight : Len := 0
  feature : Feature := .normal
  dx : Len := 0

private def layout (item : Sample) (fonts : Fallback .default) :
    Result (Paragraph .default) := do
  let run ← shape fonts item.size item.text
  if run.glyphs.any (·.missing) then throw (.notFound "unmapped specimen character")
  if let .fallback := item.feature then
    if !run.glyphs.any (·.faceIndex == 1) then throw (.notFound "no fallback glyph")
  let style : ParagraphStyle :=
    { width := some 284, alignment := item.alignment, lineHeight := item.lineHeight }
  if let .truncate := item.feature then
    let p := Paragraph.layout run
    let [line] := p.lines | throw (.invalidArgument "expected single line before truncation")
    let short ← line.truncate run 284 item.alignment
    if short.clusters.length ≥ line.clusters.length then
      throw (.invalidArgument "expected an ellipsis")
    return { p with style, lines := [short], size := ⟨284,p.size.h⟩ }
  return Paragraph.layout run style

private def draw (item : Sample) : Result Surface := do
  let palette := item.palette
  let mono ← Face.parse .default FontAsset.jetBrainsMono.bytes
  let primary ← if item.face = .jetBrainsMono then pure mono else Face.parse .default item.face.bytes
  let fallback ← match item.feature with
    | .fallback => do pure #[← Face.parse .default FontAsset.interRegular.bytes]
    | _ => pure #[]
  let p ← layout item ⟨primary,fallback⟩
  if p.lines.length != item.rows then
    throw (.invalidArgument s!"expected {item.rows} lines, got {p.lines.length}")
  let origin : Point := ⟨18 + item.dx, 36 + Len.mk ((104 - p.size.h).units / 2)⟩
  let paint := match item.feature with
    | .gradient => Paint.linear ⟨18,0⟩ ⟨302,0⟩
        [(0,.ofRgb 255 182 105),(1/2,.ofRgb 250 152 193),(1,.ofRgb 131 211 255)]
    | _ => .solid palette.ink
  let body ← p.paint paint origin
  let r := body.inkBounds
  if r.IsEmpty || r.y0 < 35 || r.y1 > 145 then
    throw (.invalidArgument s!"unexpected ink extent {repr r}")
  let canvas ← Surface.new .default 320 148
  let s := canvas.fillRect canvas.bounds palette.paper
  let header ← shape { primary := mono } 12 item.heading
  let title ← header.paint (.solid palette.accent) ⟨18,24⟩
  let x := 30 + (header.advance + 63) / 64
  let s := title.render (.ofRect ⟨0,0,320,34⟩) (s.fillRect ⟨x,19,302,20⟩ palette.accent)
  let clip ← match item.feature with
    | .clip => do
      if r.x1 ≤ 302 then throw (.invalidArgument "expected ink beyond the clip")
      pure (GRegion.ofRect ⟨18,35,302,148⟩)
    | _ => do
      if r.x0 < 4 || r.x1 > 316 then throw (.invalidArgument s!"horizontal extent {repr r}")
      pure (GRegion.ofRect ⟨0,35,320,148⟩)
  let s := body.render clip s
  if let .caret i side := item.feature then
    let some c := p.caretAt i side | throw (.invalidArgument "caret outside paragraph")
    let x := roundHalf (origin.x + c.point.x).toRat
    let y := roundHalf (origin.y + c.point.y - p.metrics.baseline).toRat
    return s.fillRect ⟨x,y,x+2,y+roundHalf p.metrics.height.toRat⟩ palette.accent
  return s

private def specimen (item : Sample) : Scene where
  name := "text-" ++ item.name
  summary := item.heading
  group := .text
  render := fun _ => draw item

/-- Twenty renderings spanning all six linked faces, line breaking, positioning,
glyph selection, proportional metrics and clipped or gradient painting. -/
def scenes : List Scene := [
  specimen {
    name := "01-leading", heading := "01  LEADING", face := .interRegular,
    size := 25, palette := linen, rows := 2,
    text := "The tide is in.\nBoats at the quay." },
  specimen {
    name := "02-center", heading := "02  CENTER", face := .interMedium,
    size := 25, palette := mint, rows := 2, alignment := .center,
    text := "The tide is in.\nBoats at the quay." },
  specimen {
    name := "03-trailing", heading := "03  TRAILING", face := .interSemiBold,
    size := 25, palette := night, rows := 2, alignment := .trailing,
    text := "The tide is in.\nBoats at the quay." },
  specimen {
    name := "04-wrap", heading := "04  WORD WRAP", face := .interRegular,
    size := 20, palette := plum, rows := 3,
    text := "By dawn the ferry had left the inlet and turned toward the open sea." },
  specimen {
    name := "05-breaks", heading := "05  CRLF + EMPTY LINE", face := .interItalic,
    size := 21, palette := night, rows := 3,
    text := "A bell in the fog.\r\n\r\nThen silence." },
  specimen {
    name := "06-line-height", heading := "06  LINE HEIGHT 44", face := .interRegular,
    size := 19, palette := linen, rows := 2, lineHeight := 44,
    text := "Northbound at sunrise\nSouthbound at dusk" },
  specimen {
    name := "07-tabs", heading := "07  FIXED TABS", face := .jetBrainsMono,
    size := 17, palette := plum, rows := 3,
    text := "NNE\t05.4 kn\nENE\t12.0 kn\nSSE\t08.2 kn" },
  specimen {
    name := "08-kerning", heading := "08  PAIR ADJUSTMENTS", face := .interBold,
    size := 36, palette := mint, rows := 2,
    text := "AV  WA  To\nVoyage" },
  specimen {
    name := "09-composites", heading := "09  COMPOSITE GLYPHS", face := .interSemiBold,
    size := 26, palette := mint, rows := 2,
    text := "Ålesund · Tromsø\nÍsafjörður" },
  specimen {
    name := "10-greek", heading := "10  GREEK", face := .interRegular,
    size := 24, palette := plum, rows := 2,
    text := "Το πρώτο φως\nπάνω στη θάλασσα" },
  specimen {
    name := "11-cyrillic", heading := "11  CYRILLIC", face := .interMedium,
    size := 24, palette := linen, rows := 2,
    text := "Северный ветер\nи тихая вода" },
  specimen {
    name := "12-fallback", heading := "12  MONO + INTER", face := .jetBrainsMono,
    size := 23, palette := night, rows := 2, feature := .fallback,
    text := "Ĳmuiden\n→ Ĳsselmeer" },
  specimen {
    name := "13-ellipsis", heading := "13  ELLIPSIS", face := .interMedium,
    size := 23, palette := plum, rows := 1, feature := .truncate,
    text := "Last departure from the eastern pier" },
  specimen {
    name := "14-subpixel", heading := "14  FRACTIONAL ORIGIN", face := .interRegular,
    size := 19.5, dx := 0.375, palette := night, rows := 2,
    text := "51° 30′ 26″ N\n00° 07′ 39″ W" },
  specimen {
    name := "15-italic", heading := "15  ITALIC OVERHANG", face := .interItalic,
    size := 36, palette := mint, rows := 2,
    text := "flying fish\njust offshore" },
  specimen {
    name := "16-gradient", heading := "16  GRADIENT INK", face := .interBold,
    size := 42, palette := night, rows := 1, feature := .gradient,
    text := "Afterglow" },
  specimen {
    name := "17-upstream", heading := "17  UPSTREAM CARET", face := .interMedium,
    size := 23, palette := linen, rows := 2, feature := .caret 7 .upstream,
    text := "Harbor\nentrance" },
  specimen {
    name := "18-downstream", heading := "18  DOWNSTREAM CARET", face := .interMedium,
    size := 23, palette := linen, rows := 2, feature := .caret 7 .downstream,
    text := "Harbor\nentrance" },
  specimen {
    name := "19-clip", heading := "19  CLIPPED WORD", face := .interBold,
    size := 36, palette := plum, rows := 1, feature := .clip,
    text := "Circumnavigation" },
  specimen {
    name := "20-mono", heading := "20  MONOSPACED", face := .jetBrainsMono,
    size := 18, palette := mint, rows := 3,
    text := "06:20  East Pier\n08:45  Lighthouse\n11:05  West Pier" }
]

end Tests.Scenes.Text
