import LeanGtk.Widgets.TextEditor
import Tests.Kit.Suite

/-! # Multiline editor layout, pointing and paint (Plan.md §4.4 T-3, T-6, T-7) -/

namespace Tests.Widgets.TextEditor
open LeanGtk

private abbrev Fonts := Fallback Limits.default

private def layout (f : Fonts) (text : String) (size : Size) :
    Result (EditorLayout Limits.default) := do
  EditorLayout.make f (← TextBuffer.ofString .default text) size 20 40

private def hard (f : Fonts) : Bool := Id.run do
  let .ok e := layout f "a\r\n\nb\n" ⟨72,160⟩ | return false
  let reverse := e.move 0 .downstream true
  let forward := (reverse.move 0).move 5 .downstream true
  let after := e.move 2 .upstream
  return e.buffer.length == 5 && e.paragraph.lines.length == 4 &&
    e.caret == ⟨0,120,1,160⟩ && e.selection.isEmpty &&
    after.caret == ⟨0,40,1,80⟩ && after.affinity == .downstream &&
    after.hit ⟨2,59⟩ == some (2,.downstream) &&
    reverse.selection == forward.selection && reverse.selection.length == 3 &&
    (e.spans 2 3).any (fun r => r.x0 == 0 && r.x1 > 0 && r.y0 == 40 && r.y1 == 80) &&
    e.spans 0 1 == [⟨0,0,12,40⟩] && e.spans 1 2 != []

private def wrap (f : Fonts) : Bool := Id.run do
  let .ok e := layout f "a b" ⟨24,80⟩ | return false
  let up := e.move 2 .upstream
  let down := e.move 2
  let node := (TextEditor "Comment" up (some Prod.mk) : View (Nat × Affinity)).one
  let some adjust := node.handlers.onAdjust | return false
  return up.caret == ⟨23,0,24,40⟩ && down.caret == ⟨0,40,1,80⟩ &&
    e.spans 1 3 == [⟨12,0,24,40⟩,⟨0,40,12,80⟩] &&
    e.hit ⟨23,10⟩ == some (2,.upstream) &&
    adjust (.point ⟨1,50⟩ ⟨24,80⟩) == some (2,.downstream) &&
    adjust (.point ⟨24,10⟩ ⟨48,80⟩) == some (2,.downstream) &&
    (adjust .increment).isNone && node.props.accessibilityValue == some "a b" &&
    node.props.accessibilityRole == some .textField && node.props.clipped

private def scroll (f : Fonts) : Bool := Id.run do
  let .ok e := layout f "a\nb\nc\nd" ⟨48,75⟩ | return false
  let mid := e.move 4
  let .ok word := layout f "abcdef" ⟨24,40⟩ | return false
  let .ok long := layout f "abcdef\n" ⟨24,80⟩ | return false
  let .ok zero := layout f "" ⟨0,0⟩ | return false
  let .ok cluster := layout f "e\u0301\n🌎" ⟨72,80⟩ | return false
  return e.scroll == ⟨0,85⟩ && e.caret == ⟨12,35,13,75⟩ &&
    e.hit ⟨12,55⟩ == some (7,.downstream) &&
    mid.scroll == ⟨0,80⟩ && (mid.move 1).scroll == ⟨0,0⟩ &&
    (e.resize ⟨48,160⟩).scroll == ⟨0,0⟩ && (e.move 0 .downstream true).selection.length == 2 &&
    word.scroll == ⟨48,0⟩ && word.caret == ⟨23,0,24,40⟩ &&
    (long.spans 6 7).isEmpty && ((long.move 6).spans 6 7 == [⟨23,0,24,40⟩]) &&
    (word.move 0).scroll == ⟨0,0⟩ && (word.move 4).scroll == word.scroll &&
    zero.selection.isEmpty && (zero.resize ⟨5,40⟩).caret == ⟨0,0,1,40⟩ &&
    cluster.buffer.length == 3 && (cluster.move 99).buffer.caret == 3 &&
    ((cluster.move 0).move 1 .downstream true).buffer.selected == "e\u0301"

private def pixels (f : Fonts) : Bool := Id.run do
  let .ok e := layout f "\n\n" ⟨24,40⟩ | return false
  let s : Scale := ⟨2,by decide⟩
  let box : IRect := ⟨4,3,52,83⟩
  let ink := Rgba.ofRgb 30 40 50
  let tint := Rgba.ofRgb 32 130 255
  let some draw := (TextEditor "Notes" e : View Unit).one.props.draw | return false
  let caret := draw box s ink
  let .ok off := TextEditor.paint e box s ink {showCaret := false} | return false
  let .ok selected := TextEditor.paint (e.move 1 .downstream true) box s ink {selection := tint}
    | return false
  let .ok t := layout f "A\nB" ⟨24,40⟩ | return false
  let .ok list := TextEditor.paint t box s ink | return false
  let .clip _ (.container [.glyphRun gs _,_]) := list | return false
  let some g := gs[0]? | return false
  return gs.size == 1 && g.placement.e == 4 &&
    g.placement.f == 3 + 2 * t.paragraph.metrics.baseline.toRat &&
    caret.denote (4,3) .transparent == ink && caret.denote (5,82) .transparent == ink &&
    caret.denote (6,3) .transparent == .transparent &&
    off.denote (4,5) .transparent == .transparent &&
    selected.denote (10,40) .transparent == tint &&
    selected.denote (3,40) .transparent == .transparent &&
    selected.denote (4,83) .transparent == .transparent

private def run : IO Nat := do
  let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
  let .ok face := Face.parse .default bytes | return ← expect "parse monospace" false
  let f : Fonts := {primary := face}
  let a ← expect "CRLF, blank lines and directed selection" (hard f)
  let b ← expect "wrap affinity, pointing and reflow" (wrap f)
  let c ← expect "two-axis reveal, resize and graphemes" (scroll f)
  let d ← expect "translated 2x glyph, caret, selection and clip" (pixels f)
  return a + b + c + d

/-- Model-owned multiline text and its retained painter. -/
def suite : Suite := ⟨"widgets.textEditor",run⟩

end Tests.Widgets.TextEditor
