import LeanGtk.App.Route
import LeanGtk.Widgets.TextSelection
import Tests.Kit.Suite

/-! # Captured text selection and focused navigation (Plan.md §4.4 T-3, §4.6 H-4, H-7) -/

namespace Tests.Widgets.TextSelection

open LeanGtk
open LeanGtk.TextSelection

private abbrev Layout := EditorLayout Limits.default
private abbrev Model := State Limits.default

private def layout (face : Face Limits.default) (text : String) (w : Len := 180)
    (h : Len := 120) : Option Layout := do
  let b ← (TextBuffer.ofString .default text).toOption
  (EditorLayout.make {primary := face} (b.select 0 0) ⟨w,h⟩ 20 40).toOption

private def sample (s : Model) (action : PointerAction) (t : Nat) (x y : Len)
    (shift : Bool := false) : Model :=
  s.step (.pointer t {action,position := ⟨x,y⟩,modifiers := {shift}} s.layout.viewport)

private def click (s : Model) (t : Nat) (x y : Len) : Model :=
  sample (sample s (.down 1) t x y) (.up 1) (t+1) x y

private def clicks (f : Face Limits.default) : Bool := Id.run do
  let some e := layout f "one two\r\nthree\n" | return false
  let a := click {layout := e} 1 34 20
  let b := click a 10 34 20
  let c := click b 20 34 20
  let far := click a 10 63 20
  let late := click a 300000003 34 20
  let fourth := click c 30 34 20
  let start := sample a (.down 1) 10 34 20
  let span := sample start .move 12 60 20
  let endDrag := sample span (.up 1) 15 4 60
  let after := click endDrag 17 34 20
  return a.layout.buffer.caret == 3 && b.layout.buffer.selected == "one" &&
    c.layout.buffer.selected == "one two\r\n" && fourth.layout.buffer.selected.isEmpty &&
    far.layout.buffer.selected.isEmpty && late.layout.buffer.selected.isEmpty &&
    span.layout.buffer.selected == "one two" &&
    endDrag.layout.buffer.selected == "one two\r\nthree" && endDrag.drag.isNone &&
    after.layout.buffer.selected.isEmpty

private def drag (f : Face Limits.default) : Bool := Id.run do
  let some e := layout f "one two\nnext\nlast" 120 40 | return false
  let a := sample {layout := e} (.down 1) 1 48 18
  let b := sample a .move 2 0 18
  let outside := sample b .move 3 60 60
  let release := sample outside (.up 1) 4 150 80
  let back := sample release (.down 1) 5 0 12 true
  let some repair := event 7 ⟨0,0⟩ e.viewport
    ⟨.pointer {action := .up 1,position := ⟨10,10⟩},true⟩ | return false
  let repaired := back.step repair
  let start := click {layout := e} 1 52 18
  let double := sample start (.down 1) 10 52 18
  let reverse := sample double .move 11 9 18
  let again := sample reverse .move 12 52 18
  return b.layout.buffer.anchor == 4 && b.layout.buffer.caret == 0 &&
    outside.layout.scroll.y == 40 && release.layout.scroll.y == 80 &&
    release.layout.buffer.selected == "two\nnext\nlast" && back.layout.buffer.anchor == 4 &&
    repair == .cancel && repaired.drag.isNone && repaired.previous.isNone &&
    repaired.layout.buffer.caret == back.layout.buffer.caret &&
    event 8 ⟨0,0⟩ e.viewport ⟨.window (.focus false),false⟩ == some .cancel &&
    reverse.layout.buffer.anchor == 7 && reverse.layout.buffer.caret == 0 &&
    again.layout.buffer.selected == "two"

private def navigation (f : Face Limits.default) : Bool := Id.run do
  let some e := layout f "abcd\nx\nabcd" | return false
  let s : Model := {layout := e.move 3}
  let short := s.step (.navigate (.vertical .forward))
  let long := short.step (.navigate (.vertical .forward) true)
  let top := long.step (.navigate (.page .backward))
  let word := top.step (.navigate (.word .forward) true)
  let all := word.step (.navigate .selectAll)
  let some wrap := layout f "a b\n\n" 24 | return false
  let finish := Navigate.select wrap (Navigate.target wrap (.lineEdge .forward))
  let home := Navigate.target (wrap.move 3) (.lineEdge .backward)
  let blank := Navigate.target (wrap.move 4) (.lineEdge .forward)
  let some unicode := layout f "e\u0301 👩‍💻" | return false
  let u := Navigate.target unicode (.cluster .forward) true
  let .ok moved := unicode.buffer.apply u.edit | return false
  return short.layout.buffer.caret == 6 && short.column == some 36 &&
    long.layout.buffer.anchor == 6 && long.layout.buffer.caret == 10 &&
    top.layout.buffer.caret == 0 && word.layout.buffer.selected == "abcd\n" &&
    word.column.isNone && all.layout.buffer.selected == e.buffer.text &&
    finish.buffer.caret == 2 && finish.affinity == .upstream && finish.caret.y0 == 0 &&
    home.caret == 2 && home.affinity == .downstream && blank.caret == 4 &&
    Navigate.lineRange wrap ⟨8,20⟩ == (0,2) && moved.selected == "e\u0301" &&
    Navigate.wordRange unicode ⟨0,20⟩ == (0,1) &&
    Navigate.wordRange unicode ⟨160,20⟩ == (2,3)

private def keyInput : Bool := Id.run do
  let k : KeyEvent := {physical := 2,logical := .left,down := true,modifiers := {control := true,shift := true}}
  return key k == some (.navigate (.word .backward) true) &&
    key {k with logical := .end} == some (.navigate (.document .forward) true) &&
    key {k with logical := .character 'A',modifiers := {«meta» := true}} ==
      some (.navigate .selectAll) &&
    (key {k with down := false}).isNone && (key {k with logical := .tab}).isNone &&
    (key {k with logical := .character 'c'}).isNone &&
    (key {k with modifiers := {alt := true}}).isNone

private def routed (f : Face Limits.default) : Bool := Id.run do
  let some e := layout f "one two" 120 40 | return false
  let view : View Input := (Text e.buffer.text).selectable e
  let stale : View Input := (Text "different").selectable e
  let .ok measured := (build view.one).toLayout (.single f) | return false
  let .ok placed := measured.place (.tight e.viewport) ⟨10,5⟩ | return false
  let n := placed.root
  let sender := fun (id' : NodeId) => if id' == n.id then some (id : Input → Input) else none
  let shortcuts := Shortcut.build (bindings n id)
  let cfg := fun now => ({handler := handler now sender,shortcuts} : Route.Config Input .default)
  let initial := (Route.present (cfg 0) .empty 0 n).state
  let down := Route.native (cfg 1) initial 1 (.pointer {action := .down 1,position := ⟨10,15⟩})
  let move := Route.native (cfg 2) down.state 2 (.pointer {action := .move,position := ⟨145,15⟩})
  let up := Route.native (cfg 3) move.state 3 (.pointer {action := .up 1,position := ⟨145,15⟩})
  let k : KeyEvent := {physical := 2,logical := .home,down := true,modifiers := {control := true}}
  let keys := Route.native (cfg 4) up.state 4 (.key k)
  let cancel := Route.native (cfg 5) down.state 5 (.window (.focus false))
  let disabled := {n with style.disabled := true}
  let blocked := handler 1 sender EventDispatch.controls n.id (.down 1 {action := .down 1,position := ⟨15,15⟩})
    ⟨.bubble,disabled⟩
  let .ok button := (build (Button "OK" Input.cancel).one).toLayout (.single f) | return false
  let .ok other := button.place .unbounded | return false
  let fallback := handler 1 (fun _ => some id) EventDispatch.controls other.root.id
    (.up 1 {action := .up 1,position := ⟨1,1⟩} true) ⟨.bubble,other.root⟩
  let [a] := down.emissions.map Prod.fst | return false
  let [b] := move.emissions.map Prod.fst | return false
  let [c] := up.emissions.map Prod.fst | return false
  let selected := [a,b,c].foldl (fun (s : Model) i => s.step i) {layout := e}
  return down.state.focus == some n.id && up.state.grab.isNone &&
    selected.layout.buffer.selected == "one two" && selected.drag.isNone &&
    keys.emissions.map Prod.fst == [.navigate (.document .backward)] &&
    cancel.emissions.map Prod.fst == [.cancel] && shortcuts.conflicts.isEmpty &&
    blocked.message.isNone && (bindings disabled id).isEmpty &&
    (bindings other.root id).isEmpty && fallback.message == some .cancel &&
    n.source.props.accessibilityRole == some .staticText && n.source.props.draw.isSome &&
    n.source.handlers.onChange.isNone && stale.one.kind == .text

/-- Pointer, key and retained-route scripts for a read-only selection owner. -/
def suite : Suite where
  name := "widgets.textSelection"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "parse monospace" false
    let a ← expect "double, triple, slop, timeout and word dragging" (clicks face)
    let b ← expect "capture, reversal, shift, scroll and cancellation" (drag face)
    let c ← expect "sticky columns, soft ends and composed graphemes" (navigation face)
    let d ← expect "navigation shortcuts decline unrelated keys" keyInput
    let e ← expect "presented selectable Text route and isolation" (routed face)
    return a+b+c+d+e

end Tests.Widgets.TextSelection
