import LeanGtk.Widgets.FindBar
import Tests.Kit.Suite

/-! # Checked find results and editor integration (Plan.md §4.4 T-3, T-6, R-PDF-6) -/

namespace Tests.Widgets.FindBar
open LeanGtk
private abbrev Fonts := Fallback Limits.default

private def checkHits (text query : String) (expected : Array TextSearch.Range)
    (mode : TextSearch.Mode := .exact) : Bool := Id.run do
  let .ok r := TextSearch.inString .default text query mode | return false
  return r.hits == expected && r.hits.all fun h =>
    mode.key (r.source.select h.start h.stop).selected == mode.key query

private def search : Bool :=
  checkHits "" "" #[] && checkHits "abc" "" #[] && checkHits "" "a" #[] &&
  checkHits "short" "shorter" #[] && checkHits "aaaaa" "aa" #[⟨0,2⟩,⟨2,4⟩] &&
  checkHits "abababac" "ababac" #[⟨2,8⟩] &&
  checkHits "é é e" "e" #[⟨4,5⟩] && checkHits "é é e" "é" #[⟨2,3⟩] &&
  checkHits "👩‍💻👩" "👩" #[⟨1,2⟩] && checkHits "🇮🇪🇮🇪" "🇮🇪" #[⟨0,1⟩,⟨1,2⟩] &&
  checkHits "x\r\ny\nz" "\n" #[⟨3,4⟩] && checkHits "aBc AbC" "abc" #[] &&
  checkHits "aBc AbC" "abc" #[⟨0,3⟩,⟨4,7⟩] .ignoreAsciiCase &&
  checkHits "Ää" "ä" #[⟨1,2⟩] .ignoreAsciiCase

private def budgets : Bool := Id.run do
  let tiny := {Limits.default with paragraphBytes := 3, children := 2}
  let .error (.limitExceeded .paragraphBytes 4 3) := TextSearch.inString tiny "x" "🌎"
    | return false
  let .error (.limitExceeded .paragraphBytes 4 3) := TextSearch.inString tiny "🌎" "x"
    | return false
  let .error (.limitExceeded .children 3 2) := TextSearch.inString tiny "xxx" "x"
    | return false
  let run := String.ofList (List.replicate 20000 'a')
  let query := String.ofList (List.replicate 1000 'a') ++ "b"
  let .ok r := TextSearch.inString .default (run ++ "b") query | return false
  return r.hits == #[⟨19000,20001⟩] && r.comparisons ≤ 2*(20001+1001)

private def controls : Bool := Id.run do
  let .ok b := TextBuffer.ofString .default "Look look LOOK" | return false
  let .ok empty := FindBar.start b | return false
  let blank := (LeanGtk.FindBar empty id).one
  let #[field,_,toggle,prev,next,close] := blank.children | return false
  let some change := field.handlers.onChange | return false
  let .ok a := empty.update b (change "look") | return false
  let some mode := toggle.handlers.onTap | return false
  let .ok m := a.update b mode | return false
  let #[_,status,_,back,fwd,_] := (LeanGtk.FindBar m id).one.children | return false
  let some prevAction := back.handlers.onTap | return false
  let some advance := fwd.handlers.onTap | return false
  let .ok last := m.update b prevAction | return false
  let .ok first := last.update b advance | return false
  let some hide := close.handlers.onTap | return false
  let .ok hidden := first.update b hide | return false
  let .ok shown := hidden.update b .open | return false
  let .ok miss := shown.update b (.change "missing") | return false
  return prev.props.disabled && next.props.disabled && !fwd.props.disabled &&
    change "one\ntwo" == .change "one two" && field.props.accessibilityLabel == some "Find in document" &&
    a.current == some ⟨5,9⟩ && status.props.text == "1 of 3" && last.status == "3 of 3" &&
    last.current == some ⟨10,14⟩ && first.current == some ⟨0,4⟩ &&
    (LeanGtk.FindBar hidden id).nodes.isEmpty && hidden.current.isNone && shown.current == first.current &&
    miss.status == "No matches" && miss.current.isNone

private def geometry (fonts : Fonts) : Bool := Id.run do
  let .ok b := TextBuffer.ofString .default "a b\na b\na b" | return false
  let .ok e := EditorLayout.make fonts b ⟨24,75⟩ 20 40 | return false
  for query in ["a b", " b", " ", "\n", "b\na", "a", "a b\na b", "z"] do
    let .ok s := FindBar.start b query | return false
    for view in [e,e.move 0,e.move 4,e.resize ⟨48,140⟩,e.resize ⟨0,0⟩] do
      let .ok marks := s.highlights view | return false
      let mut reference := #[]
      for hit in s.results.hits, i in [:s.results.hits.size] do
        for box in view.spans hit.start hit.stop do
          reference := reference.push (LeanGtk.FindBar.Highlight.mk i box)
      if marks != reference then return false
  let .ok s := FindBar.start b "a b" | return false
  let .ok selected := s.reveal e | return false
  let .ok next := s.update b .next | return false
  let .ok other := next.reveal selected | return false
  let .ok stale := FindBar.start (TextBuffer.empty .default) "a" | return false
  let .ok fresh := stale.update b .refresh | return false
  return selected.buffer.selected == "a b" && selected.buffer.start == 0 &&
    other.buffer.start == 4 && other.scroll.y > selected.scroll.y &&
    !(stale.highlights e).isOk && fresh.results.hits.size == 3

private def pixels (fonts : Fonts) : Bool := Id.run do
  let .ok b := TextBuffer.ofString .default " \n " | return false
  let .ok e := EditorLayout.make fonts b ⟨60,80⟩ 20 40 | return false
  let .ok s := FindBar.start b " " | return false
  let frame : IRect := ⟨4,3,52,163⟩
  let scale : Scale := ⟨2,by decide⟩
  let hot := Rgba.ofRgb 210 60 20
  let cold := Rgba.ofRgb 240 190 10
  let leaf := (s.editor "Story" e (some Prod.mk) ⟨cold,hot⟩ {showCaret := false}).one
  let some draw := leaf.props.draw | return false
  let d := draw frame scale (.ofRgb 0 0 0)
  let some adjust := leaf.handlers.onAdjust | return false
  return leaf.props.accessibilityValue == some b.text &&
    adjust (.point ⟨0,0⟩ ⟨24,80⟩) == some (0,.downstream) &&
    d.denote (4,3) .transparent == hot && d.denote (27,82) .transparent == hot &&
    d.denote (4,83) .transparent == cold && d.denote (28,83) .transparent == .transparent &&
    d.denote (3,3) .transparent == .transparent && d.denote (4,163) .transparent == .transparent

/-- Exercise the literal scanner, bar handlers, editor geometry and retained highlights. -/
def suite : Suite where
  name := "widgets.findBar"
  run := do
    let .ok mono := Face.parse .default (← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf")
      | return ← expect "parse mono" false
    let a ← expect "literal graphemes, fallback and case mode" search
    let b ← expect "query, source, match and comparison limits" budgets
    let c ← expect "bar binding, status, navigation and close" controls
    let d ← expect "wrapped, clipped and stale highlights" (geometry {primary := mono})
    let e ← expect "scaled layer, clipping and inherited editor pointing" (pixels {primary := mono})
    return a+b+c+d+e

end Tests.Widgets.FindBar
