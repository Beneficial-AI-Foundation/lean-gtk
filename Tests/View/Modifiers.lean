import LeanGtk.View.Modifiers
import LeanGtk.View.Map
import LeanGtk.View.Builder
import LeanGtk.View.Primitives
import LeanGtk.Dev.ViewMacros
import Tests.Kit.Suite

/-! # Modifier composition and message propagation (Plan.md §4.7 V-8, §5.2) -/

namespace Tests.View.Modifiers

open LeanGtk

private structure Counter where
  count : Nat := 0
  name : String := ""

private def counterView (s : Counter) : View (Update Counter) :=
  (VStack (spacing := 12) do
    Text s!"Hello, {s.name}" |>.font .title
    TextField "Your name" (bind% s.name)
    HStack do
      Button "−" (fun s => { s with count := s.count - 1 }) |>.disabled (s.count == 0)
      Text (toString s.count) |>.monospacedDigits
      Button "+" (fun s => { s with count := s.count + 1 }))
  |>.padding 20

private def counter : Bool := Id.run do
  let root := (counterView {}).one
  let some stack := root.children[0]? | return false
  let some label := stack.children[0]? | return false
  let some row := stack.children[2]? | return false
  let some minus := row.children[0]? | return false
  let some number := row.children[1]? | return false
  return root.kind == .padding && root.props.padding.leading == 20 &&
    stack.kind == .vstack && label.props.font == some .title &&
    minus.props.disabled && !number.props.disabled && number.props.monospacedDigits

private def style : Bool := Id.run do
  let ink := Rgba.ofRgb 9 31 42
  let card : View Nat :=
    Text "hello" |>.foreground ink |>.background .transparent |>.opacity 0.5
      |>.hidden |>.clipped |>.accessibilityLabel "hello world"
      |>.frame (minWidth := 9) (maxHeight := .infinity) |>.id "title"
  let root := card.one
  let some child := root.children[0]? | return false
  let p := child.props
  let matchesInfinity : FrameLimit → Bool := fun | .infinity => true | _ => false
  return root.kind == .frame && root.key == some (.string "title") &&
    root.props.frame.minWidth == 9 && matchesInfinity root.props.frame.maxHeight &&
    p.foreground == some ink && p.background == some .transparent && p.opacity == 128 &&
    p.hidden && p.clipped && p.accessibilityLabel == some "hello world" &&
    (card.opacity (-1)).one.props.opacity == 0 && (card.opacity 2).one.props.opacity == 255

private def mapped : Bool := Id.run do
  let child : View Nat :=
    (HStack do
      TextField "name" ⟨"first", String.length⟩
      Text "next" |>.onTap 7 |>.onHover (fun inside => if inside then 8 else 9))
    |>.overlay (Text "badge") |>.id (4 : Nat)
  let outer : View String := Group do
    Text "earlier"
    View.map toString child
  let some layer := outer.nodes[1]? | return false
  let some row := layer.children[0]? | return false
  let some badge := layer.children[1]? | return false
  let some field := row.children[0]? | return false
  let some next := row.children[1]? | return false
  let some enter := next.handlers.onHover | return false
  let some change := field.handlers.onChange | return false
  return layer.kind == .overlay && layer.key == some (.int 4) &&
    badge.props.text == "badge" && next.handlers.onTap == some "7" &&
    enter true == "8" && enter false == "9" && change "new" == "3"

private def order : Bool := Id.run do
  let block : View Nat := Group do Text "first"; Text "second"
  let layer := (block.id "pair").backgroundView (Text "behind")
  let some pair := layer.one.children[1]? | return false
  return layer.one.kind == .background && pair.kind == .group &&
    pair.key == some (.string "pair") && pair.children.map (·.props.text) == #["first","second"]

/-- Check grouping, modifier order, normalized opacity and recursive event mapping. -/
def suite : Suite where
  name := "view.modifiers"
  run := do
    let mut n := 0
    n := n + (← expect "parenthesized counter and local text styles" counter)
    n := n + (← expect "colors, opacity, key, frame and accessibility" style)
    n := n + (← expect "recursive map preserves properties and transforms each event" mapped)
    n := n + (← expect "keyed multi-root block and back-to-front layering" order)
    return n

end Tests.View.Modifiers
