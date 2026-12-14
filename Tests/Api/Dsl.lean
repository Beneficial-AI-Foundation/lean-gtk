import LeanGtk.View.Builder
import LeanGtk.View.Primitives
import LeanGtk.Dev.ViewMacros
import LeanGtk.Layout.Stack
import Tests.Kit.Suite

/-! # Executable view-builder examples (Plan.md §5.2–§5.4, docs/probes/ViewDsl.lean) -/

namespace Tests.Api.Dsl

open LeanGtk

private structure Profile where
  first : String := "Ada"
  last : String := "Lovelace"
  deriving DecidableEq

private structure Counter where
  count : Nat := 0
  profile : Profile := {}
  tags : List String := ["a","b"]
  deriving DecidableEq

private def counterView (s : Counter) : View (Update Counter) :=
  VStack (spacing := 12) do
    Text s!"Hello, {s.profile.first}!"
    TextField "First name" (bind% s.profile.first)
    HStack (alignment := .baseline) do
      Button "-" (fun s => { s with count := s.count - 1 })
      Text (toString s.count)
      Button "+" (fun s => { s with count := s.count + 1 })
    if s.count > 10 then Text "That's a lot"
    for tag in s.tags do Text tag

private def rows (s : Counter) : View (Update Counter) := Group do
  Text "first"
  if s.count > 0 then Text "positive" else Text "zero"

private def card {μ : Type} (title : String) (content : ViewM μ PUnit) : View μ :=
  VStack do
    Text title
    content

private def tagged (s : Counter) : View (Update Counter) :=
  card "Counter" do
    match s.tags with
    | [] => Text "empty"
    | x :: _ => Text x
    rows s

-- The exported UI functions and the existing data types must resolve side by side.
private def collection (g : Grid) (image : Image) : View Nat :=
  ScrollView do
    Grid (grid := g) do
      ZStack do
        Image image (label := some "sample")
        Text "caption"
      Spacer (weight := 3)

private def automatic : View Nat :=
  Grid do
    Spacer
    Text "next"

private def existingSpacer : Spacer := ⟨⟨2,3⟩,4⟩

/-- error: bind% expects a field path such as `s.name` -/
#guard_msgs in
example (s : Counter) : Binding Counter (Update Counter) := bind% s

/-- error: bind% expects a field path such as `s.name` -/
#guard_msgs in
example (s : Counter) : Binding Nat (Update Counter) := bind% (s.count + 1)

private def dispatch : Bool := Id.run do
  let root := (counterView {}).one
  let some field := root.children[1]? | return false
  let some edit := field.handlers.onChange | return false
  let some row := root.children[2]? | return false
  let some button := row.children[2]? | return false
  let some inc := button.handlers.onTap | return false
  let later : Counter := { count := 5, profile := { last := "Byron" } }
  let next := edit "Anne" (inc later)
  return root.kind == .vstack && root.props.spacing == 12 && root.children.size == 5 &&
    (counterView {count := 11}).one.children.size == 6 && row.kind == .hstack &&
    field.props.text == "Ada" && field.props.label == "First name" &&
    next == { later with count := 6, profile.first := "Anne" }

private def nested : Bool := Id.run do
  let .ok g := Grid.checked #[.auto, .fraction 1] #[.auto] #[⟨0,0,1,1⟩, ⟨1,0,1,1⟩]
    | return false
  let image := Image.ofFn 1 1 (fun _ _ => .ofRgb 1 2 3)
  let scroll := (collection g image).one
  let some grid := scroll.children[0]? | return false
  let some stack := grid.children[0]? | return false
  let some pic := stack.children[0]? | return false
  let some gap := grid.children[1]? | return false
  return scroll.kind == .scrollView && scroll.props.clipped && grid.kind == .grid &&
    grid.props.grid.isSome && stack.kind == .zstack && pic.props.image.isSome &&
    pic.props.accessibilityLabel == some "sample" && gap.kind == .spacer && gap.props.flex == 3 &&
    automatic.one.children.size == 2 && existingSpacer.weight == 4 &&
    (tagged {tags := []}).one.children.map (·.props.text) == #["Counter","empty","first","zero"]

/-- Compile the native block syntax and verify messages against a newer model. -/
def suite : Suite where
  name := "api.dsl"
  run := do
    let a ← expect "typed actions and nested field binding across queued edits" dispatch
    let b ← expect "nested builder, type names and view names" nested
    return a + b

end Tests.Api.Dsl
