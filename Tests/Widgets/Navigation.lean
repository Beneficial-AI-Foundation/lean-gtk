import LeanGtk.Backend.Headless
import LeanGtk.Driver.Assets
import LeanGtk.Widgets.Navigation
import LeanGtk.Widgets.SplitView
import LeanGtk.Widgets.TabView
import LeanGtk.Widgets.Toolbar
import Tests.Kit.Suite

/-! # Navigation on presented trees (Plan.md §4.6 H-1, §4.9 X-2, R-PDF-5) -/

namespace Tests.Widgets.Navigation
open LeanGtk

private abbrev Fonts := LayoutFonts .default
private def window : Size := ⟨224,166⟩

private inductive Step (α : Type) where
  | key (logical : LogicalKey) (messages : List α := [])
  | focus (name : String)
  | present (name : String) (exists_ : Bool := true)
  | leftOf (left right : String)
  | click (name : String) (message : α)
  | checked (name : String) (flag : Bool)

private def check (b : Bool) (reason : String) : Result Unit :=
  if b then .ok () else .error (.invalidArgument reason)

private def script {α : Type} [BEq α] (fonts : Fonts) (initial : α) (view : α → View α)
    (steps : List (Step α)) : Result Unit := do
  let p : Program α α Empty Unit := {
    init := (initial,[]), update := fun m _ => (m,[]),scene := fun s => Window "Navigation" (view s)}
  let send := fun w raw expected => do
    let next ← Headless.send p (lim := .default) w (.native raw)
    for step in next.steps do
      if let some err := step.output.errors.head? then throw err
    check (next.steps.toList.flatMap (·.output.processed) == expected) "message sequence"
    check (next.state.model == expected.head?.getD w.state.model) "model"
    return next
  let mut w ← Headless.start p (lim := .default) {
    context := {fonts,constraints := .tight window},target := {w := 224,h := 166}}
  for step in steps, i in [:steps.length] do
    try
      let some root := w.state.host.route.root | throw (.notFound "presented tree")
      let find := fun name => (A11y.nodes root).find? (fun n => A11y.nameOf n.source == name)
      match step with
      | .key logical messages =>
        let k : KeyEvent := {physical := 42,logical,down := true}
        w ← send w (.key k) messages
        w ← send w (.key {k with down := false}) []
      | .focus name =>
        let current := Route.focused w.state.host.route
        check (current.map (fun t => A11y.nameOf t.node.source) == some name) ("focus " ++ name)
      | .present name expected => check ((find name).isSome == expected) ("presence " ++ name)
      | .leftOf left right =>
        let some a := find left | throw (.notFound left)
        let some b := find right | throw (.notFound right)
        check (a.frame.x1 ≤ b.frame.x0) "directional order"
      | .checked name flag =>
        let some a := find name | throw (.notFound name)
        check (a.source.props.checked == some flag) ("checked " ++ name)
      | .click name message =>
        let some n := find name | throw (.notFound name)
        let p : Point := ⟨n.visibleFrame.x0 + 4,n.visibleFrame.y0 + 4⟩
        check ((hitTest root p).map (·.id) == some n.id) ("hit " ++ name)
        let pointer := fun action => RawEvent.pointer {action,position := p}
        w ← send w (pointer (if w.state.host.route.stream.inside then .move else .enter)) []
        w ← send w (pointer (.down 1)) []
        w ← send w (pointer (.up 1)) [message]
    catch e => throw (.invalidArgument s!"navigation step {i+1}: {e}")

private def routes (fonts : Fonts) : Result Unit := do
  let make := fun (s : Array Nat) =>
    let path : Binding (Array Nat) (Array Nat) := ⟨s,id⟩
    NavigationStack path (NavigationLink "Visit" path 7) fun n =>
      VStack do
        Text (toString n)
        NavigationLink "Visit again" path n
  script fonts #[] make [
    .present "Back" false,.key .tab,.focus "Visit",.key .enter [#[7]],.present "7",
    .present "Visit" false,.click "Visit again" #[7,7],.present "Back",.click "Back" #[7],
    .click "Back" #[],.present "Visit",.present "7" false]

private def panes (fonts : Fonts) : Result Unit := do
  for direction in [LayoutDirection.ltr,.rtl] do
    let split := fun (minimum : Len) (shown : Bool) =>
      (NavigationSplitView 224 ⟨shown,id⟩ (Text "Folders") (Text "Note") 90 minimum)
        |>.environment .layoutDirection direction
    let order := if direction == .ltr then Step.leftOf "Folders" "Note" else .leftOf "Note" "Folders"
    script fonts true (split 120) [order,.key .tab,.focus "Hide sidebar",.key .space [false],
      .present "Folders" false,.present "Note",.key .enter [true],order]
    script fonts true (split 150) [.present "Folders",.present "Note" false,
      .click "Show detail" false,.present "Folders" false,.present "Note"]
  check (NavigationSplitView.panes (-5) false 42 90 == ⟨none,some 0⟩) "negative proposal"

private def tabs (fonts : Fonts) : Result Unit := do
  for direction in [LayoutDirection.ltr,.rtl] do
    let make := fun (n : Nat) => TabView ⟨n,id⟩ #[(1,"One"),(2,"Two"),(3,"Three")]
      (fun selected => Text s!"Page {selected}") "Pages" direction
    let rtl := direction == .rtl
    script fonts 1 make [
      if rtl then .leftOf "Two" "One" else .leftOf "One" "Two",
      .key .tab,.focus "One",.checked "One" true,.key (if rtl then .left else .right) [2],
      .checked "One" false,.checked "Two" true,.present "Page 2",.present "Page 1" false,
      .key .end [3],.key .home [1],.key .tab,.focus "Two",.key .space [2]]
    check ((make 99).one.children.size == 1) "stale tab page"

private def commands (fonts : Fonts) : Result Unit := do
  let items : List (Menu.Item String) := [
    {key := "save",title := "Save",message := "saved"},
    {key := "unused",title := "Unavailable operation",message := "bad",enabled := false},
    {key := "export",title := "Export",message := "exported",shortcut := some {key := .character 'e',control := true}},
    {key := "close",title := "Close",message := "closed"}]
  let bar ← Toolbar.measure fonts items
  check ((bar.visible window.w).map (·.key) == ["save"]) "toolbar strip"
  check ((bar.overflow window.w).map (·.key) == ["unused","export","close"]) "toolbar overflow"
  check ((bar.visible 1).isEmpty && (bar.overflow 1500).isEmpty) "toolbar resize"
  check ((Toolbar.popup true bar 1500 ⟨0,0,0,0⟩).isNone) "stale popup"
  for direction in [LayoutDirection.ltr,.rtl] do
    let make := fun (s : String) =>
      Toolbar.window window ⟨s == "open",fun b => if b then "open" else "closed"⟩ bar
        (Text "Body") direction ⟨210,126⟩
    script fonts "closed" make [
      if direction == .ltr then .leftOf "Save" "More commands" else .leftOf "More commands" "Save",
      .present "Export" false,.key .tab,.focus "Save",.key .tab,.focus "More commands",
      .key .enter ["open"],.present "Unavailable operation",.present "Export",
      .key .tab,.key .tab,.focus "Export",.key .enter ["exported"],.present "Export" false,
      .click "More commands" "open",.click "Close" "closed",.present "Close" false]

private def test (name : String) (result : Result Unit) : IO Nat := do
  match result with
  | .ok _ => return 0
  | .error e => expect (name ++ ": " ++ e.toMessage) false

/-- Script the typed stack, split sidebar, tabs and measured overflow menu. -/
def suite : Suite where
  name := "widgets.navigation"
  run := do
    let .ok face := Face.parse .default Driver.FontAsset.interRegular.bytes
      | return ← expect "navigation font" false
    let fonts := LayoutFonts.single face
    let a ← test "navigation stack" (routes fonts)
    let b ← test "split sidebar" (panes fonts)
    let c ← test "tabs" (tabs fonts)
    let d ← test "toolbar" (commands fonts)
    return a+b+c+d

end Tests.Widgets.Navigation
