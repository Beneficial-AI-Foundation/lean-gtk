import LeanGtk.Backend.Headless
import LeanGtk.Driver.Assets
import LeanGtk.Widgets.Canvas
import LeanGtk.Widgets.Disclosure
import LeanGtk.Widgets.Divider
import LeanGtk.Widgets.Form
import LeanGtk.Widgets.Image
import LeanGtk.Widgets.Picker
import LeanGtk.Widgets.PixelView
import LeanGtk.Widgets.Progress
import LeanGtk.Widgets.SecureField
import LeanGtk.Widgets.Stepper
import LeanGtk.Widgets.Text
import LeanGtk.Widgets.Toggle
import Tests.Kit.Suite

/-! # Keyboard-only control inventory (Plan.md §4.9, §5.5, §7 phase 8)

Start each script in an unfocused headless window. The only external inputs
are paired physical key transitions and text commits. Checking the processed
messages at *both* edges catches duplicate activation. Each edit goes back
through update and presentation before the next assertion.
-/

namespace Tests.Widgets.Keyboard

open LeanGtk

private abbrev Fonts := LayoutFonts .default
private abbrev WindowState (α : Type) := Headless.Machine α α Empty .default

private inductive Step (α : Type) where
  | tab (name : String) (reverse : Bool := false)
  | key (k : LogicalKey) (messages : List α := []) (mods : Modifiers := {})
  | commit (text : String) (message : α)
  | value (text : String)
  | checked (on : Bool)
  | expanded (openBranch : Bool)
  | offset (top : Len)
  | present (labels : List String)

private def require (ok : Bool) (reason : String) : Result Unit :=
  if ok then .ok () else .error (.invalidArgument reason)

private def validate {α : Type} (w : WindowState α) : Result Unit := do
  for step in w.steps do
    if let some err := step.output.errors.head? then throw err
  require w.state.front.isSome "missing published surface"

private def run {α : Type} [BEq α] (fonts : Fonts) (start : α) (view : α → View α)
    (steps : List (Step α)) (height : Nat := 152) : Result Unit := do
  let p : Program α α Empty Unit := {
    init := (start,[]), update := fun a _ => (a,[]), scene := fun a => Window "Keys" (view a) }
  let send := fun (w : WindowState α) (e : RawEvent) (expected : List α) => do
    let next ← Headless.send p w (.native e)
    validate next
    require (next.steps.toList.flatMap (·.output.processed) == expected) "unexpected messages"
    require (next.state.model == expected.head?.getD w.state.model) "unexpected model"
    return next
  let press := fun w logical modifiers expected => do
    let k : KeyEvent := {physical := 42,logical,modifiers,down := true}
    let down ← send w (.key k) expected
    let up ← send down (.key {k with down := false}) []
    require up.state.host.route.keyboard.isNone "key release left a pressed control"
    return up
  let mut w ← Headless.start p (lim := .default) {
    context := {fonts,constraints := .tight ⟨244,.ofPx height⟩}
    target := {w := 244,h := height} }
  validate w
  require w.state.host.route.focus.isNone "unexpected initial focus"
  for step in steps, i in [:steps.length] do
    try
      let current := (Route.focused w.state.host.route).map (·.node)
      match step with
      | .tab name reverse =>
        w ← press w .tab {shift := reverse} []
        let actual := (Route.focused w.state.host.route).map (fun t => A11y.nameOf t.node.source)
        require (actual == some name) s!"expected focus on {name}, got {actual}"
      | .key k messages mods => w ← press w k mods messages
      | .commit text message => w ← send w (.text (.commit text)) [message]
      | .value text =>
        require (current.bind (fun n => A11y.valueOf n.source) == some text) "wrong field value"
      | .checked on =>
        require (current.bind (·.source.props.checked) == some on) "wrong checked state"
      | .expanded expanded =>
        require (current.bind (·.source.props.expanded) == some expanded) "wrong disclosure state"
      | .offset top =>
        require (current.map (·.box.scrollState.offset) == some top) s!"expected scroll to {top}"
      | .present labels =>
        let some root := w.state.host.route.root | throw (.notFound "layout")
        let names := (A11y.nodes root).map (fun n => A11y.nameOf n.source)
        for label in labels do require (names.contains label) s!"missing {label}"
    catch e => throw (.invalidArgument s!"step {i+1}: {e}")

private def actions (fonts : Fonts) : Result Unit :=
  run fonts 0 (fun _ => VStack (spacing := 4) do
    Button "First" 1
    (Button "Disabled" 99).disabled
    Button.standard "Next" 2
    Button.prominent "Send" 3
    Button.plain "Plain" 4
    Button.destructive "Delete" 5
    IconButton .plus "Add" 6
    Link "Help" 7)
    [.tab "First",.key .enter [1],.tab "Next",.key .space [2],.tab "Send",.key .enter [3],
     .tab "Plain",.key .space [4],.tab "Delete",.key .enter [5],.tab "Add",.key .space [6],
     .tab "Help",.key .enter [7],.tab "First",.tab "Help" true] 360

private def choices (fonts : Fonts) : Result Unit := do
  run fonts false (fun on => VStack do
    Toggle "Sound" ⟨on,id⟩
    Checkbox "Echo" ⟨on,id⟩)
    [.tab "Sound",.checked false,.key .space [true],.checked true,.tab "Echo",.checked true,
     .key .enter [false],.checked false,.tab "Sound" true,.checked false]
  let options := #[(0,"Small"),(1,"Medium"),(2,"Large")]
  let scripts : List (String × (Binding Nat Nat → View Nat)) :=
    [("radio",fun b => RadioGroup "Size" b options),
     ("inline",fun b => Picker "Size" b options),
     ("segmented",fun b => Picker "Size" b options .segmented)]
  for (name,make) in scripts do
    try
      run fonts 0 (fun n => make ⟨n,id⟩)
        [.tab "Small",.checked true,.key .right [1],.checked false,.tab "Medium",.checked true,
         .key .end [2],.key .right,.key .home [0],.key .space [1],.tab "Large",
         .key .enter [2],.checked true,.key .left [1],.tab "Small"]
    catch e => throw (.invalidArgument s!"{name}: {e}")

private def ranges (fonts : Fonts) : Result Unit := do
  run fonts (10 : Rat) (fun n => Slider "Gain" ⟨n,id⟩ 0 30 1)
    [.tab "Gain",.key .right [11],.key .up [12],.key .pageUp [22],.key .down [21],
     .key .pageDown [11],.key .left [10],.key .home [0],.key .left,.key .end [30],.key .up]
  run fonts (4 : Int) (fun n => Stepper "Count" ⟨n,id⟩ 0 10 2)
    [.tab "Count",.key .up [6],.tab "Decrease Count",.key .enter [4],.tab "Increase Count",
     .key .space [6],.tab "Count",.key .home [0],.key .left,.tab "Increase Count",
     .tab "Count",.key .end [10],.tab "Decrease Count",.tab "Count"]

private def fields (fonts : Fonts) : Result Unit := do
  run fonts "" (fun s => Form (Section "Profile" (TextField "Name" ⟨s,id⟩)))
    [.tab "Form",.tab "Name",.commit "Fred" "Fred",.key .home,.key .delete ["red"],
     .key .end,.key .backspace ["re"],.key (.character 'a') [] {control := true},
     .commit "Ada" "Ada",.value "Ada",.tab "Form"]
  run fonts "" (fun s => TextField.singleLine "City" ⟨s,id⟩)
    [.tab "City",.commit "AB" "AB",.key .left [] {shift := true},.commit "C" "AC",
     .key (.character 'z') ["AB"] {control := true},.key (.character 'y') ["AC"] {control := true}]
  run fonts "" (fun s => SecureField "Code" ⟨s,id⟩)
    [.tab "Code",.commit "e\u0301X" "e\u0301X",.value "••",.key .left,
     .key .backspace ["X"],.value "•",.key .delete [""],.value ""]

private def scrolling (fonts : Fonts) : Result Unit := do
  let content : View Nat := (Text "Tall").frame (height := some 240)
  for (name,v) in [("Notes",ScrollView.named "Notes" content),("Scroll area",ScrollView content)] do
    run fonts 0 (fun _ => v)
      [.tab name,.offset 0,.key .down,.offset 24,.key .pageDown,.offset 104,.key .end,.offset 160,
       .key .space [] {shift := true},.offset 80,.key .home,.offset 0,.key .up,.offset 0] 80
  let axis := Scroll.Axis.mk 240 80
  run fonts (0 : Len) (fun y => Scrollbar "Position" ⟨axis.atOffset y,(·.offset)⟩)
    [.tab "Position",.key .down [24],.key .pageDown [104],.key .end [160],.key .down,
     .key .up [136],.key .pageUp [56],.key .home [0]]

private def collections (fonts : Fonts) : Result Unit := do
  run fonts 0 (fun _ => ListView #[1,2] id (fun n => Button (toString n) n))
    [.tab "List",.tab "1",.key .enter [1],.tab "2",.key .space [2],.tab "List"]
  run fonts 1 (fun n => ListView.selectable #[1,2] id ⟨n,id⟩ toString)
    [.tab "List",.tab "1",.checked true,.tab "2",.key .space [2],.checked true,
     .tab "1" true,.checked false]
  run fonts false (fun b => DisclosureGroup "More" ⟨b,id⟩ (Button "Hide" false))
    [.tab "More",.expanded false,.tab "More",.key .right [true],.expanded true,
     .tab "Hide",.tab "More" true,.key .left [false],.expanded false,.key .enter [true],
     .tab "Hide",.key .space [false],.tab "More"]
  let tree : Array (OutlineNode Nat) := #[⟨1,#[⟨2,#[]⟩]⟩]
  run fonts 0 (fun n => OutlineGroup tree id toString (fun _ => ⟨n > 0,fun b => if b then 1 else 0⟩) id)
    [.tab "Outline",.tab "1",.key .space [1],.expanded true,.tab "2",.key .enter [2],
     .tab "1" true,.key .left [0],.tab "Outline"]

private def passive (fonts : Fonts) : Result Unit :=
  run fonts 0 (fun _ => VStack (spacing := 3) do
    Button "Before" 1
    Text "Read"
    Label "Hint" .info
    Icon .star (size := 16) (label := some "Star")
    Chip "Tag"
    Divider
    ProgressView "Loading" (1/2)
    Gauge "Power" (3/4)
    Image.fitted (Image.ofFn 2 2 fun _ _ => .ofRgb 0 90 180) ⟨16,16⟩ (label := some "Tile")
    Canvas (.container []) ⟨20,20⟩ (label := some "Plot")
    PixelView (.rgb24 ⟨#[12,34,56]⟩ 1 1) (size := some ⟨12,12⟩) (label := some "Pixel")
    Button "After" 2)
    [.present ["Read","Hint","Star","Tag","Loading","Power","Tile","Plot","Pixel"],
     .tab "Before",.tab "After",.key .space [2],.tab "Before" true] 416

/-- Reach every Tier 1 action without pointer input and skip passive content. -/
def suite : Suite where
  name := "widgets.keyboard"
  run := do
    let .ok face := Face.parse .default Driver.FontAsset.interRegular.bytes
      | return ← expect "embedded keyboard font" false
    let fonts := LayoutFonts.single face
    let mut failed := 0
    for (name,test) in [("actions",actions),("choices",choices),("ranges",ranges),
        ("fields",fields),("scrolling",scrolling),("collections",collections),("passive",passive)] do
      if let .error e := test fonts then
        failed := failed + (← expect s!"keyboard {name}: {e}" false)
    return failed

end Tests.Widgets.Keyboard
