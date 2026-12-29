import LeanGtk.App.ControlState
import LeanGtk.Test.Harness
import LeanGtk.Tree.Paint
import LeanGtk.View.Builder
import LeanGtk.View.Gesture
import LeanGtk.View.Modifiers
import LeanGtk.Widgets.Button
import LeanGtk.Widgets.List
import LeanGtk.Widgets.Picker
import LeanGtk.Widgets.Toggle
import Tests.Kit.Suite

/-! # Built-in button styles, names, input and painting (Plan.md §4.9, §5.5) -/

namespace Tests.Widgets.Button
open LeanGtk

private def palette : Bool := Id.run do
  for t in Theme.all do
    for style in [ButtonStyle.standard,.prominent,.plain,.destructive] do
      for tint in [ColorToken.accent,.positive,.destructive] do
        let rest := t.button style false tint
        let hot := ControlState.colors {hovered := true} t style tint
        let down := ControlState.colors {pressed := true} t style tint
        if rest == hot || hot == down || rest == down then return false
        if ControlState.colors {disabled := true, pressed := true, hovered := true} t style tint !=
            t.button style true tint then return false
  return true

private def family (fonts : LayoutFonts Limits.default) : Bool := Id.run do
  let controls : List (View Nat × ButtonStyle) :=
    [(LeanGtk.Button.standard "Go" 7,.standard), (LeanGtk.Button.prominent "Go" 7,.prominent),
     (LeanGtk.Button.plain "Go" 7,.plain), (LeanGtk.Button.destructive "Go" 7,.destructive),
     (IconButton .arrowRight "Go" 7,.standard)]
  for (view,style) in controls do
    let retained := build view.one
    if retained.kind != .button || A11y.nameOf retained != "Go" then return false
    let .ok tree := retained.toLayout fonts | return false
    let .ok out := tree.place .unbounded | return false
    let t := out.root
    if t.frame.width < 24 || t.frame.height < 24 || t.style.buttonStyle != style ||
        (Focus.Scope.ofTree t).order != [t.id] then return false
    let some hit := hitTest t ⟨10,10⟩ | return false
    for key in [LogicalKey.enter,.space] do
      let k : KeyEvent := {physical := 65,logical := key,down := true}
      if EventDispatch.widget hit k != some (some 7) ||
          (EventDispatch.widget hit {k with «repeat» := true}).isSome ||
          (EventDispatch.widget hit {k with down := false}).isSome then return false
  return A11y.nameOf (build (LeanGtk.Button.plain " " 7).one) == "Button" &&
    A11y.nameOf (build (IconButton .plus "" 7).one) == "Button"

private def paint (fonts : LayoutFonts Limits.default) : Bool := Id.run do
  let button : View Nat := ((IconButton .plus "Add" 3).tint .positive).theme .dark
  let .ok tree := (build button.one).toLayout fonts | return false
  let .ok out := tree.place .unbounded | return false
  let t := out.root
  let route : Route.State Nat Limits.default :=
    {gate := (), focus := some t.id, keyboard := some (t.id,65)}
  let st := t.controlState route
  let .ok colors := t.buttonColors route | return false
  let .ok painted := t.paint .one (ControlInput.ofRoute route) | return false
  let .roundedRect _ _ (.solid bg) :: .border .. :: .border _ _ _ (.solid ring) ::
      .clip _ (.stroke _ _ (.solid symbol)) :: _ := painted.root.own | return false
  let .ok dst := Surface.new .default 64 64 | return false
  let surface := painted.render (.ofRect dst.bounds) dst
  let pixel := surface.get (painted.root.frame.width/2) (painted.root.frame.height/2)
  return st.pressed && st.focused && !st.hovered && bg == Theme.dark.color .positive &&
    colors.background == bg && colors.foreground == symbol && ring == symbol &&
    pixel != bg && pixel.a == 255

private def disabled (fonts : LayoutFonts Limits.default) : Bool := Id.run do
  let v : View Nat := (LeanGtk.Button.prominent "Delete" 3).disabled
  let .ok tree := (build v.one).toLayout fonts | return false
  let .ok out := tree.place .unbounded | return false
  let t := out.root
  let active := some t.id
  let input : ControlInput := {hovered := active, pressed := active, focused := active, keyboard := active}
  let .ok a := t.paint | return false
  let .ok b := t.paint .one input | return false
  let .ok dst := Surface.new .default 128 64 | return false
  let clip : IRegion := .ofRect dst.bounds
  return (hitTest t ⟨10,10⟩).isNone && (Focus.Scope.ofTree t).order.isEmpty &&
    (a.render clip dst).bytes == (b.render clip dst).bytes && input.resolve t.id t.style.disabled == {disabled := true}

/-- One control of each sort and a view with a tap handler. The window shows which of them acted. -/
private def board : Program (List String) String Empty Unit where
  init := ([],[])
  update msg log := (log ++ [msg],[])
  scene log := Window "Board" (VStack (alignment := .leading) (spacing := 6) do
    Text s!"heard {" ".intercalate log}"
    LeanGtk.Button "Show the moon" "button"
    Toggle "Fade in slowly" ⟨false,fun _ => "switch"⟩
    Checkbox "Normalize it" ⟨false,fun _ => "box"⟩
    Picker "Format" ⟨1,fun _ => "segment"⟩ #[(1,"Free Lossless"),(2,"Uncompressed")] (style := .segmented)
    Text "A text to tap" |>.onTap "view"
    ListView.selectable #["Day train","Night ferry"] id ⟨"Day train",fun _ => "row"⟩ id)

/-- Press inside a control, let time pass, move to these places and release at the last one. The places
are relative to the press. Then compare what the program heard. -/
private def press (q : Query) (held : Duration) (path : List Point) (heard : String)
    (button : UInt8 := 1) : UITest Unit := do
  let app ← launch board
  let r := (← app.find q).frame
  let start : Point := ⟨r.x0 + 6,r.y0 + 6⟩
  app.event (.pointer {action := .enter,position := start})
  app.event (.pointer {action := .down button,position := start})
  app.advance held
  for d in path do app.event (.pointer {action := .move,position := start + d})
  app.event (.pointer {action := .up button,position := start + path.getLast?.getD ⟨0,0⟩})
  app.expect (.text s!"heard {heard}")

/-- A control acts on every release over it: after a second, 20 pixels further, and after the pointer was
outside. It does nothing if the release is outside. -/
private def clicks (name heard : String) : List (String × UITest Unit) :=
  let q := Query.button name
  [("held for a second",press q 1000000000 [] heard),
   ("moved inside",press q 10000000 [⟨20,0⟩] heard),
   ("held and moved inside",press q 1000000000 [⟨20,4⟩] heard),
   ("outside and back",press q 10000000 [⟨0,-300⟩,⟨20,0⟩] heard),
   ("released outside",press q 10000000 [⟨0,-300⟩] ""),
   ("another button of the mouse",press q 10000000 [] "" (button := 3))].map fun (what,t) =>
    (s!"{name}: {what}",t)

/-- A view that is no control keeps the limits of the tap gesture. -/
private def taps : List (String × UITest Unit) :=
  let q := Query.text "A text to tap"
  [("250 ms and 8 pixels",press q 250000000 [⟨8,0⟩] "view"),("251 ms",press q 251000000 [] ""),
   ("9 pixels",press q 10000000 [⟨9,0⟩] ""),("9 pixels and back",press q 10000000 [⟨9,0⟩,⟨0,0⟩] "")]

/-- A press on one button that ends over another one. -/
private def crossed : UITest Unit := do
  let app ← launch board
  let place (name : String) : UITest Point := do
    let r := (← app.find (.button name)).frame
    return ⟨r.x0 + 6,r.y0 + 6⟩
  let start ← place "Show the moon"
  let stop ← place "Fade in slowly"
  app.event (.pointer {action := .enter,position := start})
  app.event (.pointer {action := .down 1,position := start})
  app.event (.pointer {action := .move,position := stop})
  app.event (.pointer {action := .up 1,position := stop})
  app.expect (.text "heard ")

/-- A drag that begins on a button takes the press, also if it ends over the button. -/
private def dragged : UITest Unit := do
  let view := (LeanGtk.Button "Show the moon" "button").gesture
    {changed := fun _ => "drag",ended := some fun _ => "drop"}
  let app ← launch {board with scene := fun log => Window "Board" (VStack do
    Text s!"heard {" ".intercalate log}"
    view)}
  let r := (← app.find (.button "Show the moon")).frame
  let start : Point := ⟨r.x0 + 6,r.y0 + 6⟩
  app.event (.pointer {action := .enter,position := start})
  app.event (.pointer {action := .down 1,position := start})
  app.event (.pointer {action := .move,position := start + ⟨30,0⟩})
  app.event (.pointer {action := .up 1,position := start + ⟨30,0⟩})
  app.expect (.text "heard drag drop")
  app.tap (.button "Show the moon")
  app.expect (.text "heard drag drop button")

private def scripts (fonts : LayoutFonts Limits.default) (tests : List (String × UITest Unit)) : IO Nat := do
  let mut failures := 0
  for (what,test) in tests do
    if let .error e := UITest.run {fonts,width := 320,height := 360} test then
      failures := failures + (← expect s!"{what}: {e}" false)
  return failures

/-- Exercise the real control layout, dispatch and vector icon paint paths. -/
def suite : Suite where
  name := "widgets.button"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "button layout font" false
    let fonts := LayoutFonts.single face
    let a ← expect "distinct states for all palettes" palette
    let b ← expect "names, touch targets and keyboard" (family fonts)
    let c ← expect "focus ring, press tint and icon pixels" (paint fonts)
    let d ← expect "disabled interaction and paint" (disabled fonts)
    let e ← scripts fonts ([("Show the moon","button"),("Fade in slowly","switch"),("Normalize it","box"),
      ("Uncompressed","segment"),("Night ferry","row")].flatMap fun (name,heard) => clicks name heard)
    let f ← scripts fonts ([("released over another button",crossed),("a drag",dragged)] ++ taps)
    return a+b+c+d+e+f

end Tests.Widgets.Button
