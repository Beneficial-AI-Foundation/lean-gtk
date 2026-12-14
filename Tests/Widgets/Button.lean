import LeanGtk.App.ControlState
import LeanGtk.Widgets.Button
import LeanGtk.Tree.Paint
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
    return a+b+c+d

end Tests.Widgets.Button
