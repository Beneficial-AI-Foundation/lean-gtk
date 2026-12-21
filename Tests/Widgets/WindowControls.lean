import LeanGtk.Widgets.WindowControls
import LeanGtk.App.ControlState
import LeanGtk.Tree.Paint
import LeanGtk.Driver.Assets
import Tests.Kit.Suite

/-! # Client decoration, configuration and input (Plan.md §4.10 B-9, §5.5) -/

namespace Tests.Widgets.WindowControls
open LeanGtk

private abbrev Controls := LeanGtk.WindowControls
open LeanGtk.WindowControls (Action)
private abbrev Fonts := LayoutFonts .default
private abbrev Root := LaidOut Action .default

private def normal : Controls := {size := ⟨192,96⟩,canMinimize := true,canMaximize := true}

private def layout (fonts : Fonts) (w : Controls) (direction : LayoutDirection := .ltr) :
    Result Root := do
  let v := w.view "A long\nwindow title" id (Text "Document")
  let t ← (build v.one).toLayout fonts (Env.set {} .layoutDirection direction)
  return (← t.place (.tight w.size)).root

private def hidden (fonts : Fonts) : Bool := Id.run do
  for w in [{normal with serverDecorated := true},{normal with fullscreen := true}] do
    let .ok root := layout fonts w | return false
    let some page := root.locate [0,0] | return false
    if page.frame != ⟨0,0,192,96⟩ || !w.actions.isEmpty ||
        !(Focus.Scope.ofTree root).order.isEmpty || root.children.size != 1 then return false
  return true

private def compact (fonts : Fonts) : Bool := Id.run do
  let closeOnly : Controls := {size := normal.size}
  let short : Controls := {normal with size := ⟨48,16⟩}
  if closeOnly.actions != [.close] || !decide short.body.IsEmpty then return false
  for (width,actions) in [(48,[Action.close]),(64,[.maximize,.close]),
      (95,[.maximize,.close]),(96,[.minimize,.maximize,.close])] do
    let w : Controls := {normal with size := ⟨width,64⟩}
    let .ok root := layout fonts w | return false
    let some hit := hitTest root ⟨width-16,16⟩ | return false
    if w.actions != actions || (Focus.Scope.ofTree root).order.length != actions.length ||
        hit.handlers.onTap != some .close then return false
  let minimize : Controls := {normal with size := ⟨64,64⟩,canMaximize := false}
  return minimize.actions == [.minimize,.close]

private def inputs (fonts : Fonts) (direction : LayoutDirection) : Bool := Id.run do
  let .ok root := layout fonts normal direction | return false
  let some page := root.locate [0,0] | return false
  if page.frame != normal.body || !page.box.clip then return false
  let x := fun (i : Len) => if direction == .ltr then i else 192-i
  let title := normal.dragRegion direction
  if !decide (title.contains ⟨x 24,16⟩) || (hitTest root ⟨x 24,16⟩).isSome then return false
  let mut order := #[]
  for (i,action,label) in [(112,Action.minimize,"Minimize window"),
      (144,.maximize,"Maximize window"),(176,.close,"Close window")] do
    let p : Point := ⟨x i,16⟩
    let some hit := hitTest root p | return false
    if decide (title.contains p) || hit.handlers.onTap != some action ||
        A11y.nameOf hit.node.source != label || hit.node.frame.width < 24 ||
        hit.node.frame.height < 24 then return false
    let key : KeyEvent := {physical := 65,logical := .space,down := true}
    if EventDispatch.widget hit key != some (some action) then return false
    order := order.push hit.id
  return (Focus.Scope.ofTree root).order == order.toList

private def configured (fonts : Fonts) : Bool := Id.run do
  let .ok root := layout fonts normal | return false
  let .ok next := layout fonts {normal with maximized := true} | return false
  let some zoom := hitTest root ⟨144,16⟩ | return false
  let some restore := hitTest next ⟨144,16⟩ | return false
  if zoom.id != restore.id || restore.handlers.onTap != some .restore ||
      A11y.nameOf restore.node.source != "Restore window" then return false
  let .ok a := root.paint | return false
  let .ok b := next.paint | return false
  let .ok dst := Surface.new .default 192 96 | return false
  let clip : IRegion := .ofRect dst.bounds
  let first := a.render clip dst
  let last := b.render clip dst
  if first.bytes == last.bytes then return false
  for y in [:96] do
    for x in [:192] do
      if first.get x y != last.get x y && (x < 128 || x ≥ 160 || y ≥ 32) then return false
  return true

/-- Actual layout, accessibility, keyboard dispatch and icon rendering. -/
def suite : Suite where
  name := "widgets.windowControls"
  run := do
    let .ok face := Face.parse .default Driver.FontAsset.interRegular.bytes
      | return ← expect "window controls font" false
    let fonts := LayoutFonts.single face
    let a ← expect "server decorations and fullscreen restore content space" (hidden fonts)
    let b ← expect "narrow windows prioritize close and remove hidden targets" (compact fonts)
    let c ← expect "named buttons, hits, keyboard and focus" (inputs fonts .ltr)
    let d ← expect "mirrored buttons and drag region" (inputs fonts .rtl)
    let e ← expect "confirmed restore changes action and pixels while keeping identity" (configured fonts)
    return a+b+c+d+e

end Tests.Widgets.WindowControls
