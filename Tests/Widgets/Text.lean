import LeanGtk.Widgets.Text
import LeanGtk.Widgets.Image
import LeanGtk.Widgets.Divider
import LeanGtk.A11y.Actions
import LeanGtk.App.Route
import LeanGtk.Tree.Paint
import Tests.Kit.Suite

/-! # Text, link, image and divider integration (Plan.md §4.9, §5.2, §5.5) -/

namespace Tests.Widgets.Text

open LeanGtk

private abbrev Fonts := LayoutFonts .default
private abbrev Root := LaidOut Nat .default

private def place (fonts : Fonts) (v : View Nat) (c : Constraints := .unbounded) :
    Result Root := do
  let tree ← (build v.one).toLayout fonts
  return (← tree.place c).root

private def parity (fonts : Fonts) : Bool := Id.run do
  let .ok root := place fonts (Link "Help" 17) | return false
  let .ok (.message 17) := A11y.perform root root.id .activate | return false
  let entry := A11y.describe none {} root
  if entry.role != .link || entry.name != "Help" || !decide (Target.Meets root.box.size) then
    return false
  let cfg : Route.Config Nat .default := {}
  let s := (Route.present cfg .empty 0 root).state
  let ptr := fun action => RawEvent.pointer {action,position := ⟨3,3⟩}
  let key := fun logical => RawEvent.key {physical := 0,logical,down := true}
  let tap := Route.batch cfg s 1 [ptr .enter,ptr (.down 1),ptr (.up 1)]
  for logical in [LogicalKey.enter,.space] do
    let activated := Route.batch cfg s 1 [key .tab,key logical]
    if activated.state.focus != some root.id || activated.messages != [17] then return false
  let .ok off := place fonts ((Link " " 17).disabled) | return false
  let blocked := (Route.present cfg .empty 0 off).state
  return tap.messages == [17] && A11y.nameOf off.source == "Link" &&
    !(A11y.perform off off.id .activate).isOk &&
    (Route.batch cfg blocked 1 [key .tab,key .enter,ptr (.down 1),ptr (.up 1)]).messages.isEmpty

private def decorated (fonts : Fonts) : Bool := Id.run do
  let label : View Nat := Label "That is a lot" (symbol := .exclamationmarkTriangle)
  for theme in Theme.all do
    let .ok t := place fonts ((label.foreground .destructive).theme theme) | return false
    let .ok p := t.paint | return false
    let some icon := p.locate [0] | return false
    let some text := p.locate [1] | return false
    let [.clip _ (.stroke _ _ (.solid a))] := icon.root.own | return false
    let [.glyphRun _ (.solid b)] := text.root.own | return false
    if a != theme.color .destructive || a != b || icon.root.frame.x1 > text.root.frame.x0 then
      return false
    let .ok chip := place fonts ((Chip "Tag").theme theme) | return false
    let .ok c := chip.paint | return false
    let [.clip _ (.border _ _ _ (.solid rim))] := c.root.own | return false
    let some body := c.locate [0] | return false
    let [.glyphRun _ (.solid fg)] := body.root.own | return false
    if fg != theme.color .primary || rim != theme.color .boundary then return false
  let .ok rtl := place fonts (label.environment .layoutDirection .rtl) | return false
  let some symbol := rtl.locate [0] | return false
  let some title := rtl.locate [1] | return false
  let .ok a := place fonts (Chip "Tag") | return false
  let .ok b := place fonts ((Chip "Tag").environment .textScale 2) | return false
  return symbol.frame.x0 ≥ title.frame.x1 && b.box.w > a.box.w && b.box.h > a.box.h &&
    !b.box.overflow && A11y.nameOf rtl.source == "That is a lot"

private def divider (fonts : Fonts) : Bool := Id.run do
  let .ok h := place fonts Divider (.loose ⟨64,20⟩) | return false
  let .ok v := place fonts (Divider .vertical (some 17) 2) | return false
  let .ok t := place fonts (Divider.theme .dark) (.tight ⟨8,5⟩) | return false
  let .ok p := t.paint | return false
  let .ok dst := Surface.new .default 8 5 | return false
  let out := p.render (.ofRect dst.bounds) dst
  return h.box.size == ⟨64,1⟩ && v.box.size == ⟨2,17⟩ && A11y.roleOf h.source == .separator &&
    out.get 0 2 == Theme.dark.color .boundary && out.get 0 1 == .transparent

private def images (fonts : Fonts) : Bool := Id.run do
  let img := Image.ofFn 4 2 fun _ _ => Rgba.ofRgb 240 3 0
  let box : IRect := ⟨2,4,10,12⟩
  if img.placement .fit box != some ⟨2,0,0,2,2,6⟩ ||
      img.placement .fill box != some ⟨4,0,0,4,-2,4⟩ ||
      img.placement .stretch box != some ⟨2,0,0,4,2,4⟩ ||
      (img.placement .fit .empty).isSome then return false
  let .ok natural := place fonts (View.Image img (some "Thumbnail")) | return false
  let v : View Nat := (Image.fitted img ⟨8,8⟩ (label := "Detail")).background .surface
  let .ok t := place fonts (v.theme .dark) | return false
  let .ok p := t.paint | return false
  let .ok dst := Surface.new .default 8 8 | return false
  let out := p.render (.ofRect dst.bounds) dst
  return natural.box.size == ⟨4,2⟩ && A11y.nameOf natural.source == "Thumbnail" &&
    A11y.roleOf t.source == .image && A11y.nameOf t.source == "Detail" &&
    out.get 2 0 == Theme.dark.color .surface && out.get 2 4 == .ofRgb 240 3 0

/-- Check theme resolution, resizing, narration and genuine link activation. -/
def suite : Suite where
  name := "widgets.text"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "text widget font" false
    let fonts := LayoutFonts.single face
    let a ← expect "pointer, keyboard and accessibility link parity" (parity fonts)
    let b ← expect "label and chip themes, scale and RTL" (decorated fonts)
    let c ← expect "adaptive separator size and colour" (divider fonts)
    let d ← expect "natural image and clipped aspect transforms" (images fonts)
    return a + b + c + d

end Tests.Widgets.Text
