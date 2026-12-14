import LeanGtk.Widgets.Disclosure
import LeanGtk.Widgets.Form
import LeanGtk.Widgets.Picker
import LeanGtk.Widgets.SecureField
import LeanGtk.Widgets.Stepper
import LeanGtk.Widgets.Text
import LeanGtk.Widgets.Toggle
import Tests.Kit.Suite

/-! # Built-in target audit at natural size (Plan.md §4.5 L-8, L-9, §5.5)

Count interactive nodes as well as checking dimensions. A missing button or
an accidentally removed focus stop must not silently drop out of the audit.
-/

namespace Tests.Widgets.ControlLayout

open LeanGtk

private def binding {α : Type} (a : α) : Binding α Unit := ⟨a,fun _ => ()⟩

private def controls : List (String × Nat × View Unit) :=
  let options := #[(0,"A"),(1,"Middle"),(2,"C")]
  let tree : Array (OutlineNode Nat) := #[⟨1,#[⟨2,#[]⟩]⟩]
  let scroll := (Scroll.Axis.mk 240 80).atOffset 120
  [("button",1,Button "" ()),
   ("standard",1,Button.standard "i" ()),
   ("prominent",1,Button.prominent "Save changes" ()),
   ("plain",1,Button.plain "A\nBC" ()),
   ("destructive",1,(Button.destructive "Delete" ()).disabled),
   ("icon",1,IconButton .arrowRight "Next" ()),
   ("link",1,Link "Open" ()),
   ("toggle",1,Toggle "Wi-Fi" (binding true)),
   ("checkbox",1,Checkbox "Remember" (binding false)),
   ("radio",3,RadioGroup "Mode" (binding 0) options),
   ("picker",3,Picker "Mode" (binding 1) options),
   ("segments",3,Picker "Mode" (binding 2) options .segmented),
   ("slider",1,Slider "Speed" (binding (1/2)) (width := 0)),
   ("stepper",3,Stepper "Count" (binding 0)),
   ("empty field",1,TextField "Name" (binding "")),
   ("text field",1,TextField.singleLine "Name" (binding "a\r\nb")),
   ("secure field",1,SecureField "PIN" (binding "a\u0301")),
   ("scroll view",1,ScrollView (pure ())),
   ("named scroll",2,ScrollView.named "Items" (Button "X" ())),
   ("scrollbar",1,Scrollbar "Scroll" (binding scroll)),
   ("short bar",1,Scrollbar "Scroll" (binding ((Scroll.Axis.mk 6 4).atOffset 1))),
   ("list",3,ListView #[1,2] id (fun _ => Button "Row" ())),
   ("choices",3,ListView.selectable #[1,2] id (binding 1) toString),
   ("form",2,Form (Section "Profile" (TextField "Email" (binding "")))),
   ("expanded",2,DisclosureGroup "More" (binding true) (Button "Less" ())),
   ("collapsed",1,DisclosureGroup "More" (binding false) (Button "Less" ())),
   ("outline",3,OutlineGroup tree id toString (fun _ => binding true) (fun _ => ()))]

private def audit (fonts : LayoutFonts .default) (theme : Theme) (env : Env)
    (view : View Unit) (expected : Nat) : Bool := Id.run do
  let .ok t := (build view.one).toLayout fonts env | return false
  let natural := (t.node.intrinsic t.layoutEnv).natural
  let .ok result := t.place (.tight natural) | return false
  let mut count := 0
  for node in A11y.nodes result.root do
    let .ok actual := node.env.theme | return false
    if actual != theme then return false
    let source := node.source
    if (A11y.roleOf source).interactive || ({} : A11y.Policy Unit).focusable source then
      count := count + 1
      if !(Target.check .unbounded node.box).isOk then return false
    if let some p := node.paragraph then
      if node.box.clip || node.box.overflow then return false
      let o := node.textOrigin
      if o.x < node.frame.x0 || node.frame.x1 < o.x + p.contentWidth ||
          o.y < node.frame.y0 || node.frame.y1 < o.y + p.size.h then return false
  return count == expected

/-- Audit every theme and polarity, both directions, and tiny through large type. -/
def suite : Suite where
  name := "widgets.controlLayout"
  run := do
    let mut failed := 0
    for font in ["Inter-Regular","JetBrainsMono-Regular"] do
      let bytes ← IO.FS.readBinFile s!"assets/fonts/{font}.ttf"
      let .ok face := Face.parse .default bytes | return ← expect font false
      for theme in Theme.all do
        for direction in [LayoutDirection.ltr,.rtl] do
          for scale in ([1/16,1,5/4,3] : List Rat) do
            let env := ((({} : Env).withTheme theme).set .textScale scale).set
              .layoutDirection direction
            for (label,n,v) in controls do
              failed := failed + (← expect s!"{font} {repr theme} {repr direction} {scale} {label}"
                (audit (.single face) theme env v n))
    return failed

end Tests.Widgets.ControlLayout
