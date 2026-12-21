import LeanGtk.App.Fast.Surface
import LeanGtk.Driver.Assets
import LeanGtk.View.Builder
import LeanGtk.Widgets.Form
import LeanGtk.Widgets.Slider
import LeanGtk.Widgets.Toggle
import LeanGtk.Widgets.PixelView
import Tests.Kit.Suite

/-! # Clipped S1 and S7 presentation (Plan.md §4.3 R-1, R-4, R-10, §8.4 P-1) -/

namespace Tests.App.FastSurface
open LeanGtk LeanGtk.Presentation

-- The exact S1 form and model from Tests.Bench.Layout.
private def settings : Program Nat Nat Empty Unit where
  init := (0,[])
  update msg _ := (msg,[])
  scene n := Window "Settings" <|
    (Form do
      Section "Appearance" do
        Toggle "Dark mode" ⟨n == 1,fun b => if b then 1 else 0⟩
        Checkbox "Reduce motion" ⟨n == 2,fun b => if b then 2 else 0⟩
        Slider "Text size" ⟨100,fun v => v.floor.toNat⟩ 75 200 5 240
      Section "Sync" do
        Toggle "Save drafts" ⟨true,fun _ => 3⟩
        Button.prominent "Apply" 4)
    |>.frame (some 384) (some 360) |>.clipped

private def agrees {σ μ ε : Type} (t : Target) (old : Option Front)
    (f : Snapshot.Frame σ μ ε .default) : Bool :=
  match surfacePresent t old f, present t old f with
  | .ok a,.ok b => a.front.surface == b.front.surface && a.ops.size == b.ops.size &&
    (a.ops.zip b.ops).all fun (x,y) =>
      x.rect == y.rect && x.format == y.format && x.bytes == y.bytes
  | .error a,.error b => a == b
  | _,_ => false

private def config (fonts : LayoutFonts .default) (t : Target) : Snapshot.Context .default :=
  {fonts,constraints := .tight ⟨.ofPx t.w,.ofPx t.h⟩}

private def panel (fonts : LayoutFonts .default) : Bool := Id.run do
  let t : Target := {w := 1280,h := 800,background := .ofRgb 220 231 237}
  let .ok f := Snapshot.run (config fonts t) settings none 3 [] | return false
  let .clip (.rect r) (.container [_]) := f.displayList | return false
  if r != ⟨508,275,772,525⟩ || (blit? .default t f.displayList).isSome then return false
  let some first := surfaceChoice t none f | return false
  let .ok a := surfacePresent t none f | return false
  let #[op] := a.ops | return false
  if first.val.get 0 0 != t.background || first.val.get 640 400 == t.background ||
      op.bytes != first.val.bytes || op.rect != first.val.bounds || !agrees t none f then return false
  let prev := some a.front
  if (surfaceChoice t prev f).isSome then return false
  let .ok steady := surfacePresent t prev f | return false
  if !steady.ops.isEmpty then return false
  let large := {t with w := 1920,h := 1080}
  let .ok g := Snapshot.run (config fonts large) settings (some f.tree) 3 [] | return false
  let some resized := surfaceChoice large prev g | return false
  return resized.val.get 0 0 == t.background && resized.val.get 960 540 != t.background &&
    agrees large prev g

private def inputs (fonts : LayoutFonts .default) : Bool := Id.run do
  let t : Target := {w := 8,h := 6,background := .ofStraight ⟨42,84,32,91⟩}
  let src := Image.ofFn 8 6 fun _ _ => .ofRgb 23 4 8
  let p : Program Unit Unit Empty Unit := {
    init := ((),[]), update := fun _ x => (x,[])
    scene := fun _ => Window "Pixels" (PixelView.ofImage src .nearest)}
  let .ok direct := Snapshot.run (config fonts t) p none () [] | return false
  if (surfaceChoice t none direct).isSome || !agrees t none direct then return false
  let triple := {t with w := 24,h := 18}
  let .ok f := Snapshot.run (config fonts triple) p none () [] | return false
  if (blit? .default triple f.displayList).isNone || (surfaceChoice triple none f).isNone ||
      !agrees triple none f then return false
  let .ok panelFrame := Snapshot.run (config fonts triple) settings none 3 [] | return false
  let .ok initial := surfacePresent triple none panelFrame | return false
  let old := some initial.front
  let force := {triple with force := true}
  let large := Limits.default.side+1
  return (surfaceChoice force old panelFrame).isSome &&
    agrees {triple with w := large} old panelFrame && agrees {triple with h := large} old panelFrame &&
    agrees {triple with w := 0} old panelFrame &&
    PixelFormat.all.all fun fmt => agrees {force with format := fmt} old panelFrame

/-- Exercise fresh, resized and reusable fronts plus dispatch and refusal cases. -/
def suite : Suite where
  name := "app.fastSurface"
  run := do
    let .ok face := Face.parse .default Driver.FontAsset.interRegular.bytes
      | return ← expect "surface font" false
    let a ← expect "S1 clipped settings, unchanged reuse and S7 resize" (panel (.single face))
    let b ← expect "direct image, 3x blit, force, formats and limits" (inputs (.single face))
    return a+b

end Tests.App.FastSurface
