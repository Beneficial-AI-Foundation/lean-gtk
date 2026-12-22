import LeanGtk.App.Fast.Reuse
import LeanGtk.App.NesShell
import LeanGtk.Driver.Assets
import Tests.Kit.Suite

/-! # Row reuse in 3× presentation (Plan.md §4.12 P-1, P-3, §8.4 R-NES-8) -/

namespace Tests.App.ReuseZoom
open LeanGtk LeanGtk.Presentation

private def scaling : Bool := Id.run do
  let lim := {Limits.default with side := 12}
  let some old := Surface.ofBytes? 2 2
    ⟨#[255,3,100,6,255,16,1,0,16,8,22,21,19,0,0,255]⟩ | return false
  match cert : Image.scaleNearest lim 3 old with
  | .error _ => return false
  | .ok scaled =>
    let reuse := Image.Fast.scaleNearestReuse old scaled cert
    let draw := fun w h => Image.ofFn w h fun x y => .ofRgb x.toUInt8 y.toUInt8 40
    for img in [old,old.set 0 1 .transparent,draw 2 1,draw 2 4,draw 4 2,draw 0 2,draw 2 0,
        draw 5 6,draw 2 6] do
      match reuse img, Image.scaleNearest lim 3 img with
      | .ok a,.ok b => unless a == b do return false
      | .error a,.error b => unless a == b do return false
      | _,_ => return false
    return true

private def same {σ μ ε : Type} (t : Target) (old : Option Front)
    (f : Snapshot.Frame σ μ ε .default) : Bool :=
  match reusePresent t old f, surfacePresent t old f with
  | .error a,.error b => a == b
  | .ok a,.ok b =>
    a.front.surface == b.front.surface &&
      uploadRect a.front.surface a.delta == uploadRect b.front.surface b.delta &&
      a.ops.size == b.ops.size && (a.ops.zip b.ops).all fun (x,y) =>
        x.rect == y.rect && x.format == y.format && x.bytes == y.bytes
  | _,_ => false

private def console (fonts : LayoutFonts .default) : Bool := Id.run do
  let cfg : Snapshot.Context .default := {fonts,constraints := .tight ⟨768,720⟩}
  let t : Target := {w := 768,h := 720}
  let p := NesShell.program {}
  let model := fun tick => {NesShell.initial {} with frame := NesShell.framebuffer {tick}}
  let .ok first := Snapshot.run cfg p none (model 1) [] | return false
  let .ok a := reusePresent t none first | return false
  let some src := source? .default a.front | return false
  let .ok next := Snapshot.run cfg p (some first.tree) (model 2) [] | return false
  let prev := some a.front
  let .ok b := reusePresent t prev next | return false
  let some dst := source? .default b.front | return false
  let .ok again := reusePresent t (some b.front) next | return false
  let shared := Fold.range 0 src.val.h 0 fun count y =>
    if src.val.row y == dst.val.row y then count+1 else count
  return shared > 0 && shared < src.val.h && src.val.w == 256 && src.val.h == 240 &&
    same t none first && same t prev next && again.ops.isEmpty &&
    again.front.surface == b.front.surface && same {t with h := Limits.default.side+1} prev next

private def fallback (fonts : LayoutFonts .default) : Bool := Id.run do
  let cfg : Snapshot.Context .default := {fonts,constraints := .tight ⟨6,6⟩}
  let t : Target := {w := 6,h := 6}
  let img := Image.ofFn 2 2 fun _ _ => .ofRgb 20 30 40
  let p : Program Image Unit Empty Unit := {
    init := (img,[]), update := fun _ x => (x,[])
    scene := fun source => Window "Reuse" (PixelView.ofImage source .nearest)}
  let .ok opaqueFrame := Snapshot.run cfg p none img [] | return false
  let alpha := img.set 1 0 .transparent
  let .ok alphaFrame := Snapshot.run cfg p none alpha [] | return false
  let .ok a := surfacePresent t none alphaFrame | return false
  let .ok b := surfacePresent t none opaqueFrame | return false
  return (source? .default a.front).isNone && (source? .default b.front).isSome &&
    same t (some a.front) opaqueFrame && same t (some b.front) alphaFrame &&
    same {t with w := 7} (some b.front) opaqueFrame &&
    PixelFormat.all.all fun fmt => same {t with format := fmt,force := true} (some b.front) opaqueFrame

/-- Compare whole images, uploads and failure paths, including actual indexed S3 frames. -/
def suite : Suite where
  name := "app.reuseZoom"
  run := do
    let .ok face := Face.parse .default Driver.FontAsset.interRegular.bytes
      | return ← expect "reuse zoom font" false
    let mut n ← expect "raw RGBA, edited rows, dimensions and both limit errors" scaling
    n := n + (← expect "indexed 3× mixed rows and unchanged damage" (console (.single face)))
    n := n + (← expect "old and current alpha, resize and forced formats" (fallback (.single face)))
    return n

end Tests.App.ReuseZoom
