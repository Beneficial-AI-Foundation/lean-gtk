import LeanGtk.App.Fast.Blit
import LeanGtk.App.NesShell
import LeanGtk.Driver.Assets
import Tests.Kit.Suite

/-! # Full-frame integer blit and fallback (Plan.md §8.3 S3, §8.4 P-1, R-NES-8) -/

namespace Tests.App.FastBlit
open LeanGtk LeanGtk.Presentation

private def equalOps (a b : Array PresentOp) : Bool :=
  a.size == b.size && (a.zip b).all fun (x,y) =>
    x.rect == y.rect && x.format == y.format && x.bytes == y.bytes

private def agrees {σ μ ε : Type} (t : Target) (old : Option Front)
    (f : Snapshot.Frame σ μ ε .default) : Bool :=
  match fastPresent t old f, present t old f with
  | .ok a,.ok b => a.front.surface == b.front.surface && equalOps a.ops b.ops
  | .error a,.error b => a == b
  | _,_ => false

-- Construct exactly the keyed scene and two indexed sources from the S3
-- benchmark. Check that the dispatcher actually selects the new kernel.
private def s3 (fonts : LayoutFonts .default) : Bool := Id.run do
  let cfg : Snapshot.Context .default := {fonts,constraints := .tight ⟨768,720⟩}
  let t : Target := {w := 768,h := 720}
  let p := NesShell.program {}
  let model := fun tick => {NesShell.initial {} with frame := NesShell.framebuffer {tick}}
  let .ok first := Snapshot.run cfg p none (model 1) [] | return false
  let some one := blit? .default t first.displayList | return false
  let .ok a := fastPresent t none first | return false
  let #[op] := a.ops | return false
  if op.rect != one.val.bounds || op.bytes != one.val.bytes || !agrees t none first then return false
  let .ok next := Snapshot.run cfg p (some first.tree) (model 2) [] | return false
  let some two := blit? .default t next.displayList | return false
  let .ok b := fastPresent t (some a.front) next | return false
  let #[changed] := b.ops | return false
  return a.front.surface.bytes != b.front.surface.bytes && changed.rect == two.val.bounds &&
    changed.bytes == two.val.bytes && agrees t (some a.front) next

private def frameFor (fonts : LayoutFonts .default) (img : Image) (w h : Nat) :
    Result (Snapshot.Frame Unit Unit Empty .default) :=
  let cfg : Snapshot.Context .default :=
    {fonts,constraints := .tight ⟨.ofPx w,.ofPx h⟩}
  let p : Program Unit Unit Empty Unit := {
    init := ((),[]), update := fun _ x => (x,[])
    scene := fun _ => Window "Blit" (PixelView.ofImage img .nearest)}
  Snapshot.run cfg p none () []

private def guarded (t : Target) (d : DisplayList) : Bool := Id.run do
  let .clip (.rect outer) (.container [.clip (.rect inner) (.container [.transform m image])]) := d
    | return false
  let build := fun a b transform =>
    DisplayList.clip (.rect a) (.container [.clip (.rect b) (.container [.transform transform image])])
  let crop := {inner with x0 := 1}
  return [build crop inner m, build outer crop m, build outer inner {m with e := 0},
    build outer inner {m with c := 1}, .container [d,d]].all fun other =>
      (blit? .default t other).isNone

private def fallbacks (fonts : LayoutFonts .default) : Bool := Id.run do
  let opaqueImage := Image.ofFn 4 3 fun _ _ => .ofRgb 5 19 201
  let transparent := Image.ofFn 4 3 fun x y =>
    if x == 0 && y == 0 then .transparent else .ofRgb 1 2 3
  let t : Target := {w := 8,h := 6,background := .ofRgb 230 44 10}
  let .ok alpha := frameFor fonts transparent 8 6 | return false
  let .ok fraction := frameFor fonts opaqueImage 9 6 | return false
  let .ok full := frameFor fonts opaqueImage 8 6 | return false
  let other := {t with w := 9}
  let .ok a := fastPresent t none full | return false
  let .ok b := fastPresent t (some a.front) full | return false
  let large := {t with w := Limits.default.side+1}
  let .error (.limitExceeded .side _ _) := fastPresent large none full | return false
  return (blit? .default t alpha.displayList).isNone && agrees t none alpha &&
    (blit? .default other fraction.displayList).isNone && agrees other none fraction &&
    (blit? .default t full.displayList).isSome && guarded t full.displayList && b.ops.isEmpty &&
    agrees t (some a.front) full && agrees large none full &&
    PixelFormat.all.all fun fmt => agrees {t with format := fmt,force := true} (some a.front) full

/-- Exercise actual S3 publication, clipping, alpha, formats and refusal paths. -/
def suite : Suite where
  name := "app.fastBlit"
  run := do
    let .ok face := Face.parse .default Driver.FontAsset.interRegular.bytes
      | return ← expect "blit font" false
    let a ← expect "S3 indexed 3x fresh and changed blits" (s3 (.single face))
    let b ← expect "alpha and fractional fallback, empty damage, formats and refusal"
      (fallbacks (.single face))
    return a+b

end Tests.App.FastBlit
