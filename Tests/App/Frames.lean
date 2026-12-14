import LeanGtk.Widgets.PixelView
import LeanGtk.App.Frame
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Raster and native presentation across updates (Plan.md §4.7 V-5, R-4, R-10) -/

namespace Tests.App.Frames

open LeanGtk

private abbrev Cfg := Snapshot.Context Limits.default
private def target : Presentation.Target := {w := 20,h := 14,format := .bgra}
private def red := Rgba.ofRgb 200 0 0
private def blue := Rgba.ofRgb 0 0 210
private def tile {μ : Type} (n : Nat) : View μ :=
  View.Image (Image.ofFn 4 3 (fun _ _ => if n = 0 then red else blue))

private def app : Program Nat Nat Nat Unit where
  init := (0,[])
  update digit n := (n*10+digit,[.app digit])
  scene n := Window (toString n) (tile n)

private def changes (cfg : Cfg) : Bool := Id.run do
  let .ok a := Presentation.run cfg target app none 0 [] none | return false
  let #[first] := a.ops | return false
  let .ok b := Presentation.run cfg target app (some a.snapshot.tree) 0 [1,2] (some a.front)
    | return false
  let #[op] := b.ops | return false
  let [.app 1,.app 2] := b.snapshot.commands | return false
  let .ok c := Presentation.run cfg target app (some b.snapshot.tree) 12 [] (some b.front)
    | return false
  let ref := frame b.snapshot.displayList target.background a.front.surface
  return first.rect == a.front.surface.bounds && first.bytes.size == 20*14*4 &&
    b.snapshot.title == "12" && b.snapshot.model == 12 &&
    a.front.surface.get 3 3 == red && b.front.surface.get 3 3 == blue &&
    b.front.surface.bytes == ref.bytes && op.rect.contains ⟨3,3⟩ &&
    op.format == .bgra && op.bytes == Surface.rectBytes .bgra ref op.rect &&
    op.bytes.size < first.bytes.size && c.ops.isEmpty && c.front.surface.bytes == ref.bytes

private def invalidation (cfg : Cfg) : Bool := Id.run do
  let .ok a := Presentation.run cfg target app none 0 [] none | return false
  let variants := [{target with w := 10},{target with h := 7},{target with background := blue},
    {target with format := .argb},{target with force := true}]
  let tooWide := {target with w := Limits.default.side + 1}
  let .error (.limitExceeded .side _ _) :=
    Presentation.present tooWide (some a.front) a.snapshot | return false
  let .ok zero := Presentation.present {target with w := 0} (some a.front) a.snapshot
    | return false
  return zero.ops.isEmpty && zero.front.surface.bytes.size == 0 && variants.all fun t => Id.run do
    let .ok b := Presentation.present t (some a.front) a.snapshot | return false
    let #[op] := b.ops | return false
    let .full := b.delta | return false
    return op.rect == b.front.surface.bounds && op.bytes.size == 4*t.w*t.h &&
      op.format == t.format && b.front.surface.get 0 0 == t.background

private def nativePixels (cfg : Cfg) : Bool := Id.run do
  let cfg := {cfg with origin := ⟨0,0⟩, constraints := .tight ⟨20,14⟩}
  let t := {target with background := blue}
  let program := {app with scene := (fun n =>
    let pixels := Image.ofFn 20 14 fun x y =>
      if n != 0 && x == 0 && y == 0 then .transparent else red
    Window "Pixel" (PixelView.ofImage pixels))}
  let .ok a := Presentation.run cfg t program none 0 [] none | return false
  let .ok b := Presentation.run cfg t program (some a.snapshot.tree) 1 [] (some a.front)
    | return false
  return a.front.surface.bytes == (Presentation.fresh t a.snapshot.displayList).bytes &&
    b.front.surface.bytes == (Presentation.fresh t b.snapshot.displayList).bytes &&
    a.front.surface.get 0 0 == red && b.front.surface.get 0 0 == blue &&
    b.front.surface.get 19 13 == red

private def localApp : Program Nat (LocalMsg Nat) Nat Unit where
  init := (0,[])
  update m n := match m with
    | .app i => (n+i,[.app i])
    | _ => (999,[.quit])
  scene n := Window (toString n) (stateful "tile" (0 : Nat) fun count _ => tile count)

private def localBatch (cfg : Cfg) : Bool := Id.run do
  let .ok a := Presentation.runLocal cfg target localApp none 0 [] none | return false
  let edit := LocalState.setter a.snapshot.tree.id (1 : Nat)
  let .ok b := Presentation.runLocal cfg target localApp (some a.snapshot.tree)
    a.snapshot.model [.app 2,edit,.app 3] (some a.front) | return false
  let [.app 2,.app 3] := b.snapshot.commands | return false
  return b.snapshot.model == 5 && b.snapshot.title == "5" &&
    LocalState.read Nat b.snapshot.tree == some 1 && b.ops.size == 1 &&
    b.front.surface.bytes == (Presentation.fresh target b.snapshot.displayList).bytes &&
    a.front.surface.get 3 3 == red && b.front.surface.get 3 3 == blue

/-- Exercise native transfers, incremental redraw, empty damage, exposure and local edits. -/
def suite : Suite where
  name := "app.frames"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "frame font" false
    let cfg : Cfg := {fonts := .single face,constraints := .unbounded,origin := ⟨2,2⟩}
    let a ← expect "full, partial and unchanged frames" (changes cfg)
    let b ← expect "resize, format, exposure, background, zero and limits" (invalidation cfg)
    let c ← expect "mixed local batch through raster" (localBatch cfg)
    let d ← expect "native frame and first-pixel transparency fallback" (nativePixels cfg)
    return a+b+c+d

end Tests.App.Frames
