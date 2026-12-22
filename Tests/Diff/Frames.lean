import LeanGtk.App.Runtime
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers
import LeanGtk.View.Offset
import LeanGtk.Widgets.PixelView
import Tests.Kit.Gen

/-!
# Differential frame campaign (Plan.md §8, §9)

Generate small windows with opaque pixel buffers or keyed, overlapping layers.
Random native key pairs move layers, change opacity and insert or remove keys.
Check startup and every input against a cold snapshot painted one pixel at a
time by the display-list denotation. The other path retains the runtime, damage
cache and previous uploads. No native window, clock or shared random state.
-/

namespace Tests.Diff.Frames
open LeanGtk Tests.Kit

private abbrev App := Program Nat Nat Empty Unit
private abbrev Config := Runtime.Config Nat .default

private def sample (seed slot : Nat) : Nat :=
  (mix64 (seed.toUInt64 + goldenGamma * slot.toUInt64)).toNat

private def color (n : Nat) : Rgba :=
  .ofRgb n.toUInt8 (n / 256).toUInt8 (n / 65536).toUInt8

private def scene (seed w h model : Nat) : View Nat :=
  if seed % 4 == 0 then
    PixelView.ofImage (Image.ofFn w h fun x y => color (sample seed (x + y*w) + model))
  else
    ZStack (alignment := {horizontal := .leading, vertical := .top}) do
      for i in [:2 + (seed + model) % 5] do
        let n := sample seed (i + 4)
        let pos := if i % 2 == 0 then n else sample n model
        let x := Int.ofNat (pos % (w+3)) - 2
        let y := Int.ofNat ((pos / 64) % (h+3)) - 2
        let size : Size := ⟨.ofPx (2 + n % 7),.ofPx (2 + n / 8 % 7)⟩
        (View.Spacer size 0).background (.fixed (color n))
          |>.offset ⟨.ofPx x,.ofPx y⟩
          |>.opacity ((1 + (pos / 1024 % 4 : Nat) : Rat) / 4) |>.id i
      -- A visible witness even if every moving layer is clipped.
      (View.Spacer ⟨1,1⟩ 0).background (.fixed (color model)) |>.id 10

private def program (seed w h : Nat) : App where
  init := (0,[])
  update value _ := (value,[])
  scene n := Window "Diff" (scene seed w h n)
  subscriptions _ := [.rawKeys (fun k => if k.down then k.physical.toNat else 0)]

private def compareBytes (w : Nat) (expected actual : ByteArray) : Except String Unit := do
  unless expected.size == actual.size do
    throw s!"expected {expected.size} bytes, got {actual.size}"
  for i in [:expected.size] do
    let a := Buf.rd expected i
    let b := Buf.rd actual i
    if a != b then
      throw s!"pixel ({i/4%w},{i/4/w}) channel {i%4} expected {a}, got {b}"

/-- Flip the last channel in a second pixel and require a mismatch. -/
def negativeControl : Bool :=
  let a : ByteArray := ⟨#[0,0,0,0,0,0,0,255]⟩
  let b : ByteArray := ⟨#[0,0,0,0,0,0,0,254]⟩
  (compareBytes 2 a a).isOk && !(compareBytes 2 a b).isOk

private def applyUploads (w h : Nat) (previous : ByteArray) (ops : Array PresentOp) :
    Except String ByteArray := do
  let mut bytes := previous
  for op in ops do
    let x := op.rect.x0.toNat
    let y := op.rect.y0.toNat
    let rw := op.rect.width.toNat
    let rh := op.rect.height.toNat
    unless op.format == .rgba && op.rect.x0 ≥ 0 && op.rect.y0 ≥ 0 &&
        rw > 0 && rh > 0 && x+rw ≤ w && y+rh ≤ h && op.bytes.size == 4*rw*rh do
      throw "invalid RGBA transfer"
    for row in [:rh] do
      bytes := op.bytes.copySlice (4*rw*row) bytes (4*((y+row)*w+x)) (4*rw)
  return bytes

private def check (app : App) (cfg : Config) (model : Nat) (previous : ByteArray)
    (state : Runtime.State Nat Nat .default) (out : HostOutput Nat Empty) :
    Except String ByteArray := do
  unless out.errors.isEmpty && state.model == model && out.published &&
      (Runtime.continuation (ρ := Unit) state out).isNone do
    throw s!"expected publication for {model}, got {state.model}, errors={out.errors}"
  let some front := state.front | throw "missing front"
  let .ok cold := Snapshot.run cfg.context app none model [] | throw "cold snapshot failed"
  let t := cfg.target
  let reference := Image.ofFn t.w t.h fun x y =>
    cold.displayList.denote (x,y) t.background
  unless front.surface.w == t.w && front.surface.h == t.h do throw "front dimensions changed"
  (compareBytes t.w reference.bytes front.surface.bytes).mapError ("front: " ++ ·)
  let display ← applyUploads t.w t.h previous out.present
  (compareBytes t.w reference.bytes display).mapError ("upload: " ++ ·)
  if previous == display then throw "expected visible change"
  return display

/-- Replay one independently indexed scene and trace. Return the number of checked frames. -/
def trial (font : Face .default) (seed index : Nat) : Except String Nat := do
  let n := sample seed index
  let w := 8 + sample n 0 % 10
  let h := 8 + sample n 1 % 10
  let cfg : Config := {
    context := {fonts := .single font, constraints := .tight ⟨.ofPx w,.ofPx h⟩}
    target := {w,h,background := color (sample n 2)}}
  let app := program n w h
  let (initial,out) := Runtime.start app cfg
  let blank := (Image.ofFn w h fun _ _ => .transparent).bytes
  let mut display ← (check app cfg 0 blank initial out).mapError ("startup: " ++ ·)
  let mut state := initial
  let pairs := 1 + sample n 3 % 5
  for i in [:pairs] do
    let key := 10 + sample n (10+i) % 100
    for down in [true,false] do
      let k : KeyEvent := {physical := key.toUInt32, logical := .character 'a', down}
      let (next,result) := Runtime.step app state (.native (.key k))
      let expected := if down then key else 0
      display ← (check app cfg expected display next result).mapError fun e =>
        s!"pair {i} key {key} down={down}: {e}"
      state := next
  return 1 + pairs * 2

end Tests.Diff.Frames
