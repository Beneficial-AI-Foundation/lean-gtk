import LeanGtk.App.Runtime
import LeanGtk.Backend.Mac.Surfaces
import LeanGtk.Driver.Assets
import LeanGtk.View.Primitives

/-! # One moved page on a large target (Plan.md §8.1–§8.3)

The scenes of docs/macos-frames-plan.md §5.6, issue #61. One opaque page image lies under a clip
on a target of 3456×1956 device pixels. The damage of every frame is the whole target. The
scenes use the ordinary headless CPU runtime, one initial publication and one discarded changed
frame. Each sample times one `Runtime.step`, from the input to the prepared presentation. Setup,
checks and CSV output are outside that interval.

* `S10.move` draws a 4200×2960 page at 1:1 and moves it by (7, 24) pixels a frame. The direction
  reverses every 16 frames, so the page always covers the target.
* `S10.scroll` draws the page of `S10.move` and moves it by (0, 24): a plain vertical scroll. It
  runs 384 pixels one way before it turns, and every frame shows 24 rows that the frame before
  did not.
* `S10.scale2` draws a 2100×1480 page at scale 2 and moves it the same way.
* `S10.pinch` draws the page of `S10.scale2` at a fixed offset. Its scale grows by 3/1000 a frame
  from 2, so the scale is no whole number. The input is a scroll here too: the routing of a pinch
  is not what the scene is about.
* `S10.bgra` runs the frames of `S10.move`. Its sample also includes the conversion of the changed
  rows by `Mac.Surfaces.rows`, the function that the macOS backend calls before it writes a
  surface. The copy into the surface is not in it.

After every frame the screen is compared with the page at 63 places, among them the four
corners. `S10.bgra` also compares one converted pixel in 61. No target is set (D8 of the plan).
-/

namespace Tests.Bench.Page
open LeanGtk

private def W : Nat := 3456
private def H : Nat := 1956

private def pagePixel (x y : Nat) : Rgba :=
  if x%220 < 150 && y%23 < 6 then .ofRgb 42 53 65
  else .ofRgb (200+x%50).toUInt8 (y%251).toUInt8 113

/-- Offset of the page in device pixels, and its scale in thousandths. -/
private structure Model where
  x : Int := 600
  y : Int := 600
  scale : Nat
  deriving DecidableEq

/-- What one input does: move the page, and let its scale grow. -/
private structure Move where
  dx : Int
  dy : Int
  deriving DecidableEq

private def Model.apply (pinch : Bool) (m : Model) (d : Move) : Model :=
  if pinch then {m with scale := m.scale+3} else {m with x := m.x+d.dx,y := m.y+d.dy}

private def page (image : Image) (m : Model) : View Move :=
  let k : Rat := (m.scale : Rat)/1000
  let w : Int := (image.w*m.scale/1000 : Nat)
  let h : Int := (image.h*m.scale/1000 : Nat)
  -- Clip before transforming, as S4 does. The drawing is the clip itself and no container.
  .emit {kind := .custom "Page"
         props := {minimum := ⟨Len.ofPx W,Len.ofPx H⟩,clipped := true
                   draw := some fun _ _ _ =>
                     .clip (.rect ⟨-m.x,-m.y,-m.x+w,-m.y+h⟩)
                       (.transform ⟨k,0,0,k,-m.x,-m.y⟩ (.image image .nearest))}
         handlers := {onAdjust := some fun
           | .wheel d => some ⟨d.x.units / 64,d.y.units / 64⟩
           | _ => none}}

/-- The page column or row under the centre of a device pixel. -/
private def source (scale : Nat) (offset : Int) (v : Nat) : Nat :=
  (2*(offset+v)+1).toNat*1000/(2*scale)

private def matchesPage (surface : Surface) (m : Model) : Bool :=
  surface.w == W && surface.h == H &&
    [0,1,2,611,1202,1727,2500,3454,3455].all fun x : Nat =>
      [0,1,2,977,1300,1954,1955].all fun y : Nat =>
        surface.get x y == pagePixel (source m.scale m.x x) (source m.scale m.y y)

/-- The converted bytes are the whole surface with red and blue exchanged, at one pixel in 61. -/
private def matchesBgra (surface : Surface) (bytes : ByteArray) : Bool :=
  bytes.size == 4*W*H && Fold.range 0 (W*H/61) true fun ok i =>
    let at' (k : Nat) := Buf.rd bytes (4*(61*i)+k)
    let ch (k : Nat) := Buf.rd surface.bytes (4*(61*i)+k)
    ok && at' 0 == ch 2 && at' 1 == ch 1 && at' 2 == ch 0 && at' 3 == ch 3

/-- The rows that a surface which showed the frame before has missed, as the macOS backend
converts them. -/
private def converted (before after : Option Surface) (ops : Array PresentOp) : ByteArray :=
  match after with
  | some s => Mac.Surfaces.rows s (Mac.Surfaces.band s.w s.h (Mac.Surfaces.damage before s ops))
  | none => .empty

private def moving (fonts : LayoutFonts .default) (frames : Nat) (scene : String)
    (image : Image) (scale : Nat) (dx : Int) (pinch bgra : Bool) : IO Unit := do
  let p : Program Model Move Empty Unit := {
    init := ({scale},[])
    update := fun d m => (m.apply pinch d,[])
    scene := fun m => Window "Page" (page image m)}
  let cfg : Runtime.Config Move .default :=
    {context := {fonts,constraints := .tight ⟨Len.ofPx W,Len.ofPx H⟩},target := {w := W,h := H}}
  let (ready,startup) := Runtime.start p cfg
  unless startup.published && startup.errors.isEmpty do
    throw (IO.userError s!"{scene} startup failed")
  -- The validator accepts scroll samples only after the pointer enters.
  let (entered,arrival) := Runtime.step p ready
    (.native (.pointer {action := .enter,position := ⟨400,200⟩}))
  unless arrival.errors.isEmpty do throw (IO.userError s!"{scene} pointer entry failed")
  let mut state := entered
  for i in [:frames+1] do
    let sign : Int := if i/16%2 == 0 then 1 else -1
    let move : Move := ⟨dx*sign,24*sign⟩
    let expected := state.model.apply pinch move
    -- The macOS backend holds the old surface during the step. The other scenes do not.
    let before := if bgra then state.front.map (·.surface) else none
    let input := HostInput.native
      (.scroll {position := ⟨400,200⟩,delta := ⟨.ofPx move.dx,.ofPx move.dy⟩})
    let start ← IO.monoNanosNow
    let (next,out) := Runtime.step p state input
    let bytes := if bgra then converted before (next.front.map (·.surface)) out.present else .empty
    let stop ← IO.monoNanosNow
    let some front := next.front | throw (IO.userError s!"{scene} missing surface {i}")
    unless stop > start && out.published && out.errors.isEmpty && out.processed == [move] &&
        next.model == expected && Mac.Surfaces.changed out.present == front.surface.bounds &&
        matchesPage front.surface expected && (!bgra || matchesBgra front.surface bytes) do
      throw (IO.userError s!"{scene} scroll or pixel mismatch on frame {i}")
    state := next
    if i > 0 then IO.println s!"{scene},{i},{stop-start},0"

/-- Emit headerless scene,index,elapsed_ns,jitter_ns rows, numbered from one. Only the image of
the chosen scene is made. -/
def run (scene : String) (frames : Nat) : IO Unit := do
  let .ok font := Face.parse .default Driver.FontAsset.interRegular.bytes
    | throw (IO.userError "Missing benchmark font")
  let plain := scene == "S10.move" || scene == "S10.scroll" || scene == "S10.bgra"
  unless plain || scene == "S10.scale2" || scene == "S10.pinch" do
    throw (IO.userError s!"Unknown page scene {scene}")
  let (w,h) := if plain then (4200,2960) else (2100,1480)
  moving (.single font) frames scene (Image.ofFn w h pagePixel) (if plain then 1000 else 2000)
    (if scene == "S10.scroll" then 0 else 7) (scene == "S10.pinch") (scene == "S10.bgra")

end Tests.Bench.Page
