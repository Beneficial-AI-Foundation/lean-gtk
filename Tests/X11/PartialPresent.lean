import LeanGtk.Backend.X11.Session
import LeanGtk.App.Runtime
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Runtime damage through session PutImage requests (Plan.md §8.4 R-4, B-8) -/

namespace Tests.X11.PartialPresent

open LeanGtk LeanGtk.X11 LeanGtk.X11.Wire

private def app : Program Bool Bool Unit Bool where
  init := (false,[.app (),.app (),.app ()])
  update b _ := (b,[])
  onEffect _ b := some b
  scene b := Window "tile" (View.Image (Image.ofFn 3 2 fun x y =>
    .ofRgb (if b then 75 else 31) x.toUInt8 y.toUInt8))

private def dst : Present.Target := ⟨⟨8,none⟩,13,19,24,.bgrx⟩

private def matchesTile (s : Surface) (ops : Array PresentOp) : Bool := Id.run do
  let #[op] := ops | return false
  let .ok rs := Session.frameRequests .default dst 0 ops | return false
  let mut positions := #[]
  let mut bytes := ByteArray.empty
  for req in rs do
    let .ok packet := req.encode .default dst.caps | return false
    let .ok (.putImage 2 13 19 w 1 x y 0 24 pixels) :=
      GraphicsRequest.decode .default dst.caps packet | return false
    positions := positions.push (x,y,w)
    bytes := bytes ++ pixels
  return positions == #[(5,7,2),(7,7,1),(5,8,2),(7,8,1)] &&
    bytes == Surface.rectBytes .bgrx s ⟨5,7,8,9⟩ && op.bytes == bytes &&
    !(Session.frameRequests .default {dst with format := .xrgb} 0 ops).isOk &&
    !(Session.frameRequests .default dst Limits.default.eventQueue ops).isOk

private def full (s : Surface) (ops : Array PresentOp) : Bool := Id.run do
  let #[op] := ops | return false
  let t := {dst with caps := ⟨1024,none⟩}
  let .ok [.putImage 2 13 19 20 14 0 0 0 24 pixels] := Session.frameRequests .default t 0 ops
    | return false
  return op.rect == s.bounds && pixels == Surface.rectBytes .bgrx s s.bounds

private def exercise (cfg : Runtime.Config Bool .default) : Bool := Id.run do
  let (s,first) := Runtime.start app cfg
  let some initial := s.front | return false
  let (next,update) := Runtime.step app s (.effectDone 0 true)
  let some live := next.front | return false
  let (same,steady) := Runtime.step app next (.effectDone 1 true)
  let .ok [] := Session.frameRequests .default dst 0 steady.present | return false
  let (exposed,refresh) := Runtime.step app same (.native (.window .expose))
  let (_,discard) := Runtime.step app {exposed with front := none} (.effectDone 2 true)
  let (_,mapped) := Runtime.step app exposed (.native (.window .mapped))
  let (_,changed) := Runtime.step app {exposed with cfg.target.format := .xrgb} (.effectDone 2 true)
  let #[op] := changed.present | return false
  return full initial.surface first.present && live.surface != initial.surface &&
    matchesTile live.surface update.present && steady.published && steady.present.isEmpty &&
    full live.surface refresh.present && full live.surface discard.present &&
    full live.surface mapped.present && op.rect == live.surface.bounds && op.format == .xrgb &&
    op.bytes == Surface.rectBytes .xrgb live.surface live.surface.bounds

/-- Check partial, steady, exposed and discarded runtime fronts over X11. -/
def suite : Suite where
  name := "x11.partialPresent"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "runtime font" false
    return ← expect "runtime tile offsets, wire bytes, exposure and discard" (exercise {
      context := {fonts := .single face,constraints := .unbounded,origin := ⟨5,7⟩}
      target := {w := 20,h := 14,format := .bgrx}})

end Tests.X11.PartialPresent
