import LeanGtk.Widgets.TiledCanvas
import LeanGtk.Graphics.Denote
import Tests.Kit.Suite

/-! # Zoomed page requests and device pixels (Plan.md §1.4 R-PDF-1/2) -/

namespace Tests.Widgets.TiledCanvas
open LeanGtk LeanGtk.TiledCanvas

private def page : LeanGtk.TiledCanvas.Layout :=
  {page := 3, content := ⟨513,1⟩, viewport := ⟨2,1⟩, offset := ⟨511,0⟩}

private def red := Rgba.ofRgb 240 0 0
private def blue := Rgba.ofRgb 0 0 240
private def gray := Rgba.ofRgb 192 192 192

private def seam : Bool := Id.run do
  let .ok (s,[left,right]) := start .default 2052 page | return false
  if left.request.width != 512 || right.request.width != 1 then return false
  let frame : IRect := ⟨10,3,15,7⟩
  let paint := fun (d : DisplayList) x => d.denote (x,3) .transparent
  let d := s.painter gray frame
  if paint d 10 != gray || paint d 11 != gray || paint d 9 != .transparent ||
      paint d 12 != .transparent then return false
  let .ok (s,[]) := s.receive right (Image.ofFn 1 1 fun _ _ => blue) | return false
  let d := s.painter gray frame
  if paint d 10 != gray || paint d 11 != blue then return false
  let pixels := Image.ofFn 512 1 fun x _ => if x == 511 then red else blue
  let .ok (s,[]) := s.receive left pixels | return false
  let .ok (s,[]) := s.receive left pixels | return false
  let d := s.painter gray frame
  return paint d 9 == .transparent && paint d 10 == red && paint d 11 == blue &&
    paint d 12 == .transparent

private def navigation : Bool := Id.run do
  let l := {page with content := ⟨1024,1024⟩, viewport := ⟨512,512⟩, offset := ⟨0,0⟩}
  let .ok (s,[first]) := start .default (4*512*512) l | return false
  let v := (LeanGtk.TiledCanvas s id).one
  let some adjust := v.handlers.onAdjust | return false
  let some d := adjust (.wheel ⟨512,512⟩) | return false
  if (adjust (.wheel ⟨-1,-1⟩)).isSome then return false
  let .ok (s,[second]) := s.update (s.layout.pan d) | return false
  if second.request.key != ⟨3,1,1⟩ || s.cache.pending != [second.request] then return false
  let .ok (s,[]) := s.receive first (Image.ofFn 1 1 fun _ _ => red) | return false
  let .ok (s,[third]) := s.update (s.layout.zoomAt 2 ⟨0,0⟩) | return false
  if s.layout.offset != ⟨1024,1024⟩ || third.request.key != ⟨3,2,2⟩ ||
      third.density != 2 || third.request.generation == first.request.generation then return false
  let .ok (s,[]) := s.receive second (Image.ofFn 1 1 fun _ _ => red) | return false
  let .ok (s,[retry]) := (s.cancel third).update s.layout | return false
  return retry.request.serial != third.request.serial && s.cache.entries.isEmpty &&
    (l.zoomAt 2 ⟨10,20⟩).offset == ⟨10,20⟩

private def limits : Bool := Id.run do
  let .error _ := start .default 2051 page | return false
  let .error _ := start .default 2052 {page with zoom := 0} | return false
  let .error (.limitExceeded .eventQueue 2 1) :=
    start {Limits.default with eventQueue := 1} 2052 page | return false
  let .ok (_,[]) := start .default 0 {page with viewport := ⟨0,1⟩} | return false
  let huge := {page with
    content := ⟨10000000,10000000⟩, zoom := 1024,
    offset := ⟨1000000000,1000000000⟩, scale := (Scale.ofRat? (3/2)).getD .one}
  let .ok (_,[j]) := start .default (4*512*512) huge | return false
  return j.density == 1536 && j.request.key == ⟨3,2929687,2929687⟩

/-- Requests, clipping, asynchronous arrivals, navigation and viewport budgets. -/
def suite : Suite where
  name := "widgets.tiledCanvas"
  run := do
    let a ← expect "page placeholder and tile seam after out-of-order delivery" seam
    let b ← expect "pan, zoom, retry and obsolete results" navigation
    let c ← expect "large page, fractional scale and limits" limits
    return a+b+c

end Tests.Widgets.TiledCanvas
