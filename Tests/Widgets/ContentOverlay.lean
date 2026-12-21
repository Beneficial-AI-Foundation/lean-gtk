import LeanGtk.Widgets.ContentOverlay
import LeanGtk.Graphics.Denote
import LeanGtk.View.Modifiers
import Tests.Kit.Suite

/-! # Page annotation placement and hit testing (Plan.md §4.2 G-2, R-PDF-3) -/

namespace Tests.Widgets.ContentOverlay
open LeanGtk LeanGtk.ContentOverlay

private def red := Rgba.ofRgb 220 0 0
private def green := Rgba.ofRgb 0 200 0
private def blue := Rgba.ofRgb 0 0 210

private def note (id : Nat) (anchor : Pt) : Mark :=
  .note ⟨id,anchor,⟨2,2⟩,.roundedRect ⟨-1,-1,4,4⟩ 0 (.solid blue)⟩

private def marks : List Mark :=
  [.bands [⟨1,0,3,1⟩,⟨1,1,4,2⟩] red,
   .highlight ⟨2,1,4,2⟩ green,
   .ink (.line ⟨2,3⟩ ⟨5,3⟩) 1 red,
   note 1 ⟨5,0⟩, note 2 ⟨6,0⟩]

private def pixels : Bool := Id.run do
  let p : Placement := ⟨⟨-2,2⟩,2,⟨1,2,13,10⟩⟩
  let d := p.draw marks
  let atPx := fun x y => d.denote (x,y) .transparent
  return atPx 0 2 == .transparent && atPx 1 2 == red && atPx 3 4 == green &&
    atPx 5 7 == red && atPx 7 2 == .transparent && atPx 8 2 == blue &&
    atPx 12 2 == blue && atPx 13 2 == .transparent &&
    p.noteAt marks ⟨9,3⟩ == some 1 && p.noteAt marks ⟨10,3⟩ == some 2 &&
    p.noteAt marks ⟨13,3⟩ == none && p.noteAt marks ⟨10,6⟩ == none

private def alignment : Bool := Id.run do
  let l : TiledCanvas.Layout := {
    page := 0, content := ⟨20.25,4⟩, viewport := ⟨5.5,10⟩, offset := ⟨100,0⟩}
  let .ok (s,_) := TiledCanvas.start .default 4096 l | return false
  let p := placement s ⟨40,10,100,60⟩
  let v := (TiledCanvas s id).overlay (ContentOverlay s marks)
  if v.one.children.size != 2 || p.origin != ⟨26,10⟩ || p.clip != ⟨40,10,46,14⟩ then
    return false
  let .ok (s,_) := s.update {l with zoom := 5/4, scale := (Scale.ofRat? (3/2)).getD .one}
    | return false
  let q := placement s ⟨20,3,60,30⟩
  let x : Pt := ⟨23/7,4/9⟩
  return q.density == 15/8 && q.toContent (q.toScreen x) == x &&
    q.toScreen (q.toContent x) == x

/-- Check clipping, layering, ink, note hits, zoom and page-edge snapping. -/
def suite : Suite where
  name := "widgets.contentOverlay"
  run := do
    let a ← expect "page marks, ink, frontmost note and clipping" pixels
    let b ← expect "trailing edge alignment and exact fractional zoom" alignment
    return a+b

end Tests.Widgets.ContentOverlay
