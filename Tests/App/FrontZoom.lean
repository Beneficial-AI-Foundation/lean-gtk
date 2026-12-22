import LeanGtk.App.Fast.Blit
import Tests.Kit.Suite

/-! # Previous 3× front and scaler dispatch (Plan.md §4.12 P-1, P-3, §8.4 R-NES-8) -/

namespace Tests.App.FrontZoom
open LeanGtk LeanGtk.Presentation

private def view (img : Image) (a b : IRect) (m : Aff) (filter : ImageFilter := .nearest) :
    DisplayList :=
  .clip (.rect a) (.container [.clip (.rect b) (.container [.transform m (.image img filter)])])

private def full : IRect := ⟨0,0,6,3⟩
private def zoom : Aff := ⟨3,0,0,3,1/2,1/2⟩
private def target : Target := {w := 6, h := 3, background := .ofRgb 8 9 10}
private def pixels : Image :=
  Image.ofFn 2 1 fun x _ => if x == 0 then .ofRgb 1 2 3 else .ofRgb 4 5 6

private def hit : Bool := Id.run do
  let d := view pixels full full zoom
  let some s := blit? .default target d | return false
  let old : Front := ⟨target,d,s.val,s.property⟩
  let lim := {Limits.default with side := 6}
  let some img := source? lim old | return false
  let some r := blit3With? lim (Image.Fast.scaleNearest lim 3)
    (by intro i; rw [Image.Fast.scaleNearest_eq]) target d | return false
  return img.val == pixels && r.val == old.surface &&
    (source? {lim with side := 5} old).isNone

private def refused (t : Target) (d : DisplayList) (lim := Limits.default) : Bool :=
  (source? lim ⟨t,d,fresh t d,rfl⟩).isNone &&
    (blit3With? lim (Image.scaleNearest lim 3) (fun _ => rfl) t d).isNone

private def shape : Bool :=
  let crop := {full with x0 := 1}
  let d := view pixels full full zoom
  let alpha := Image.ofFn 2 1 fun x _ => if x == 1 then .transparent else .ofRgb 1 2 3
  [view pixels crop full zoom, view pixels full crop zoom,
   view pixels full full {zoom with e := 0}, view pixels full full {zoom with c := 1},
   view pixels full full zoom .bilinear, view alpha full full zoom, .container [d,d]].all
    fun other => refused target other

private def dimensions : Bool :=
  let t := {target with h := 6, w := 3}
  let r : IRect := ⟨0,0,3,6⟩
  let tall := Image.ofFn 1 2 fun _ _ => .ofRgb 1 2 3
  refused t (view tall r r zoom) {Limits.default with side := 5} &&
    refused t (view pixels r r zoom) &&
    refused target (view (Image.ofFn 2 2 fun _ _ => .ofRgb 1 2 3) full full zoom) &&
    refused target (view (Image.ofFn 1 1 fun _ _ => .ofRgb 1 2 3) full full zoom)

/-- Verify hits, refusal under changed limits and shape checks on both paths. -/
def suite : Suite where
  name := "app.frontZoom"
  run := do
    let mut n ← expect "recover previous 3× source and dispatch verified scaler" hit
    n := n + (← expect "reject clips, affine changes, filter, alpha and siblings" shape)
    n := n + (← expect "both dimensions and height limit" dimensions)
    return n

end Tests.App.FrontZoom
