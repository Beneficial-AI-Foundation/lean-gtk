import LeanGtk.Event.HitTest
import LeanGtk.Tree.Paint
import LeanGtk.View.Builder
import LeanGtk.View.Primitives
import LeanGtk.View.Modifiers
import Tests.Kit.Suite

/-! # Pointer targets and presented paint order (Plan.md §4.6 H-1) -/

namespace Tests.Event.HitTest

open LeanGtk

private abbrev Tree := LaidOut Nat .default

private def sample (fonts : LayoutFonts .default) : Bool := Id.run do
  let red := Image.ofFn 6 5 (fun _ _ => .ofRgb 200 0 0)
  let blue := Image.ofFn 6 5 (fun _ _ => .ofRgb 0 0 200)
  let clear := Image.ofFn 6 5 (fun _ _ => .transparent)
  let view : View Nat := (ZStack do
    View.Image red |>.onTap 1
    View.Image blue |>.onTap 2
    View.Image red |>.onTap 3 |>.hidden
    View.Image red |>.onTap 4 |>.opacity 0
    View.Image clear |>.onTap 5 |>.disabled
    View.Image clear)
    |>.clipped |>.onTap 0
  let .ok layout := (build view.one).toLayout fonts | return false
  let .ok out := layout.place .unbounded ⟨1,1⟩ (some ⟨2,1,7,5⟩) | return false
  let .ok paint := out.root.paint | return false
  let .ok dst := Surface.new .default 9 8 | return false
  let bitmap := paint.render (.ofRect dst.bounds) dst
  let some target := hitTest out.root ⟨2,1⟩ | return false
  let some top := paint.locate [1] | return false
  let some back := hitTest out.root ⟨2,1⟩ (fun r => r.handlers.onTap == some 1) | return false
  return target.handlers.onTap == some 2 && top.root.id == target.id &&
    target.path.map (·.id) == [out.root.id, target.id] && back.handlers.onTap == some 1 &&
    bitmap.get 2 1 == .ofRgb 0 0 200 && bitmap.get 1 1 == .transparent &&
    (hitTest out.root ⟨1,1⟩).isNone && (hitTest out.root ⟨7,2⟩).isNone &&
    (hitTest out.root ⟨6,5⟩).isNone && (hitTest out.root ⟨6,4⟩).isSome

-- The child's presentation changes independently of its retained identity.
private def layer (x : Len) (tag : Nat) (children : Array Tree := #[]) : Tree :=
  let n : Node Nat :=
    { kind := .custom "layer", handlers.onTap := some tag, key := some (Storable.encode tag) }
  let source := build n
  { source, env := {}, style := {}, origin := ⟨x,0⟩, box := {size := ⟨8,8⟩}
    paragraph := none, textOrigin := ⟨0,0⟩, clip := none, children }

private def tap (t : Tree) (x : Len) : Option Nat :=
  (hitTest t ⟨x,1⟩).bind (·.handlers.onTap)

private def frames : Bool :=
  let child := layer 6 3
  let parent := layer 0 2 #[child]
  let root := layer 4 1 #[parent]
  let clipped := { root with box.clip := true }
  let moving := { parent with children := #[{ child with origin := ⟨10,0⟩ }] }
  let disabled := { parent with style.disabled := true }
  let hidden := { parent with style.hidden := true }
  let masked := { parent with clip := some .empty }
  tap root 6 == some 3 && tap root 12 == some 3 && tap clipped 12 == none &&
    tap clipped 11 == some 3 && tap moving 6 == some 2 && tap moving 10 == some 3 &&
    tap moving 18 == none && tap disabled 6 == none && tap hidden 6 == none &&
    tap masked 6 == none

/-- Compare targeting with rendered pixels and with independently moved children. -/
def suite : Suite where
  name := "event.hitTest"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "hit test font" false
    let a ← expect "paint order, inherited clip, route and eligibility" (sample (.single face))
    let b ← expect "presentation, overflow and all ancestors" frames
    return a + b

end Tests.Event.HitTest
