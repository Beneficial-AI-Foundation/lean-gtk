import LeanGtk.App.Fast.Scroll
import Tests.Kit.Suite

/-! # Snapshot scroll presentation with retained tiles (Plan.md §8.4 R-7, P-1, P-3) -/

namespace Tests.App.ScrollFrame

open LeanGtk LeanGtk.Presentation

private def target : Target :=
  {w := 24,h := 20,background := .ofStraight ⟨40,30,60,100⟩}

private def page (i : Nat) (img : Image) (off : Int) : DisplayList :=
  let x : Int := 2 + 11*(i%2 : Nat)
  let y : Int := 14*(i/2 : Nat)-off
  .clip (.rect ⟨x,y,x+9,y+12⟩) (.transform ⟨3/2,0,0,3/2,x,y⟩ (.image img .nearest))

private def pages (seed : Nat) : Program Int Int Empty Unit :=
  let images := (Array.range 4).map fun i => Image.ofFn 6 8 fun x y =>
    .ofStraight ⟨(seed+30*i).toUInt8,(20*x).toUInt8,(30*y).toUInt8,157⟩
  {init := (3,[]), update := fun delta off => (off+delta,[])
   scene := fun off => Window "Pages" (.emit {
     kind := .custom "Four pages"
     props := {minimum := ⟨24,20⟩, clipped := true
               draw := some fun _ _ _ =>
                 .container (images.mapIdx fun i img => page i img off).toList}})}

private abbrev Snap := Snapshot.Frame Int Int Empty Limits.default

private def agrees (t : Target) (b : Front) (f : Snap) : Bool :=
  match scrollPresent t (some b) f, present t (some b) f with
  | .ok a,.ok ref => a.front.surface == ref.front.surface && a.ops.size == ref.ops.size &&
    (a.ops.zip ref.ops).all fun (x,y) =>
      x.rect == y.rect && x.format == y.format && x.bytes == y.bytes
  | .error a,.error b => a == b
  | _,_ => false

-- The two-pixel shift cuts the first four-pixel tile but keeps the second.
-- Reverse the scroll without recapturing either tile.
private def retained (a b c : Front) : Bool := Id.run do
  let some up := pageScroll? b.target a b.displayList | return false
  let some down := pageScroll? c.target b c.displayList | return false
  have hp : a.surface.Premul := by
    rw [a.correct]
    exact render_premul _ _ (Image.ofFn_premul _ _ _)
  let some first := Tiles.capture a.surface hp 4 (by decide) (1,0) | return false
  let some second := Tiles.capture a.surface hp 4 (by decide) (1,1) | return false
  let start := ScrollTiles.ofCache (((Tiles.Cache.empty _ _ 2).insert first).insert second)
  let shifted := start.retain b up
  let back := shifted.retain c down
  return up.dy == -2 && down.dy == 2 && shifted.cache.entries.length == 1 &&
    shifted.read 5 0 == none && shifted.read 5 2 == some (b.surface.get 5 2) &&
    shifted.read 5 5 == some (a.surface.get 5 7) && shifted.read 5 6 == none &&
    back.offset == 0 && back.read 5 1 == none && back.read 5 4 == some (c.surface.get 5 4)

private def exercise (fonts : LayoutFonts .default) : Bool := Id.run do
  let cfg : Snapshot.Context .default := {fonts,constraints := .tight ⟨24,20⟩}
  let program := pages 12
  let .ok a := Snapshot.run cfg program none 3 [] | return false
  let .ok b := Snapshot.run cfg program (some a.tree) 3 [2] | return false
  let .ok changed := Snapshot.run cfg (pages 13) (some a.tree) 3 [2] | return false
  let .ok first := scrollPresent target none a | return false
  let prev := some first.front
  if (reuseChoice target prev b).isSome then return false
  let some chosen := scrollChoice target prev b | return false
  let .ok moved := scrollPresent target prev b | return false
  let .ok back := scrollPresent target (some moved.front) a | return false
  let #[op] := moved.ops | return false
  let forced := {target with force := true}
  return chosen.val == moved.front.surface && moved.front.surface != first.front.surface &&
    op.rect == ⟨2,0,22,20⟩ &&
    op.bytes == Surface.rectBytes .rgba moved.front.surface op.rect && back.front.surface == first.front.surface &&
    retained first.front moved.front back.front && agrees target first.front b &&
    agrees target moved.front a && (scrollChoice target prev changed).isNone &&
    agrees target first.front changed && (pageScroll? forced first.front b.displayList).isNone &&
    agrees forced first.front b && agrees {target with w := Limits.default.side+1} first.front b

/-- Exercise the actual presentation selector, tile retention and fallback. -/
def suite : Suite where
  name := "app.scrollFrame"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "page font" false
    return ← expect "prepared scroll, reverse, tile hits, clipped eviction and fallback"
      (exercise (.single face))

end Tests.App.ScrollFrame
