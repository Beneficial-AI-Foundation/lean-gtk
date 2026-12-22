import LeanGtk.Graphics.Fast.BlendRows
import Tests.Kit.Suite

/-! # Clipped source-over rows (Plan.md §4.3 R-6, §4.12 P-1, §8.4)

Run the compiled suite with LEAN_ABORT_ON_NONLINEAR=1 to detect any
copy-on-write after the destination has been marked.
-/

namespace Tests.Graphics.FastBlendRows
open LeanGtk

-- Deliberately include channels above alpha so that a transparent source
-- must still clamp the destination inside the clip.
private def raw (w h : Nat) : Surface :=
  let f := fun i : Nat => (i*97+183).toUInt8
  ⟨w,h,Buf.build (4*w*h) f,(Buf.build_spec _ f).1⟩

private def source (p : Px) : Rgba :=
  match (p.1 + p.2) % 3 with
  | 0 => .transparent
  | 1 => .ofRgb 70 200 31
  | _ => .ofStraight ⟨201,25,160,(p.1.toNat*23+p.2.toNat*47).toUInt8⟩

@[noinline] private def marked (s : Surface) : Surface :=
  ⟨s.w,s.h,s.bytes.markLinear,s.size_eq⟩

@[noinline] private def compare (s : Surface) (clip : IRegion) : Bool :=
  let expected := s.mapRegion clip fun p d => over₈ (source p) d
  let actual := Blend.rows (marked s) clip source
  actual.w == expected.w && actual.h == expected.h && actual.bytes == expected.bytes

private def transparent (s : Surface) : Bool :=
  let clip : IRegion := .ofRect ⟨1,0,2,1⟩
  let actual := Blend.rows (marked s) clip (fun _ => .transparent)
  actual.bytes == (s.set 1 0 (s.get 1 0)).bytes && actual.bytes != s.bytes

/-- Exercise single pixels, clipped and overlapping spans, and multiple full rows. -/
def suite : Suite where
  name := "Graphics.FastBlendRows"
  run := do
    let s := raw 17 5
    let clip : IRegion := ⟨[⟨-8,0,9,4⟩,⟨3,2,13,7⟩,⟨15,-3,20,5⟩]⟩
    let mut n ← expect "clip holes and overlaps" (compare s clip)
    n := n + (← expect "transparent source canonicalizes one raw pixel" (transparent s))
    n := n + (← expect "empty surface and clips"
      (compare (raw 0 3) clip && compare (raw 7 0) clip && compare s ⟨[]⟩ &&
        compare s (.ofRect ⟨1,3,0,0⟩) && compare s (.ofRect ⟨22,3,40,6⟩)))
    n := n + (← expect "last pixel" (compare s (.ofRect ⟨16,4,17,5⟩)))
    let wide := raw 1027 16
    return n + (← expect "linear multi-row destination" (compare wide (.ofRect wide.bounds)))

end Tests.Graphics.FastBlendRows
