import LeanGtk.Graphics.Fast.Stroke
import Tests.Kit.Suite

/-! # Stroke centre lines and outlines (Plan.md §4.2 G-5, §4.12 P-1, §8.4) -/

namespace Tests.Graphics.FastPath
open LeanGtk LeanGtk.Raster

private def flags : Bool :=
  let a : FPt := ⟨-1, 2⟩
  let b : FPt := ⟨0, 2⟩
  let pre := #[(a, false)]
  FastStroke.cubicPts 2 a a b b pre == #[(a, false), (b, true), (b, false)] &&
    FastStroke.cubicPts 3 a a a a pre == #[(a, false), (a, true), (a, true), (a, false)]

private def agrees (n : Nat) (a b c d : FPt) : Bool :=
  let pre := #[(a, false), (b, true)]
  FastStroke.cubicPts n a b c d pre == Stroke.cubicPts n a b c d n 1 pre

private def counts : Bool := Id.run do
  for n in [0, 1, 2, 3, 4, 7, 31, 128, 511, 512, 513] do
    unless agrees n ⟨-9, 121⟩ ⟨17, -127⟩ ⟨-103, 49⟩ ⟨81, -1⟩ do return false
  let a : FPt := ⟨1073741824, -1073741824⟩
  let b : FPt := ⟨-1073741824, 1073741824⟩
  return agrees 512 a b a b && agrees 512 a ⟨1073741825, 0⟩ b a

private def outline (cfg : Config) (t : Aff) (style : StrokeStyle) : Bool :=
  let q := ((Path.empty.moveTo ⟨-3, 2⟩).quadTo ⟨3, 8⟩ ⟨6, -1⟩).close
  let p := ((q.moveTo ⟨0, 5⟩).lineTo ⟨3, 4⟩).cubicTo ⟨2, 9⟩ ⟨7, -8⟩ ⟨8, 1⟩
  let es := FastStroke.strokePath cfg t style p
  !es.isEmpty && es == Stroke.strokePath cfg t style p

/-- Check integer stepping and end-to-end outlines under several dash policies. -/
def suite : Suite where
  name := "Graphics.FastPath"
  run := do
    let mut n ← expect "negative tie, horizontal and repeated smooth samples" flags
    n := n + (← expect "complete point arrays at guard boundaries" counts)
    n := n + (← expect "hairline, closed quadratic and open cubic"
      (outline {} Aff.id { width := 0, cap := .square, join := .bevel }))
    let style : StrokeStyle := { cap := .round, join := .round, dash := #[3], dashOffset := -1 }
    n := n + (← expect "odd dash array and anisotropic transform"
      (outline {} (Aff.scale (-3/2) (7/3)) style))
    n := n + (← expect "dash budget fallback" (outline { maxDashSteps := 0 } Aff.id style))
    return n

end Tests.Graphics.FastPath
