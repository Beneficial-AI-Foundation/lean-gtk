import LeanGtk.Layout.Box
import Tests.Kit.Suite
import Tests.Kit.Prop

/-! # Constraint projection and child containment (Plan.md §4.5 L-1, L-2, L-14) -/

namespace Tests.Layout.Constraints

open LeanGtk Tests.Kit

private def mixed : Bool := Id.run do
  let .ok c := Constraints.checked 2 3 (.finite 8) .infinity | return false
  let huge : Len := ⟨2^100⟩
  return c.constrain ⟨10, huge⟩ == ⟨8, huge⟩ &&
    c.constrain ⟨⟨127⟩, 0⟩ == ⟨2, 3⟩ &&
    c.loosen.constrain ⟨⟨127⟩, 0⟩ == ⟨⟨127⟩, 0⟩

private def children : Bool := Id.run do
  let a := Box.leaf .unbounded ⟨2,3⟩ (some (-1))
  let b : Box := {size := ⟨4,3⟩, baseline := some 5, clip := true,
                  children := #[⟨⟨0,0⟩,a⟩,⟨⟨2,0⟩,a⟩]}
  let fit := b.constrain .unbounded
  let small := b.constrain (.loose ⟨⟨255⟩,3⟩)
  let some p := small.children[1]? | return false
  let large := small.constrain (.tight ⟨5,5⟩)
  return fit.childrenFit && fit.firstOverflow == none && !fit.overflow &&
    !small.childrenFit && small.firstOverflow == some 1 && small.overflow && small.clip &&
    p.frame == ⟨2,0,4,3⟩ && p.box.baseline == some 0 && small.baseline == some 3 &&
    large.childrenFit && large.overflow

/-- Dynamic validation, logical units, placement, baseline clamping and projection laws. -/
def suite : Suite where
  name := "layout.constraints"
  run := do
    let mut fails := 0
    fails := fails + (← expect "reject negative minima and inverted intervals"
      (!(Constraints.checked (-1) 0 .infinity .infinity).isOk &&
       !(Constraints.checked 0 4 .infinity (.finite 3)).isOk &&
       !(Constraints.checked 2 0 (.finite 1) .infinity).isOk))
    fails := fails + (← expect "finite width and unbounded height" mixed)
    fails := fails + (← expect "tight projection normalizes negative dimensions"
      ((Constraints.tight ⟨-1,7⟩).constrain ⟨8,9⟩ == ⟨0,7⟩))
    fails := fails + (← expect "exact fit and one-unit overflow with clipping" children)
    fails := fails + (← checkWith "loose projection in logical subpixels"
      (do return (← Gen.intRange (-512) 1024, ← Gen.intRange (-512) 1024))
      (fun _ => []) (fun (x,y) =>
        let c := Constraints.loose ⟨5,9⟩
        let s := c.constrain ⟨⟨x⟩,⟨y⟩⟩
        decide (c.Fits s) && c.constrain s == s &&
          s.w.units == max 0 (min 320 x) && s.h.units == max 0 (min 576 y)) 128)
    return fails

end Tests.Layout.Constraints
