import LeanGtk.Layout.Scroll
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Static scroll geometry and drag tests (Plan.md §4.5 L-10) -/

namespace Tests.Layout.Scroll

open LeanGtk LeanGtk.Scroll Tests.Kit

private def resize : Bool := Id.run do
  let box := Box.leaf (.tight ⟨100,50⟩) ⟨20,30⟩
  let content : Size := ⟨80,250⟩
  let h := Axis.horizontal content box.size
  let a := Axis.vertical content box.size
  let s := (a.atOffset 180).move 40
  let t := s.resize ⟨220,50⟩
  return h.clamp 14 == 0 && s.offset == 200 && t.offset == 170 &&
    (t.resize ⟨220,20⟩).offset == 170 && (t.resize ⟨220,250⟩).offset == 0 &&
    (s.move (-250)).offset == 0

private def propertyCheck (values : Int × Int × Int × Int × Int) : Bool := Id.run do
  let (c,v,t,p,q) := values
  let b : Bar := {axis := ⟨⟨c⟩,⟨v⟩⟩, track := ⟨t⟩}
  let x : Len := ⟨min p q⟩
  let y : Len := ⟨max p q⟩
  return decide (0 ≤ b.position x ∧ b.position x ≤ b.position y ∧
    b.position y + b.thumb ≤ b.length ∧ 0 ≤ b.offsetAt x ∧
    b.offsetAt x ≤ b.offsetAt y ∧ b.offsetAt y ≤ b.axis.maxOffset) &&
    b.position x == b.position (b.axis.clamp x)

/-- Exact scaled positions, independent geometry changes, saturation and degeneracies. -/
def suite : Suite where
  name := "layout.scroll"
  run := do
    let mut fails := 0
    fails := fails + (← expect "scroll and resize both extents of a constrained viewport" resize)
    let b : Bar := ⟨⟨400,100⟩,80,12⟩
    fails := fails + (← expect "quarter thumb and exact midpoint drag"
      (b.thumb == 20 && b.position 150 == 30 && b.offsetAt 30 == 150 &&
       b.position 500 == 60 && b.offsetAt 61 == 300 && b.offsetAt (-7) == 0))
    let short : Bar := {b with track := 8}
    let noneVisible : Bar := {b with track := 0}
    let fits : Bar := {b with axis := ⟨4,10⟩}
    fails := fails + (← expect "zero travel and minimum longer than track"
      (short.thumb == 8 && short.position 100 == 0 && short.offsetAt 9 == 0 &&
       noneVisible.thumb == 0 && noneVisible.position 200 == 0 &&
       fits.thumb == 80 && fits.offsetAt 5 == 0))
    let sub : Bar := {axis := ⟨⟨8⟩,⟨1⟩⟩, track := ⟨4⟩}
    fails := fails + (← expect "subpixel floor and exact far end"
      (sub.thumb == ⟨1⟩ && sub.position ⟨3⟩ == ⟨1⟩ && sub.offsetAt ⟨1⟩ == ⟨2⟩ &&
       sub.position ⟨7⟩ == ⟨3⟩ && sub.offsetAt ⟨3⟩ == ⟨7⟩))
    fails := fails + (← checkWith "monotone thumb and drag stay within bounds"
      (do return (← Gen.intRange 0 100000, ← Gen.intRange 0 50000, ← Gen.intRange 0 10000,
        ← Gen.intRange (-1000) 80000, ← Gen.intRange (-1000) 80000))
      (fun _ => []) propertyCheck 1024)
    return fails

end Tests.Layout.Scroll
