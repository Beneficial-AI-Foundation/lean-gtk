import LeanGtk.Layout.Target
import LeanGtk.Layout.Stack
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Minimum interactive frame tests (Plan.md §4.5 L-9) -/

namespace Tests.Layout.Target

open LeanGtk Tests.Kit

private def icon : LayoutNode := .leaf {natural := ⟨7,10⟩} (some 6)

private def exact : Bool := Id.run do
  let c := Constraints.tight ⟨24,24⟩
  let .ok p := Target.place icon {} c | return false
  let some child := p.box.children[0]? | return false
  let .ok rtl := Target.place icon {rtl := true} c {horizontal := .leading} | return false
  return p.calls == 2 && p.diagnostics.isEmpty && p.box.size == ⟨24,24⟩ &&
    child.origin == ⟨8.5,7⟩ && child.box.size == ⟨7,10⟩ && p.box.baseline == some 13 &&
    rtl.box.children.map Placed.origin == #[⟨17,7⟩]

private def pressure : Bool := Id.run do
  let short : Len := 24 - Len.mk 1
  let w := Constraints.loose ⟨short,100⟩
  let h := Constraints.tight ⟨100,short⟩
  let .error ew := Target.place icon {} w | return false
  let .error eh := Target.place icon {} h | return false
  let b := layout (icon.minimumTarget) {} w
  let .error impossible := Target.check w b | return false
  let .error small := Target.check .unbounded b | return false
  let .error outside := Target.check (.tight ⟨30,30⟩) b | return false
  return ew == Target.incompatible && eh == Target.incompatible &&
    b.w == short && b.h == 24 && decide (w.Fits b.size) &&
    impossible == Target.incompatible && small == Target.undersized && outside == Target.outside

private def composition : Bool := Id.run do
  let row := LayoutNode.hstack [icon.minimumTarget,icon.minimumTarget] 2
  let s := row.intrinsic {}
  let b := layout row {} (.loose ⟨50,24⟩)
  let .ok pass := Target.place (icon.offset ⟨20,0⟩) {} .unbounded | return false
  return s.minimum == ⟨50,24⟩ && s.natural == ⟨50,24⟩ && !b.overflow &&
    b.children.map Placed.frame == #[⟨0,0,24,24⟩,⟨26,0,50,24⟩] &&
    pass.diagnostics.length == 1 && pass.box.size == ⟨24,24⟩

private def trial (args : Int × Int × Int × Int) : Bool := Id.run do
  let (w,h,x,y) := args
  let c := Constraints.loose ⟨⟨w⟩,⟨h⟩⟩
  let n := LayoutNode.leaf {natural := ⟨⟨x⟩,⟨y⟩⟩}
  match Target.place n {} c with
  | .ok p =>
    return w ≥ 1536 && h ≥ 1536 && p.box.w.units == min w (max x 1536) &&
      p.box.h.units == min h (max y 1536) && (Target.check c p.box).isOk
  | .error err => return (w < 1536 || h < 1536) && err == Target.incompatible

/-- Check actual placement, parent pressure, diagnostic preservation and subpixel limits. -/
def suite : Suite where
  name := "layout.target"
  run := do
    let mut n := 0
    n := n + (← expect "24 px target, baseline and RTL leading visual child" exact)
    n := n + (← expect "one subpixel short, impossible and defective measurements" pressure)
    n := n + (← expect "stack reserves targets and existing diagnostics survive" composition)
    n := n + (← checkWith "target geometry against 1536-subpixel cutoff"
      (do return (← Gen.intRange 1500 1800, ← Gen.intRange 1500 1800,
        ← Gen.intRange 0 2200, ← Gen.intRange 0 2200))
      (fun _ => []) trial 1024)
    return n

end Tests.Layout.Target
