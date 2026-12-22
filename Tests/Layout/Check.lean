import LeanGtk.Layout.Check
import LeanGtk.Layout.Mirror
import LeanGtk.Layout.Snap
import Tests.Kit.Prop
import Tests.Kit.Suite

/-!
# Random measured layout trees (Plan.md §4.5 L-1–L-4, L-12, §9)

Each trial includes both linear axes, a checked multi-track grid, and nested
containers. The outer seed selects a replayable per-tree seed. The test compares
the checked driver output with independently computed frame positions and uses
deliberately malformed output to exercise the failure paths.
-/

namespace Tests.Layout.Check

open LeanGtk LeanGtk.LayoutCheck Tests.Kit

private structure Sample where
  node : LayoutNode
  schema : Schema

private def build (n : LayoutNode) (children : List Sample) (kind : Kind := .ordinary) : Sample :=
  ⟨n,.node kind (children.map Sample.schema)⟩

private def len (maxUnits : Nat) : Gen Len := do
  return ⟨← Gen.nat maxUnits⟩

private def signed (bound : Nat) : Gen Len := do
  return ⟨← Gen.int bound⟩

private def leaf : Gen Sample := do
  let lo : Size := ⟨← len 200,← len 300⟩
  let w ← len 1400
  let h ← len 1300
  let base ← if ← Gen.bool then do pure (some (← len 1500)) else pure none
  let weight ← Gen.nat 4
  let priority ← Gen.int 3
  if (← Gen.nat 5) == 0 then
    return build (.spacer lo weight) []
  return build (.leaf {minimum := lo,natural := ⟨lo.w+w,lo.h+h⟩,flex := weight,priority} base) []

private def alignment : Gen Alignment := do
  let a : HorizontalAlignment := match ← Gen.nat 2 with
    | 0 => .leading | 1 => .trailing | _ => .center
  let b : VerticalAlignment := match ← Gen.nat 3 with
    | 0 => .top | 1 => .bottom | 2 => .baseline | _ => .center
  return ⟨a,b⟩

private def decorate (s : Sample) : Gen Sample := do
  let x ← signed 220
  let y ← signed 220
  let a ← alignment
  match ← Gen.nat 8 with
  | 0 => return build (s.node.insets ⟨x,y,y,x⟩ (.uniform y) {leading := x}) [s]
  | 1 => return build (s.node.frame (some (← len 2000)) none 0 y .natural .infinity a) [s]
  | 2 => return build (s.node.offset ⟨x,y⟩) [s]
  | 3 => return build (s.node.aspectRatio (if ← Gen.bool then 3/2 else 1/3) a) [s]
  | 4 =>
    let d ← leaf
    return build (s.node.overlay d.node a (← Gen.bool)) [s,d]
  | 5 =>
    let d ← leaf
    return build (s.node.background d.node a (← Gen.bool)) [d,s]
  | 6 =>
    let d ← leaf
    return build (.zstack [d.node,s.node] a) [d,s]
  | 7 => return build (s.node.alignmentGuide (fun b => b.baselineGuide + y)) [s]
  | _ => return s

private def line (rtl : Bool) (axis : StackAxis) (kids : List Sample) : Gen Sample := do
  let a ← alignment
  let gap ← signed 192
  let ns := kids.map Sample.node
  match axis with
  | .horizontal =>
    return build (.hstack ns gap a.vertical) kids
      (.stack ⟨.horizontal,gap,{vertical := a.vertical},rtl⟩)
  | .vertical =>
    return build (.vstack ns gap a.horizontal) kids
      (.stack ⟨.vertical,gap,{horizontal := a.horizontal},rtl⟩)

private def track : Gen GridTrack := do
  match ← Gen.nat 3 with
  | 0 => return .fixed (← len 600)
  | 1 => return .auto
  | _ => return .fraction (← Gen.natRange 1 5)

private def gridSample (rtl : Bool) (child : Sample) : Gen (Option Sample) := do
  let cols := #[← track,← track,← track]
  let rows := #[← track,← track]
  let cells : Array GridCell := if ← Gen.bool then
    #[⟨0,0,1,2⟩,⟨1,0,2,1⟩,⟨1,1,1,1⟩,⟨2,1,1,1⟩]
  else #[⟨0,1,3,1⟩,⟨2,0,1,1⟩,⟨1,0,1,1⟩,⟨0,0,1,1⟩]
  let .ok g := Grid.checked cols rows cells (← len 256) (← len 256) | return none
  let kids := [child,← leaf,← decorate (← leaf),← leaf]
  let .ok node := g.node (kids.map Sample.node) | return none
  return some (build node kids (.grid {g with rtl}))

private def constraints : Gen Constraints := do
  let w ← len 4200
  let h ← len 4500
  match ← Gen.nat 6 with
  | 0 => return .unbounded
  | 1 => return .tight ⟨w,h⟩
  | 2 => return .tight ⟨0,h⟩
  | 3 => return .loose ⟨w,0⟩
  | 4 => return (Constraints.checked w 0 .infinity (.finite h)).toOption.getD .unbounded
  | 5 => return (Constraints.checked 0 h (.finite w) .infinity).toOption.getD .unbounded
  | _ => return .loose ⟨w,h⟩

private def sample : Gen (Option (Sample × LayoutEnv × Constraints)) := do
  let rtl ← Gen.bool
  let horizontal ← Gen.bool
  let kids ← Gen.listOf 4 (do decorate (← leaf))
  let inner ← line rtl (if horizontal then .vertical else .horizontal) kids
  let some g ← gridSample rtl (← decorate inner) | return none
  let siblings ← Gen.listOf 3 (do decorate (← leaf))
  let main := if ← Gen.bool then g :: siblings else siblings ++ [g]
  let outer ← line rtl (if horizontal then .horizontal else .vertical) main
  let root ← decorate outer
  return some (root, {rtl, textScale := if ← Gen.bool then 1 else 5/4}, ← constraints)

/-- Reconstruct each physical start from preceding measured lengths, with no calls to
the stack allocator or its distance functions. -/
private def positions (s : LinearStack) (b : Box) : Bool := Id.run do
  let mut pos : Int := 0
  for p in b.children do
    let x := p.origin.x.units
    let y := p.origin.y.units
    let w := p.box.w.units
    let h := p.box.h.units
    match s.axis with
    | .horizontal =>
      if (if s.rtl then b.w.units-x-w else x) != pos then return false
      pos := pos+w
    | .vertical =>
      if y != pos then return false
      pos := pos+h
    pos := pos + max 0 s.spacing.units
  return true

private def extra (schema : Schema) (b : Box) (o : Point) (d : DeviceBox) (s : Scale) : Bool :=
  match schema with
  | .node kind marks =>
    let structural := match kind with
      | .ordinary => true
      | .stack line => positions line b
      | .grid _ => !b.overflow
    let ms := marks.toArray
    structural && d.frame == s.snapRectAt o b.bounds && d.children.size == b.children.size &&
      b.children.attach.zipIdx.all fun (p,i) =>
        match ms[i]?,d.children[i]? with
        | some m,some child => extra m p.val.box (o+p.val.origin) child s
        | _,_ => false
termination_by sizeOf b
decreasing_by
  have h := Array.sizeOf_lt_of_mem p.property
  cases b
  rcases p with ⟨⟨origin,child⟩,hc⟩
  simp at *
  omega

private def checkSeed (seed : UInt64) : Bool := Id.run do
  let some (tree,e,c) := Gen.sample sample seed.toNat | return false
  let p := layoutPass tree.node e c
  let scale : Scale := if e.rtl then ⟨5/4,by decide +kernel⟩ else ⟨3/2,by decide +kernel⟩
  let d := p.box.snap scale
  return LayoutCheck.pass tree.node e tree.schema c p && extra tree.schema p.box ⟨0,0⟩ d scale

private def broken : Bool := Id.run do
  let c := Constraints.tight ⟨5,2⟩
  let a := Box.leaf .unbounded ⟨2,2⟩
  let b : Box := {size := ⟨5,2⟩, children := #[⟨⟨0,0⟩,a⟩,⟨⟨3,0⟩,a⟩]}
  let s : LinearStack := {axis := .horizontal,spacing := 1}
  let overlap : Box := {b with children := b.children.setIfInBounds 1 ⟨⟨1,0⟩,a⟩}
  let out : Box := {b with overflow := true, clip := true, children := #[⟨⟨4,0⟩,a⟩]}
  let xs : Array Intrinsics := #[{natural := a.size,flex := 1},{natural := a.size}]
  let bad : Box := {b with size := ⟨4,2⟩}
  let .ok g := Grid.checked #[.fixed 2,.fixed 2] #[.fixed 2] #[⟨0,0,1,1⟩,⟨1,0,1,1⟩] 1 0
    | return false
  return size c b && !size c bad && stackOrder s b && !stackOrder s overlap &&
    stackFill s xs c b && !stackFill s xs c bad && grid g xs c b && !grid g xs c overlap &&
    !containment [] out && containment [⟨out.bounds,⟨4,0,6,2⟩⟩] out &&
    !containment [⟨out.bounds,⟨3,0,5,2⟩⟩] out &&
    !containment [⟨out.bounds,⟨4,0,6,2⟩⟩] {out with overflow := false}

/-- Exercise rejection paths and 10,000 deterministic mixed trees under the ordinary driver. -/
def suite : Suite where
  name := "layout.check"
  run := do
    let defects ← expect "detect corrupted size, missing diagnostic, order, fill and spanning" broken
    let generated ← checkWith "10,000 mixed layout trees against layout laws" Gen.uint64
      (fun _ => []) checkSeed 10000
    return defects + generated

end Tests.Layout.Check
