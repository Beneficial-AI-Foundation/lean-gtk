import LeanGtk.Widgets.Fast.Lazy
import Tests.Kit.Suite

/-! # LazyVStack work at viewport edges (Plan.md §4.7 V-11, §8.4 S2) -/

namespace Tests.Widgets.LazyWork
open LeanGtk LazyRows

private def paint (i : Nat) (_ : IRect) : DisplayList :=
  .roundedRect ⟨0,0,20,20⟩ 0 (.solid (.ofRgb (i+1).toUInt8 0 0))

private def sample (count : Nat) (height offset : Len) (rect : IRect)
    (indices : List Nat) : Bool := Id.run do
  let v : View Nat := LazyVStack count height ⟨320,480⟩ paint offset
  let some callback := v.one.props.draw | return false
  let .clip _ (.container rows) := callback rect .one .transparent | return false
  let l := Fast.layout count height offset rect .one
  let (_,w) := Fast.measured l paint
  return l.visible == indices && rows.length == indices.length &&
    w == ⟨indices.length,indices.length,2*indices.length+1⟩ &&
    rows.all (fun row => match row with
      | .clip (.rect _) (.container [.clip (.rect _) _]) => true
      | _ => false)

private def scene : Bool :=
  let rect : IRect := ⟨0,0,320,480⟩
  sample 100000 32 (.ofPx (50000*32)) rect (List.range' 50000 15) &&
    sample 100000 32 (.ofPx (50000*32+19)) rect (List.range' 50000 16) &&
    sample 100000 32 (.ofPx 9999999) rect (List.range' 99985 15)

private def edges : Bool :=
  let rect : IRect := ⟨1,2,5,6⟩
  sample 0 1 0 rect [] && sample 7 0 1 rect [1,2,3,4] &&
    sample 3 2 100 rect [1,2] && sample 100 3 0 {rect with y1 := 2} [] &&
    sample 100 3 0 {rect with y1 := 1} [] && sample 100 3 0 {rect with x1 := 1} [0,1]

private def clipping : Bool := Id.run do
  let .ok dst := Surface.new .default 7 8 | return false
  let l := Fast.layout 20 3 2 ⟨1,2,5,6⟩ .one
  let clip := GRegion.ofRect dst.bounds
  let actual := render (Fast.draw l paint) clip dst
  return actual.bytes == (render (l.eager paint) clip dst).bytes &&
    actual.get 0 2 == .transparent && actual.get 1 6 == .transparent &&
    actual.get 2 2 == .ofRgb 1 0 0 && actual.get 2 3 == .ofRgb 2 0 0

/-- S2's initial and shifted viewports, degenerate inputs, and oversize ink. -/
def suite : Suite where
  name := "widgets.lazyWork"
  run := do
    let a ← expect "S2 constructs 15 aligned or 16 offset rows" scene
    let b ← expect "empty, inverted, clamped and zero-pitch cases" edges
    let c ← expect "partial rows clip oversized ink with eager parity" clipping
    return a+b+c

end Tests.Widgets.LazyWork
