import LeanGtk.Widgets.Lazy
import Tests.Kit.Suite

/-! # Virtual viewport rendering and construction (Plan.md §4.7 V-11) -/

namespace Tests.Widgets.Lazy
open LeanGtk

-- Overdraw the entire target to expose missing row and cell clips.
private def paint (i : Nat) (_ : IRect) : DisplayList :=
  .roundedRect ⟨0,0,16,16⟩ 0 (.solid (.ofRgb (i+1).toUInt8 0 0))

private def parity : Bool := Id.run do
  let .ok dst := Surface.new .default 10 9 | return false
  let damage := GRegion.ofRect dst.bounds
  for cols in [1,3] do
    for offset in [0,1,2,3,4,8,1000] do
      let l : LazyRows.Layout := {
        frame := ⟨1,1,9,7⟩,count := 11,pitch := 2,offset,columns := cols}
      let a := render (l.draw paint) damage dst
      if a.bytes != (render (l.eager paint) damage dst).bytes then return false
      if a.get 0 0 != .transparent || a.get 9 6 != .transparent then return false
      if cols == 3 && offset == 1 then
        if a.get 1 1 != .ofRgb 1 0 0 || a.get 3 2 != .ofRgb 5 0 0 ||
            a.get 1 6 != .ofRgb 10 0 0 || a.get 8 6 != .transparent then return false
  return true

private def views : Bool := Id.run do
  let frame : IRect := ⟨0,0,8,6⟩
  let l : LazyRows.Layout := {frame,count := 1000000000,pitch := 3,offset := 300000001}
  if l.visible != [100000000,100000001,100000002] ||
      !{l with count := 0}.visible.isEmpty || !{l with frame.y1 := 0}.visible.isEmpty then
    return false
  let list : View Nat := LazyVStack l.count 3 ⟨8,6⟩ paint 300000001
  let grid : View Nat := LazyGrid 5 3 3 ⟨8,6⟩ paint
  let some listDraw := list.one.props.draw | return false
  let some gridDraw := grid.one.props.draw | return false
  let .clip _ (.container rows) := listDraw frame .one .transparent | return false
  let .clip _ (.container [_,.clip _ (.container cells)]) :=
    gridDraw frame .one .transparent | return false
  return rows.length == 3 && cells.length == 2

/-- Test actual view callbacks, partial rows, deep scroll and oversized ink. -/
def suite : Suite where
  name := "widgets.lazy"
  run := do
    let a ← expect "deep scroll and partial last grid row" views
    let b ← expect "virtual viewport matches eager pixels" parity
    return a+b

end Tests.Widgets.Lazy
