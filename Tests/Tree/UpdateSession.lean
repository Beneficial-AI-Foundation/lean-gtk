import LeanGtk.App.Fast.Update
import LeanGtk.View.Primitives
import LeanGtk.View.Modifiers
import LeanGtk.View.Builder
import Tests.Kit.Suite

/-! # Repeated frames and keyed changes in an application (Plan.md §4.7 V-6, §8.4 P-3) -/

namespace Tests.Tree.UpdateSession
open LeanGtk LeanGtk.Snapshot

private abbrev Cfg := Context Limits.default

private def program : Program Nat Nat Nat Unit where
  init := (0,[])
  update key _ := (key,[.app key])
  scene n := Window (toString n) (VStack do
    (Button "Top" n).id "top"
    if n == 0 then
      (Button "A" 1).id "a"
      (Button "B" 2).id "b"
      (Button "C" 3).id "c"
    else if n == 1 then
      (Button "C" 3).id "c"
      (Button "D" 4).id "d"
      (Button "A" 5).id "a"
    else
      (Button "A" 6).id "a"
      (Button "B" 7).id "a")

private def updates (cfg : Cfg) : Bool := Id.run do
  let .ok (a,start) := Incremental.step cfg program (.cold none) ⟨0,[]⟩ | return false
  let edited := {a.tree with
    children := a.tree.children.modify 1 fun x => {x with state := .string "live"}}
  let .ok (_,dirty) := Incremental.step cfg program (.dirty start.cache (some edited)) ⟨0,[]⟩
    | return false
  unless dirty.cache.paint.val.hit do return false
  let .ok (b,moved) := Incremental.step cfg program (.clean dirty.cache) ⟨1,[]⟩ | return false
  let .planned (some batch) _ := moved.change | return false
  let some top := moved.cache.paint.val.children[0]? | return false
  let some child := b.tree.locate [3] | return false
  unless top.hit && child.state == .string "live" && child.handlers.onTap == some 5 &&
      batch.moves.length == 1 && batch.remove == [.string "b"] &&
      batch.insertions == [.string "d"] do return false
  let .ok (c,hit) := Incremental.step cfg program (.clean moved.cache) ⟨1,[.app 9]⟩
    | return false
  let .unchanged _ := hit.change | return false
  let [.app 9] := c.commands | return false
  let .ok (d,dup) := Incremental.step cfg program (.clean hit.cache) ⟨2,[]⟩ | return false
  let .planned none _ := dup.change | return false
  return d.warnings.size == 1 && b.title == "1"

private def traceKeys := #[0,0,0,0,1,1,1,1,0,0]

private def pixels (cfg : Cfg) : Bool := Id.run do
  let .ok dst := Surface.new .default 100 180 | return false
  let clip := GRegion.ofRect ⟨16,0,24,180⟩
  let mut prior : Incremental.Prior cfg program := .cold none
  let mut old := none
  for k in traceKeys ++ #[2,2,0] do
    let b : Batch Nat Nat Nat := ⟨k,[]⟩
    let .ok (f,u) := Incremental.step cfg program prior b | return false
    let .ok ref := buildWith keyed cfg program old b | return false
    let localCommands (f : Frame Nat Nat Nat Limits.default) :=
      { IncrementalPaint.localOf f.painted with own := [f.displayList] }
    unless (localCommands f).same (localCommands ref) do return false
    let out := render f.displayList clip dst
    if out.bytes == dst.bytes || out.bytes != (render ref.displayList clip dst).bytes then
      return false
    prior := .clean u.cache
    old := some ref.tree
  return true

private def context : IO Cfg := do
  let data ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
  let .ok face := Face.parse .default data | throw (.userError "invalid fixture font")
  return {fonts := .single face, constraints := .unbounded}

/-- Run either snapshot pipeline over identical ten-frame cycles. -/
private def exercise (cfg : Cfg) (candidate : Bool) (cycles : Nat) : IO Nat := do
  let mut prior : Incremental.Prior cfg program := .cold none
  let mut old := none
  let mut count := 0
  for _ in [:cycles] do
    for k in traceKeys do
      let b : Batch Nat Nat Nat := ⟨k,[]⟩
      if candidate then
        let .ok (f,u) := Incremental.step cfg program prior b | throw (.userError "session")
        prior := .clean u.cache
        count := count + f.tree.children.size
      else
        let .ok f := buildWith keyed cfg program old b | throw (.userError "reference")
        old := some f.tree
        count := count + f.tree.children.size
  return count

/-- Time ten application updates per cycle with font setup outside the clock.
Pass false for Snapshot.buildWith keyed and true for the retained session. -/
def probe (candidate : Bool) (cycles : Nat) : IO Nat := do
  let cfg ← context
  let start ← IO.monoNanosNow
  let count ← exercise cfg candidate cycles
  let stop ← IO.monoNanosNow
  unless count == 40 * cycles do throw (.userError "unexpected child count")
  return stop - start

/-- Compare visual output and check the batch, effects and invalidation behavior. -/
def suite : Suite where
  name := "tree.updateSession"
  run := do
    let cfg ← context
    let n ← expect "dirty state, move, new handlers, clean commands, duplicate fallback" (updates cfg)
    return n + (← expect "keyed and repeated frames match full rendering" (pixels cfg))

end Tests.Tree.UpdateSession
