import LeanGtk.App.Animation
import LeanGtk.App.ControlState
import LeanGtk.App.Fast.Blit
import LeanGtk.App.Runtime
import LeanGtk.App.ScrollMotion
import LeanGtk.App.Snapshot
import LeanGtk.Graphics.Blur
import LeanGtk.Graphics.Bounds
import LeanGtk.Graphics.Checksum
import LeanGtk.Graphics.Clip
import LeanGtk.Graphics.Composite
import LeanGtk.Graphics.Coverage
import LeanGtk.Graphics.Cull
import LeanGtk.Graphics.Damage
import LeanGtk.Graphics.Deflate
import LeanGtk.Graphics.Denote
import LeanGtk.Graphics.DisplayList
import LeanGtk.Graphics.Fast.Bilinear
import LeanGtk.Graphics.Fast.Blend
import LeanGtk.Graphics.Fast.BlendRows
import LeanGtk.Graphics.Fast.Border
import LeanGtk.Graphics.Fast.DenseRow
import LeanGtk.Graphics.Fast.Fill
import LeanGtk.Graphics.Fast.Filters
import LeanGtk.Graphics.Fast.Flatten
import LeanGtk.Graphics.Fast.GridDraw
import LeanGtk.Graphics.Fast.Image
import LeanGtk.Graphics.Fast.ImageRow
import LeanGtk.Graphics.Fast.Inflate
import LeanGtk.Graphics.Fast.Layers
import LeanGtk.Graphics.Fast.Nearest
import LeanGtk.Graphics.Fast.Occlusion
import LeanGtk.Graphics.Fast.PageShift
import LeanGtk.Graphics.Fast.Paint
import LeanGtk.Graphics.Fast.Parallel
import LeanGtk.Graphics.Fast.PathInt
import LeanGtk.Graphics.Fast.PathIntRect
import LeanGtk.Graphics.Fast.PixelFormat
import LeanGtk.Graphics.Fast.Rounded
import LeanGtk.Graphics.Fast.RowBlocks
import LeanGtk.Graphics.Fast.RowReuse
import LeanGtk.Graphics.Fast.Scratch
import LeanGtk.Graphics.Fast.Scroll
import LeanGtk.Graphics.Fast.SmallSort
import LeanGtk.Graphics.Fast.Solid
import LeanGtk.Graphics.Fast.SolidRow
import LeanGtk.Graphics.Fast.Stroke
import LeanGtk.Graphics.Fast.Tiles
import LeanGtk.Graphics.Fast.Transfer
import LeanGtk.Graphics.Fast.Triple
import LeanGtk.Graphics.Fast.TripleCursor
import LeanGtk.Graphics.Fill
import LeanGtk.Graphics.FillLemmas
import LeanGtk.Graphics.Flatten
import LeanGtk.Graphics.FlattenClosed
import LeanGtk.Graphics.Fuel
import LeanGtk.Graphics.Image
import LeanGtk.Graphics.Inflate
import LeanGtk.Graphics.Mask
import LeanGtk.Graphics.Notation
import LeanGtk.Graphics.Opaque
import LeanGtk.Graphics.Paint
import LeanGtk.Graphics.Path
import LeanGtk.Graphics.PixelFormat
import LeanGtk.Graphics.Png.ChunkLemmas
import LeanGtk.Graphics.Png.Chunks
import LeanGtk.Graphics.Png.Decode
import LeanGtk.Graphics.Png.Encode
import LeanGtk.Graphics.Png.ParseLemmas
import LeanGtk.Graphics.Png.PixelLemmas
import LeanGtk.Graphics.Png.Pixels
import LeanGtk.Graphics.Png.RoundTrip
import LeanGtk.Graphics.Render
import LeanGtk.Graphics.RenderCounted
import LeanGtk.Graphics.Stroke
import LeanGtk.Graphics.StrokeLemmas
import LeanGtk.Graphics.Surface
import LeanGtk.Tree.Env
import LeanGtk.Tree.Fast.Arena
import LeanGtk.Tree.Fast.Columns
import LeanGtk.Tree.Fast.Cull
import LeanGtk.Tree.Fast.LayoutSession
import LeanGtk.Tree.Fast.LazyFonts
import LeanGtk.Tree.Fast.Moves
import LeanGtk.Tree.Fast.Paint
import LeanGtk.Tree.Fast.PaintFrame
import LeanGtk.Tree.Fast.PixelBuffer
import LeanGtk.Tree.Fast.Reconcile
import LeanGtk.Tree.Fast.Reflow
import LeanGtk.Tree.Fast.Spans
import LeanGtk.Tree.Fast.Update
import LeanGtk.Tree.KeyedCounted
import LeanGtk.Tree.PixelStore
import LeanGtk.Tree.Presentation
import LeanGtk.View.Animation
import LeanGtk.View.Basic
import LeanGtk.View.Binding
import LeanGtk.View.Builder
import LeanGtk.View.DragDrop
import LeanGtk.View.Environment
import LeanGtk.View.ForEach
import LeanGtk.View.Gesture
import LeanGtk.View.Macros
import LeanGtk.View.Map
import LeanGtk.View.Memo
import LeanGtk.View.Modifiers
import LeanGtk.View.Offset
import LeanGtk.View.Primitives
import LeanGtk.View.Stateful
import LeanGtk.View.Theme
import LeanGtk.View.Transition
import LeanGtk.Widgets.Alert
import LeanGtk.Widgets.Button
import LeanGtk.Widgets.Canvas
import LeanGtk.Widgets.ContentOverlay
import LeanGtk.Widgets.ControlState
import LeanGtk.Widgets.Disclosure
import LeanGtk.Widgets.Divider
import LeanGtk.Widgets.FileChooser
import LeanGtk.Widgets.FindBar
import LeanGtk.Widgets.Form
import LeanGtk.Widgets.Icon
import LeanGtk.Widgets.Image
import LeanGtk.Widgets.Layer
import LeanGtk.Widgets.Lazy
import LeanGtk.Widgets.List
import LeanGtk.Widgets.Menu
import LeanGtk.Widgets.MenuBar
import LeanGtk.Widgets.Navigation
import LeanGtk.Widgets.Picker
import LeanGtk.Widgets.PixelView
import LeanGtk.Widgets.Progress
import LeanGtk.Widgets.ScrollView
import LeanGtk.Widgets.Scrollbar
import LeanGtk.Widgets.SecureField
import LeanGtk.Widgets.Sheet
import LeanGtk.Widgets.Slider
import LeanGtk.Widgets.SplitView
import LeanGtk.Widgets.Stepper
import LeanGtk.Widgets.TabView
import LeanGtk.Widgets.Text
import LeanGtk.Widgets.TextEditor
import LeanGtk.Widgets.TextField
import LeanGtk.Widgets.TextSelection
import LeanGtk.Widgets.TileCache
import LeanGtk.Widgets.TiledCanvas
import LeanGtk.Widgets.Toggle
import LeanGtk.Widgets.Toolbar
import LeanGtk.Widgets.Tooltip
import LeanGtk.Widgets.WindowChrome
import LeanGtk.Widgets.WindowControls
import Tests.Kit.DeepCalls
import Tests.Kit.DeepControl
import Tests.Kit.Suite

/-! # Which compiled functions use stack for each round (Plan.md §4.1 S-4, §6.3, review/PLAN.md §7c)

The lists below are complete for their modules: `deepCalls%` reads them from the compiled declarations. A new
function that calls itself inside another call makes this suite fail until its bound is known. Then it gets a
line here and one in `docs/resource-bounds.md`. The suite also compares the loops with the plain recursions on
trees whose order and shape matter. -/

namespace Tests.Core.Recursion
open LeanGtk

/-- What bounds the stack of a function. -/
private inductive Bound where
  /-- The tree was checked, or each level is checked before the function descends into it. -/
  | levels
  /-- Compiled code runs a loop with the same result instead (`@[csimp]`). -/
  | replaced
  /-- It occurs in statements and proofs only. -/
  | statement
  /-- A hash table updates the bucket of one key, one call for each earlier key of the same bucket. The table has
  at most one key for each node of an accepted tree. -/
  | bucket
  /-- One call for each band of a parallel frame, `parallel_bands_bounded`. -/
  | bands
  /-- Row 7c.rec.image of the plan decides it. Nothing is claimed here. -/
  | later
  deriving Repr

private def compare (area : String) (found : List String) (known : List (String × Bound)) : IO Nat := do
  let names := known.map (·.1)
  let mut bad := 0
  for f in found do
    unless names.contains f do bad := bad + (← expect s!"{area}: {f} uses stack for each round" false)
  for f in names do
    unless found.contains f do bad := bad + (← expect s!"{area}: {f} is a loop now, or gone" false)
  return bad + (← expect s!"{area}: something was read" (!found.isEmpty))

/-- The reader finds each planted kind, and no loop. -/
private def control : IO Nat := do
  let (count,found) := deepCalls% [Tests.Kit.DeepControl]
  return (← expect "planted functions" (found == ["Tests.Kit.DeepControl.Tree.count",
      "Tests.Kit.DeepControl.Tree.countAll","Tests.Kit.DeepControl.adds","Tests.Kit.DeepControl.sums"])) +
    (← expect "planted loops were read" (count > 6))

private def view : List (String × Bound) := [
  ("LocalState.visit",.levels),("Node.mapMessages",.replaced),("Node.overridesAt",.statement),
  ("Node.propagate",.replaced),("OutlineGroup.visit",.replaced),("Walk.fold",.replaced)]

private def frame : List (String × Bound) := [
  ("IncrementalPaint.sameDraw",.levels),("IncrementalPaint.sameList",.levels),("IncrementalPaint.visit",.levels),
  ("Keyed.atPathCounted",.statement),("Keyed.collect",.levels),("Keyed.resolve",.levels),
  ("Keyed.scanCounted",.statement),("LaidOut.buildPaint",.levels),("LaidOut.matchesTree",.levels),
  ("LaidOut.project",.levels),("Lifecycle.gather",.levels),("Lifecycle.history",.statement),
  ("Lifecycle.roster",.bucket),("LocalState.descend",.levels),("MeasuredTree.attach",.levels),
  ("MeasuredTree.prepare",.levels),("Node.check",.levels),("Node.count",.statement),("Node.cut",.statement),
  ("Node.mixed",.statement),("Node.overridesAt",.statement),("Node.propagate",.replaced),
  ("PaintedTree.compile",.levels),("PaintedTree.prepare",.levels),("Reconcile.atPath",.levels),
  ("Retained.buildAt",.levels),("Retained.count",.statement),("Retained.shape",.levels),
  ("Runtime.needsCapture",.levels),("ScrollMotion.install",.levels),("Spans.layered",.levels),("Spans.run",.levels),
  ("Transactions.collect",.levels),("Transactions.presented",.statement),("Transitions.entering",.levels),
  ("Transitions.scan",.levels),("TreeArena.pack",.levels),("WindowAnimation.Controls.stage",.bucket)]

private def raster : List (String × Bound) := [
  ("Clip.bounds",.levels),("Clip.cov",.levels),("Damage.nested",.levels),("Damage.same",.levels),
  ("Damage.sameChildren",.levels),("Damage.siblings",.levels),("Deflate.Ref.rev",.later),
  ("Deflate.deflateStoredFrom",.later),("DisplayList.Bounds.atMap",.levels),
  ("DisplayList.Bounds.children",.levels),("DisplayList.checkChildren",.levels),
  ("DisplayList.checkClip",.levels),("DisplayList.checkNode",.levels),("DisplayList.cull",.levels),
  ("DisplayList.cullChildren",.levels),("DisplayList.depth",.statement),("DisplayList.eval",.levels),
  ("DisplayList.evalChildren",.levels),("DisplayList.nodes",.statement),("Inflate.blocksW",.later),
  ("Inflate.codesW",.later),("Inflate.decodeGoW",.later),("Inflate.readLengthsW",.later),
  ("Occlusion.select?",.levels),("Parallel.bands",.bands),("Parallel.run",.levels),("Parallel.start",.bands),
  ("Raster.Coverage.natSum",.statement),("Raster.FillProof.psum",.statement),
  ("Raster.SmallSort.before",.statement),("Raster.SmallSort.behind",.statement),
  ("RenderWork.clipNodes",.statement),("RenderWork.measure",.statement),
  ("RenderWork.measureChildren",.statement),("RenderWork.visit",.statement),
  ("RenderWork.visitChildren",.statement),("instDecidableEqClip.decEq",.levels)]

private def leaf (label : String) (n : Nat) : Node Nat :=
  {kind := .text, props := {label}, handlers := {onTap := some n}}

/-- A tree with different numbers of children, so that a wrong order or a lost child shows. -/
private def bush : Nat → Nat → Node Nat
  | 0,k => leaf s!"{k}" k
  | d+1,k => {kind := .vstack, key := some (.int k), handlers := {onTap := some k}
              props := {label := s!"{d}-{k}", environment := if k % 2 = 0 then #[("k",.int k)] else #[]}
              children := (Array.range (k % 4)).map fun i => bush d (3 * k + i + 1)}

private def texts : Nat → Node Nat → List String
  | 0,_ => []
  | d+1,n => s!"{n.props.label} {repr n.handlers.onTap} {repr n.key}" :: n.children.toList.flatMap (texts d)

private def contexts : Nat → EnvTree → List String
  | 0,_ => []
  | d+1,t => s!"{repr t.here.bindings}" :: t.children.toList.flatMap (contexts d)

-- The recursions again, because compiled code of the library uses the loops.
private def mapped (f : Nat → Nat) : Nat → Node Nat → Node Nat
  | 0,n => n
  | d+1,n => {n with handlers := n.handlers.mapMessages f, children := n.children.map (mapped f d)}

private def spread : Nat → Env → Node Nat → EnvTree
  | 0,e,_ => ⟨e,#[]⟩
  | d+1,e,n => ⟨e.enter n.props,n.children.map (spread d (e.enter n.props))⟩

private def outline : Nat → Nat → OutlineNode Nat
  | 0,k => {value := k}
  | d+1,k => {value := k, children := (Array.range (k % 4)).map fun i => outline d (3 * k + i + 1)}

-- An entry that divides by five is closed.
private def visible : Nat → Nat → OutlineNode Nat → List (Nat × Nat)
  | 0,_,_ => []
  | fuel+1,depth,n => (n.value,depth) ::
    if n.value % 5 = 0 then [] else n.children.toList.flatMap (visible fuel (depth + 1))

private def loops : IO Nat := do
  let mut bad := 0
  for k in [0,1,2,3,7,11] do
    let n := bush 5 k
    bad := bad + (← expect s!"mapped messages {k}"
      (texts 9 (n.mapMessages (· * 2)) == texts 9 (mapped (· * 2) 9 n)))
    bad := bad + (← expect s!"environments {k}"
      (contexts 9 (n.propagate ⟨[("root",.unit)]⟩) == contexts 9 (spread 9 ⟨[("root",.unit)]⟩ n)))
    let roots := #[outline 4 k,outline 3 (k + 1)]
    let rows := OutlineGroup.rows (μ := Nat) roots id toString (fun x => ⟨x % 5 != 0,fun _ => x⟩) id
    let shown := roots.toList.flatMap (visible 9 0)
    bad := bad + (← expect s!"outline {k}" (rows.toList.map (·.key) == shown.map fun x => some (.int x.1)))
  return bad + (← expect "the trees differ" (texts 9 (bush 5 7) != texts 9 (bush 5 11) &&
    (texts 9 (bush 5 7)).length > 20))

/-- A dashed line has all its edges after the rounds that the stroker allows. Half of them are not enough, so the
check can fail. -/
private def rounds : IO Nat := do
  let pen := Raster.Stroke.Pen.make (Raster.Stroke.userToSub Aff.id) (1/2) {}
  let mut bad := 0
  for (name,dash,offset) in [("even",#[3,2],0),("odd",#[1,2,5],-7),("dots",#[0,4],0),("late",#[2,9,1,1],12)] do
    let some (arr,per,ph) := Raster.Stroke.dashSetup {dash, dashOffset := offset} |
      return ← expect s!"dash pattern {name}" false
    let points := #[(⟨0,0⟩,false),(⟨9000,300⟩,false),(⟨9000,300⟩,true),(⟨40,7000⟩,false)]
    let segs := Raster.Stroke.mkSegs pen .pen points
    let st := Raster.Stroke.dashStartGo arr ph arr.size 0 0
    let walk (n : Nat) := Raster.Stroke.dashLoop {cap := .round} 0 pen segs arr n {idx := st.1, rem := st.2} #[]
    let most := segs.size + Raster.Stroke.dashEstimate arr per segs + 1
    bad := bad + (← expect s!"dash pattern {name}, all rounds"
      ((walk most).size > 20 && (walk most).size == (walk (4 * most)).size))
    bad := bad + (← expect s!"dash pattern {name}, half the rounds" ((walk (most / 2)).size < (walk most).size))
  return bad

/-- Functions that use stack, and the loops that replaced some of them. -/
def suite : Suite where
  name := "core.recursion"
  run := do
    return (← control) + (← loops) + (← rounds) +
      (← compare "view" (deepCalls% [LeanGtk.View,LeanGtk.Widgets,LeanGtk.Tree.Env,LeanGtk.Core.Fold,
        LeanGtk.Core.Walk]).2 view) +
      (← compare "frame" (deepCalls% [LeanGtk.Tree,LeanGtk.App.Runtime,LeanGtk.App.ScrollMotion,
        LeanGtk.App.Animation,LeanGtk.App.ControlState,LeanGtk.App.Snapshot]).2 frame) +
      (← compare "raster" (deepCalls% [LeanGtk.Graphics,LeanGtk.App.Fast.Blit]).2 raster)

end Tests.Core.Recursion
