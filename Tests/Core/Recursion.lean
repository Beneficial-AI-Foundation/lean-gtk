import LeanGtk.App.Animation
import LeanGtk.App.ControlState
import LeanGtk.App.Runtime
import LeanGtk.App.ScrollMotion
import LeanGtk.App.Snapshot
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
import LeanGtk.Tree.Env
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

/-- Functions that use stack, and the loops that replaced some of them. -/
def suite : Suite where
  name := "core.recursion"
  run := do
    return (← control) + (← loops) +
      (← compare "view" (deepCalls% [LeanGtk.View,LeanGtk.Widgets,LeanGtk.Tree.Env,LeanGtk.Core.Fold,
        LeanGtk.Core.Walk]).2 view) +
      (← compare "frame" (deepCalls% [LeanGtk.Tree,LeanGtk.App.Runtime,LeanGtk.App.ScrollMotion,
        LeanGtk.App.Animation,LeanGtk.App.ControlState,LeanGtk.App.Snapshot]).2 frame)

end Tests.Core.Recursion
