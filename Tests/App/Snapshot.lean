import LeanGtk.App.Snapshot
import LeanGtk.View.Primitives
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers
import Tests.Kit.Suite

/-! # Ordered batches and exactly one final view (Plan.md §4.7 V-5) -/

namespace Tests.App.Snapshot

open LeanGtk

private abbrev Cfg := LeanGtk.Snapshot.Context Limits.default

private def digits : Program Nat Nat Nat Unit where
  init := (0,[])
  update digit n := (10*n+digit,[.app n,.app digit])
  scene n := Window (toString n) (if n = 1 then
    .emit {kind := .text, props := {environment := #[(EnvKey.textScale.name,.unit)]}}
    else Button (toString n) n)

private def batch (cfg : Cfg) : Bool := Id.run do
  let .error _ := LeanGtk.Snapshot.run cfg digits none 0 [1] | return false
  let .ok f := LeanGtk.Snapshot.run cfg digits none 0 [1,2,3] | return false
  let [.app 0,.app 1,.app 1,.app 2,.app 12,.app 3] := f.commands | return false
  let .ok dst := Surface.new .default 80 40 | return false
  let clip := GRegion.ofRect dst.bounds
  let pixels := render f.displayList clip dst
  return f.model == 123 && f.title == "123" && f.tree.props.label == "123" &&
    f.layout.root.source.handlers.onTap == some 123 && f.layout.root.matchesTree f.tree &&
    f.painted.root.id == f.tree.id && pixels.bytes == (f.painted.render clip dst).bytes &&
    pixels.bytes != dst.bytes

private def row (id : Nat) : View (LocalMsg Nat) :=
  (stateful "counter" (0 : Nat) fun n set => Button (toString n) (set (n+1))).id id

private def rows : Program Nat (LocalMsg Nat) Nat Unit where
  init := (0,[])
  update m n := match m with
    | .app digit => (10*n+digit,[.app digit])
    | _ => (999,[.quit])
  scene n := Window (toString n) (VStack do
    if n = 0 then
      row 1
      row 2
    else
      row 2
      row 1)

private def moved (cfg : Cfg) : Bool := Id.run do
  let .ok a := LeanGtk.Snapshot.runLocal cfg rows none 0 [] | return false
  let some first := a.tree.locate [0,0] | return false
  let some tap := first.handlers.onTap | return false
  let .ok b := LeanGtk.Snapshot.runLocal cfg rows (some a.tree) a.model [.app 4,tap,.app 2]
    | return false
  let [.app 4,.app 2] := b.commands | return false
  let some child := b.layout.root.locate [1,0] | return false
  let some paint := b.painted.locate [1,0] | return false
  let .error _ := LeanGtk.Snapshot.runLocal cfg rows none 0 [tap] | return false
  return b.model == 42 && b.title == "42" && child.id == first.id &&
    child.source.props.label == "1" && paint.root.id == first.id && b.warnings.isEmpty

/-- Skip a malformed intermediate scene and carry a local write through a keyed move. -/
def suite : Suite where
  name := "app.snapshot"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "snapshot font" false
    let cfg : Cfg := {fonts := .single face,constraints := .unbounded}
    let a ← expect "only final model builds, command order and pixels" (batch cfg)
    let b ← expect "local writes and application messages in one batch" (moved cfg)
    return a+b

end Tests.App.Snapshot
