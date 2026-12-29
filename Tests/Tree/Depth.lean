import LeanGtk.App.Runtime
import LeanGtk.App.Windows
import LeanGtk.Event.HitTest
import LeanGtk.View.Transition
import Tests.Kit.Suite

/-! # Trees at and beyond the limits (Plan.md §4.1 S-4, review/PLAN.md §7c)

Every stage gets a tree with one level less than its limit, one at the limit and one beyond it, deep ones and
wide ones. The first two must pass and the third must fail with the exact error, so a check that is missing,
off by one or always refuses is found. The deep trees that would end a small stack are in `core.stress`. -/

namespace Tests.Tree.Depth
open LeanGtk

private def levels (n : Nat) : Limits := {Limits.default with treeDepth := n}
private def count (n : Nat) : Limits := {Limits.default with nodes := n}

/-- `d` views inside each other. The innermost one takes input. -/
private def tower (kind : NodeKind) (d : Nat) (props : NodeProps := {}) : Node Nat :=
  let leaf : Node Nat := {kind := .spacer, props := {minimum := ⟨20,20⟩}, handlers := {onTap := some 1}}
  (List.range (d-1)).foldl (fun n _ =>
    let children := match kind with
      | .overlay | .background => #[n,{kind := .spacer}]
      | _ => #[n]
    {kind, props, children}) leaf

/-- A root with `n-1` leaves. -/
private def row (n : Nat) : Node Nat :=
  {kind := .zstack, children := Array.ofFn (n := n-1) fun _ => {kind := .spacer, props := {minimum := ⟨20,20⟩}}}

private def tooDeep (n : Nat) : Error := .limitExceeded .treeDepth (n+1) n
private def tooMany (n : Nat) : Error := .limitExceeded .nodes (n+1) n

private def failure {α : Type} : Result α → Option Error
  | .ok _ => none
  | .error e => some e

/-- One less, the limit and one more. Much more has the same error as one more. -/
private def edges (name : String) (limit : Nat) (error : Error) (run : Nat → Option Error) : IO Nat := do
  return (← expect s!"{name}, one less" (run (limit-1) == none)) +
    (← expect s!"{name}, at the limit" (run limit == none)) +
    (← expect s!"{name}, one more" (run (limit+1) == some error)) +
    (← expect s!"{name}, many more" (run (20*limit) == some error))

private def declared : IO Nat := do
  return (← edges "declared levels" 8 (tooDeep 8) fun d => failure ((tower .vstack d).validate (levels 8))) +
    (← edges "declared nodes" 50 (tooMany 50) fun n => failure ((row n).validate (count 50))) +
    (← expect "what is cut off does not change the answer"
      (failure (((tower .vstack 90).cut 8).validate (levels 8)) == some (tooDeep 8) &&
        Nested.depth ((tower .vstack 90).cut 8) == 9 && Nested.depth ((tower .vstack 5).cut 8) == 5))

/-- `d` local states inside each other, each in the body of the one before. -/
private def nested : Nat → View (LocalMsg Nat)
  | 0 => .emit {kind := .spacer}
  | d+1 => stateful "level" d fun (_ : Nat) _ => nested d

private def expanded : IO Nat := do
  let render (lim : Limits) (v : View (LocalMsg Nat)) := Snapshot.stateful lim none v
  let shape (d : Nat) := match render (levels 8) (nested (d-1)) with
    | .ok r => if Nested.depth r == d then none else some (.invalidArgument "wrong shape")
    | .error e => some e
  let wide (n : Nat) : View (LocalMsg Nat) := stateful "wide" (0 : Nat) fun _ _ =>
    ((List.range (n-1)).forM fun _ => ViewM.emit {kind := .spacer} : ViewM (LocalMsg Nat) PUnit)
  -- An edit of the innermost state keeps the shape.
  let edited : Result Bool := do
    let r ← render (levels 8) (nested 7)
    let some t := r.locate (List.replicate 6 0) | throw (.notFound "state")
    let next ← LocalState.write r t.id (Storable.encode (41 : Nat))
    return Nested.depth next == 8 && Nested.nodes next == 8
  return (← edges "levels of local state" 8 (tooDeep 8) shape) +
    (← edges "nodes of local state" 50 (tooMany 50) fun n => failure (render (count 50) (wide n))) +
    (← expect "an edit keeps the levels" (edited.toOption == some true))

private def reconciled : IO Nat := do
  let old := [none,some (build (tower .vstack 2)),some (build (tower .vstack 8)),some (build (row 30))]
  let mut bad := 0
  for prior in old do
    bad := bad + (← edges "reconciled levels" 8 (tooDeep 8) fun d =>
      match Snapshot.keyed (levels 8) prior (.emit (tower .vstack d)) with
      | .ok r => if Nested.depth r == d && Nested.nodes r == d then none else some (.invalidArgument "shape")
      | .error e => some e)
  return bad

private def fonts (lim : Limits) : IO (LayoutFonts lim) := do
  let .ok face := Face.parse lim (← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf")
    | throw (.userError "font")
  return .single face

private def place (lim : Limits) (n : Node Nat) : IO (Result (MeasuredTree Nat lim × LaidOut Nat lim)) := do
  let fonts ← fonts lim
  return do
    let m ← (build n).toLayout fonts
    return (m,(← m.place (.tight ⟨300,300⟩)).root)

private def kinds : List NodeKind :=
  [.group,.vstack,.hstack,.zstack,.grid,.scrollView,.padding,.frame,.overlay,.background]

private def laid : IO Nat := do
  let mut bad := 0
  for kind in kinds do
    let run (d : Nat) : IO (Option Error) := do
      match ← place (levels 8) (tower kind d) with
      | .ok (m,t) =>
        let shown := t.present (fun _ => none)
        let all := [Nested.depth m,Nested.depth m.node,Nested.depth t,Nested.depth shown]
        return if all == [d,d,d,d] then none else some (.invalidArgument s!"{all}")
      | .error e => return some e
    let seen := [← run 7,← run 8,← run 9,← run 90]
    bad := bad + (← expect s!"levels of a layout, {repr kind}"
      (seen == [none,none,some (tooDeep 8),some (tooDeep 8)]))
  let seen := [← place (count 50) (row 49),← place (count 50) (row 50),← place (count 50) (row 51)]
  return bad + (← expect "nodes of a layout" (seen.map failure == [none,none,some (tooMany 50)]))

private def deepList (d : Nat) : DisplayList := (List.range (d-1)).foldl (fun x _ => .container [x]) (.container [])
private def deepClip (d : Nat) : Clip :=
  (List.range (d-1)).foldl (fun x _ => .both x (.rect ⟨0,0,9,9⟩)) (.rect ⟨0,0,9,9⟩)

private def paint (lim : Limits) (n : Node Nat) : IO (Except Error Nat) := do
  -- Layout has other limits here, so that only the display list can be refused.
  match ← place {lim with treeDepth := 1000} n with
  | .error e => return .error e
  | .ok (_,t) => match t.paint with
    | .error e => return .error e
    | .ok p => return (p.displayList.validate lim).map fun _ => p.displayList.depth

private def drawn : IO Nat := do
  let own (d : DisplayList) : Node Nat :=
    {kind := .custom "own", props := {minimum := ⟨9,9⟩, draw := some fun _ _ _ => d}}
  let seen (f : Nat → Node Nat) (ds : List Nat) := ds.mapM fun d => paint (levels 8) (f d)
  let same (a : List (Except Error Nat)) (b : List (Except Error Nat)) : Bool :=
    a.map Except.toOption == b.map Except.toOption && a.map failure == b.map failure
  let over : Except Error Nat := .error (tooDeep 8)
  return (← expect "two display levels for a view"
      (same (← seen (tower .vstack) [3,4,5,90]) [.ok 6,.ok 8,over,over])) +
    (← expect "three with partial opacity"
      (same (← seen (tower .vstack · {opacity := 100}) [2,3,4]) [.ok 5,.ok 8,over])) +
    -- The view has a clip, a group and one more clip around its own drawing.
    (← expect "levels of an own drawing"
      (same (← seen (fun d => own (deepList d)) [4,5,6,90]) [.ok 7,.ok 8,over,over])) +
    (← expect "levels of an own clip"
      (same (← seen (fun d => own (.clip (deepClip d) (.container []))) [3,4,5,90]) [.ok 7,.ok 8,over,over]))

private def program (view : Nat → View Nat) : Program Nat Nat Empty Unit := {
  init := (0,[]), update := fun m _ => (m,[]), scene := fun k => Window "" (view k)}

/-- The whole runtime with the default limits: 128 views inside each other are shown, one more is not. The
window keeps its view and shows the next one that fits. -/
private def shown : IO Nat := do
  let cfg : Runtime.Config Nat .default := {
    context := {fonts := ← fonts .default, constraints := .tight ⟨.ofPx 30,.ofPx 30⟩}
    target := {w := 30,h := 30}}
  let start (d : Nat) := Runtime.start (program fun _ => .emit (tower .zstack d)) cfg
  let error := tooDeep Limits.default.treeDepth
  let mut bad := 0
  for (d,fits) in [(127,true),(128,true),(129,false),(256,false),(257,false),(5000,false)] do
    let (s,o) := start d
    let depth := s.host.route.root.map Nested.depth
    bad := bad + (← expect s!"window with {d} levels" (if fits then
      o.errors.isEmpty && o.published && depth == some d && s.tree.map Nested.depth == some d
      else o.errors == [error] && !o.published && depth == none && s.tree.isNone))
  let p := program fun k => .emit (tower .zstack ([3,400,5][k]?.getD 1))
  let (s₀,_) := Runtime.start p cfg
  let show' (s : Runtime.State Nat Nat .default) (k : Nat) :=
    Runtime.step p {s with model := k,dirty := true} .pump
  let (s₁,o₁) := show' s₀ 1
  let (s₂,o₂) := show' s₁ 2
  let depth (s : Runtime.State Nat Nat .default) := s.host.route.root.map Nested.depth
  return bad + (← expect "a refused view keeps the last one"
      (depth s₀ == some 3 && o₁.errors == [error] && depth s₁ == some 3 && s₁.front.isSome)) +
    (← expect "the next view is shown" (o₂.errors.isEmpty && depth s₂ == some 5))

/-- A target and what is above it, in a layout at the limit and beyond a hit. -/
private def targets : IO Nat := do
  let mut bad := 0
  for d in [1,7,8] do
    let .ok (_,t) ← place (levels 8) (tower .group d) | return ← expect "placed" false
    bad := bad + (← expect s!"a target at level {d}" (((hitTest t ⟨5,5⟩).map (·.ancestors.length + 1)) == some d &&
      (HitTarget.paintOrder t).length == d && (hitTest t ⟨-1,5⟩).isNone))
  return bad

private def config (lim : Limits) : IO (Runtime.Config Nat lim) := do
  return {context := {fonts := ← fonts lim, constraints := .tight ⟨.ofPx 100,.ofPx 100⟩}
          target := {w := 100,h := 100}, host.interval := 10000000}

/-- A view that enters and leaves with a movement and an opacity, or nothing. -/
private def visitor (there : Bool) : View Nat :=
  let card : View Nat := View.transition (.emit (tower .zstack 10)) ((Transition.move .trailing).combined .opacity)
  .emit {kind := .zstack, children := if there then (card.id "card").nodes else #[]}

/-- The view before, in the middle of the transition and after it, with the levels on the screen. -/
private structure Passage where
  before : Option Nat
  middle : Option Nat
  after : Option Nat
  errors : List Error
  moving : Bool
  late : List Error

private def pass (limit : Nat) (enters : Bool) : IO Passage := do
  let p : Program Nat Nat Empty Unit := {
    init := (if enters then 0 else 1,[]), update := fun m _ => (m,[]), scene := fun k => Window "" (visitor (k == 1))}
  let (s,_) := Runtime.start p (← config (levels limit))
  let depth (s : Runtime.State Nat Nat (levels limit)) := s.front.map (·.displayList.depth)
  let change := HostInput.retry [{message := if enters then 1 else 0, animation := some (.linear 100000000)}]
  let (first,o₁) := Runtime.step p s change
  let (mid,o₂) := Runtime.step p first (.clock 50000000)
  let (last,o₃) := Runtime.step p {mid with dirty := true} (.clock 100000000)
  return ⟨depth first,depth mid,depth last,o₁.errors ++ o₂.errors,mid.transitions.active,o₃.errors⟩

/-- A transition draws more levels than the views before and after it. If they are too many, the window keeps the
last view that it drew and drops the transition, and then shows the new view. -/
private def passages : IO Nat := do
  let mut bad := 0
  for enters in [true,false] do
    let name := if enters then "entering" else "leaving"
    let free ← pass 200 enters
    let some most := free.middle | return ← expect s!"{name} view" false
    bad := bad + (← expect s!"{name} adds levels" (free.errors.isEmpty && free.moving &&
      free.before.any (· < most) && free.after.any (· < most)))
    for limit in [most+1,most] do
      let seen ← pass limit enters
      bad := bad + (← expect s!"{name}, {most} levels of {limit}" (seen.errors.isEmpty && seen.moving &&
        seen.middle == some most && seen.after == free.after))
    let seen ← pass (most-1) enters
    bad := bad + (← expect s!"{name}, {most} levels of {most-1}" (seen.errors == [tooDeep (most-1)] &&
      !seen.moving && seen.middle == free.before && seen.late.isEmpty && seen.after == free.after))
  return bad

/-- In full screen the content is drawn below the bar, in a container with one more clip. -/
private def covered : IO Nat := do
  let shown (limit : Nat) (fullScreen : Bool) : IO (Option Nat × List Error) := do
    let p : Program Nat Nat Empty Unit := {program (fun _ => .emit (tower .zstack 12)) with
      scene := fun _ => {Window "Deep" (.emit (tower .zstack 12)) with options := {fullScreen}}}
    match Windows.start p (← config (levels limit)) with
    | .error e => return (none,[e])
    | .ok (m,o) =>
      let front := (m.state.windows.toList.head?.bind fun x => x.2.front).map (·.displayList.depth)
      return (front,o.errors.toList)
  let plain := 24
  let composite := 28
  return (← expect "the content alone" ((← shown plain false) == (some plain,[]) &&
      (← shown (plain-1) false) == (none,[tooDeep (plain-1)]))) +
    (← expect "full screen, one less" ((← shown (composite+1) true) == (some composite,[]))) +
    (← expect "full screen, at the limit" ((← shown composite true) == (some composite,[]))) +
    (← expect "full screen, one more" ((← shown (composite-1) true) == (none,[tooDeep (composite-1)])))

/-- Levels and nodes at every stage. -/
def suite : Suite where
  name := "tree.depth"
  run := do
    return (← declared) + (← expanded) + (← reconciled) + (← laid) + (← drawn) + (← shown) + (← passages) + (← covered) + (← targets)

end Tests.Tree.Depth
