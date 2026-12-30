import LeanGtk.Anim.Transition
import LeanGtk.Tree.Transaction
import LeanGtk.Tree.Presentation
import LeanGtk.Tree.Paint

/-! # Window-local insertion and retirement (Plan.md §4.8 A-8, §5.6)

Diff the previous presentation and the next live layout by complete owner
lineage. Only the outermost transitioning root of a changed branch captures
its subtree. A departure becomes display commands, never a second layout.
Use the live projection for input and accessibility. Composite outgoing
layers in departure order after live content, until their absolute deadlines.
-/

namespace LeanGtk.Transitions
open Anim

variable {μ : Type} {lim : Limits}

/-- The layout and matching paint before adding any retiring layers. The
snapshot supplies lifetimes and trigger declarations, even if geometry has
already been sampled. Clip is the initial window clip, before local clips. -/
structure Source (μ : Type) (lim : Limits) where
  snapshot : Transactions.Snapshot
  root : LaidOut μ lim
  painted : PaintedTree
  scale : Scale := .one
  clip : Option Rect := none
  /-- The previous publication's incoming group transforms. Keep its paint
  tree unflattened for identity matching even when the displayed list was
  a composite. This table contains no handlers or retained nodes. -/
  insertion : NodeId → Option Transition.Pose := fun _ => none

/-- Build a checked pair directly from the current window session. -/
def source (session : Lifecycle.Session μ) (root : LaidOut μ lim)
    (scale : Scale := .one) (input : ControlInput := {}) (clip : Option Rect := none) :
    Result (Source μ lim) := do
  return ⟨← Transactions.snapshot session root input,root,← root.paint scale input,scale,clip,fun _ => none⟩

/-- Progress in raw units on the interval 0 to 65536, not logical pixels. -/
structure Motion where
  effect : Transition
  timeline : Timeline Len
  rtl : Bool

/-- Schedule a bounded curve or spring. A reduced request has zero duration. -/
def schedule (lim : Limits) (time : Nat) (effect : Transition) (animation : Animation)
    (rtl reduce : Bool) : Motion :=
  ⟨effect,ReduceMotion.start reduce lim animation time 0 (Len.mk 65536),rtl⟩

/-- Use the same saturated progress for geometry, content transforms and fade. -/
def Motion.pose (m : Motion) (phase : Transition.Phase) (a : Attributes) (time : Nat) :
    Transition.Pose :=
  m.effect.pose phase a (m.timeline.sample time).units m.rtl

/-- Only incoming tracks have an identity. Check the full ancestry on reuse. -/
structure Incoming where
  owner : Lifecycle.Owner
  lineage : List Lifecycle.Owner
  motion : Motion

/-- Detached paint data. No node id, owner, callback, focus entry or message
type survives capture. The root opacity is applied by the pose. -/
structure Ghost where
  motion : Motion
  base : Attributes
  drawing : DisplayList
  scale : Scale
  clip : Option Rect
  ancestorAlpha : UInt8

/-- The active tracks for one window. Departures can outlive multiple
updates, including a new birth at the same address. -/
structure State where
  incoming : Array Incoming := #[]
  ghosts : Array Ghost := #[]

/-- Prune even on frames with no new model. A global preference change
settles all active work, including detached visuals with no surviving owner. -/
def State.advance (s : State) (time : Nat) (forceReduce : Bool := false) : State :=
  if forceReduce then {} else
    ⟨s.incoming.filter (·.motion.timeline.active time),s.ghosts.filter (·.motion.timeline.active time)⟩

/-- Whether a sampled state still requires animation frames. -/
def State.active (s : State) : Bool := !s.incoming.isEmpty || !s.ghosts.isEmpty

/-- Reject growth across rapid batches. Check the aggregate display payload
even when the current sample has zero opacity. -/
def State.checked (s : State) (lim : Limits) : Result State := do
  lim.check .nodes (s.incoming.size + s.ghosts.size)
  if !s.ghosts.isEmpty then
    (DisplayList.container (s.ghosts.toList.map Ghost.drawing)).validate lim
  return s

/-- Successful admission bounds the total track count. -/
theorem State.checked_bound (s out : State) (lim : Limits) (h : s.checked lim = .ok out) :
    out.incoming.size + out.ghosts.size ≤ lim.nodes := by
  cases hc : lim.check .nodes (s.incoming.size + s.ghosts.size) with
  | error e => simp [checked,hc,bind,Except.bind] at h
  | ok u =>
    cases u
    have bound := (lim.check_eq_ok_iff _ _).mp hc
    have eq : s = out := by
      simp only [checked,hc,bind,Except.bind] at h
      split at h
      · split at h <;> first | contradiction | injection h
      · exact Except.ok.inj h
    exact eq ▸ bound

private def multiply (a b : UInt8) : UInt8 :=
  ((a.toNat * b.toNat + 127) / 255).toUInt8

private def layer (pose : Transition.Pose) (sourceScale scale : Scale)
    (drawing : DisplayList) : DisplayList :=
  if pose.opacity == 0 || pose.transform.a == 0 then .container [] else
  let ratio := scale.factor / sourceScale.factor
  let map := Aff.scale ratio ratio * pose.deviceMap scale
  let body := if map == Aff.id then drawing else DisplayList.transform map drawing
  if pose.opacity == 255 then body else .opacityGroup pose.opacity body

/-- Generate a draw command only while active. The inherited clip stays in
window space as the captured subtree moves or changes device scale. -/
def Ghost.draw (g : Ghost) (time : Nat) (scale : Scale) : Option DisplayList :=
  if g.motion.timeline.active time then
    let p := g.motion.pose .removal g.base time
    let d := layer {p with opacity := multiply g.ancestorAlpha p.opacity} g.scale scale g.drawing
    some (match g.clip with
      | none => d
      | some r => .clip (.rect (scale.snapRectAt ⟨0,0⟩ r)) d)
  else none

/-- A stale cached ghost cannot draw at or after its deadline. -/
theorem Ghost.expired (g : Ghost) (time : Nat) (scale : Scale)
    (h : g.motion.timeline.deadline ≤ time) : g.draw time scale = none := by
  simp [draw,Timeline.active,Nat.not_lt.mpr h]

/-- Retirement filtering preserves the exact subsequence of live ghosts. -/
theorem State.mem_advance (s : State) (time : Nat) (reduce : Bool) (g : Ghost) :
    g ∈ (s.advance time reduce).ghosts ↔
      reduce = false ∧ g ∈ s.ghosts ∧ g.motion.timeline.duration ≠ 0 ∧
        time < g.motion.timeline.deadline := by
  cases reduce <;> simp [advance,Timeline.active]

private def partHash : IdPart → UInt64
  | .position i => hash i
  | .key (.int n) => mixHash 1 (hash n)
  | .key (.string s) => mixHash 2 (hash s)
  | .key v => hash v.toText

local instance : Hashable NodeId :=
  ⟨fun id => id.path.reversed.foldl (fun h k => mixHash h (partHash k)) (hash id.stateTag)⟩

private def index (s : State) : Std.HashMap NodeId Incoming :=
  Std.HashMap.ofList (s.incoming.toList.map fun i => (i.owner.id,i))

/-- Identity includes every ancestor's birth, not only a reused leaf key. -/
def survives (other : Transactions.Snapshot) (e : Transactions.Entry) : Bool :=
  (other.lookup e.scope.owner.id).any (fun x => x.lineage == e.lineage)

private def commands (paint : PaintNode) : DisplayList :=
  (PaintedTree.mk {paint with opacity := 255} none).displayList

private structure Context where
  request : Option Animation
  clip : Option Rect
  alpha : UInt8 := 255
  reduce : Bool := false
  transform : Option Aff := none

-- Both traversals run in document order. A matched parent supplies the
-- closest implicit request, from the new descriptor even on removal.
private def scan (src : Source μ lim) (other : Transactions.Snapshot)
    (phase : Transition.Phase) (previous : Std.HashMap NodeId Incoming)
    (time : Nat) (ctx : Context) (t : LaidOut μ lim) (paint : PaintNode)
    (acc : State) : Result State := do
  let some entry := src.snapshot.lookup t.id | throw (.invalidArgument "missing transition entry")
  if paint.id != t.id || paint.children.size != t.children.size then
    throw (.invalidArgument "transition paint identity mismatch")
  let matched := survives other entry
  let pair := if matched then other.lookup t.id else none
  let implicitAnimation := pair.bind fun e =>
    if phase == .insertion then Transactions.implicitRequest e entry
    else Transactions.implicitRequest entry e
  let request := implicitAnimation <|> ctx.request
  let reduced := ctx.reduce || entry.reduceMotion ||
    (phase == .removal && pair.any (·.reduceMotion))
  -- A departure during insertion starts at the last displayed pose. Keep
  -- the transform outside the captured subtree and apply its alpha once.
  let pose := src.insertion t.id
  let transform := (pose.map (·.deviceMap src.scale)) <|> ctx.transform
  let opacity := (pose.map Transition.Pose.opacity).getD paint.opacity
  if !reduced then
    if matched && phase == .insertion then
      if let some prior := previous[t.id]? then
        if prior.lineage == entry.lineage then
          return {acc with incoming := acc.incoming.push prior}
    if !matched then
      if let (some effect,some animation) := (t.source.props.transition,request) then
        let rtl := (← t.env.read .layoutDirection) == .rtl
        let motion := schedule lim time effect animation rtl false
        if motion.timeline.active time then
          if phase == .insertion then
            let track := Incoming.mk entry.scope.owner entry.lineage motion
            return {acc with incoming := acc.incoming.push track}
          if !t.style.hidden && ctx.alpha != 0 then
            let base := {entry.values with frame := t.frame,textOrigin := t.textOrigin,
                                           opacity}
            let drawing := match transform with
              | none => commands paint
              | some map => DisplayList.transform map (commands paint)
            let g := Ghost.mk motion base drawing src.scale ctx.clip ctx.alpha
            return {acc with ghosts := acc.ghosts.push g}
  let childCtx := Context.mk request t.clip (multiply ctx.alpha opacity) reduced transform
  let mut next := acc
  for c in t.children.attach, i in [:t.children.size] do
    let some child := paint.children[i]? | throw (.invalidArgument "missing transition paint")
    next ← scan src other phase previous time childCtx c.val child next
  return next
termination_by sizeOf t
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases t
  simp at h ⊢
  omega

/-- If the prior layout had no declared transitions, its snapshot suffices.
No departing node can need its paint. Keep older detached layers alive. -/
def insertions (old : Transactions.Snapshot) (current : Source μ lim) (prior : State)
    (time : Nat) (explicit : Option Animation) (forceReduce : Bool) : Result State := do
  if forceReduce then return {}
  let live := prior.advance time
  let next ← scan current old .insertion (index live) time ⟨explicit,current.clip,255,false,none⟩
    current.root current.painted.root {ghosts := live.ghosts}
  next.checked lim

/-- Commit a lifetime change. Supply the accepted explicit request, if any.
A persistent insertion keeps its original clock. Scoped changes on surviving
parents override the explicit request. No request means no new work. -/
def update (old current : Source μ lim) (prior : State) (time : Nat)
    (explicit : Option Animation := none) (forceReduce : Bool := false) : Result State := do
  if forceReduce then return {}
  let live := prior.advance time
  let previous := index live
  let exited ← scan old current.snapshot .removal previous time ⟨explicit,old.clip,255,false,none⟩
    old.root old.painted.root {ghosts := live.ghosts}
  let entered ← scan current old.snapshot .insertion previous time ⟨explicit,current.clip,255,false,none⟩
    current.root current.painted.root exited
  entered.checked lim

/-- Sampled poses of the entering groups. Lookup only, never iterated. -/
abbrev Poses := Std.HashMap NodeId Transition.Pose

/-- A stale incoming track cannot affect a reborn identity. Evaluate the
transform only once per active group, relative to its latest target. -/
def poses (s : State) (snapshot : Transactions.Snapshot) (time : Nat)
    (forceReduce : Bool) : Poses := Id.run do
  if forceReduce then return ∅
  let mut table : Poses := ∅
  for track in s.incoming do
    if track.motion.timeline.active time then
      if let some e := snapshot.lookup track.owner.id then
        if e.lineage == track.lineage && !e.reduceMotion then
          table := table.insert track.owner.id (track.motion.pose .insertion e.values time)
  return table

/-- Freeze just the sampled entering groups for an interruption at a later
publication. Evaluate the table now so the cache need not retain a layout. -/
def State.capture (s : State) (snapshot : Transactions.Snapshot) (time : Nat)
    (forceReduce : Bool := false) : NodeId → Option Transition.Pose :=
  let table := poses s snapshot time forceReduce
  fun id => table[id]?

/-- The pose of one identity in an evaluated table. `State.capture` returns a function, so the
compiler builds its table again for every identity. Evaluate `poses` once and pass `table.pose?`. -/
def Poses.pose? (table : Poses) (id : NodeId) : Option Transition.Pose := table[id]?

/-- Both give the same pose for every identity. -/
theorem Poses.pose_eq (s : State) (snapshot : Transactions.Snapshot) (time : Nat)
    (forceReduce : Bool) :
    (poses s snapshot time forceReduce).pose? = s.capture snapshot time forceReduce := rfl

private def project (table : Poses) (snapshot : Transactions.Snapshot) : LaidOut.Samples :=
  fun id => do
    let e ← snapshot.lookup id
    if let some p := table[id]? then
      return (fun k => k == .frame || k == .textOrigin || k == .opacity,p.root e.values)
    let p ← e.parents.findSome? (fun parent => table[parent.owner.id]?)
    return (fun k => k == .frame || k == .textOrigin,p.descendant e.values)

/-- Sparse overlays for an already sampled live snapshot. Outgoing paint
cannot supply any channel, even for a new node at the same address. -/
def State.samples (s : State) (snapshot : Transactions.Snapshot) (time : Nat)
    (forceReduce : Bool := false) : LaidOut.Samples :=
  project (poses s snapshot time forceReduce) snapshot

/-- The sole tree published to hit testing, keyboard traversal and accessibility.
Sample from the live model or matched presentation, never from previous ghosts. -/
def State.live (s : State) (src : Source μ lim) (time : Nat)
    (forceReduce : Bool := false) : LaidOut μ lim :=
  let table := poses s src.snapshot time forceReduce
  if table.isEmpty then src.root
  else src.root.present (project table src.snapshot) src.clip

/-- Retired visuals can never affect a live node, its handlers, its
eligibility, or the set and order of nodes available to input. -/
theorem State.live_without_ghosts (s : State) (src : Source μ lim) (time : Nat)
    (forceReduce : Bool) :
    s.live src time forceReduce = ({s with ghosts := #[]} : State).live src time forceReduce := rfl

-- A group is painted once at its full resting size under the exact affine
-- transform. Retain real ancestor clips, but expand cached ink extents to
-- the viewport on changed paths because moving ink may leave old bounds.
private def entering (table : Poses) (viewport : IRect) (scale : Scale)
    (n : PaintNode) : PaintNode × Bool := Id.run do
  if let some p := table[n.id]? then
    return ({n with extent := viewport,clips := false,opacity := 255,children := #[],
                    own := [layer p scale scale (commands n)]},true)
  let mut changed := false
  let mut children := #[]
  for c in n.children.attach do
    let (child,dirty) := entering table viewport scale c.val
    children := children.push child
    changed := changed || dirty
  if !changed then return (n,false)
  return ({n with children,extent := viewport},true)
termination_by sizeOf n
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases n
  simp at h ⊢
  omega

/-- Display-only composition in window pixels. Use the unflattened source
for subsequent lifetime comparisons. No synthetic id or retained callback
is created. Without a transition it is the ordinary paint tree. The views that
come and the views that leave stay apart in it, so that `Composition.shows` can tell
what lies over a view. -/
def State.compose (s : State) (src : Source μ lim) (time : Nat) (viewport : IRect)
    (forceReduce : Bool := false) : Result Composition := do
  let table := poses s src.snapshot time forceReduce
  let over := if forceReduce then [] else s.ghosts.toList.filterMap (·.draw time src.scale)
  let canvas := match src.clip with
    | none => viewport
    | some r => viewport ∩ src.scale.snapRectAt ⟨0,0⟩ r
  if over.isEmpty && table.isEmpty then return {live := src.painted,canvas}
  let live := if table.isEmpty then src.painted else
    PaintedTree.mk (entering table canvas src.scale src.painted.root).1 (some canvas)
  let picture : Composition := {live,moving := table.contains,over,canvas}
  picture.tree.displayList.validate lim
  return picture

/-- Views are painted inside the window and inside the clip of the content. -/
theorem State.compose_canvas {s : State} {src : Source μ lim} {time : Nat} {viewport : IRect} {forceReduce : Bool}
    {v : Composition} (h : s.compose src time viewport forceReduce = .ok v) :
    v.canvas = match src.clip with
      | none => viewport
      | some r => viewport ∩ src.scale.snapRectAt ⟨0,0⟩ r := by
  unfold compose at h
  extract_lets table over canvas live picture at h
  split at h
  · cases h; rfl
  · simp only [bind,Except.bind,pure,Except.pure] at h
    split at h
    · cases h
    · rw [← Except.ok.inj h]

/-- The view with this identity has just come: its entrance still runs at this time. The track belongs to this very birth of
the view, and the view has not asked for less motion. -/
def State.Entering (s : State) (snapshot : Transactions.Snapshot) (time : Nat) (id : NodeId) : Prop :=
  ∃ track ∈ s.incoming, track.owner.id = id ∧ track.motion.timeline.active time = true ∧
    ∃ e, snapshot.lookup id = some e ∧ e.lineage = track.lineage ∧ e.reduceMotion = false

private theorem table_has {id : NodeId} {good : Incoming → Prop} {f : Incoming → Poses → Id (ForInStep Poses)}
    (step : ∀ x (a : Poses), ∃ b : Poses, f x a = .yield b ∧ (a.contains id = true ∨ good x → b.contains id = true))
    (xs : List Incoming) (a : Poses) (h : a.contains id = true ∨ ∃ x ∈ xs, good x) :
    (Id.run (forIn xs a f)).contains id = true := by
  induction xs generalizing a with
  | nil => simpa using h
  | cons x xs ih =>
    obtain ⟨b,eq,keeps⟩ := step x a
    rw [List.forIn_cons,eq]
    refine ih b ?_
    rcases h with old | ⟨y,mem,yes⟩
    · exact .inl (keeps (.inl old))
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact .inl (keeps (.inr yes))
      · exact .inr ⟨y,mem,yes⟩

private theorem poses_entering {s : State} {snapshot : Transactions.Snapshot} {time : Nat} {id : NodeId}
    (h : s.Entering snapshot time id) : (poses s snapshot time false).contains id = true := by
  unfold poses
  simp only [Bool.false_eq_true,↓reduceIte,← Array.forIn_toList]
  obtain ⟨track,mem,own⟩ := h
  refine table_has (good := fun track => track.owner.id = id ∧ track.motion.timeline.active time = true ∧
    ∃ e, snapshot.lookup id = some e ∧ e.lineage = track.lineage ∧ e.reduceMotion = false)
    (fun x a => ?_) s.incoming.toList ∅ (.inr ⟨track,Array.mem_def.mp mem,own⟩)
  repeat' split
  all_goals refine ⟨_,rfl,fun h => ?_⟩
  all_goals rcases h with old | ⟨rfl,runs,e,found,same,moves⟩
  all_goals simp_all [Std.HashMap.contains_insert]

/-- The composition knows every view that has just come. -/
theorem State.compose_moving {s : State} {src : Source μ lim} {time : Nat} {viewport : IRect} {v : Composition}
    (h : s.compose src time viewport = .ok v) {id : NodeId} (new : s.Entering src.snapshot time id) :
    v.moving id = true := by
  have has := poses_entering new
  unfold compose at h
  extract_lets table over canvas live picture at h
  split at h
  · next none_ =>
    simp only [Bool.and_eq_true] at none_
    have := Std.HashMap.isEmpty_iff_forall_contains.mp none_.2 id
    rw [show table = _ from rfl,has] at this
    cases this
  · simp only [bind,Except.bind,pure,Except.pure] at h
    split at h
    · cases h
    · rw [← Except.ok.inj h]
      exact has

/-- What is drawn of the composition. -/
def State.paint (s : State) (src : Source μ lim) (time : Nat) (viewport : IRect)
    (forceReduce : Bool := false) : Result PaintedTree := do
  return (← s.compose src time viewport forceReduce).tree

/-- No stale ghost can affect even a composite made before pruning. -/
theorem State.paint_expired (s : State) (src : Source μ lim) (time : Nat) (viewport : IRect)
    (forceReduce : Bool) (g : Ghost) (h : g.motion.timeline.deadline ≤ time) :
    ({s with ghosts := s.ghosts.push g} : State).paint src time viewport forceReduce =
      s.paint src time viewport forceReduce := by
  have eq : poses {s with ghosts := s.ghosts.push g} src.snapshot time forceReduce =
      poses s src.snapshot time forceReduce := rfl
  simp only [paint,compose,eq,Array.toList_push,List.filterMap_append,List.filterMap_cons,
    g.expired time src.scale h,List.filterMap_nil,List.append_nil]

/-- Every displayed identity comes from the live target at the same path. -/
theorem State.live_id (s : State) (src : Source μ lim) (time : Nat)
    (forceReduce : Bool) (path : List Nat) :
    ((s.live src time forceReduce).locate path).map LaidOut.id =
      (src.root.locate path).map LaidOut.id := by
  simp only [live]
  split
  · rfl
  · exact LaidOut.present_id ..

/-- The global preference clears both lists before inspecting either tree. -/
theorem update_reduced (old current : Source μ lim) (prior : State) (time : Nat)
    (explicit : Option Animation) : update old current prior time explicit true = .ok {} := rfl

/-- Even a burst of overlapping removals must pass admission before commit. -/
theorem update_bound (old current : Source μ lim) (prior : State) (time : Nat)
    (explicit : Option Animation) (forceReduce : Bool) (out : State)
    (h : update old current prior time explicit forceReduce = .ok out) :
    out.incoming.size + out.ghosts.size ≤ lim.nodes := by
  cases forceReduce with
  | true =>
    rw [update_reduced] at h
    cases h
    simp
  | false =>
    simp only [update,Bool.false_eq_true,↓reduceIte,bind,Except.bind] at h
    split at h
    · contradiction
    split at h
    · contradiction
    exact State.checked_bound _ _ _ h

/-- The live tree has the levels and nodes of its layout. A departure adds none (Plan.md §4.1 S-4). -/
theorem State.live_depth (s : State) (src : Source μ lim) (time : Nat) (forceReduce : Bool) :
    Nested.depth (s.live src time forceReduce) = Nested.depth src.root ∧
      Nested.nodes (s.live src time forceReduce) = Nested.nodes src.root ∧
      (s.live src time forceReduce).source.children = src.root.source.children := by
  simp only [live]
  split
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨(LaidOut.present_depth ..).1,(LaidOut.present_depth ..).2,LaidOut.present_source ..⟩

/-- A view that enters or leaves keeps the paragraphs of the layout. -/
theorem State.live_worded (s : State) {src : Source μ lim} (few : src.root.Worded) (time : Nat)
    (forceReduce : Bool) : (s.live src time forceReduce).Worded := by
  simp only [live]
  split
  · exact few
  · exact LaidOut.present_worded few _ _

/-- A view that enters or leaves changes the nature of no view (review/PLAN.md §4b.inv). -/
theorem State.live_each {R : Nature μ → Prop} (s : State) {src : Source μ lim} (from_ : src.root.Each R)
    (time : Nat) (forceReduce : Bool) : (s.live src time forceReduce).Each R := by
  simp only [live]
  split
  · exact from_
  · exact LaidOut.present_each from_ _ _

/-- A view that enters or leaves changes no handler (review/PLAN.md §4b.inv). -/
theorem State.live_every {P : Handlers μ → Prop} (s : State) {src : Source μ lim} (from_ : src.root.Every P)
    (time : Nat) (forceReduce : Bool) : (s.live src time forceReduce).Every P :=
  s.live_each (R := fun f => P f.handlers) from_ time forceReduce

/-- A composite is checked like an ordinary frame. Without one the ordinary frame is returned. -/
theorem State.paint_fits (s : State) {src : Source μ lim} {time : Nat} {viewport : IRect}
    {forceReduce : Bool} {out : PaintedTree} (valid : src.painted.displayList.WellFormed lim)
    (h : s.paint src time viewport forceReduce = .ok out) : out.displayList.WellFormed lim := by
  unfold paint compose at h
  extract_lets table over canvas live picture at h
  split at h
  · cases h; exact valid
  · simp only [bind,Except.bind,pure,Except.pure] at h
    split at h <;> try contradiction
    rename_i made
    split at made <;> try contradiction
    cases made
    cases h
    assumption

/-! ## What the transitions of a window store (Plan.md §4.1 S-4, review/PLAN.md §7c) -/

/-- The stored tracks and the drawings of all departed views are within the limits together. -/
structure State.Bounded (s : State) (lim : Limits) : Prop where
  /-- Every departed view fits below the level that holds them all. -/
  levels : ∀ g ∈ s.ghosts, g.drawing.depth < lim.treeDepth
  /-- The commands of all departed views, not of each one. -/
  nodes : (s.ghosts.toList.map (·.drawing.nodes)).sum ≤ lim.nodes
  /-- The views that enter or leave. -/
  tracks : s.incoming.size + s.ghosts.size ≤ lim.nodes

/-- Nothing moves. -/
theorem State.Bounded.empty (lim : Limits) : State.Bounded {} lim :=
  ⟨fun _ mem => (nomatch Array.mem_def.mp mem),Nat.zero_le _,Nat.zero_le _⟩

/-- The check that every new set of transitions passes. -/
theorem State.checked_bounded {s out : State} (h : s.checked lim = .ok out) : out.Bounded lim := by
  have tracks := s.checked_bound out lim h
  simp only [checked,bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  split at h
  · split at h <;> try contradiction
    rename_i valid
    cases h
    have fits := DisplayList.WellFormed.depth_le valid
    refine ⟨fun g mem => ?_,?_,tracks⟩
    · have : Nested.depth (.inl g.drawing : DisplayList ⊕ Clip) <
          Nested.depth (.inl (.container (s.ghosts.toList.map Ghost.drawing)) : DisplayList ⊕ Clip) :=
        Nested.depth_kid (by simp only [Nested.kids,List.mem_map]; exact ⟨_,⟨g,Array.mem_toList_iff.mpr mem,rfl⟩,rfl⟩)
      exact Nat.lt_of_lt_of_le this fits.1
    · have := fits.2
      rw [DisplayList.nodes,Nested.nodes_eq] at this
      simp only [Nested.kids,List.map_map] at this
      exact Nat.le_trans (Nat.le_add_left _ 1) this
  · rename_i none
    cases h
    have none : s.ghosts = #[] := by simpa using none
    exact ⟨by simp [none],by simp [none],tracks⟩

private theorem sum_filter {α : Type} (f : α → Nat) (p : α → Bool) (xs : List α) :
    ((xs.filter p).map f).sum ≤ (xs.map f).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.filter_cons]
    split <;> simp only [List.map_cons,List.sum_cons] <;> omega

/-- Pruning only removes. -/
theorem State.advance_bounded {s : State} (h : s.Bounded lim) (time : Nat) (reduce : Bool) :
    (s.advance time reduce).Bounded lim := by
  unfold advance
  split
  · exact .empty lim
  · refine ⟨fun g mem => h.levels g (Array.mem_filter.mp mem).1,?_,?_⟩
    · rw [Array.toList_filter]
      exact Nat.le_trans (sum_filter ..) h.nodes
    · exact Nat.le_trans (Nat.add_le_add Array.size_filter_le Array.size_filter_le) h.tracks

/-- Every accepted change of the views leaves bounded transitions, whatever was stored before. -/
theorem update_bounded {old current : Source μ lim} {prior out : State} {time : Nat}
    {explicit : Option Animation} {forceReduce : Bool}
    (h : update old current prior time explicit forceReduce = .ok out) : out.Bounded lim := by
  simp only [update,bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals first | contradiction | (cases h; exact .empty lim) | exact State.checked_bounded h

/-- So does a change without departures. -/
theorem insertions_bounded {old : Transactions.Snapshot} {current : Source μ lim} {prior out : State}
    {time : Nat} {explicit : Option Animation} {forceReduce : Bool}
    (h : insertions old current prior time explicit forceReduce = .ok out) : out.Bounded lim := by
  simp only [insertions,bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals first | contradiction | (cases h; exact .empty lim) | exact State.checked_bounded h

/-! ## No transition depends on a private text (review/PLAN.md §4b) -/

/-- The same source with the private texts of its layout changed by `g`. -/
def Source.cover (g : String → String) (s : Source μ lim) : Source μ lim := {s with root := s.root.cover g}

private theorem scan_cover (g : String → String) (src : Source μ lim) (other : Transactions.Snapshot)
    (phase : Transition.Phase) (previous : Std.HashMap NodeId Incoming) (time : Nat) (ctx : Context)
    (t : LaidOut μ lim) (paint : PaintNode) (acc : State) :
    scan (src.cover g) other phase previous time ctx (t.cover g) paint acc =
      scan src other phase previous time ctx t paint acc := by
  induction t using Nested.induct generalizing ctx paint acc with | step t ih =>
  rw [scan,scan]
  have after {α β : Type} {x : Result α} {k k' : α → Result β} (h : ∀ a, k' a = k a) : (x >>= k') = (x >>= k) := by
    rw [funext h]
  have branch {β : Type} {c : Prop} [Decidable c] {x y x' y' : Result β} (h : x' = x) (h' : y' = y) :
      (if c then x' else y') = (if c then x else y) := by rw [h,h']
  simp only [Source.cover,LaidOut.cover_id,LaidOut.cover_source,LaidOut.cover_style,LaidOut.cover_env,
    LaidOut.cover_frame,LaidOut.cover_textOrigin,LaidOut.cover_clip,Retained.cover_props,
    show (t.cover g).children.size = t.children.size by simp] at ih ⊢
  repeat' first
    | refine congrArg (· >>= _) (loop_same (c := LaidOut.cover g) (t.cover_children g) fun x m _ a => ?_)
      simp only [ih x (Array.mem_toList_iff.mpr m)]
    | refine after fun _ => ?_
    | refine branch ?_ ?_
    | split
    | rfl

/-- Which views enter and leave, and how, does not depend on a private text. -/
theorem update_cover (g : String → String) (old current : Source μ lim) (prior : State) (time : Nat)
    (explicit : Option Animation) (forceReduce : Bool) :
    update (old.cover g) (current.cover g) prior time explicit forceReduce =
      update old current prior time explicit forceReduce := by
  have a := scan_cover g old
  have b := scan_cover g current
  simp only [Source.cover] at a b
  simp only [update,Source.cover,a,b]

theorem insertions_cover (g : String → String) (old : Transactions.Snapshot) (current : Source μ lim)
    (prior : State) (time : Nat) (explicit : Option Animation) (forceReduce : Bool) :
    insertions old (current.cover g) prior time explicit forceReduce =
      insertions old current prior time explicit forceReduce := by
  have b := scan_cover g current
  simp only [Source.cover] at b
  simp only [insertions,Source.cover,b]

/-- The layout that gets the input is the covered one. -/
theorem State.live_cover (g : String → String) (s : State) (src : Source μ lim) (time : Nat)
    (forceReduce : Bool) : s.live (src.cover g) time forceReduce = (s.live src time forceReduce).cover g := by
  simp only [live,Source.cover,LaidOut.present_cover]
  split <;> rfl

/-- The composition does not depend on a private text. -/
theorem State.compose_cover (g : String → String) (s : State) (src : Source μ lim) (time : Nat) (viewport : IRect)
    (forceReduce : Bool) : s.compose (src.cover g) time viewport forceReduce = s.compose src time viewport forceReduce :=
  rfl

/-- The picture with all entering and leaving views does not depend on a private text. -/
theorem State.paint_cover (g : String → String) (s : State) (src : Source μ lim) (time : Nat) (viewport : IRect)
    (forceReduce : Bool) : s.paint (src.cover g) time viewport forceReduce = s.paint src time viewport forceReduce :=
  rfl

end LeanGtk.Transitions
