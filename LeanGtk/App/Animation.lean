import LeanGtk.App.Snapshot
import LeanGtk.App.ScrollMotion
import LeanGtk.App.Scheduler
import LeanGtk.Tree.Transaction
import LeanGtk.Tree.Transition
import LeanGtk.Tree.Presentation
import LeanGtk.Anim.Presentation

/-!
# Window animation publication (Plan.md §3.3, §4.8 A-2 through A-7, §4.9 X-7)

Advance an independent presentation clock on host readings. Accumulate only
accepted action requests until the update budget has fully drained. Build a
target frame and its prospective lifetime session, then publish from that
target. Commit the returned state only when the front buffer is accepted.
The retained target snapshot holds neither application models nor handlers.
-/

namespace LeanGtk.WindowAnimation

variable {σ μ ε : Type} {lim : Limits}

/-- Active owners in the same order as the laid-out model tree. -/
abbrev Bindings := List (Lifecycle.Owner × Anim.Tracks)

/-- Last semantic snapshots and the sparse set of unfinished interactions. -/
structure Controls where
  targets : List ControlMotion.Target := []
  live : List ControlMotion.Motion := []

/-- One window's animation state. Set the global preference from host appearance
changes and mark the window dirty. Clear the state on shutdown. -/
structure State where
  clock : Scheduler.Clock := {}
  targets : Option Transactions.Snapshot := none
  tracks : Bindings := []
  scroll : ScrollMotion.State := {}
  controls : Controls := {}
  pending : Option Animation := none
  forceReduce : Bool := false

/-- Fold one portion's accepted messages. Plain messages and empty retries do
not erase the last explicit request. Only successful publication consumes it. -/
def State.accept (s : State) (accepted : List (μ × Option Animation)) : State :=
  { s with pending := accepted.foldl (fun prev item => item.2 <|> prev) s.pending }

/-- Budget boundaries are invisible to request selection. -/
theorem State.accept_append (s : State) (xs ys : List (μ × Option Animation)) :
    (s.accept xs).accept ys = s.accept (xs ++ ys) := by
  simp [accept,List.foldl_append]

/-- Tick host time and sample animation only if a frame is due. Include the
returned flag in dirty state even when this is the final frame. -/
def State.advance (s : State) (hostNow interval cap : Nat) : State × Bool :=
  let (clock,info) := s.clock.advance hostNow interval cap
  ({s with clock},info.isSome)

/-- Heterogeneous deadlines use animation timestamps, never wall time. -/
def deadlines (tracks : Bindings) : List (Option Nat) :=
  tracks.flatMap fun item => item.2.deadlines

/-- Merge after timer, subscription, gesture and message demand. -/
def State.plan (s : State) (interval : Nat) (host : Scheduler.Plan) : Scheduler.Plan :=
  Scheduler.planTracks s.clock interval (deadlines s.tracks) host

private def partHash : IdPart → UInt64
  | .position n => hash n
  | .key (.int n) => mixHash 1 (hash n)
  | .key (.string s) => mixHash 2 (hash s)
  | .key v => hash v.toText

local instance : Hashable Lifecycle.Owner :=
  ⟨fun o => o.id.path.reversed.foldl (fun h k => mixHash h (partHash k))
    (mixHash (hash o.birth) (hash o.id.stateTag))⟩

/-- Sampled control paint on the matched geometry, before entering or retiring
layers are composited. A departure can cache exactly this unflattened paint. -/
structure ControlFrame where
  state : Controls
  painted : PaintedTree
  errors : List Error := []

/-- Compare semantic targets from successive model layouts by lifetime.
The two tables are lookup-only. The traversal fixes the order of diagnostics
and the sparse list of trajectories. No previous layout is retained. -/
def Controls.stage (prior : Controls) (enabled force : Bool) (now : Nat)
    (session : Lifecycle.Session μ) (input : ControlInput) (model : LaidOut μ lim) :
    Result (Controls × List Error) := do
  if !enabled || force then return ({},[])
  let old : Std.HashMap Lifecycle.Owner ControlMotion.Target :=
    prior.targets.foldl (fun acc t => acc.insert t.owner t) ∅
  let running : Std.HashMap Lifecycle.Owner ControlMotion.Motion :=
    prior.live.foldl (fun acc m => acc.insert m.target.owner m) ∅
  let mut targets := []
  let mut live := []
  let mut errors := []
  for node in Focus.nodes model do
    let some target ← ControlMotion.read session input node | continue
    let previous := running[target.owner]?
    let motion := ControlMotion.update lim now old[target.owner]? target previous
    targets := target :: targets
    if motion.active now then live := motion :: live
    errors := (motion.diagnostics previous).reverse ++ errors
  return (⟨targets.reverse,live.reverse⟩,errors.reverse)

-- `ControlMotion.lookup` searches the whole list for each node. When a program changes many controls
-- at once, that is quadratic. Lookup only, the table is never iterated.
private def motions (live : List ControlMotion.Motion) :
    Std.HashMap Lifecycle.Owner ControlMotion.Motion :=
  live.reverse.foldl (fun m x => m.insert x.target.owner x) ∅

private def motionIn (table : Std.HashMap Lifecycle.Owner ControlMotion.Motion)
    (session : Lifecycle.Session μ) (now : Nat) (id : NodeId) : Option ControlMotion.Values := do
  let owner ← Lifecycle.owner? session id
  let m ← table[owner]?
  m.sample? owner now

private theorem motions_eq (live : List ControlMotion.Motion) (owner : Lifecycle.Owner) :
    (motions live)[owner]? = live.find? (fun m => m.target.owner == owner) := by
  induction live with
  | nil => simp [motions]
  | cons x xs ih =>
    have he : motions (x :: xs) = (motions xs).insert x.target.owner x := by
      simp [motions,List.foldl_append]
    rw [he,Std.HashMap.getElem?_insert,ih,List.find?_cons]
    cases x.target.owner == owner <;> rfl

private theorem motionIn_eq (live : List ControlMotion.Motion) (session : Lifecycle.Session μ)
    (now : Nat) : motionIn (motions live) session now = ControlMotion.lookup live session now := by
  funext id
  unfold motionIn ControlMotion.lookup
  simp only [motions_eq]
  cases live with
  | nil => cases Lifecycle.owner? session id <;> rfl
  | cons => rfl

/-- Only repaint when a live trajectory exists. Evaluate samples against the
prospective session, so a newly inserted identity cannot reuse old paint. -/
def Controls.publish (prior : Controls) (enabled force : Bool) (now : Nat)
    (session : Lifecycle.Session μ) (cfg : Snapshot.Context lim)
    (model : LaidOut μ lim) (base : Snapshot.Frame σ μ ε lim) : Result ControlFrame := do
  let (state,errors) ← prior.stage enabled force now session cfg.controls model
  if state.live.isEmpty then return ⟨state,base.painted,errors⟩
  let table := motions state.live
  let painted ← base.layout.root.paint cfg.scale cfg.controls (motionIn table session now)
  return ⟨state,painted,errors⟩

/-- The static fast path and sampled path have the same direct paint equation.
Host reduction clears the full registry, including interrupted motion. -/
theorem Controls.publish_ok (prior : Controls) (enabled force : Bool) (now : Nat)
    (session : Lifecycle.Session μ) (cfg : Snapshot.Context lim)
    (model : LaidOut μ lim) (base : Snapshot.Frame σ μ ε lim) (out : ControlFrame)
    (h : prior.publish enabled force now session cfg model base = .ok out)
    (paint : base.layout.root.paint cfg.scale cfg.controls = .ok base.painted) :
    prior.stage enabled force now session cfg.controls model = .ok (out.state,out.errors) ∧
    (force = true ∨ enabled = false → out.state.live = []) ∧
    base.layout.root.paint cfg.scale cfg.controls
      (ControlMotion.lookup out.state.live session now) = .ok out.painted := by
  have reset (state : Controls) (errors : List Error)
      (ok : prior.stage enabled force now session cfg.controls model = .ok (state,errors))
      (off : force = true ∨ enabled = false) : state.live = [] := by
    rcases off with rfl|rfl <;> simp [stage,pure,Except.pure] at ok <;> rw [← ok.1] <;> rfl
  simp only [publish,motionIn_eq,bind,Except.bind,pure,Except.pure] at h
  split at h
  · contradiction
  next pair ok =>
    obtain ⟨state,errors⟩ := pair
    dsimp only at h
    split at h
    next empty =>
      cases h
      refine ⟨ok,reset _ _ ok,?_⟩
      have noSamples : ControlMotion.lookup state.live session now = fun _ => none := by
        rw [List.isEmpty_iff.mp empty]
        rfl
      dsimp only
      rw [noSamples]
      exact paint
    · split at h
      · contradiction
      · cases h
        exact ⟨ok,reset _ _ ok,by assumption⟩

-- Lookup only. No hash table iteration can affect presentation or diagnostics.
private def index (xs : Bindings) : Std.HashMap Lifecycle.Owner Anim.Tracks :=
  xs.reverse.foldl (fun m item => m.insert item.1 item.2) ∅

private theorem index_eq (xs : Bindings) (owner : Lifecycle.Owner) :
    (index xs)[owner]? = xs.lookup owner := by
  induction xs with
  | nil => simp [index]
  | cons x xs ih =>
    have he : index (x :: xs) = (index xs).insert x.1 x.2 := by
      simp [index,List.foldl_append]
    rw [he,Std.HashMap.getElem?_insert,ih]
    cases x
    simp [List.lookup_cons]
    grind

/-- Reconcile only matched live owners. Stale identities and removed nodes
are never appended from the prior registry. Keep diagnostics through staging. -/
def State.updates (s : State) (limits : Limits) (current : Transactions.Snapshot) : Bindings :=
  if s.forceReduce then [] else
    match s.targets with
    | none => []
    | some old =>
      let previous := index s.tracks
      (Transactions.compute old current s.pending).map fun item =>
        (item.1,Anim.Tracks.update limits s.clock.animation item.2 previous[item.1]?)

/-- Reconciliation is exact on the computed transaction stream, including
the full owner lifetime used to find the previous trajectory. -/
theorem State.mem_updates (s : State) (limits : Limits) (current : Transactions.Snapshot)
    (owner : Lifecycle.Owner) (t : Anim.Tracks) :
    (owner,t) ∈ s.updates limits current ↔ s.forceReduce = false ∧
      ∃ old, s.targets = some old ∧ ∃ tx,
        (owner,tx) ∈ Transactions.compute old current s.pending ∧
        t = Anim.Tracks.update limits s.clock.animation tx (s.tracks.lookup owner) := by
  cases hr : s.forceReduce <;> cases ho : s.targets <;>
    simp [updates,hr,ho,index_eq]
  grind

/-- Finalize one target snapshot. Remove owners with no running channels,
anchor the first animation frame and stop the clock on the final snap. -/
def State.stage (s : State) (limits : Limits) (current : Transactions.Snapshot) :
    State × List Error :=
  let all := s.updates limits current
  let tracks := all.filter fun item => item.2.active s.clock.animation
  let clock := s.clock.armTracks (deadlines tracks)
  ({s with clock,targets := some current,tracks,pending := none},
    all.filterMap fun item => item.2.diagnostic)

/-- Bind samples to the prospective session. Never serve a previous birth
at the same path. Compute each channel once per lookup. -/
def State.samples (s : State) (session : Lifecycle.Session μ) : LaidOut.Samples :=
  let table := index s.tracks
  fun id => do
    let owner ← Lifecycle.owner? session id
    let t ← table[owner]?
    guard (t.active s.clock.animation)
    return t.sample s.clock.animation

-- The body of `State.samples` with its table as an argument. `State.samples` returns a function,
-- so a caller that asks for one node after another would build the table for each of them.
private def sampleIn (table : Std.HashMap Lifecycle.Owner Anim.Tracks)
    (session : Lifecycle.Session μ) (now : Nat) : LaidOut.Samples := fun id => do
  let owner ← Lifecycle.owner? session id
  let t ← table[owner]?
  guard (t.active now)
  return t.sample now

private theorem sampleIn_eq (s : State) (session : Lifecycle.Session μ) :
    sampleIn (index s.tracks) session s.clock.animation = s.samples session := rfl

/-- Owner lookup agrees with the ordered registry. -/
theorem State.samples_eq (s : State) (session : Lifecycle.Session μ) (id : NodeId) :
    s.samples session id = (do
      let owner ← Lifecycle.owner? session id
      let t ← s.tracks.lookup owner
      guard (t.active s.clock.animation)
      return t.sample s.clock.animation) := by
  simp only [samples,index_eq]

/-- Project a freshly staged registry from the model layout, preserving the
model, commands and retained tree. Return the identical target without
another layout walk, paint pass or display-list wrapper on the idle path. -/
def State.project (s : State) (cfg : Snapshot.Context lim) (session : Lifecycle.Session μ)
    (target : Snapshot.Frame σ μ ε lim) : Result (Snapshot.Frame σ μ ε lim) := do
  if s.tracks.isEmpty then return target
  let table := index s.tracks
  let root := target.layout.root.present (sampleIn table session s.clock.animation) cfg.clip
  let painted ← root.paint cfg.scale cfg.controls
  return {target with
    layout.root := root
    painted := painted
    displayList := painted.displayList
    displayList_eq := rfl}

/-- One candidate publication. Use the same returned frame for rasterization,
dispatch and accessibility. Forward errors only on a successful commit. -/
structure Output (σ μ ε : Type) (lim : Limits) where
  state : State
  frame : Snapshot.Frame σ μ ε lim
  errors : List Error

/-- Pass the prospective session from `Lifecycle.step previous (some target.tree)`.
Store the unsampled attributes, never the just-projected output. -/
def State.publish (s : State) (cfg : Snapshot.Context lim) (session : Lifecycle.Session μ)
    (target : Snapshot.Frame σ μ ε lim) : Result (Output σ μ ε lim) := do
  let current ← Transactions.snapshot session target.layout.root cfg.controls
  let (state,errors) := s.stage lim current
  let frame ← state.project cfg session target
  return ⟨state,frame,errors⟩

/-- Every successful projection preserves the application batch and scene
identity. When active, the projected layout is exactly the one repainted. -/
theorem State.project_ok (s : State) (cfg : Snapshot.Context lim) (session : Lifecycle.Session μ)
    (target frame : Snapshot.Frame σ μ ε lim)
    (h : s.project cfg session target = .ok frame) :
    frame.toBatch = target.toBatch ∧ frame.tree = target.tree ∧ frame.title = target.title ∧
    frame.warnings = target.warnings ∧
    (if s.tracks.isEmpty then frame = target else
      frame.layout.root = target.layout.root.present (s.samples session) cfg.clip ∧
      frame.layout.root.paint cfg.scale cfg.controls = .ok frame.painted) := by
  simp only [project,sampleIn_eq,bind,Except.bind,pure,Except.pure] at h
  split at h
  · cases h
    simp_all
  · split at h
    · contradiction
    · cases h
      simp_all

/-- Publication records exactly the target layout's attribute snapshot,
with no animation deltas in the stored targets. -/
theorem State.publish_ok (s : State) (cfg : Snapshot.Context lim) (session : Lifecycle.Session μ)
    (target : Snapshot.Frame σ μ ε lim) (out : Output σ μ ε lim)
    (h : s.publish cfg session target = .ok out) :
    ∃ current, Transactions.snapshot session target.layout.root cfg.controls = .ok current ∧
      s.stage lim current = (out.state,out.errors) ∧ out.state.targets = some current ∧
      out.state.pending = none ∧ out.state.project cfg session target = .ok out.frame := by
  simp only [publish,bind,Except.bind,pure,Except.pure] at h
  split at h
  · contradiction
  next current hc =>
    split at h
    · contradiction
    · cases h
      exact ⟨current,hc,rfl,rfl,rfl,by assumption⟩

/-- Frame demand is exactly the original host demand or an active owner.
A completed registry leaves all host wake sources unchanged. -/
theorem State.plan_frame (s : State) (interval : Nat) (host : Scheduler.Plan) :
    (s.plan interval host).frame = true ↔ host.frame = true ∨
      ∃ item ∈ s.tracks, item.2.active s.clock.animation = true := by
  have hd (t : Anim.Tracks) :
      Scheduler.running s.clock t.deadlines = t.active s.clock.animation := by
    simp only [Scheduler.running,Anim.Tracks.deadlines,List.any_map,Anim.Tracks.active]
    apply congrArg (List.any Anim.Tracks.keys)
    funext k
    simp only [Function.comp_apply,Anim.Tracks.live]
    cases t.get k with
    | none => rfl
    | some x =>
      by_cases h : x.duration = 0 <;> by_cases he : s.clock.animation < x.deadline <;>
        simp [Anim.Timeline.active,Option.filter,h,he]
  have live : Scheduler.running s.clock (deadlines s.tracks) =
      s.tracks.any (fun item => item.2.active s.clock.animation) := by
    simp only [Scheduler.running,deadlines,List.any_flatMap]
    exact congrArg (List.any s.tracks) (funext fun item => hd item.2)
  simp [plan,Scheduler.planTracks,live,List.any_eq_true]
  grind

/-- Both entering and leaving groups use the same capped presentation clock. -/
def transitionDeadlines (s : Transitions.State) : List (Option Nat) :=
  s.incoming.toList.map (fun x => Scheduler.track x.motion.timeline) ++
  s.ghosts.toList.map (fun x => Scheduler.track x.motion.timeline)

/-- Deadlines of independently retargetable interaction channels. -/
def Controls.deadlines (controls : Controls) : List (Option Nat) :=
  controls.live.flatMap ControlMotion.Motion.deadlines

/-- Even under an interrupted press, only active channels contribute demand. -/
theorem Controls.running (controls : Controls) (clock : Scheduler.Clock) :
    Scheduler.running clock controls.deadlines =
      controls.live.any (fun m => m.active clock.animation) := by
  simp only [Scheduler.running,deadlines,List.any_flatMap]
  apply congrArg (List.any controls.live)
  funext m
  simp only [ControlMotion.Motion.deadlines,ControlMotion.Motion.active,List.any_map]
  apply congrArg (List.any _)
  funext timeline
  by_cases h : timeline.duration = 0 <;> simp [Function.comp_apply,h,Anim.Timeline.active]

/-- Runtime demand combines matched tracks, transitions, controls and scrolling. -/
def State.allDeadlines (s : State) (layers : Transitions.State) : List (Option Nat) :=
  deadlines s.tracks ++ transitionDeadlines layers ++ s.scroll.deadlines s.clock.animation ++
    s.controls.deadlines

/-- Arm from the pre-stage clock. The matched-only stage may have disarmed
while an entering or retiring layer still needs the existing anchor. -/
def State.armAll (s : State) (prior : Scheduler.Clock) (layers : Transitions.State) : State :=
  {s with clock := prior.armTracks ({s with clock := prior}.allDeadlines layers)}

/-- Preserve earlier host wakes and pace both kinds of work together. -/
def State.planAll (s : State) (layers : Transitions.State) (interval : Nat)
    (host : Scheduler.Plan) : Scheduler.Plan :=
  Scheduler.planTracks s.clock interval (s.allDeadlines layers) host

/-- No stale or instantaneous timeline can keep a window awake. -/
theorem State.planAll_frame (s : State) (layers : Transitions.State) (interval : Nat)
    (host : Scheduler.Plan) :
    (s.planAll layers interval host).frame = true ↔ host.frame = true ∨
      (∃ item ∈ s.tracks, item.2.active s.clock.animation = true) ∨
      Scheduler.running s.clock (transitionDeadlines layers) = true ∨
      Scheduler.running s.clock (s.scroll.deadlines s.clock.animation) = true ∨
      (∃ m ∈ s.controls.live, m.active s.clock.animation = true) := by
  have base := s.plan_frame interval host
  have both : Scheduler.running s.clock (s.allDeadlines layers) =
      (Scheduler.running s.clock (deadlines s.tracks) ||
       Scheduler.running s.clock (transitionDeadlines layers) ||
       Scheduler.running s.clock (s.scroll.deadlines s.clock.animation) ||
       Scheduler.running s.clock s.controls.deadlines) := by
    simp [Scheduler.running,allDeadlines,Bool.or_assoc]
  unfold planAll Scheduler.planTracks
  unfold plan Scheduler.planTracks at base
  rw [both, Controls.running]
  simp only [Bool.or_eq_true,List.any_eq_true]
  cases h : Scheduler.running s.clock (deadlines s.tracks) <;>
    simp [h] at base ⊢ <;> grind

/-! ## What the animations of a window store (Plan.md §4.1 S-6, review/PLAN.md §7c) -/

/-- The records of targets and running tracks have at most as many entries as a window has views. -/
structure State.Bounded (s : State) (lim : Limits) : Prop where
  /-- The attributes that the next view is compared with. -/
  targets : ∀ t, s.targets = some t → t.entries.length ≤ lim.nodes
  /-- The running tracks. -/
  tracks : s.tracks.length ≤ lim.nodes
  /-- The controls that the next view is compared with. -/
  controls : s.controls.targets.length ≤ lim.nodes
  /-- The controls that move. -/
  live : s.controls.live.length ≤ lim.nodes
  /-- The views that scroll by themselves. -/
  scroll : s.scroll.tracks.length ≤ lim.nodes

/-- Nothing moves. -/
theorem State.Bounded.empty (lim : Limits) : State.Bounded {} lim :=
  ⟨fun _ none => (nomatch none),Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

private theorem nodes_size (t : LaidOut μ lim) : (Focus.nodes t).length = Nested.nodes t := by
  rw [Focus.nodes,A11y.nodes_eq]
  induction t using Nested.induct with | step t ih =>
  rw [A11y.preorder,List.length_cons,List.length_flatMap,Nested.nodes_eq]
  have each : (t.children.attach.toList.map fun c => (A11y.preorder c.val).length) =
      (Nested.kids t).map Nested.nodes := by
    rw [show (Nested.kids t).map Nested.nodes =
      t.children.attach.toList.map (fun c => Nested.nodes c.val) by simp [Nested.kids]]
    exact List.map_congr_left fun c _ => ih c.val (Array.mem_toList_iff.mpr c.property)
  rw [each]
  omega

/-- Each view gives at most one control target and one motion. -/
theorem Controls.stage_size {prior out : Controls} {enabled force : Bool} {now : Nat}
    {session : Lifecycle.Session μ} {input : ControlInput} {model : LaidOut μ lim} {errors : List Error}
    (h : prior.stage enabled force now session input model = .ok (out,errors)) :
    out.targets.length ≤ Nested.nodes model ∧ out.live.length ≤ Nested.nodes model := by
  simp only [stage,bind,Except.bind,pure,Except.pure] at h
  split at h
  · cases h; exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  split at h <;> try contradiction
  rename_i result loop
  cases h
  have := Nested.loop_ok (fun front a => a.1.length ≤ front.length ∧ a.2.1.length ≤ front.length)
    ⟨Nat.le_refl _,Nat.le_refl _⟩ (by
      intro front x a s _ h step
      simp only [List.length_append,List.length_cons,List.length_nil]
      repeat' split at step
      all_goals first | contradiction | skip
      all_goals
        cases step
        refine ⟨_,rfl,?_⟩
        simp only [List.length_cons]
        omega) loop
  rw [nodes_size] at this
  simpa using this

/-- A published frame leaves bounded records: one for each view of the layout that the model asked for. -/
theorem State.publish_bounded {s : State} {cfg : Snapshot.Context lim} {session : Lifecycle.Session μ}
    {target : Snapshot.Frame σ μ ε lim} {out : Output σ μ ε lim}
    (h : s.publish cfg session target = .ok out) (fits : Nested.nodes target.layout.root ≤ lim.nodes) :
    (∀ t, out.state.targets = some t → t.entries.length ≤ lim.nodes) ∧
      out.state.tracks.length ≤ lim.nodes := by
  obtain ⟨current,taken,staged,targets,_⟩ := s.publish_ok cfg session target out h
  have size := Transactions.snapshot_size taken
  refine ⟨fun t eq => ?_,?_⟩
  · rw [targets] at eq
    cases eq
    omega
  · have := congrArg (fun x => x.1.tracks.length) staged
    simp only [stage] at this
    rw [← this]
    refine Nat.le_trans (List.length_filter_le ..) ?_
    unfold updates
    split
    · exact Nat.zero_le _
    split
    · exact Nat.zero_le _
    · rw [List.length_map]
      exact Nat.le_trans (Transactions.compute_size ..) (by omega)

/-! ## No animation depends on a private text (review/PLAN.md §4b) -/

private theorem Controls.stage_alike {g : String → String} {a b : Lifecycle.Session μ} (same : a.Same b)
    {x y : LaidOut μ lim} (root : x.cover g = y.cover g) (prior : Controls) (enabled force : Bool) (now : Nat)
    (input : ControlInput) : prior.stage enabled force now a input x = prior.stage enabled force now b input y := by
  have one {c d : Lifecycle.Session μ} (same : c.Same d) (t : LaidOut μ lim) :
      prior.stage enabled force now c input (t.cover g) = prior.stage enabled force now d input t := by
    unfold stage
    simp only [Focus.nodes,A11y.nodes_cover,List.forIn_map,ControlMotion.read_cover g same]
  rw [← one ⟨rfl,rfl,rfl⟩ x,root,one same]

private theorem motionIn_same {a b : Lifecycle.Session μ} (same : a.Same b)
    (table : Std.HashMap Lifecycle.Owner ControlMotion.Motion) (now : Nat) :
    motionIn table a now = motionIn table b now := by
  funext id
  simp only [motionIn,same.owner]

/-- The painted controls of two alike frames are equal. -/
theorem Controls.publish_alike {τ : Type} {g : String → String} {a b : Lifecycle.Session μ} (same : a.Same b)
    {x y : LaidOut μ lim} (model : x.cover g = y.cover g) {f : Snapshot.Frame σ μ ε lim}
    {h : Snapshot.Frame τ μ ε lim} (root : f.layout.root.cover g = h.layout.root.cover g)
    (painted : f.painted = h.painted) (prior : Controls) (enabled force : Bool) (now : Nat)
    (cfg : Snapshot.Context lim) :
    prior.publish enabled force now a cfg x f = prior.publish enabled force now b cfg y h := by
  have paint (samples) : f.layout.root.paint cfg.scale cfg.controls samples =
      h.layout.root.paint cfg.scale cfg.controls samples := by
    rw [← LaidOut.paint_cover g,root,LaidOut.paint_cover]
  simp only [publish,stage_alike same model,motionIn_same same,painted,paint]

/-- Two steps of the animation that look the same. -/
structure Output.Alike (g : String → String) (a b : Output σ μ ε lim) : Prop where
  state : a.state = b.state
  frame : a.frame.Alike g b.frame
  errors : a.errors = b.errors

private theorem State.project_alike {g : String → String} {a b : Lifecycle.Session μ} (same : a.Same b)
    {f h : Snapshot.Frame σ μ ε lim} (frame : f.Alike g h) (s : State) (cfg : Snapshot.Context lim) :
    Both (Snapshot.Frame.Alike g) (s.project cfg a f) (s.project cfg b h) := by
  have samples (now : Nat) : sampleIn (index s.tracks) a now = sampleIn (index s.tracks) b now := by
    funext id
    simp only [sampleIn,same.owner]
  unfold project
  split
  · exact .ok frame
  · dsimp only
    rw [samples]
    have root (now : Nat) : (f.layout.root.present (sampleIn (index s.tracks) b now) cfg.clip).cover g =
        (h.layout.root.present (sampleIn (index s.tracks) b now) cfg.clip).cover g := by
      rw [← LaidOut.present_cover,frame.root,LaidOut.present_cover]
    refine (Both.same (by rw [← LaidOut.paint_cover g,root,LaidOut.paint_cover])).bind fun x y eq => ?_
    subst eq
    exact .ok ⟨frame.title,frame.tree,frame.warnings,root _,frame.pass,frame.constraints,rfl⟩

/-- **Two frames that look the same move the same.** -/
theorem State.publish_alike {g : String → String} {a b : Lifecycle.Session μ} (same : a.Same b)
    {f h : Snapshot.Frame σ μ ε lim} (frame : f.Alike g h) (s : State) (cfg : Snapshot.Context lim) :
    Both (Output.Alike g) (s.publish cfg a f) (s.publish cfg b h) := by
  unfold publish
  refine (Both.same (?_ : Transactions.snapshot a f.layout.root cfg.controls =
    Transactions.snapshot b h.layout.root cfg.controls)).bind fun x y eq => ?_
  · rw [← Transactions.snapshot_cover g ⟨rfl,rfl,rfl⟩,frame.root,Transactions.snapshot_cover g same]
  subst eq
  dsimp only
  exact (project_alike same frame _ cfg).bind fun x y alike => .ok ⟨rfl,alike,rfl⟩

end LeanGtk.WindowAnimation
