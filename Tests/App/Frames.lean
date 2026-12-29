import LeanGtk.Widgets.PixelView
import LeanGtk.App.Deliveries
import LeanGtk.App.Fast.Latency
import LeanGtk.App.Frame
import LeanGtk.Test.Harness
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives
import LeanGtk.Widgets.Sheet
import Tests.Kit.Suite

/-! # Raster and native presentation across updates (Plan.md §4.7 V-5, R-4, R-10)

The second part runs what `Spec/Security/PresentedInput.lean` states about the tree that input is tested
against (§4.6 H-1), and about the rest before a press on a protected target (H-8). The third part runs
what `Spec/Security/PresentedGrab.lean` states about the view that holds the pointer (H-4). -/

namespace Tests.App.Frames

open LeanGtk

private abbrev Cfg := Snapshot.Context Limits.default
private def target : Presentation.Target := {w := 20,h := 14,format := .bgra}
private def red := Rgba.ofRgb 200 0 0
private def blue := Rgba.ofRgb 0 0 210
private def tile {μ : Type} (n : Nat) : View μ :=
  View.Image (Image.ofFn 4 3 (fun _ _ => if n = 0 then red else blue))

private def app : Program Nat Nat Nat Unit where
  init := (0,[])
  update digit n := (n*10+digit,[.app digit])
  scene n := Window (toString n) (tile n)

private def changes (cfg : Cfg) : Bool := Id.run do
  let .ok a := Presentation.run cfg target app none 0 [] none | return false
  let #[first] := a.ops | return false
  let .ok b := Presentation.run cfg target app (some a.snapshot.tree) 0 [1,2] (some a.front)
    | return false
  let #[op] := b.ops | return false
  let [.app 1,.app 2] := b.snapshot.commands | return false
  let .ok c := Presentation.run cfg target app (some b.snapshot.tree) 12 [] (some b.front)
    | return false
  let ref := frame b.snapshot.displayList target.background a.front.surface
  return first.rect == a.front.surface.bounds && first.bytes.size == 20*14*4 &&
    b.snapshot.title == "12" && b.snapshot.model == 12 &&
    a.front.surface.get 3 3 == red && b.front.surface.get 3 3 == blue &&
    b.front.surface.bytes == ref.bytes && op.rect.contains ⟨3,3⟩ &&
    op.format == .bgra && op.bytes == Surface.rectBytes .bgra ref op.rect &&
    op.bytes.size < first.bytes.size && c.ops.isEmpty && c.front.surface.bytes == ref.bytes

private def invalidation (cfg : Cfg) : Bool := Id.run do
  let .ok a := Presentation.run cfg target app none 0 [] none | return false
  let variants := [{target with w := 10},{target with h := 7},{target with background := blue},
    {target with format := .argb},{target with force := true}]
  let tooWide := {target with w := Limits.default.side + 1}
  let .error (.limitExceeded .side _ _) :=
    Presentation.present tooWide (some a.front) a.snapshot | return false
  let .ok zero := Presentation.present {target with w := 0} (some a.front) a.snapshot
    | return false
  return zero.ops.isEmpty && zero.front.surface.bytes.size == 0 && variants.all fun t => Id.run do
    let .ok b := Presentation.present t (some a.front) a.snapshot | return false
    let #[op] := b.ops | return false
    let .full := b.delta | return false
    return op.rect == b.front.surface.bounds && op.bytes.size == 4*t.w*t.h &&
      op.format == t.format && b.front.surface.get 0 0 == t.background

private def nativePixels (cfg : Cfg) : Bool := Id.run do
  let cfg := {cfg with origin := ⟨0,0⟩, constraints := .tight ⟨20,14⟩}
  let t := {target with background := blue}
  let program := {app with scene := (fun n =>
    let pixels := Image.ofFn 20 14 fun x y =>
      if n != 0 && x == 0 && y == 0 then .transparent else red
    Window "Pixel" (PixelView.ofImage pixels))}
  let .ok a := Presentation.run cfg t program none 0 [] none | return false
  let .ok b := Presentation.run cfg t program (some a.snapshot.tree) 1 [] (some a.front)
    | return false
  return a.front.surface.bytes == (Presentation.fresh t a.snapshot.displayList).bytes &&
    b.front.surface.bytes == (Presentation.fresh t b.snapshot.displayList).bytes &&
    a.front.surface.get 0 0 == red && b.front.surface.get 0 0 == blue &&
    b.front.surface.get 19 13 == red

private def localApp : Program Nat (LocalMsg Nat) Nat Unit where
  init := (0,[])
  update m n := match m with
    | .app i => (n+i,[.app i])
    | _ => (999,[.quit])
  scene n := Window (toString n) (stateful "tile" (0 : Nat) fun count _ => tile count)

private def localBatch (cfg : Cfg) : Bool := Id.run do
  let .ok a := Presentation.runLocal cfg target localApp none 0 [] none | return false
  let edit := LocalState.setter a.snapshot.tree.id (1 : Nat)
  let .ok b := Presentation.runLocal cfg target localApp (some a.snapshot.tree)
    a.snapshot.model [.app 2,edit,.app 3] (some a.front) | return false
  let [.app 2,.app 3] := b.snapshot.commands | return false
  return b.snapshot.model == 5 && b.snapshot.title == "5" &&
    LocalState.read Nat b.snapshot.tree == some 1 && b.ops.size == 1 &&
    b.front.surface.bytes == (Presentation.fresh target b.snapshot.displayList).bytes &&
    a.front.surface.get 3 3 == red && b.front.surface.get 3 3 == blue

/-! ## The tree that input is tested against -/

/-- Few levels, so that a message can ask for a view that cannot be made. -/
private def shallow : Limits := {Limits.default with treeDepth := 24}

/-- The model is the width of the only target. From 50 on the view is too deep. The message 99 asks to
close the window. -/
private def board (full : Bool) (start : Nat := 10) : Program Nat Nat Empty Unit where
  init := (start,[])
  update n _ := (n,if n == 99 then [.closeWindow] else [])
  scene n :=
    let leaf : View Nat := View.Spacer |>.frame (some (.ofPx n)) (some 10) |>.onTap 20
    let content := (List.range (if n ≥ 50 then 40 else 0)).foldl (fun v _ => v.padding 0) leaf
    {Window "Target" content with options := {initial := some ⟨80,60⟩,fullScreen := full}}

/-- What a test can see of a window after one input. -/
private structure Look where
  /-- Whether the host got a frame of this window. -/
  drawn : Bool
  /-- Whether there was an error. -/
  failed : Bool
  /-- The frame number and the box of the presented tree, if there is one. -/
  tree : Option (Nat × Rect)
  /-- The stored width. It need not be that of the tree. -/
  stored : MaxLen
  /-- Whether a press at a place finds a target. -/
  hit : Point → Bool

private def first : WindowRoster.Owner := ⟨.main,1⟩
private abbrev Board := Runtime.Config Nat shallow

private def hits (s : Runtime.State Unit Nat shallow) (at' : Point) : Bool :=
  ((Route.context (Host.routing s.cfg.host s.subscriptions) s.host.route).bind (Grab.pick · at')).isSome

private def look (r : Headless.Multi.Round Nat Nat Empty Unit shallow) : Option Look := do
  let w ← r.machine.state.windows[first]?
  let route := w.host.route
  return {
    drawn := r.steps.any fun s => s.output.frames.any (·.owner == first)
    failed := r.steps.any fun s => !s.output.errors.isEmpty
    tree := route.root.map fun t => (route.session.frame,t.frame)
    stored := w.cfg.context.constraints.maxW, hit := hits w }

/-- The looks after the start and after each input. -/
private def looks (cfg : Board) (p : Program Nat Nat Empty Unit)
    (inputs : List (Windows.Input Nat Unit)) : Option (List Look) := do
  let mut r ← (Headless.Multi.start p cfg).toOption
  let mut seen := [← look r]
  for i in inputs do
    r ← (Headless.Multi.send p r i).toOption
    seen := (← look r) :: seen
  return seen.reverse

private def say (n : Nat) : Windows.Input Nat Unit := .service first n

private def inside : Point := ⟨5,5⟩

/-- A declaration that is refused keeps the old tree and its number. The next good one replaces it. This
catches a failure that installs the new tree, clears the old one or advances the session. -/
private def keepsFailed (cfg : Board) (broken good : Nat) : Bool := Id.run do
  let some [a,b,c] := looks cfg (board false) [say broken,say good] | return false
  let (some x,some y,some z) := (a.tree,b.tree,c.tree) | return false
  return a.drawn && !a.failed && !b.drawn && b.failed && y == x && a.hit inside && b.hit inside &&
    c.drawn && !c.failed && z.1 == x.1+1

/-- One window whose model is set first, as if a message had just changed it, and then one input. The
result has the state before the input, the one after it, and whether a view was published. -/
private def alone (cfg : Board) (n : Nat) (input : HostInput Nat Unit) :
    Runtime.State Nat Nat shallow × Runtime.State Nat Nat shallow × Bool :=
  let (s,_) := Runtime.start (board false) cfg
  let (next,out) := Runtime.step (board false) {s with model := n} input
  (s,next,out.published)

private def shown (s : Runtime.State Nat Nat shallow) : Option (Nat × Rect) :=
  s.host.route.root.map fun t => (s.host.route.session.frame,t.frame)

private def finds (s : Runtime.State Nat Nat shallow) (at' : Point) : Bool :=
  ((Route.context (Host.routing s.cfg.host s.subscriptions) s.host.route).bind (Grab.pick · at')).isSome

/-- A window whose first view fails has no tree and no target. A good first view gives it both. This
catches a claim that every open window has a last view. -/
private def blankFirst (cfg : Board) (n : Nat) (failing : Bool) : Bool :=
  let (s,out) := Runtime.start (board false n) cfg
  out.published == !failing && (shown s).isNone == failing && finds s inside == !failing && !s.closed

/-- After a resize whose view fails, the stored width is new and the tree is still the old one, so a
place outside the new width is hit. With a view that can be made it is not. This catches a witness that
reads the stored constraints. -/
private def keepsGeometry (cfg : Board) (n : Nat) (failing : Bool) : Bool := Id.run do
  let (s,next,published) := alone cfg n (.native (.window (.resized ⟨40,30⟩)))
  let far : Point := ⟨60,25⟩
  let (some x,some y) := (shown s,shown next) | return false
  return published == !failing && finds s far && next.cfg.context.constraints.maxW == .finite 40 &&
    (if failing then x == y && finds next far else y.1 == x.1+1 && y.2.x1 == 40 && !finds next far)

/-- The same for a set of windows and a view that cannot be drawn, because the surface of the host is
wider than the limit. The same event with a surface within it gives a new tree. -/
private def keepsOversized (cfg : Board) (width : Nat) (failing : Bool) : Bool := Id.run do
  let p := board false
  let .ok r := Headless.Multi.start p cfg | return false
  let r := {r with machine.state.windows := r.machine.state.windows.modify first fun w =>
    {w with cfg.target.w := width}}
  let .ok next := Headless.Multi.send p r (.native first (.window .expose)) | return false
  let (some a,some b) := (look r,look next) | return false
  let (some x,some y) := (a.tree,b.tree) | return false
  return b.drawn == !failing && b.failed == failing && b.hit inside &&
    (if failing then y == x else y.1 == x.1+1)

/-- In full screen nothing in the bar is hit and the content below it is. In a window the same place is
hit. This catches a witness with the stored constraints, or without the bar. -/
private def belowBar (cfg : Board) (full : Bool) : Bool := Id.run do
  let some [a] := looks cfg (board full) [] | return false
  let some (_,box) := a.tree | return false
  return !a.failed && a.stored == cfg.context.constraints.maxW && a.hit ⟨60,55⟩ &&
    (if full then !a.hit ⟨60,2⟩ && 0 < box.y0 else a.hit ⟨60,2⟩ && box.y0 == 0)

/-- A failed view at another scale is rolled back: tree, number and scale stay. A good one takes the
scale. This catches a scale that stays although its view was never shown. -/
private def scaleBack (cfg : Board) (n : Nat) (failing : Bool) (scale : Scale) : Bool := Id.run do
  let (s,next,published) := alone cfg n (.scale scale)
  let (some x,some y) := (shown s,shown next) | return false
  return published == !failing && s.cfg.context.scale != scale && finds next inside &&
    (if failing then x == y && next.cfg.context.scale == s.cfg.context.scale
      else y.1 == x.1+1 && next.cfg.context.scale == scale)

/-- The end of a window leaves no tree and no target. Any other event of the window keeps both. This
catches an end that keeps the old tree. -/
private def ends (cfg : Board) (event : WindowEvent) (closing : Bool) : Bool := Id.run do
  let (s,next,_) := alone cfg 10 (.native (.window event))
  return (shown s).isSome && finds s inside && (shown next).isNone == closing &&
    finds next inside == !closing

/-- A real click after a resize to half the width, beside the new width. It reaches the old target as long
as the old view is on the screen, that is if the new one could not be made. This catches a router that
tests a press against the stored geometry or against a view that failed. -/
private def clicks (cfg : Board) (n : Nat) (failing : Bool) (at' : Point) (reached : Bool) : Bool :=
  let (_,s,published) := alone cfg n (.native (.window (.resized ⟨40,30⟩)))
  let click (s : Runtime.State Nat Nat shallow) (a : PointerAction) :=
    (Runtime.step (board false) s (.native (.pointer {action := a,position := at'}))).1
  let after := [PointerAction.down 1,.up 1].foldl click s
  published == !failing && after.model == if reached then 20 else n

/-! ## The rest before a press on a protected target (§4.6 H-8) -/

/-- A step of a host: an input, or the reset that follows skipped samples. -/
private inductive Act where
  | input (i : HostInput Nat Unit)
  | skip

private def rest : Nat := shallow.secureDelay
private def at' (time : Instant) : Act := .input (.clock time)
private def point (a : PointerAction) (p : Point := inside) : Act :=
  .input (.native (.pointer {action := a,position := p}))

/-- The only target is protected if `safe`. The result is the state after these steps, and whether the
router says that samples may be skipped there. -/
private def guarded (cfg : Board) (safe : Bool) (acts : List Act) : Option (Nat × Bool) := do
  let (s,_) := Runtime.start (board false) cfg
  let r ← (Route.context (Host.routing s.cfg.host s.subscriptions) s.host.route).bind (Grab.pick · inside)
  let cfg := {cfg with host.routing.secure := fun id => safe && id == r.target.id}
  let (s,_) := Runtime.start (board false) cfg
  let done := acts.foldl (init := s) fun s act => match act with
    | .input i => (Runtime.step (board false) s i).1
    | .skip => Runtime.Latency.interrupt s
  return (done.model,Runtime.Latency.allowed .hover done)

/-- Whether the click after these steps reaches the target. -/
private def pressed (cfg : Board) (acts : List Act) (safe : Bool := true) : Option Bool :=
  (guarded cfg safe (acts ++ [point (.down 1),point (.up 1)])).map (·.1 == 20)

/-- The denied traces stand beside one that differs in one step and is let through. -/
private def rested (cfg : Board) (two : Scale) : List (String × Bool) :=
  let enter := [at' 0,point .enter,point .move]
  let half := at' (rest/2)
  let later := at' (rest/2+rest)
  -- The same view again, and the same view at another scale.
  let expose := Act.input (.native (.window .expose))
  let scale := Act.input (.scale two)
  [ -- Catches a gate that never permits.
    ("a press after the rest is let through",pressed cfg (enter ++ [at' rest]) == some true),
    -- Catches a policy that ignores the time.
    ("a press just before the end of the rest is not",pressed cfg (enter ++ [at' (rest-1)]) == some false),
    ("without protection it is",pressed cfg (enter ++ [at' (rest-1)]) false == some true),
    -- Catches a press that is judged without a sample before it.
    ("a press without a rest is not",pressed cfg [at' rest] == some false),
    -- Catches a view that resets the rest although nothing changed.
    ("a new view of the same target keeps the rest",
      pressed cfg (enter ++ [half,expose,at' rest]) == some true),
    -- Catches a change of the scale that keeps the old rest.
    ("another scale starts the rest again",pressed cfg (enter ++ [half,scale,at' rest]) == some false),
    ("and it can be completed",pressed cfg (enter ++ [half,scale,later]) == some true),
    -- Catches a departure that is not a sample.
    ("a departure starts the rest again",
      pressed cfg (enter ++ [half,point .leave,point .enter,at' rest]) == some false),
    ("and after it too",
      pressed cfg (enter ++ [half,point .leave,point .enter,later]) == some true),
    -- Catches an `interrupt` that keeps the dwell.
    ("a skip starts the rest again",
      pressed cfg (enter ++ [half,.skip,point .move,at' rest]) == some false),
    ("and after a skip too",
      pressed cfg (enter ++ [half,.skip,point .move,later]) == some true),
    -- Catches an `allowed` that does not look for protected targets.
    ("no sample is skipped above a protected target",(guarded cfg true enter).map (·.2) == some false),
    ("without protection one may be",(guarded cfg false enter).map (·.2) == some true),
    -- The reason for the clock reading that docs/embedding.md requires. The pointer comes just before the
    -- press in both traces, and only the first host says so.
    ("a clock reading before the pointer input counts the real rest",
      pressed cfg [at' 0,at' rest,point .enter] == some false),
    ("without it the rest counts from the last reading",
      pressed cfg [at' 0,point .enter,at' rest] == some true)]

private def presented (cfg : Board) (two : Scale) : List (String × Bool) := [
  ("a refused declaration keeps the presented tree",keepsFailed cfg 60 30),
  ("a failed first view presents nothing",blankFirst cfg 60 true),
  ("a good first view is presented",blankFirst cfg 30 false),
  ("a failed resize keeps the presented geometry",keepsGeometry cfg 60 true),
  ("a good resize replaces it",keepsGeometry cfg 30 false),
  ("a view that cannot be drawn keeps the tree",keepsOversized cfg (shallow.side+1) true),
  ("the same event with a good surface replaces it",keepsOversized cfg 100 false),
  ("a click reaches the view on the screen",clicks cfg 60 true ⟨60,25⟩ true),
  ("a click misses a view that was replaced",clicks cfg 30 false ⟨60,25⟩ false),
  ("a click reaches the new view",clicks cfg 30 false inside true),
  ("full screen presents the content below the bar",belowBar cfg true),
  ("a window has no bar",belowBar cfg false),
  ("a failed scale is rolled back",scaleBack cfg 60 true two),
  ("a good scale is presented",scaleBack cfg 30 false two),
  ("a closed window presents nothing",ends cfg .closed true),
  ("an exposed window keeps its tree",ends cfg .expose false)]

/-! ## Who holds the pointer (§4.6 H-4) -/

/-- What stands around the button "a" on the left half. The button "b" on the right half is always there. -/
private inductive Scene where
  | plain | gone | disabled | hidden | covered | sheet | renewed | broken
  deriving DecidableEq

private structure Stage where
  scene : Scene := .plain
  taps : List Nat := []

private def stage : Program Stage Nat Empty Unit where
  init := ({},[])
  update n s := ({s with taps := s.taps ++ [n]},[])
  scene s :=
    let half (key : String) (tap : Nat) : View Nat :=
      View.Spacer |>.frame (some 40) (some 60) |>.onTap tap |>.id key
    let a := match s.scene with
      | .gone => View.Spacer |>.frame (some 40) (some 60) |>.id "nobody"
      | .renewed => half "another" 1
      | .disabled => (half "a" 1).disabled
      | .hidden => (half "a" 1).hidden
      | .broken => (List.range 40).foldl (fun v _ => v.padding 0) (half "a" 1)
      | _ => half "a" 1
    let row := HStack (do a; half "b" 2) (spacing := 0)
    let cover : View Nat := View.Spacer |>.frame (some 80) (some 60) |>.onTap 3 |>.id "cover"
    let content := ZStack do
      row
      if s.scene == .covered then cover
    Window "Grab" (if s.scene == .sheet then Sheet ⟨80,60⟩ content "ask" ⟨20,20⟩ (half "yes" 4) else content)

/-- A step of the story: an input, or a new declaration that is published at once. -/
private inductive Beat where
  | input (i : HostInput Nat Unit)
  | show (scene : Scene)

private def left : Point := ⟨5,5⟩
private def right : Point := ⟨60,5⟩
private def outside : Point := ⟨500,-40⟩
private def mouse (a : PointerAction) (p : Point) : Beat :=
  .input (.native (.pointer {action := a,position := p}))

private def signalName : EventDispatch.Signal → String
  | .down .. => "down"
  | .up _ _ true => "tap"
  | .up .. => "up"
  | .cancel _ => "cancel"
  | _ => "sees"

/-- The deliveries of a story by the definitions of the specification, the messages of the program, and
whether the pointer is held at the end. "a" is the button that a fresh hit finds on the left at first. -/
private def tell (cfg : Board) (beats : List Beat) : Option (List String × List Nat × Bool) := do
  let start := (Runtime.start stage cfg).1
  let find (p : Point) :=
    (Route.context (Host.routing start.cfg.host start.subscriptions) start.host.route).bind (Grab.pick · p)
  let (a,b) := (← find left,← find right)
  let name (d : Grab.Delivery Nat shallow) : String :=
    let who := if d.recipient.owner == a.owner then "a" else if d.recipient.owner == b.owner then "b" else "?"
    s!"{who} {signalName d.signal}"
  let mut s := start
  let mut told := []
  for beat in beats do
    let (prior,i) : Runtime.State Stage Nat shallow × HostInput Nat Unit := match beat with
      | .input i => (s,i)
      | .show scene => ({s with model := {s.model with scene},dirty := true},.pump)
    let given := (Runtime.update .ordinary stage prior (Runtime.receiveInput stage prior i) [] i).state
    let (next,out) := Runtime.step stage prior i
    let turn := if out.published then (next.host.route.root.map (Runtime.drawnSent given)).getD []
      else if next.closed then Runtime.endedSent given else []
    told := told ++ (Runtime.inputSent prior i ++ turn).map name
    s := next
  return (told,s.model.taps,s.host.route.grab.isSome)

private def grabbed (cfg : Board) (two : Scale) : List (String × Bool) :=
  let story (beats : List Beat) (told : List String) (taps : List Nat) (held : Bool) : Bool :=
    tell cfg beats == some (told,taps,held)
  let press := mouse (.down 1) left
  let release := mouse (.up 1) left
  let window (e : WindowEvent) := Beat.input (.native (.window e))
  -- The holder is lost in the middle. A release after it activates nobody.
  let lost (b : Beat) := story [press,b,release] ["a down","a cancel"] [] false
  let kept (b : Beat) := story [press,b,release] ["a down","a tap"] [1] false
  [ -- The positive control of all traces below. Catches a router that never delivers.
    ("a click is a press and a tap of the same button",kept (.show .plain)),
    -- Catches a grab that is dropped or handed over when the pointer moves.
    ("a move over another button stays with the holder",
      story [press,mouse .move right,mouse .move left] ["a down","a sees","a sees"] [] true),
    -- Catches a release that goes to the view under the pointer, or a tap that ignores the place.
    ("a release over another button goes to the holder without a tap",
      story [press,mouse (.up 1) right] ["a down","a up"] [] false),
    ("the other button does answer its own press",
      story [mouse (.down 1) right,mouse (.up 1) right] ["b down","b tap"] [2] false),
    -- Catches a grab that ends at the edge of the window.
    ("outside the window the holder still sees moves and the release",
      story [press,mouse .move outside,mouse (.up 1) outside] ["a down","a sees","a up"] [] false),
    ("leaving the window keeps the grab",
      story [mouse .enter left,press,mouse .leave left,mouse .move outside,mouse (.up 1) outside]
        ["a sees","a down","a sees","a sees","a up"] [] false),
    ("the wheel belongs to the holder too",
      story [press,.input (.native (.scroll {position := right,delta := ⟨0,1⟩}))]
        ["a down","a sees"] [] true),
    -- Catches a press that steals a grab.
    ("another button of the mouse is an observation of the holder",
      story [press,mouse (.down 3) right,mouse (.up 3) right] ["a down","a sees","a sees"] [] true),
    -- Each of these catches a repair that leaves out its reason, or that tells twice.
    ("a button that is gone is cancelled once",lost (.show .gone)),
    ("another button in its place gets nothing",lost (.show .renewed)),
    ("a disabled button is cancelled once",lost (.show .disabled)),
    ("a hidden button is cancelled once",lost (.show .hidden)),
    ("a sheet cancels what is behind it",lost (.show .sheet)),
    ("a new scale cancels",lost (.input (.scale two))),
    ("the loss of the focus cancels",lost (window (.focus false))),
    ("the end of the window cancels",
      story [press,window .closed] ["a down","a cancel"] [] false),
    -- The other side. Catches a cancellation that comes too often.
    ("a view that cannot be made keeps the grab",kept (.show .broken)),
    ("an exposure keeps the grab",kept (window .expose)),
    ("a focus that comes keeps the grab",kept (window (.focus true))),
    -- What the code does although a reader may expect a cancellation: covering is not asked. Catches a
    -- release that runs the covered button or the cover.
    ("a covered button keeps the grab, but its release is no tap",
      story [press,.show .covered,release] ["a down","a up"] [] false),
    ("a cover that goes away again leaves the click",
      story [press,.show .covered,.show .plain,release] ["a down","a tap"] [1] false),
    -- Catches a grab without an owner.
    ("a press on nothing holds nothing",story [mouse (.down 1) outside] [] [] false),
    ("a press on a button holds",story [press] ["a down"] [] true)]

/-- What a protected button sends on release needs the rest before its press, not before its release. -/
private def releases (cfg : Board) : List (String × Bool) :=
  let enter := [at' 0,point .enter,point .move]
  [ ("a rested press is released with its message",pressed cfg (enter ++ [at' rest]) == some true),
    -- Catches a gate that is asked at the release only.
    ("a rest between press and release does not help",
      (guarded cfg true (enter ++ [point (.down 1),at' rest,point (.up 1)])).map (·.1) == some 10)]

/-! ## A first view exists (§4.7 V-5) -/

/-- The usual colored area with a tap is one of those that `area_view_exists` speaks of. -/
example (size : Size) (weight : Nat) (color : ColorValue) (message : Nat) :
    (View.Spacer size weight |>.background color |>.onTap message : View Nat).one.Area := by
  have one (n : Node Nat) (f : Node Nat → Node Nat) : (ViewM.emit n).mapNodes f = .emit (f n) := by
    simp [ViewM.mapNodes,ViewM.emit,ViewM.nodes]
  change (ViewM.mapNodes _ (ViewM.mapNodes _ (ViewM.emit _))).one.Area
  rw [one,one,ViewM.one_emit]
  cases color <;> constructor <;> rfl

private def area (color : Rgba) : Program Nat Nat Empty Unit where
  init := (0,[])
  update m _ := (m,[])
  scene _ := Window "Area" (View.Spacer |>.background color |>.onTap 7)

/-- Whether the first budget publishes a view, and whether a click on it is heard. -/
private def begins {lim : Limits} (cfg : Runtime.Config Nat lim) : Bool × Bool :=
  let (s,out) := Runtime.start (area red) cfg
  let click (s : Runtime.State Nat Nat lim) (a : PointerAction) :=
    (Runtime.step (area red) s (.native (.pointer {action := a,position := inside}))).1
  (out.published,([PointerAction.down 1,.up 1].foldl click s).model == 7)

/-- The first scene of the theorem at its bounds. The failures stand beside the same window that fits. -/
private def existing (cfg : Board) (two : Scale) : List (String × Bool) :=
  let oversized := {cfg with target.w := shallow.side+1}
  let unreadable := {cfg with context.env := ⟨[(EnvKey.reduceMotion.name,.string "maybe")]⟩}
  [ ("a plain area is published and can be clicked",begins cfg == (true,true)),
    ("at another scale too",begins {cfg with context.scale := two} == (true,true)),
    ("as large as the limit",begins {cfg with target.w := shallow.side,target.h := 1} == (true,true)),
    -- Catches a theorem without the bound of the surface, and a runtime that ignores it.
    ("a surface above the limit is not published",begins oversized == (false,false)),
    -- Catches a theorem that forgets the settings that only the animation reads.
    ("an unreadable setting is not published",begins unreadable == (false,false))]

/-- Exercise native transfers, incremental redraw, empty damage, exposure and local edits. -/
def suite : Suite where
  name := "app.frames"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "frame font" false
    let cfg : Cfg := {fonts := .single face,constraints := .unbounded,origin := ⟨2,2⟩}
    let a ← expect "full, partial and unchanged frames" (changes cfg)
    let b ← expect "resize, format, exposure, background, zero and limits" (invalidation cfg)
    let c ← expect "mixed local batch through raster" (localBatch cfg)
    let d ← expect "native frame and first-pixel transparency fallback" (nativePixels cfg)
    let .ok small := Face.parse shallow bytes | return ← expect "frame font" false
    let board : Board := {context := {fonts := .single small,constraints := .tight ⟨80,60⟩}
                          target := {w := 80,h := 60,format := .bgra}}
    let mut bad := a+b+c+d
    for (name,ok) in presented board ⟨2,by decide⟩ do bad := bad + (← expect name ok)
    for (name,ok) in rested board ⟨2,by decide⟩ do bad := bad + (← expect name ok)
    for (name,ok) in grabbed board ⟨2,by decide⟩ do bad := bad + (← expect name ok)
    for (name,ok) in releases board do bad := bad + (← expect name ok)
    for (name,ok) in existing board ⟨2,by decide⟩ do bad := bad + (← expect name ok)
    return bad

end Tests.App.Frames
