import LeanGtk.Widgets.PixelView
import LeanGtk.App.Deliveries
import LeanGtk.App.Fast.Latency
import LeanGtk.App.Frame
import LeanGtk.Test.Harness
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives
import LeanGtk.Widgets.Sheet
import Tests.App.Pictures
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
    -- This button is not protected, so covering is not asked. Catches a release that runs the covered button or
    -- the cover, and a rule for protected buttons that reaches this one.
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

/-! ## A protected button whose window changes (§4.6 H-4, H-8; review/PLAN.md §6, acceptance)

Every refused story stands beside one that differs in one step and is let through. The times are one
nanosecond before the threshold and at it. -/

namespace Guarded

/-- What the window shows. The protected button "a" is on the left in `plain`. -/
private inductive Face where
  | plain | relabelled | gone | renewed | disabled | hidden | moved | veil | cover | corner | glass | sheet | broken
  | priced | repriced | dearer
  deriving DecidableEq

private def faces : List Face :=
  [.plain,.relabelled,.gone,.renewed,.disabled,.hidden,.moved,.veil,.cover,.corner,.glass,.sheet,.broken,
   .priced,.repriced,.dearer]

/-- A message from 100 on shows a face, 90 does nothing, and the others are kept as taps. -/
private def ask (f : Face) : Nat := 100 + faces.idxOf f

/-- The protected buttons say 1, or 5 with the same label, and 6 if another button is in the place. "Pay 5" says 7, or 8 with
the same text, and "Pay 5000" says 9. The
right half says 2, a cover 3 and a sheet 4. None of these three is protected. -/
private def program : Program (Face × List Nat) Nat Empty Unit where
  init := ((.plain,[]),[])
  update n s := match faces[n-100]? with
    | some f => if n < 100 then (if n == 90 then s else (s.1,s.2 ++ [n]),[]) else ((f,s.2),[])
    | none => (s,[])
  scene s :=
    let half (key : String) (tap : Nat) : View Nat := Button "" tap |>.frame (some 40) (some 60) |>.id key
    let pay (label : String) (tap : Nat) : View Nat := Button label tap |>.frame (some 40) (some 60) |>.id "a"
    let empty : View Nat := View.Spacer |>.frame (some 40) (some 60) |>.id "nobody"
    let a := match s.1 with
      | .relabelled => half "a" 5
      | .priced => pay "Pay 5" 7
      | .repriced => pay "Pay 5" 8
      | .dearer => pay "Pay 5000" 9
      | .gone => empty
      | .renewed => half "another" 6
      | .disabled => (half "a" 1).disabled
      | .hidden => (half "a" 1).hidden
      -- The view that fails would say something else.
      | .broken => (List.range 40).foldl (fun v _ => v.padding 0) (half "a" 5)
      | _ => half "a" 1
    let other := View.Spacer |>.frame (some 40) (some 60) |>.onTap 2 |>.id "b"
    let row := HStack (do if s.1 == .moved then other; a else a; other) (spacing := 0)
    -- Neither takes any input. The first one has a handler.
    let above := View.Spacer |>.frame (some 80) (some 60) |>.id "above"
    let content := ZStack do
      row
      if s.1 == .cover then above.onTap 3
      if s.1 == .veil then above
      -- The button is drawn from 8 to 32. This lies over its right edge and not under the pointer.
      if s.1 == .corner then View.Spacer |>.frame (some 30) (some 10) |>.id "corner"
      if s.1 == .glass then above.opacity 0
    Window "Guarded" (if s.1 == .sheet then Sheet ⟨80,60⟩ content "ask" ⟨20,20⟩ (View.Spacer |>.onTap 4) else content)

variable {lim : Limits}

private def cfg (board : Runtime.Config Nat lim) (safe : Bool := true) : Runtime.Config Nat lim :=
  {board with host.routing.secure := fun id => safe && id.kind == .button}

/-- The state after these steps, with all their continuations. -/
private def go (first : Runtime.State (Face × List Nat) Nat lim) (acts : List Act) :
    Runtime.State (Face × List Nat) Nat lim := Id.run do
  let mut s := first
  for act in acts do
    match act with
    | .skip => s := Runtime.Latency.interrupt s
    | .input i =>
      let mut (next,out) := Runtime.step program s i
      for _ in [:8] do
        let some more := Runtime.continuation (ρ := Unit) next out | break
        (next,out) := Runtime.step program next more
      s := next
  return s

private def taps (board : Runtime.Config Nat lim) (acts : List Act) (safe : Bool := true) : List Nat :=
  (go (Runtime.start program (cfg board safe)).1 acts).model.2

/-- Over the button on the left, and over what is on the right. -/
private def inside : Point := ⟨20,30⟩
private def beside : Point := ⟨60,30⟩
private def point (a : PointerAction) (p : Point := inside) : Act :=
  .input (.native (.pointer {action := a,position := p}))
private def turn (f : Face) : Act := .input (.retry [{message := ask f}])
private def down (p : Point := inside) : Act := point (.down 1) p
private def up (p : Point := inside) : Act := point (.up 1) p

/-- Changes before the press. The pointer enters at 0 and does not move. -/
private def before (board : Board) : List (String × Bool) :=
  let half := rest/2
  let enter := [at' 0,point .enter]
  -- The window shows these faces, one after another, and then comes a click at this time.
  let click (shows : List (Nat × Face)) (time : Nat) : List Nat :=
    taps board (enter ++ shows.flatMap (fun (t,f) => [at' t,turn f]) ++ [at' time,down,up])
  -- The rest of the last button starts at `since`.
  let anew (name : String) (shows : List (Nat × Face)) (since tap : Nat) : String × Bool :=
    (name,click shows (since+rest-1) == [] && click shows (since+rest) == [tap])
  -- The rest that began at 0 goes on.
  let kept (name : String) (shows : List (Nat × Face)) (tap : Nat) : String × Bool :=
    (name,click shows (rest-1) == [] && click shows rest == [tap])
  [ kept "the threshold with nothing in between" [] 1,
    kept "the same view again" [(half,.plain)] 1,
    anew "another button under a resting pointer" [(half,.renewed)] half 6,
    anew "the old button comes back with the same key and a new lifetime" [(half,.renewed),(half+1,.plain)] (half+1) 1,
    ("a button that is gone takes no press",click [(half,.gone)] (2*rest) == []),
    anew "the same place after an empty view" [(half,.gone),(half+1,.plain)] (half+1) 1,
    anew "disabled for a moment" [(half,.disabled),(half+1,.plain)] (half+1) 1,
    ("a disabled button takes no press",click [(half,.disabled)] (2*rest) == []),
    anew "hidden for a moment" [(half,.hidden),(half+1,.plain)] (half+1) 1,
    -- A cover without a handler blocks the press as well.
    ("a later layer that takes no input blocks the press",click [(half,.veil)] (2*rest) == []),
    anew "and its removal starts the rest" [(half,.veil),(half+1,.plain)] (half+1) 1,
    -- Catches a rule that asks only under the pointer. The part that is covered is 5 pixels away.
    ("a layer over the edge of the button blocks the press",click [(rest,.corner)] rest == []),
    ("and its removal lets the next press through",click [(rest-1,.corner),(rest,.plain)] rest == [1]),
    ("a transparent layer does not",click [(rest,.glass)] rest == [1]),
    ("a layer that comes after the whole rest blocks too",click [(rest,.veil)] rest == []),
    ("a cover gets the press itself",click [(rest,.cover)] rest == [3]),
    anew "covered for a moment" [(half,.cover),(half+1,.plain)] (half+1) 1,
    anew "behind a sheet for a moment" [(half,.sheet),(half+1,.plain)] (half+1) 1,
    -- A failed redraw neither shows its button nor touches the rest of the old one.
    kept "a view that cannot be made keeps button, message and rest" [(half,.broken)] 1,
    anew "a good view after a failed one" [(half,.broken),(half+1,.renewed)] (half+1) 6,
    anew "a failed view after a good one" [(half,.renewed),(half+1,.broken)] half 6,
    -- What the code does: the lifetime counts, and not what the button says.
    kept "another label and message keep the rest" [(half,.relabelled)] 5,
    ("a button that moves away is not pressed",click [(half,.moved)] rest == [2]),
    ("a button that moves under the pointer has no rest yet",
      let come := fun time => taps board ([at' 0,point .enter beside,at' half,turn .moved,at' time,down beside,up beside])
      come (half+rest-1) == [] && come (half+rest) == [1]) ]

/-- Changes between an approved press and its release, and what a control makes of a long press. -/
private def during (board : Board) (two : Scale) : List (String × Bool) :=
  let enter := [at' 0,point .enter,at' rest]
  let held (acts : List Act) : List Nat := taps board (enter ++ [down] ++ acts ++ [up])
  let late := at' (20*rest)
  -- The longest press begins at `rest`, so it ends here.
  let limit := rest+shallow.secureHold
  let free (acts : List Act) : List Nat := taps board (enter ++ [down] ++ acts ++ [up]) false
  let holds (acts : List Act) : Bool := (go (Runtime.start program (cfg board)).1 (enter ++ [down] ++ acts)).host.route.grab.isSome
  [ ("an approved press is a click",held [] == [1]),
    -- Catches a press without a limit, and one that is over before its time.
    ("one nanosecond before the limit it still is",held [at' (limit-1)] == [1]),
    ("at the limit it is none",held [at' limit] == []),
    ("the clock alone lets the button go",holds [at' (limit-1)] && !holds [at' limit]),
    ("a move does not begin the time again",held [at' (limit-1),point .move,at' limit] == []),
    ("nor does a new view",
      held [at' (limit-1),turn .plain] == [1] && held [at' (limit-1),turn .plain,at' limit] == []),
    ("the next press has the whole time again",
      held [at' limit,up,at' (limit+1),down,at' (2*limit-rest)] == [1]),
    ("a waiting window is woken at the limit",
      Route.deadline (go (Runtime.start program (cfg board)).1 (enter ++ [down])).host.route == some limit &&
        Route.deadline (go (Runtime.start program (cfg board)).1 enter).host.route == none),
    ("a button that is not protected has no limit",free [at' (4*limit)] == [1] && free [] == [1]),
    -- A control has no limit of movement, and this one none that is as short as that of a tap.
    ("also after a long time",held [late] == [1]),
    ("also after a way around",held [point .move beside,point .move ⟨500,-40⟩,late,point .move] == [1]),
    ("not beside the button",taps board (enter ++ [down,point .move beside,up beside]) == []),
    -- The same three with a press that came too early. The long hold does not replace the rest.
    ("a refused press is none after a long time",
      taps board [at' 0,point .enter,at' (rest-1),down,late,up] == []),
    ("nor after a way around",
      taps board [at' 0,point .enter,at' (rest-1),down,point .move beside,late,point .move,up] == []),
    ("but its hold is a rest for the next press",
      taps board [at' 0,point .enter,at' (rest-1),down,at' rest,up,down,up] == [1]),
    ("a press that began on another button is none",
      taps board [at' 0,point .enter beside,down beside,point .move,late,up] == []),
    ("the rest under a held pointer counts from the arrival",
      let slide := fun time => taps board
        [at' 0,point .enter beside,down beside,at' 7,point .move,at' (7+time),up,down,up]
      slide (rest-1) == [] && slide rest == [1]),
    ("the same view keeps the press",held [turn .plain] == [1]),
    ("a failed redraw keeps the press and its message",held [turn .broken] == [1]),
    ("a button that is gone is not released",held [turn .gone] == []),
    ("nor another one in its place",held [turn .renewed] == []),
    ("nor the same key with a new lifetime",held [turn .gone,turn .plain,late] == []),
    ("nor a button that was disabled for a moment",held [turn .disabled,turn .plain,late] == []),
    ("nor one that was hidden for a moment",held [turn .hidden,turn .plain,late] == []),
    ("nor one that was behind a sheet",held [turn .sheet,turn .plain,late] == []),
    ("a button that moved is not under the pointer",held [turn .moved] == []),
    ("a cover with a handler takes the click",held [turn .cover] == []),
    -- Each of these catches a cover that is asked at the release only, or under the pointer only, or only if
    -- it takes input. The same stories with a button that is not protected are the control.
    ("and does not give it back",held [turn .cover,turn .plain] == [] && free [turn .cover,turn .plain] == [1]),
    ("a cover without a handler ends the press",held [turn .veil] == [] && free [turn .veil] == [1]),
    ("also if it goes away again",held [turn .veil,turn .plain] == [] && free [turn .veil,turn .plain] == [1]),
    ("so does one over the edge of the button",
      held [turn .corner] == [] && held [turn .corner,turn .plain] == [] && free [turn .corner] == [1]),
    ("the cover alone lets the button go",holds [turn .plain] && !holds [turn .corner]),
    ("a transparent layer is no cover",held [turn .glass] == [1]),
    ("after a cover the next press needs its own rest",
      let next := fun time => held [turn .veil,turn .plain,up,at' (rest+time),down]
      next (rest-1) == [] && next rest == [1]),
    ("a release says what the button said at the press",held [turn .relabelled] == [1] && free [turn .relabelled] == [5]),
    ("a new scale ends the press",held [.input (.scale two)] == []),
    ("a lost focus ends the press",held [.input (.native (.window (.focus false))),point .enter,late] == []),
    ("a focus that comes does not",held [.input (.native (.window (.focus true))),late] == [1]),
    ("after a lost press the next one needs its own rest",
      let next := fun time => held [turn .gone,turn .plain,up,at' (rest+time),down]
      next (rest-1) == [] && next rest == [1]) ]

/-- A click on "Pay 5", which becomes something else while it is held. -/
private def prices (board : Board) : List (String × Bool) :=
  let first := [at' 0,point .enter,turn .priced,at' (2*rest),down]
  let click (acts : List Act) (safe := true) : List Nat := taps board (first ++ acts ++ [up]) safe
  let state (acts : List Act) := (go (Runtime.start program (cfg board)).1 (first ++ acts)).host.route
  let kept (acts : List Act) : Bool := (state acts).pressed.isSome
  [ ("nothing changes",click [] == [7] && click [] false == [7]),
    -- Catches a router that sends the message of the view of now.
    ("Pay 5 becomes Pay 5000: no message",click [turn .dearer] == [] && click [turn .dearer] false == [9]),
    ("also if it becomes Pay 5 again",click [turn .dearer,turn .priced] == []),
    ("the same text with another message: the message of the press",
      click [turn .repriced] == [7] && click [turn .repriced] false == [8]),
    ("the change alone lets the button go",(state [turn .repriced]).grab.isSome && (state [turn .dearer]).grab.isNone),
    ("the next press sends the new message",
      click [turn .dearer,up,at' (4*rest),down] == [9] && click [turn .repriced,up,at' (4*rest),down] == [7,8]),
    -- What the press kept is gone with the hold, however it ends.
    ("the message is kept during the hold only",kept [] && kept [turn .repriced] && [
      [up],[turn .dearer],[turn .veil],[turn .gone],[at' (2*rest+shallow.secureHold)],
      [.input (.native (.window (.focus false)))]].all fun acts => !kept acts),
    ("a button that is not protected keeps nothing",
      (go (Runtime.start program (cfg board false)).1 first).host.route.pressed.isNone) ]

/-- Press and release with these stamps of the display, read together or `read` nanoseconds apart. -/
private def stamps (board : Board) : List (String × Bool) :=
  let click (first last : Option UInt32) (safe := true) (read : Nat := 0) : List Nat :=
    let act (a : PointerAction) (gestureTimeMs : Option UInt32) : Act :=
      .input (.native (.pointer {action := a,position := inside,gestureTimeMs}))
    taps board [at' 0,point .enter,at' rest,act (.down 1) first,at' (rest+read),act (.up 1) last] safe
  let limit : UInt32 := .ofNat (shallow.secureHold / 1000000)
  -- The counter wraps during the hold, 1 ms after the press.
  let edge : UInt32 := 0xffffffff
  let state (acts : List Act) := (go (Runtime.start program (cfg board)).1 ([at' 0,point .enter,at' rest] ++ acts)).host.route
  let at'' (a : PointerAction) (t : UInt32) : Act := .input (.native (.pointer {action := a,position := inside,gestureTimeMs := some t}))
  [ ("11 s apart and read together is too long",click (some 500) (some 11500) == []),
    ("9 s apart is a click",click (some 500) (some 9500) == [1]),
    ("so is one millisecond before the limit",click (some 500) (some (500+limit-1)) == [1]),
    ("at the limit it is none",click (some 500) (some (500+limit)) == []),
    ("the counter wraps between: 11 s",click (some edge) (some (edge+11000)) == []),
    ("the counter wraps between: 9 s",click (some edge) (some (edge+9000)) == [1]),
    ("a clock that went back says nothing",click (some 11500) (some 500) == [1]),
    ("then the time of the reading counts",click (some 11500) (some 500) (read := shallow.secureHold) == []),
    -- Half a turn is the border between long and back.
    ("almost half a turn is long",click (some 0) (some 0x7fffffff) == []),
    ("half a turn is back",click (some 0) (some 0x80000000) == [1]),
    ("no stamp on the press",click none (some 11500) == [1]),
    ("no stamp on the release",click (some 500) none == [1]),
    ("without a stamp the time of the reading counts",click none none (read := shallow.secureHold) == []),
    ("a button that is not protected has no limit",click (some 500) (some 11500) false == [1]),
    ("nothing is held afterwards",
      (state [at'' (.down 1) 500]).grab.isSome && (state [at'' (.down 1) 500,at'' (.up 1) 11500]).grab.isNone),
    ("the next press counts",taps board [at' 0,point .enter,at' rest,at'' (.down 1) 500,at'' (.up 1) 11500,
      at' (3*rest),at'' (.down 1) 11600,at'' (.up 1) 11700] == [1]),
    -- A limit of zero is no limit.
    ("the rule itself, with a limit of zero",
      !Grab.tooLong {shallow with secureHold := 0} (some 500) (some 11500) && Grab.tooLong shallow (some 500) (some 11500)) ]

/-- The buttons have a gesture recognizer too. It says 10 more than the button. -/
private def gestures (board : Board) : List (String × Bool) :=
  let run (kind : Gesture.Press.Kind) (safe : Bool) (acts : List Act) : List Nat :=
    let c := cfg board safe
    let c := {c with
      host.routing.recognizers := fun t => if t.node.source.handlers.onTap.isSome then [.press {kind}] else []
      host.routing.onGesture := fun t _ => t.node.source.handlers.onTap.map (10 + ·)}
    (go (Runtime.start program c).1 ([at' 0,point .enter,turn .priced,at' (2*rest)] ++ acts)).model.2
  let tap := run .tap true
  let double := run .doubleTap true
  [ ("a tap",tap [down,up] == [17]),
    ("a tap on a changed text gives nothing",tap [down,turn .dearer,up] == []),
    -- The gesture goes on after the first release. Catches a check that ends with the hold.
    ("a double tap",double [down,up,down,up] == [17]),
    ("a double tap with another text between gives nothing of the first",double [down,up,turn .dearer,down,up] == []),
    ("the same text between is harmless",double [down,up,turn .priced,down,up] == [17]),
    ("so is another text of a button that is not protected",run .doubleTap false [down,up,turn .dearer,down,up] == [19]) ]

/-- The model has a new button, but other messages keep the old view for a while. A press then belongs to
the button that is still shown. The rest on the new one begins with its publication and not with its
message. This catches a router that looks at the model. `wait` is the only difference. -/
private def delayed (board : Runtime.Config Nat lim) (wait : Bool) (after : Nat) :
    Option (List Nat × List Nat) := do
  let s := go (Runtime.start program (cfg board)).1 [at' 0,point .enter,at' (rest/2)]
  let late := {s with host := (Host.offer s.host ((List.replicate (if wait then 6 else 0) 90).map ({message := ·}))).state}
  -- One message in each step, so the later ones still wait.
  let step (s : Runtime.State (Face × List Nat) Nat lim) (i : HostInput Nat Unit) := (Runtime.step program s i).1
  let s := step {late with model := (.renewed,[]),dirty := true} (if wait then .clock (rest/2) else .pump)
  let s := [at' rest,down,up].foldl (init := s) fun s act => match act with
    | .input i => step s i
    | .skip => s
  let s := go s [.input .pump]
  return (s.model.2,(go s [at' after,down,up]).model.2)

private def delays (board : Runtime.Config Nat lim) : List (String × Bool) :=
  [ ("a press during a delayed frame belongs to the shown button",
      delayed board true (2*rest-1) == some ([1],[1])),
    ("the rest on the new button counts from its publication",delayed board true (2*rest) == some ([1],[1,6])),
    ("without the delay the press is refused",delayed board false (rest+rest/2-1) == some ([],[])),
    ("and the rest counts from the earlier publication",delayed board false (rest+rest/2) == some ([],[6]))]

end Guarded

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
    for (name,ok) in Guarded.before board do bad := bad + (← expect s!"before a protected press: {name}" ok)
    let .ok slow := Face.parse {shallow with msgsPerFrame := 1} bytes | return ← expect "frame font" false
    for (name,ok) in Guarded.delays {context := {fonts := .single slow,constraints := .tight ⟨80,60⟩}
                                     target := board.target} do
      bad := bad + (← expect s!"a delayed frame: {name}" ok)
    for (name,ok) in Guarded.prices board do bad := bad + (← expect s!"the message of a protected press: {name}" ok)
    for (name,ok) in Guarded.stamps board do bad := bad + (← expect s!"the stamps of a protected press: {name}" ok)
    for (name,ok) in Guarded.gestures board do bad := bad + (← expect s!"a gesture on a protected button: {name}" ok)
    for (name,ok) in Guarded.during board ⟨2,by decide⟩ do bad := bad + (← expect s!"during a protected press: {name}" ok)
    return bad + (← Pictures.checks (.single face))

end Tests.App.Frames
