import LeanGtk.Driver.Mac
import LeanGtk.Driver.Assets
import LeanGtk.View.Gesture
import LeanGtk.View.Primitives

/-! # A window with a burst of input (Plan.md §4.6 H-3, H-9; docs/macos-frames-plan.md §5.5)

Run by `scripts/test-macos-driver.sh`. The effect handler hands a block of scrolls, drags, pinches, moves and keys to
the window, on macOS as events of AppKit (`BurstInput.m`), on every system also as records of a stand-in
(`BurstFake.c`), which checks this program and the Lean side, and nothing of AppKit.

**Why the events wait together.** The handler runs on the worker, which is also the only reader of the ring of the
shim. It waits until the main thread has handed over the whole block. So every record of a block is in the ring
before one is read. The checks still use bounds, because the window may add records of its own.

**A block ends with a key.** Nothing is merged across it, and its message starts the next block, so every block
starts from a message of the input. The key is no event of the burst.

**The limit of a block.** The ring has 4096 places (`LGTK_MAC_EVENTS`). A block of 5000 moves cannot pass: the worker
stands still while the block is handed over. If another thread asked for the block, it would be a race, and lost
with the first frame, which needs the main thread, and that is in the block. So the 5000 moves of check 6 come as 4000
and 1000: 4096 less room for the key and for records of the window itself. A last window shows what one block of 5000
does.

**A hang** ends in one of three ways: a window without an event for five seconds closes and its checks fail; a call
that does not return ends the program after 20 seconds; and the script has a limit of its own.
-/
open LeanGtk LeanGtk.Driver

@[extern "lgtk_burst_lean_real"] private opaque realWindow : IO Bool
/-- Bring the window to the front. Whether it has the keyboard. -/
@[extern "lgtk_burst_lean_front"] private opaque front : IO Bool
/-- Hand over a block of steps, five words each. The answer is 0 or an error number (`BurstInput.h`). -/
@[extern "lgtk_burst_lean_send"] private opaque sendBlock (steps : @& ByteArray) : IO UInt32
/-- The vertical distances of the last block in 1/64 points, added up as the events say them. -/
@[extern "lgtk_burst_lean_distance"] private opaque blockDistance : IO UInt32
/-- What the first event of each kind says about itself. -/
@[extern "lgtk_burst_lean_said"] private opaque firstEvents : IO String
@[extern "lgtk_burst_lean_state"] private opaque windowState : IO String

/-- One event: the kind, the place in points, and two numbers (`BurstInput.h`). -/
private structure Step where
  kind : Int32
  x : Int
  y : Int
  a : Int := 0
  b : Int := 0

private def Step.write (w : Bytes.Writer) (s : Step) : Bytes.Writer :=
  w.i32le s.kind |>.i32le (.ofInt s.x) |>.i32le (.ofInt s.y) |>.i32le (.ofInt s.a) |>.i32le (.ofInt s.b)

private def bytes (l : List Step) : ByteArray := (l.foldl Step.write (.empty (20 * l.length))).bytes

private def enter : Step := {kind := 0,x := 20,y := 20}
private def move (x y : Int) : Step := {kind := 1,x,y}
private def drag (x y : Int) : Step := {kind := 2,x,y}
private def press (x y : Int) : Step := {kind := 3,x,y}
private def release (x y : Int) : Step := {kind := 4,x,y}
/-- A key goes down and up. -/
private def key (code : Int) (char : Char) : List Step :=
  [{kind := 5,x := 0,y := 0,a := code,b := char.toNat},{kind := 6,x := 0,y := 0,a := code,b := char.toNat}]
/-- A precise scroll in pixels. -/
private def scroll (dy : Int) : Step := {kind := 7,x := 20,y := 20,b := dy}
/-- One click of a wheel. -/
private def click (dy : Int) : Step := {kind := 8,x := 20,y := 20,b := dy}
/-- The phase as in `NSEventPhase`, and the change in 1/65536. -/
private def pinch (phase change : Int) : Step := {kind := 9,x := 20,y := 20,a := phase,b := change}

/-- The key that ends a block, and the one inside a burst. -/
private def finish : List Step := key 14 'e'
private def middle : List Step := key 40 'k'

/-- What the program was told. Distances are in 1/64 points. -/
private inductive Heard where
  | scroll (d : Int)
  /-- The primary button went down at this place of the window. -/
  | press (x y : Int)
  /-- From here on the displacement from the press. -/
  | drag (x y : Int)
  | drop (x y : Int)
  | pinch (phase : MagnifyPhase) (change : Int)
  | key
  deriving DecidableEq

/-- 1/64 points as points. -/
private def points (d : Int) : String :=
  let n := (d.natAbs * 100 + 32) / 64
  let rest := if n % 100 == 0 then "" else s!".{n / 10 % 10}{n % 10}"
  s!"{if d < 0 then "-" else ""}{n / 100}{rest}"

private instance : ToString Heard where
  toString
    | .scroll d => s!"scroll {points d}"
    | .press x y => s!"press at {points x} {points y}"
    | .drag x y => s!"drag by {points x} {points y}"
    | .drop x y => s!"release after {points x} {points y}"
    | .pinch p c => s!"pinch {match p with
        | .began => "began" | .changed => "changed" | .ended => "ended" | .cancelled => "cancelled"} {c}/65536"
    | .key => "key"

private def text (l : List Heard) : String := ", ".intercalate (l.map toString)

private structure Model where
  heard : Array Heard := #[]
  /-- How far the page was scrolled, in 1/64 points. -/
  offset : Int := 0
  /-- The displacement of the drag, in 1/64 points. -/
  place : Int × Int := (0,0)
  zoom : Rat := 1
  /-- Blocks that were asked for. -/
  asked : Nat := 0
  /-- Seconds without an event. -/
  quiet : Nat := 0
  stuck : Bool := false
  over : Bool := false

private inductive Msg where
  | told (h : Heard)
  | pinched (e : MagnifyEvent)
  | key (code : UInt32) (down : Bool)
  | second
  | stored
  | other

private inductive Ask where
  | ready
  | block (i : Nat)
  | report (m : Model)

private def page : Image := Image.ofFn 100 100 fun x y => if (x / 10 + y / 10) % 2 == 0 then .ofRgb 42 53 65 else .ofRgb 200 120 40

/-- A page over the whole window. Every scroll, drag and change of a pinch of the checks changes the picture. The
page comes back after 199 points, which no block of them reaches exactly. -/
private def program (blocks : Nat) : Program Model Msg Ask Msg where
  init := ({},[.app .ready])
  subscriptions _ := [.every 1000000000 .second,.rawKeys fun e => .key e.physical e.down,
    .activated fun e _ => match e.raw with
      | .pointer {action := .down 1,position := p,..} => .told (.press p.x.units p.y.units)
      | _ => .other]
  onEffect _ msg := some msg
  scene m := Window "LeanGtk bursts" (.emit {
    kind := .custom "Page"
    props := {
      minimum := ⟨Len.ofPx 240,Len.ofPx 240⟩,clipped := true
      draw := some fun _ _ _ => .transform ⟨m.zoom,0,0,m.zoom,((m.place.1 / 64 % 199 : Int) : Rat),
        (((m.offset + m.place.2) / 64 % 199 : Int) : Rat)⟩ (.image page .nearest)}
    handlers := {
      onAdjust := some fun
        | .wheel d => some (.told (.scroll d.y.units))
        | _ => none
      onMagnify := some .pinched
      drag := some {
        changed := fun p => .told (.drag p.x.units p.y.units)
        ended := some fun p => .told (.drop p.x.units p.y.units)
        minimumDistance := 0}}})
  update msg m :=
    let add := fun (m : Model) (h : Heard) => {m with heard := m.heard.push h,quiet := 0}
    match msg with
    | .told h =>
      let m := add m h
      (match h with
        | .scroll d => {m with offset := m.offset + d}
        | .drag x y | .drop x y => {m with place := (x,y)}
        | _ => m,[])
    | .pinched e => ({add m (.pinch e.phase e.change) with zoom := e.zoom m.zoom (1/8) 8},[])
    | .key 14 true =>
      if m.over then (m,[]) else
      if m.asked < blocks then ({m with asked := m.asked+1,quiet := 0},[.app (.block m.asked)])
      else ({m with over := true},[.app (.report m)])
    | .key 40 true => (add m .key,[])
    | .key .. | .other => (m,[])
    | .second =>
      if m.over then (m,[]) else
      if m.quiet < 5 then ({m with quiet := m.quiet+1},[]) else
        let m := {m with stuck := true,over := true}
        (m,[.app (.report m)])
    | .stored => (m,[.quit])

/-- What a window left behind. -/
private structure Outcome where
  model : Model := {}
  stats : Mac.Loop.Stats := {}
  /-- Why it ended too early, if it did. -/
  fault : Option IO.Error := none
  /-- How far the events themselves say that they scroll, in 1/64 points. -/
  distance : Int := 0
  /-- What the first event of each kind says about itself. -/
  first : String := ""

private def line (text : String) : IO Unit := do
  IO.println text
  (← IO.getStdout).flush

/-- When something was last asked of the window, and what. -/
private abbrev Beat := IO.Ref (Nat × String)

private def beat (b : Beat) (what : String) : IO Unit := do b.set (← IO.monoMsNow,what)

/-- End the program if it hangs. -/
private def watch (b : Beat) (over : IO.Ref Bool) : IO Unit := do
  while !(← over.get) do
    let (since,what) ← b.get
    if (← IO.monoMsNow) > since + 20000 then
      line s!"  FAIL the program hangs: expected an end within 20 s, came nothing since {what}"
      IO.Process.forceExit 1
    IO.sleep 100

/-- Wait up to 5 seconds for the keyboard. -/
private def awaitFront : IO Unit := do
  let start ← IO.monoMsNow
  while !(← front) do
    if (← IO.monoMsNow) > start + 5000 then
      throw (.userError s!"the window did not get the keyboard within 5 s; {← windowState}")
    IO.sleep 50

private def send (steps : List Step) : IO Unit := do
  let code ← sendBlock (bytes steps)
  unless code == 0 do throw (.userError s!"handing over a block ended with error {code}; {← windowState}")

/-- One window that gets these blocks. `single` turns the merging off, and without it the default of the library
counts. -/
private def run (fonts : LayoutFonts .default) (real : Bool) (b : Beat) (name : String) (blocks : List (List Step))
    (single : Bool) : IO Outcome := do
  let out ← IO.mkRef ({} : Outcome)
  let handler := fun (ask : Ask) => do
    match ask with
    | .ready =>
      beat b s!"the first events of \"{name}\""
      awaitFront
      send (enter :: finish)
      discard firstEvents
      return none
    | .block i =>
      beat b s!"block {i+1} of \"{name}\""
      send (blocks.getD i [] ++ finish)
      let d := (← blockDistance).toInt32.toInt
      let first ← firstEvents
      out.modify fun o => {o with distance := o.distance + d,first := if i == 0 then first else o.first}
      return none
    | .report model =>
      let fault ← if model.stuck then
          some <$> do return .userError s!"no event for 5 s after block {model.asked}; {← windowState}"
        else pure none
      out.modify ({· with model,fault})
      return some Msg.stored
  beat b s!"the window of \"{name}\""
  let cfg : Mac.Loop.Config Msg .default := {backend := {fonts},size := ⟨240,240⟩,layerSurfaces := real}
  try
    let stats ← Driver.Mac.run (program blocks.length) (if single then {cfg with mergeInput := false} else cfg) handler
    out.modify ({· with stats})
  catch e => out.modify ({· with fault := some e})
  out.get

private def Outcome.scrolls (o : Outcome) : List Int :=
  o.model.heard.toList.filterMap fun | .scroll d => some d | _ => none

/-- Print the line of a check and count it if it failed. -/
private def check (failed : IO.Ref Nat) (o : Outcome) (what : String) (ok : Bool) (expected came : String) :
    IO Unit := do
  if ok && o.fault.isNone && o.stats.refused == 0 then line s!"  ok {what}: {came}" else
    failed.modify (·+1)
    let heard := o.model.heard.toList
    line s!"  FAIL {what}\n    expected: {expected}, 0 refused\n    came: {came}\n    the run: {
      (o.fault.map toString).getD "came to its end"}\n    {repr o.stats}\n    the first events: {
      "; ".intercalate (o.first.splitOn "\n")}\n    the program was told {heard.length} times, first {text (heard.take 4)}; last {
      text (heard.drop (heard.length - 4))}"

private def percent (r : Rat) : String :=
  let n := (r * 10000).floor.toNat
  s!"{n / 100}.{n / 10 % 10}{n % 10} %"

/-- A path of n places that ends exactly at the last one, from 20, 20. -/
private def path (n : Nat) (x y : Int) : List Step :=
  (List.range n).map fun (i : Nat) => drag (20 + (x-20) * (i+1) / n) (20 + (y-20) * (i+1) / n)

def main : IO UInt32 := do
  let begun ← IO.monoMsNow
  let real ← realWindow
  line s!"macos burst: {if real then "a window of AppKit" else "a stand-in for AppKit"}"
  let face ← Driver.checked (Face.parse .default Driver.FontAsset.interRegular.bytes)
  let failed ← IO.mkRef 0
  let over ← IO.mkRef false
  let b : Beat ← IO.mkRef (← IO.monoMsNow,"the start")
  let guard ← IO.asTask (prio := .dedicated) (watch b over)
  let run := fun (name : String) (blocks : List (List Step)) (single : Bool) => run (.single face) real b name blocks single
  let check := check failed

  -- One event of each kind, without merging: that they reach the program as they were made.
  let o ← run "one of each kind"
    [[move 20 20,scroll (-2),click (-1),press 20 20,drag 30 24,release 30 24,pinch 1 0,pinch 4 655,pinch 8 0]] true
  for l in o.first.splitOn "\n" do line s!"  first {l}"
  line s!"  the program was told: {text o.model.heard.toList}"
  check o "each kind of event arrives as it was made"
    (o.scrolls.length == 2 && o.scrolls.all (· > 0) && o.scrolls.sum == -o.distance &&
      o.model.heard.toList.drop 2 == [.press 1280 1280,.drag 640 256,.drop 640 256,.pinch .began 0,.pinch .changed 655,
        .pinch .ended 0])
    "a scroll and a click of the wheel with the distances of the events, a press, a drag and a release, a pinch"
    s!"{o.model.heard.size} messages, scrolled by {points o.scrolls.sum} of {points (-o.distance)} points"

  let down := List.replicate 300 (scroll (-2))
  let o ← run "scrolls" [down] false
  check o "1. 300 scrolls in one block"
    (o.distance != 0 && o.model.offset == -o.distance && o.stats.frames < 30 && o.stats.merged ≥ 200)
    s!"the offset {points (-o.distance)}, fewer than 30 frames, at least 200 merged"
    s!"offset {points o.model.offset} of {points (-o.distance)}, {o.stats.frames} frames, {o.stats.merged} merged, {
      o.scrolls.length} messages"

  let o ← run "scrolls without merging" [down] true
  check o "2. the same with mergeInput := false"
    (o.distance != 0 && o.model.offset == -o.distance && o.scrolls.length == 300 && o.stats.frames ≥ 300 &&
      o.stats.merged == 0)
    s!"the offset {points (-o.distance)}, 300 messages, at least 300 frames, 0 merged"
    s!"offset {points o.model.offset} of {points (-o.distance)}, {o.stats.frames} frames, {o.stats.merged} merged, {
      o.scrolls.length} messages"

  let o ← run "a drag" [press 20 20 :: path 300 200 140 ++ [release 200 140]] false
  let heard := o.model.heard.toList
  let last := heard.drop (heard.length - 2)
  check o "3. 300 drags between a press and a release"
    (heard.head? == some (.press 1280 1280) && last == [.drag (180*64) (120*64),.drop (180*64) (120*64)] &&
      heard.countP (· matches .drop ..) == 1)
    "first the press at 20 20, last the place 180 120 from it and then the release there, once"
    s!"{heard.length} messages, first {text (heard.take 1)}; last {text last}, {o.stats.merged} merged, {
      o.stats.frames} frames"

  let o ← run "a scroll back" [List.replicate 100 (scroll (-2)) ++ [scroll 1] ++ List.replicate 100 (scroll (-2))] false
  let signs := o.scrolls.map Int.sign
  let turns := signs.zip (0 :: signs) |>.filterMap fun (a,b) => if a == b then none else some a
  check o "4. a scroll up between 200 down"
    (o.scrolls.length ≥ 3 && turns == [1,-1,1] && o.distance != 0 && o.model.offset == -o.distance)
    s!"at least 3 scrolls, down, up and down, and the offset {points (-o.distance)}"
    s!"{o.scrolls.length} scrolls, {" ".intercalate (turns.map fun s => if s > 0 then "down" else "up")}, offset {
      points o.model.offset} of {points (-o.distance)}, {o.stats.merged} merged"

  -- Of 60 changes 59 can merge. The bound is the same share as 200 of 300.
  let o ← run "a pinch" [pinch 1 0 :: List.replicate 60 (pinch 4 655) ++ [pinch 8 0]] false
  let heard := o.model.heard.toList
  let want : Rat := (1 + 655/65536 : Rat)^60
  let off := (o.model.zoom / want - 1).abs
  check o "5. 60 pinches between a begin and an end"
    (off ≤ 1/100 && heard.head? == some (.pinch .began 0) && heard.getLast? == some (.pinch .ended 0) &&
      heard.countP (· matches .pinch .changed _) + 2 == heard.length && o.stats.merged ≥ 40 && o.stats.frames < 30)
    s!"the zoom {percent want} within 1 %, the begin first, the end last, at least 40 merged, fewer than 30 frames"
    s!"zoom {percent o.model.zoom} of {percent want}, {heard.length} messages, {
      text (heard.take 1)} to {text (heard.drop (heard.length - 1))}, {o.stats.merged} merged, {o.stats.frames} frames"

  let moves := fun (n : Nat) => (List.range n).map fun (i : Nat) => move (20 + i % 200) (20 + i / 200 * 9)
  let o ← run "moves" [moves 4000,moves 1000] false
  check o "6. 5000 moves, 4000 and 1000 in one block"
    (!o.model.stuck && o.model.asked == 2 && o.stats.merged ≥ 3333)
    "the keys after both blocks, at least 3333 merged"
    s!"{o.model.asked} blocks and the key after each, {o.stats.merged} merged, {o.stats.refused} refused, {
      o.stats.frames} frames"

  let o ← run "a key in a drag"
    [press 20 20 :: path 150 120 80 ++ middle ++ (path 150 200 140).map (fun s => {s with x := max s.x 121}) ++
      [release 200 140]] false
  let heard := o.model.heard.toList
  let before := heard.takeWhile (· != .key)
  let after := heard.drop (before.length + 1)
  let beyond := fun | Heard.drag x _ | .drop x _ => decide (x > 100*64) | _ => false
  check o "7. a key between two halves of 300 moves with the button held"
    (heard.countP (· == .key) == 1 && before.getLast? == some (.drag (100*64) (60*64)) && !before.any beyond &&
      after.all beyond && after.getLast? == some (.drop (180*64) (120*64)))
    "the key once, before it the last place of the first half (100 60), after it only places of the second"
    s!"{before.length} messages, the last {text before.getLast?.toList}, then the key, then {after.length} messages, the last {
      text after.getLast?.toList}, {o.stats.merged} merged"

  let o ← run "clicks of a wheel" [List.replicate 20 (click (-1))] false
  check o "8. 20 clicks of a wheel in one block"
    (o.scrolls.length == 20 && o.stats.merged == 0 && o.distance != 0 && o.model.offset == -o.distance)
    s!"20 scrolls, 0 merged, the offset {points (-o.distance)}"
    s!"{o.scrolls.length} scrolls, {o.stats.merged} merged, offset {points o.model.offset} of {
      points (-o.distance)}, {o.stats.frames} frames"

  -- Not one of the checks: what the limit of the ring does. ENOBUFS is 55 on macOS and 105 on Linux.
  let o ← run "one block of 5000 moves" [moves 5000] false
  match o.fault with
  | none => line s!"  note one block of 5000 moves: the run went on, {o.stats.merged} merged"
  | some e =>
    if e matches .otherError 55 _ | .otherError 105 _ then
      line s!"  note one block of 5000 moves: more than the 4096 places of the ring, so the run ended: {e}"
    else
      failed.modify (·+1)
      line s!"  FAIL one block of 5000 moves\n    expected: the full ring as the fault, or none\n    came: {e}"

  over.set true
  IO.ofExcept (← IO.wait guard)
  line s!"  {(← IO.monoMsNow) - begun} ms"
  let bad ← failed.get
  if bad > 0 then
    line s!"macos burst: {bad} checks FAILED"
    return 1
  return 0
