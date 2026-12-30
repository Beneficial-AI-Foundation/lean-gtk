import LeanGtk.App.MenuCommands
import LeanGtk.App.Program
import LeanGtk.Backend.Jobs
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # What a program can make a window keep, for the loops of one window (Plan.md §4.1 S-7, review/PLAN.md §7b)

The same script for the loops of Wayland, Win32 and AppKit, each against its own stand-in for the system. The
limits are small. Every refused run stands beside a permitted one that differs in one command, byte or gesture.
`Tests/App/Bounds.lean` has the like for X11, and `Spec/Stability/WindowBounds.lean` the statements. -/

namespace Tests.Kit.Backlog
open LeanGtk

/-- Ten commands with twenty bytes of text may wait, and twelve jobs may run. -/
def limits (base : Limits) (activations : Nat := 1000) (table : Nat := 12) : Limits :=
  {base with eventQueue := table,commands := 10,commandBytes := 20,activations}

/-- The same with a hundred nodes, and with twelve messages in a budget. -/
def narrow (base : Limits) : Limits := {limits base with nodes := 100,msgsPerFrame := 12}

/-- What a program asks for. The jobs have numbers, so that their order can be seen. -/
inductive Order where
  | jobs (first count : Nat)
  | say (text : String)
  | reads (count : Nat)
  | quit

/-- The program follows a script: one line for each gesture of the user, and one for the end of its window. -/
structure Script where
  lines : List (List Order)
  farewell : List Order := []
  /-- So many reads of the clipboard follow every text that it gets. -/
  again : Nat := 0
  /-- So many more subscriptions hear the events of the window, so that its end takes several turns. -/
  mourners : Nat := 0
  /-- So many more subscriptions hear the scale of the window, each with a message of its own. -/
  ears : Nat := 0
  /-- And after the first gesture so many more. -/
  late : Nat := 0
  /-- After the first gesture so many commands with a shortcut are in force. -/
  keys : Nat := 0
  /-- The view has so many rows, and each says that it has appeared. -/
  rows : Nat := 0

/-- What it hears. -/
inductive Msg where
  | gesture | closed | done (n : Nat) | text | other

/-- An order as commands, with the messages for the end of a job and for a text of the clipboard. -/
def Order.commands {μ ε : Type} (done : Nat → μ) (text : String → μ) : Order → List (Cmd μ ε)
  | .jobs first count => (List.range count).map fun i => .task ⟨fun _ => done (first+i)⟩
  | .say words => [.announce words]
  | .reads count => .replicate count (.clipboardRead text)
  | .quit => [.quit]

private def orders (l : List Order) : List (Cmd Msg Nat) := l.flatMap (·.commands .done fun _ => .text)

/-- The view of the script. A row that appears tells the number 2000. -/
def Script.content {μ : Type} (s : Script) (gestures : Nat) (tell : Nat → μ) : ViewM μ PUnit :=
  if s.rows == 0 then Text (toString gestures) else
  VStack do for i in [:s.rows] do
    .emit ({kind := .custom "row",key := some (.int i),handlers := {onAppear := some (tell 2000)}})

/-- The subscriptions beside those that every script has. An ear tells the number 1000. -/
def Script.more {μ : Type} (s : Script) (gestures : Nat) (tell : Nat → μ) : List (LeanGtk.Sub μ) :=
  let after := fun n => if gestures == 0 then 0 else n
  let row := fun i : Nat => ({group := "A",key := toString i,title := "Row",message := tell 3000
                              shortcut := some {key := .character (Char.ofNat (0x4e00+i)),control := true}} :
    MenuCommands.Command Nat μ)
  .replicate s.mourners (.windowEvents fun _ => tell 4000) ++
    .replicate (s.ears + after s.late) (.scale fun _ => tell 1000) ++
    if after s.keys == 0 then [] else [(MenuCommands.build 0 ((List.range s.keys).map row)).subscription]

/-- What it remembers. -/
structure Model where
  gestures : Nat := 0
  done : List Nat := []
  texts : Nat := 0

/-- The program for the loops of Win32 and AppKit. -/
def program (s : Script) : Program Model Msg Nat Nat where
  init := ({},[])
  scene m := Window "Backlog" (s.content m.gestures Msg.done)
  update msg m := match msg with
    | .gesture => ({m with gestures := m.gestures+1},orders (s.lines[m.gestures]?.getD []))
    | .closed => (m,orders s.farewell)
    | .done n => ({m with done := m.done ++ [n]},[])
    | .text => ({m with texts := m.texts+1},orders [.reads s.again])
    | .other => (m,[])
  subscriptions m := .activated (fun _ _ => .gesture) :: .windowEvents (fun
    | .closed | .disconnected => .closed
    | _ => .other) :: s.more m.gestures Msg.done

/-- What can be seen of a loop between two inputs. -/
structure View where
  waiting : Nat
  live : Nat
  /-- The jobs that were launched, in order. -/
  jobs : List Nat
  done : List Nat
  exit : Option UInt32

/-- A loop with a stand-in for its system. No step moves the clock but `pass`. -/
structure Rig (S : Type) where
  start : Script → Except String S
  /-- One gesture of the user. -/
  press : S → Except String S
  /-- This job ends. -/
  finish : Nat → S → Except String S
  /-- So many nanoseconds go by. -/
  pass : Nat → S → Except String S
  /-- The native window or the connection is gone. -/
  lose : S → Except String S
  /-- A set of windows answers what still waits as denied when its last window is gone. One window carries it out. -/
  denies : Bool := false
  view : S → View

variable {S : Type}

private def need (what : String) (ok : Bool) : Except String Unit := if ok then .ok () else .error what

private def over (what : String) (r : Except String S) (kind : LimitKind) (value bound : Nat) :
    Except String Unit :=
  match r with
  | .ok _ => .error s!"{what}: accepted"
  | .error e => need s!"{what}: {e}" (e.endsWith (Error.limitExceeded kind value bound).toMessage)

private def Rig.presses (rig : Rig S) (s : S) (n : Nat) : Except String S := do
  let mut s := s
  for _ in [:n] do s ← rig.press s
  return s

/-- All twelve places for jobs are taken, by turns within the limits. The script goes on after that. -/
private def full : List (List Order) := [[.jobs 0 8],[.jobs 8 4]]

private def Rig.full (rig : Rig S) (rest : List (List Order)) (farewell : List Order := [])
    (mourners : Nat := 0) : Except String S := do
  let s ← rig.presses (← rig.start {lines := Backlog.full ++ rest,farewell,mourners}) 2
  let v := rig.view s
  need s!"a full table: {v.jobs} {v.waiting}" (v.jobs == List.range 12 && v.waiting == 0)
  return s

/-- Commands behind a full table, from one message and from many, and thirty partial drains. Mutations: no
check in `commit`; a check of the new commands alone (`many`); a load that is carried on without what was
decided (`drained`). -/
def commands (rig : Rig S) : Except String Unit := do
  for n in [9,10] do
    let v := rig.view (← rig.press (← rig.full [[.jobs 200 n]]))
    need s!"{n} commands: {v.waiting} wait" (v.waiting == n && v.jobs.length == 12)
  over "11 commands" (rig.press (← rig.full [[.jobs 200 11]])) .commands 11 10
  -- One by one, then a message without commands, and the message after the last one that fits.
  let ones := (List.range 10).map fun i => [Order.jobs (200+i) 1]
  let many ← rig.presses (← rig.full (ones ++ [[],[.jobs 210 1]])) 11
  need "ten by one" ((rig.view many).waiting == 10)
  over "eleven by one" (rig.press many) .commands 11 10
  -- Each end of a job lets the oldest command go, and there is room for one more.
  let more := (List.range 31).map fun i => [Order.jobs (210+i) 1]
  let mut s ← rig.presses (← rig.full (ones ++ more)) 10
  for i in [:30] do
    s ← rig.finish (if i < 12 then i else i+188) s
    let v := rig.view s
    need s!"drain {i}: {v.waiting}, {v.jobs}" (v.waiting == 9 && v.jobs.length == 13+i)
    s ← rig.press s
    need s!"refill {i}" ((rig.view s).waiting == 10)
  over "after the drains" (rig.press s) .commands 11 10
  let v := rig.view s
  need s!"the order {v.jobs}" (v.jobs == List.range 12 ++ (List.range 30).map (200 + ·))
  need s!"the messages {v.done}" (v.done == List.range 12 ++ (List.range 18).map (200 + ·))

/-- Text by its bytes, decided at once and behind a full table. A letter of two bytes counts as two.
Mutations: letters for bytes, or only the text that waits. -/
def text (rig : Rig S) : Except String Unit := do
  let a (n : Nat) := Order.say ("".pushn 'a' n)
  let one := fun (line : List Order) => do rig.press (← rig.start {lines := [line]})
  for n in [19,20] do
    need s!"{n} bytes" ((rig.view (← one [a n])).waiting == 0)
  over "21 bytes" (one [a 21]) .commandBytes 21 20
  let _ ← one [.say "éééééééééé"]
  over "22 bytes" (one [.say "ééééééééééé"]) .commandBytes 22 20
  -- What was decided before does not count again.
  let _ ← rig.presses (← rig.start {lines := [[a 20],[a 20]]}) 2
  let two := fun (n : Nat) => do rig.presses (← rig.full [[.jobs 200 1,a 12],[a n]]) 2
  let s ← two 8
  need "text that waits" ((rig.view s).waiting == 3)
  over "one byte more behind it" (two 9) .commandBytes 21 20
  need "a drain takes all" ((rig.view (← rig.finish 0 s)).waiting == 0)

/-- The ends of a run, each beside one that differs in one command. After the window is gone the program still says
something, in one turn or in several, and at the limit all of it is carried out. One command more is an error.
Only the last output has no limit. Mutations: a check of the last output; no check after the window is gone (the
first and the second refusal); a smaller limit then (the turns that reach ten). -/
def ends (rig : Rig S) : Except String Unit := do
  let gone := fun (waiting : Nat) (farewell : List Order) (mourners : Nat) => do
    rig.lose (← rig.press (← rig.full [[.jobs 200 waiting]] farewell mourners))
  let last := List.range 12 ++ (List.range 10).map (200 + ·)
  for (waiting,farewell,mourners) in [(10,[],0),(9,[Order.jobs 209 1],0),(9,[.jobs 209 1],3)] do
    let v := rig.view (← gone waiting farewell mourners)
    need s!"a lost window with {waiting} commands: {v.exit}, {v.jobs}" (v.exit == some 0)
    need s!"the last effects: {v.jobs}" (v.jobs == if rig.denies then List.range 12 else last)
  over "one command more than there is place for" (gone 10 [.jobs 300 1] 3) .commands 11 10
  over "eleven commands behind an empty queue" (gone 0 [.jobs 300 11] 3) .commands 11 10
  over "the same without the loss" (rig.presses (← rig.full [[.jobs 200 10],[.jobs 300 1]]) 2) .commands 11 10
  -- The last output has a turn's worth of commands and one more.
  let words := fun n => List.replicate n (Order.say "a")
  let quit ← rig.press (← rig.start {lines := [words 10 ++ [.quit]]})
  need s!"a last output: {(rig.view quit).exit}" ((rig.view quit).exit == some 0)
  over "the same without the end" (do rig.press (← rig.start {lines := [words 11]})) .commands 11 10

/-- Many gestures at one reading of the clock, for a rig with four activations. Mutations: no check, and a
size that `tick` does not take down (the last line). -/
def gestures (rig : Rig S) (window : Nat) : Except String Unit := do
  let s ← rig.start {lines := []}
  for n in [3,4] do
    let live := (rig.view (← rig.presses s n)).live
    need s!"{n} gestures: {live}" (live == n)
  over "5 gestures" (rig.presses s 5) .activations 5 4
  let four ← rig.presses s 4
  -- The last nanosecond of the permission, and the first one after it.
  let same ← rig.pass window four
  need "the last moment" ((rig.view same).live == 4)
  over "a gesture then" (rig.press same) .activations 5 4
  let later ← rig.presses (← rig.pass (window+1) four) 4
  need "after the window" ((rig.view later).live == 4)

/-- The lists that a turn leaves, for a rig with a hundred nodes. The first view makes one message for each
subscription to the scale and one for each row, and the queue takes twelve. Mutations: no check of the messages;
no check of the subscriptions; a check of their number that leaves out what the commands carry. -/
def lists (rig : Rig S) : Except String Unit := do
  let one := fun (s : Script) => do rig.press (← rig.start s)
  let told := fun (s : S) n => (rig.view s).done.count n
  -- Nothing is lost at the limit.
  for rows in [13,14] do
    let s ← rig.start {lines := [],ears := 98,rows}
    need s!"{rows} rows: {told s 1000} {told s 2000}" (told s 1000 == 98 && told s 2000 == rows)
  over "a row more" (rig.start {lines := [],ears := 98,rows := 15}) .nodes 101 100
  -- The script has two subscriptions of its own. Those that come later hear the scale too.
  for late in [97,98] do need "late ones" (told (← one {lines := [],late}) 1000 == late)
  over "one more" (one {lines := [],late := 99}) .nodes 101 100
  let _ ← rig.start {lines := [],ears := 98}
  over "one more at the start" (rig.start {lines := [],ears := 99}) .nodes 101 100
  -- A command with a shortcut counts three times, and the subscription once.
  for late in [0,1] do let _ ← one {lines := [],keys := 32,late}
  over "commands" (one {lines := [],keys := 32,late := 2}) .nodes 101 100

/-- All of it as a number of failures. `few` is a rig with four activations, `narrow` one with a hundred
nodes and twelve messages in a budget. -/
def checks {T U : Type} (rig : Rig S) (few : Rig T) (narrow : Rig U) (window : Nat) : IO Nat := do
  let mut bad := 0
  for (name,result) in [("commands",commands rig),("text",text rig),("ends",ends rig),
      ("gestures",gestures few window),("lists",lists narrow)] do
    if let .error why := result then IO.eprintln s!"{name}: {why}"
    bad := bad + (← expect s!"what a program can pile up: {name}" result.isOk)
  return bad

/-! ## A host for the loops of Win32 and AppKit -/

/-- The clock moves only when a test says so. A job is its number, and it ends when the test says so. -/
structure Host where
  now : Nat := 40000000000
  input : List ByteArray := []
  jobs : List Nat := []
  ended : List Nat := []
  /-- Waits without anything between them. -/
  idle : Nat := 0

abbrev H := EStateM String Host

/-- A record that is there, or none at once. -/
def next : H (Option ByteArray) := modifyGet fun h => match h.input with
  | b :: rest => (some b,{h with input := rest,idle := 0})
  | [] => (none,{h with idle := h.idle+1})

/-- The jobs of this host. -/
def jobs : LeanGtk.Backend.Jobs.Ops H Msg Nat Nat Nat where
  effect := fun _ => pure none
  launch := fun run => do
    let .done n := run () | throw "another task"
    modify fun h => {h with jobs := h.jobs ++ [n],idle := 0}
    return n
  check := fun n => modifyGet fun h =>
    if h.ended.contains n then (some (.done n),{h with ended := h.ended.erase n,idle := 0}) else (none,h)
  cancel := fun _ => pure ()

/-- A loop with its host. A loop that has ended is on the left. -/
structure Running (Ended Loop : Type) where
  host : Host := {}
  loop : Sum Ended Loop

/-- A time after which the window is closed, much later than the end of every gesture. -/
@[noinline] def closing : Nat := 1000000000000000

/-- Turns until the loop only waits. -/
def Running.go {E L : Type} (perform : L → H (Result (Sum E L))) (s : Running E L) :
    Except String (Running E L) := do
  let mut s := {s with host.idle := 0}
  for _ in [:5000] do
    let .inr loop := s.loop | return s
    if s.host.idle ≥ 8 then return s
    match (perform loop).run s.host with
    | .error e _ => throw e
    | .ok (.error e) _ => throw e.toMessage
    | .ok (.ok next) host => s := {host,loop := next}
  throw "no end"

end Tests.Kit.Backlog
