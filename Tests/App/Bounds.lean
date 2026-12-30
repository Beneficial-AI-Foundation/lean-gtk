import LeanGtk.Backend.X11.Multi
import LeanGtk.Backend.Jobs
import LeanGtk.Backend.LateQueue
import LeanGtk.Backend.X11.Loop
import LeanGtk.View.Primitives
import LeanGtk.View.Builder
import Tests.Kit.Backlog

/-! # What a program can make a session keep (Plan.md §4.14 S-7, review/PLAN.md §7b)

The checks run the X11 loop against a scripted server with small limits, one below, at and above each
limit. A refused run stands beside a permitted one that differs in one command, byte or gesture. The
names of the statements are in `Spec/Stability/WindowBounds.lean`. -/

namespace Tests.App.Bounds
open LeanGtk LeanGtk.Bytes LeanGtk.X11 LeanGtk.X11.Wire

/-- The table of jobs is short, so that a program can fill it. -/
private def limits (commands bytes activations : Nat) : Limits :=
  {Limits.default with eventQueue := 128,commands,commandBytes := bytes,activations}

private def hello : ByteArray :=
  ⟨#[1,0,11,0,0,0,29,0, 7,0,0,0, 0,0,32,0, 255,255,31,0, 0,0,0,0, 3,0,255,255, 1,1,0,1,
     32,32,8,9, 0,0,0,0, 88,89,90,0, 24,32,32,0,0,0,0,0,
     42,0,0,0, 44,0,0,0, 255,255,255,0, 0,0,0,0, 0,0,0,0,
     0,4,0,3, 16,1,204,0, 1,0,1,0, 53,0,0,0, 0,1,24,1,
     24,0,1,0,0,0,0,0, 53,0,0,0, 4,8,0,1, 0,0,255,0, 0,255,0,0, 255,0,0,0, 0,0,0,0]⟩

private def packet (b : Array UInt8) : ByteArray := ⟨b ++ Array.replicate (32-b.size) 0⟩

/-- What a message asks for. The jobs have numbers, so that their order can be seen. -/
private inductive Order where
  | jobs (first count : Nat)
  | say (text : String)

private inductive Msg where
  | orders (os : List Order)
  | done (n : Nat)

private def Order.commands : Order → List (Cmd Msg Nat)
  | .jobs first count => (List.range count).map fun i => .task ⟨fun _ => .done (first+i)⟩
  | .say text => [.announce text]

private def app : Program (List Nat) Msg Nat Nat where
  init := ([],[])
  update msg m := match msg with
    | .orders os => (m,os.flatMap Order.commands)
    | .done n => (m ++ [n],[])
  scene _ := Window "A" (Spacer.onTap (.orders []))

variable {lim : Limits}

private structure World (lim : Limits) where
  client : X11.Multi.State (List Nat) Msg Nat Nat lim
  serial : Nat := 0
  windows : List UInt32 := []
  output : Array ByteArray := #[]
  /-- The jobs that were launched, in order. -/
  jobs : List (TaskId × Nat) := []
  said : List String := []
  exit : Option UInt32 := none

private def need {α : Type} (x : Option α) : Result α := match x with
  | some a => .ok a
  | none => .error (.notFound "test value")

private def World.request (s : World lim) (b : ByteArray) : Result (World lim) := do
  let n := s.serial + 1
  let (lo,hi) := (n.toUInt8,(n/256).toUInt8)
  let s := {s with serial := n}
  let say := fun b => {s with output := s.output.push b}
  match ← need b[0]? with
  | 1 =>
    let .createWindow _ id .. ← WindowRequest.decode lim ⟨65535,none⟩ b | throw (.notFound "window")
    return {s with windows := id :: s.windows}
  | 16 => return say (packet #[1,0,lo,hi,0,0,0,0,100+lo])
  | 20 | 43 | 98 | 119 => return say (packet #[1,0,lo,hi])
  | 101 => return say (packet #[1,2,lo,hi,4] |>.append (Values.ofList 0 [97,65,98,66]).words)
  | _ => return s

private def World.batch (s : World lim) (b : ByteArray) : Result (World lim) := do
  let mut s := s
  let mut pos := 0
  for _ in [:b.size] do
    if pos == b.size then return s
    let stop := pos + 4*((← need b[pos+2]?).toNat + 256*(← need b[pos+3]?).toNat)
    if stop ≤ pos || stop > b.size then throw (.notFound "request")
    s ← s.request (b.extract pos stop)
    pos := stop
  return s

/-- One input and all its continuations. An error of the loop is the result. -/
private def World.input (s : World lim) (e : X11.Multi.Input Msg Nat) : Result (World lim) := do
  let mut s := s
  let mut e := e
  for _ in [:400] do
    let (client,o) ← X11.Multi.step s.client e
    let records := o.outputs.toList.flatMap (·.records.toList)
    let jobs := records.filterMap fun x => match x.2.request with
      | .task id job => match job.run () with
        | .done n => some (id,n)
        | _ => none
      | _ => none
    let said := records.filterMap fun x => match x.2.request with | .announce t => some t | _ => none
    s ← World.batch {s with client,jobs := s.jobs ++ jobs,said := s.said ++ said} o.display
    e := .pump
    if !o.more then return {s with exit := o.exit}
  throw (.notFound "end of the input")

private def World.settle (s : World lim) : Result (World lim) := do
  let mut s := s
  for _ in [:200] do
    if s.output.isEmpty || s.exit.isSome then return s
    s ← World.input {s with output := #[]} (.display (s.output.foldl (· ++ ·) .empty))
  throw (.notFound "end of the answers")

private def World.owner (s : World lim) : Result WindowRoster.Owner :=
  need (s.client.runtime.bind (·.state.roster.owner? .main))

private def World.order (s : World lim) (os : List Order) : Result (World lim) := do
  (← s.input (.service (← s.owner) (.orders os))).settle

private def World.waiting (s : World lim) : Nat := s.client.runtime.elim 0 (·.waiting.length)

private def World.ledger (s : World lim) : Nat := s.client.runtime.elim 0 (·.activations)

/-- Job number `n` ends. -/
private def World.finish (s : World lim) (n : Nat) : Result (World lim) := do
  let (id,_) ← need (s.jobs.find? (·.2 == n))
  (← s.input (.taskDone (← s.owner) id (.done n))).settle

private def opened (font : Face lim) (app : Program (List Nat) Msg Nat Nat := app) : Result (World lim) := do
  let cfg : X11.Backend.Config Msg lim :=
    {startup := {title := "Test",size := ⟨32,32⟩},fonts := .single font}
  let (client,_) ← X11.Multi.start app cfg
  (← World.input {client} (.display hello)).settle

/-- All 128 places for jobs are taken, by turns that each stay within ten commands. -/
private def full (font : Face lim) (app : Program (List Nat) Msg Nat Nat := app) : Result (World lim) := do
  let mut s ← opened font app
  for i in [:16] do s ← s.order [.jobs (8*i) 8]
  if s.jobs.length != 128 || s.waiting != 0 then throw (.notFound "full table")
  return s

private def over {α : Type} (r : Result α) (kind : LimitKind) (value bound : Nat) : Bool :=
  match r with
  | .error (.limitExceeded k v b) => k == kind && v == value && b == bound
  | _ => false

/-- Commands behind a full table, from one message and from many. A turn over the limit is an error,
so the state before it stays the last one. Mutations: no check in `commit`, a check of the new commands
alone (`many`), or a count that is not taken down again (`drained`). -/
private def backlog (font : Face lim) : Bool := Option.isSome do
  let s ← (full font).toOption
  for n in [9,10] do
    let t ← (s.order [.jobs 200 n]).toOption
    guard (t.waiting == n && t.jobs.length == 128)
  guard (over (s.order [.jobs 200 11]) .commands 11 10)
  -- One by one, and the message after the last one that fits.
  let mut many := s
  for i in [:10] do many ← (many.order [.jobs (200+i) 1]).toOption
  guard (many.waiting == 10 && over (many.order [.jobs 210 1]) .commands 11 10)
  -- A message without commands is no problem with a full queue.
  let still ← (many.order []).toOption
  guard (still.waiting == 10)
  -- Partial drains: each end lets the oldest one go, and there is room for one more.
  let mut drained := still
  for i in [:30] do
    drained ← (drained.finish (if i < 128 then i else i+72)).toOption
    guard (drained.waiting == 9 && drained.jobs.length == 129+i)
    drained ← (drained.order [.jobs (210+i) 1]).toOption
    guard (drained.waiting == 10)
  guard (over (drained.order [.jobs 999 1]) .commands 11 10)
  guard (drained.jobs.map (·.2) == List.range 128 ++ (List.range 30).map (200 + ·))
  guard (drained.client.runtime.any (·.state.model == List.range 30))
  -- The end is not refused, also with a full queue.
  let quit ← (← (drained.input .quit).toOption).settle.toOption
  guard (quit.exit == some 0)

/-- The event for a press or release of the mouse button in the window. -/
private def World.click (s : World lim) (down : Bool) : Result ByteArray := do
  let id ← need s.windows.head?
  let code : UInt8 := if down then 4 else 5
  return packet (#[code,1,s.serial.toUInt8,(s.serial/256).toUInt8,0,0,0,1] ++
    (Fields.w32 42).data ++ (Fields.w32 id).data ++
    #[0,0,0,0, 5,0,5,0, 5,0,5,0, 0,if down then 0 else 1,1,0])

/-- A press or release of the mouse button in the window. The clock does not move. -/
private def World.button (s : World lim) (down : Bool) : Result (World lim) := do
  (← s.input (.display (← s.click down))).settle

/-- The program that asks for so many jobs when it is clicked. -/
private def clicked (n : Nat) : Program (List Nat) Msg Nat Nat :=
  {app with scene := fun _ => Window "A" (Spacer.onTap (.orders [.jobs 300 n]))}

/-- The turns after the connection is lost have the limit of all others. The end of a click was read, and waits for
its turn when the connection is lost. Behind a full table of jobs ten commands may wait, and one more is an error.
Mutation: no check after the loss. -/
private def lost (font : Face lim) : Bool := Option.isSome do
  let after := fun (waiting late : Nat) => do
    let s ← (← (← full font (clicked late)).order [.jobs 200 waiting]).button true
    -- One action for each step, so that the packet is read and nothing more.
    let (client,_) ← X11.Multi.step {s.client with cfg.quantum := 1} (.display (← s.click false))
    return (client.waiting.length,← World.input {s with client} .disconnected)
  for (waiting,late) in [(10,0),(9,1),(0,10)] do
    let (left,t) ← (after waiting late).toOption
    guard (left == 1 && t.exit == some 1 && t.waiting == 0)
  guard (over (after 10 1) .commands 11 10 && over (after 0 11) .commands 11 10)

/-- Text by its bytes: decided at once, and behind a full table. A character of two bytes counts as two.
Mutations: characters for bytes, or only the text that waits. -/
private def text (font : Face lim) : Bool := Option.isSome do
  let a (n : Nat) := Order.say ("".pushn 'a' n)
  let s ← (opened font).toOption
  for n in [19,20] do
    let t ← (s.order [a n]).toOption
    guard (t.said.map (·.utf8ByteSize) == [n] && t.waiting == 0)
  guard (over (s.order [a 21]) .commandBytes 21 20)
  guard ((s.order [.say "éééééééééé"]).isOk && over (s.order [.say "ééééééééééé"]) .commandBytes 22 20)
  -- What was said before does not count again.
  let twice ← (← (s.order [a 20]).toOption).order [a 20] |>.toOption
  guard (twice.said.length == 2)
  let s ← (full font).toOption
  let t ← (s.order [.jobs 200 1,a 12]).toOption
  let u ← (t.order [a 8]).toOption
  guard (u.waiting == 3 && u.said.isEmpty && over (t.order [a 9]) .commandBytes 21 20)
  let v ← (u.finish 0).toOption
  guard (v.waiting == 0 && v.said.map (·.length) == [12,8])

private def World.presses (s : World lim) (n : Nat) : Result (World lim) := do
  let mut s := s
  for i in [:n] do s ← s.button (i % 2 == 0)
  return s

/-- Many gestures at one reading of the clock. Mutations: no check, and a size that `tick` does not take
down (`later`). -/
private def gestures (font : Face lim) : Bool := Option.isSome do
  let s ← (opened font).toOption
  guard (s.ledger == 0)
  for n in [3,4] do guard (((← (s.presses n).toOption).ledger) == n)
  guard (over (s.presses 5) .activations 5 4)
  let four ← (s.presses 4).toOption
  let time := four.client.now + lim.activationWindow
  -- The last nanosecond of the permission, and the first one after it.
  let same ← (four.input (.clock time)).toOption
  guard (same.ledger == 4 && over (same.presses 1) .activations 5 4)
  let later ← (four.input (.clock (time+1))).toOption
  guard (((← (later.presses 4).toOption).ledger) == 4)

/-! ## Lists (`Spec/Stability/ListBounds.lean`) -/

/-- A queue of twelve and a hundred nodes. -/
private def narrow : Limits := Kit.Backlog.narrow Limits.default

/-- Two windows, each with these subscriptions to the scale, these rows, and subscriptions that hear nothing yet. -/
private def twins (ears rows : Nat) (silent : Nat := 0) : Program (List Nat) Msg Nat Nat where
  init := ([],[])
  update msg m := match msg with
    | .orders _ => (m,[])
    | .done n => (m ++ [n],[])
  scene _ :=
    let script : Kit.Backlog.Script := {lines := [],rows}
    (Window "A" (script.content 0 .done)).addWindow (.named "B") "B" (script.content 0 .done)
  subscriptions _ := .replicate ears (.scale fun _ => .done 1000) ++ .replicate silent (.activated fun _ _ => .done 0)

/-- The messages that one input makes for two windows. Each of them stays under the limit alone, so the sum
counts. The subscriptions of each window count alone. Mutations: no check, or one of the messages of the largest
window. -/
private def lists (font : Face lim) : Bool := Option.isSome do
  let opened := fun (ears rows silent : Nat) => do
    let cfg : X11.Backend.Config Msg lim :=
      {startup := {title := "Test",size := ⟨32,32⟩},fonts := .single font}
    let (client,_) ← X11.Multi.start (twins ears rows silent) cfg
    (← World.input {client} (.display hello)).settle
  -- Each window makes `ears+rows` messages, and its queue takes twelve.
  for (ears,rows) in [(60,1),(61,1)] do
    let s ← (opened ears rows 0).toOption
    let told ← s.client.runtime.map (·.state.model)
    guard (told.count 1000 == 2*ears && told.count 2000 == 2*rows)
  guard (over (opened 62 1 0) .nodes 102 100)
  for silent in [98,99] do let _ ← (opened 1 1 silent).toOption
  guard (over (opened 1 1 100) .nodes 101 100)

/-! ## The registry of a loop -/

open LeanGtk.Backend LeanGtk.Backend.Jobs

private abbrev small : Limits := {Limits.default with eventQueue := 3}
private abbrev Registry := Jobs.State Nat Nat Nat Nat small

private def effect (s : Registry) (id : Nat) : Result Registry := do
  match ← s.issue (Command.effect 0 id id : Command Nat Nat Nat) (·) with
  | .ready next => return next
  | .effect (late := some (_,wait)) .. => return wait ()
  | _ => throw (.notFound "effect")

/-- The host answers every effect later. Three wait, three more are refused with an empty reply, and the
next one is an error until a reply is delivered. Mutation: no second check. -/
private def refusals (n : Nat) : Bool := Option.isSome do
  let mut s : Registry := {}
  for i in [:6] do s ← (effect s i).toOption
  guard (s.waiting.length == 3 && s.queued.length == 3 && s.refused == 3)
  for i in [:n] do
    guard (over (effect s (6+i)) .eventQueue 4 3)
    let (reply,next) ← s.pop
    guard (reply.effect? == some (3+i,none))
    s ← (effect next (6+i)).toOption
  guard (s.waiting.length + s.queued.length == 6)

/-- Tasks that run and results that wait have one limit. -/
private def tasks (n : Nat) : Bool := Option.isSome do
  let launch (s : Registry) (id : Nat) : Result Registry := do
    match ← s.issue (Command.launch 0 id ⟨fun _ => id⟩ : Command Nat Nat Nat) (·) with
    | .launch _ next => return next id
    | _ => throw (.notFound "task")
  let mut s : Registry := {}
  for i in [:3] do s ← (launch s i).toOption
  guard (over (launch s 3) .eventQueue 4 3)
  for i in [:n] do
    let .probe active next := (s.probe id : Work Nat Nat Nat Nat Nat Registry) | none
    let (key,_) ← active.head?
    let ended := next (some (key,0))
    -- The result still has its place.
    guard (ended.handles.length == 2 && over (launch ended (3+i)) .eventQueue 4 3)
    let (_,free) ← ended.pop
    s ← (launch free (3+i)).toOption
  guard (s.handles.length == 3)

/-- Answers of other threads: three fit, the fourth is refused and changes nothing. -/
private def answers (n : Nat) : Bool := Option.isSome do
  let mut q ← (({} : LateQueue Nat small).start).toOption
  for i in [:3] do q ← (q.put i (some i)).toOption
  for i in [:n] do
    guard (over (q.put 99 none) .eventQueue 4 3 && q.size == 3)
    let (x,next) := q.take
    guard (x == some (i,some i) && next.size == 2)
    q ← (next.put (3+i) (some (3+i))).toOption
  guard (q.contents.map (·.1) == [n,n+1,n+2])

private abbrev Host := Driver.Loop.State Nat Nat Nat Nat Nat

/-- A service that takes pastes, each for as many bytes as its number says. -/
private def service : Option Host := do
  let address ← (DBus.Address.parse .default "unix:path=/tmp/example").toOption
  let cfg : DBus.Pump.Config Nat (Driver.Loop.Update Nat Nat Nat) (Driver.Notice Nat) := {
    address,initial := 0
    startup := fun s _ => .ok {model := s}
    receive := fun s _ => .ok {model := s}
    application := fun s _ => .ok {model := s} }
  let b ← (Driver.Loop.start cfg 42 0 {
    capture := fun r => r.request.ticket?
    rejected := fun o => some (.message o 7) }).toOption
  return {service := some b}

private def Host.batch (s : Host) (count bytes : Nat) : Option Host :=
  (s.sent {outputs := #[{records := Array.replicate count (⟨.main,1⟩,.paste bytes)}]} 0 none 0).toOption

private def Host.queued (s : Host) : Option (Nat × Bool) :=
  s.service.map fun b => (b.queue.size,b.excess.isSome)

/-- The commands for a service at both of its limits. The batch that goes over is whole, the next ones
add nothing and are answered at once, and then the service ends. Mutations: `gather` that also collects
after an excess, or `orphans` that says nothing then. -/
private def bus (extra : Nat) : Bool := Option.isSome do
  let s ← service
  let most := Limits.default.eventQueue
  let bytes := Limits.default.displayReply
  let ends := fun (t : Host) (kind : LimitKind) (value bound answers : Nat) => Option.isSome do
    let b ← t.service
    let e ← b.excess
    guard (over (.error e : Result Unit) kind value bound)
    let after := t.failed e
    guard (after.service.isNone && after.stats.busError.isSome && after.notices.length == answers)
  for n in [most-1,most] do guard ((← s.batch n 0).queued == some (n,false))
  let over ← s.batch (most+1) 0
  guard (over.queued == some (most+1,true) && ends over .eventQueue (most+1) most 0)
  -- In two batches, and with room in between.
  let near ← s.batch (most-1) 0
  let full ← near.batch 1 0
  guard (full.queued == some (most,false) && full.notices.isEmpty)
  let mut late ← full.batch extra 0
  guard (late.queued == some (most+extra,true) && late.notices.isEmpty)
  for i in [:3] do
    late ← late.batch extra 0
    guard (late.queued == some (most+extra,true) && late.notices.length == (i+1)*extra)
  -- The bytes. Few commands are left, so each of them has its own answer.
  for n in [bytes-1,bytes] do guard ((← s.batch 1 n).queued == some (1,false))
  let large ← s.batch 1 (bytes+1)
  guard (large.queued == some (1,true) && ends large .displayReply (bytes+1) bytes 1)
  let more ← large.batch extra 1
  guard (more.queued == some (1,true) && ends more .displayReply (bytes+1) bytes (extra+1))

/-! ## The transfer slot -/

/-- Copies a text of the next length in the list for each key. -/
private def copier : Program (List Nat) UserActivation Nat Nat where
  init := ([19,20,21,5],[])
  update token ns := match ns with
    | [] => ([],[])
    | n :: rest => (rest,[.clipboardWrite token ("".pushn 'a' n)])
  scene _ := Window "A" (Text "A")
  subscriptions _ := [.activated (fun _ t => t)]

/-- One key and all its turns: the bytes in the slot afterwards, and the refusals. -/
private def copyKey (m : Windows.Machine (List Nat) UserActivation Nat Nat lim) :
    Result (Windows.Machine (List Nat) UserActivation Nat Nat lim × List Error) := do
  let press := RawEvent.key {physical := 1,logical := .tab,down := true}
  let (m,out) ← Windows.step copier m (.native ⟨.main,1⟩ press)
  let mut m := m
  let mut records := out.records.toList
  for _ in [:20] do
    if !m.busy then break
    let (next,out) := Windows.resume copier m
    m := next
    records := records ++ out.records.toList
  return (m,records.filterMap fun x => match x.2.request with | .denied e => some e | _ => none)

/-- The slot holds a text of 19 and of 20 bytes. One of 21 is refused with the error of the limit and
never gets there, and the next copy finds the slot free. Mutation: no check in `issueOne`. -/
private def slot (font : Face lim) : Bool := Option.isSome do
  let cfg : Runtime.Config UserActivation lim :=
    {context := {fonts := .single font,constraints := .tight ⟨32,32⟩},target := {w := 32,h := 32}}
  let mut m := (← (Windows.start copier cfg .ordinary true).toOption).1
  for n in [19,20,21,5] do
    let (next,refused) ← (copyKey {m with clipboard := none}).toOption
    let held := next.clipboard.map fun x => Commands.bytes x.2.command
    if n ≤ 20 then guard (held == some n && refused.isEmpty)
    else
      let [.limitExceeded .clipboard value bound] := refused | none
      guard (held.isNone && value == n && bound == 20)
    m := next

/-- Backlog, text, gestures, the registry of a loop and the queue of its service. -/
def suite : Suite where
  name := "app.bounds"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf"
    let .ok ten := Face.parse (limits 10 1000 100) bytes | return ← expect "font" false
    let .ok twenty := Face.parse (limits 100 20 100) bytes | return ← expect "font" false
    let .ok four := Face.parse (limits 100 1000 4) bytes | return ← expect "font" false
    let .ok hundred := Face.parse narrow bytes | return ← expect "font" false
    let .ok small := Face.parse {Limits.default with clipboard := 20} bytes | return ← expect "font" false
    let h ← expect "messages of two windows: 98, 100 and 102, subscriptions: 99, 100 and 101" (lists hundred)
    let a ← expect "waiting commands: nine, ten and eleven, and partial drains" (backlog ten)
    let j ← expect "commands that wait after the connection is lost: ten and eleven" (lost ten)
    let b ← expect "text of commands: 19, 20 and 21 bytes" (text twenty)
    let c ← expect "gestures at one clock reading: three, four and five" (gestures four)
    let d ← expect "refused effects have a limit of their own" (refusals 7)
    let e ← expect "tasks and their results share a limit" (tasks 7)
    let f ← expect "late answers" (answers 7)
    let g ← expect "commands for the bus service" (bus 5)
    let i ← expect "a copy of 19, 20 and 21 bytes, and one after the refusal" (slot small)
    return a+b+c+d+e+f+g+h+i+j

end Tests.App.Bounds
