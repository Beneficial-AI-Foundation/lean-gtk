import LeanGtk.Backend.X11.Host
import LeanGtk.View.Primitives
import LeanGtk.View.Builder
import Tests.Kit.Suite

/-! # What waits for the X11 display (Plan.md §4.1 S-7, review/PLAN.md §7b)

The checks run the X11 loop against a scripted server, with small limits and one iteration to a step,
so that the longest queue of a run can be seen. A run over a limit stands beside one that just meets it.
The names of the statements are in `Spec/Stability/DisplayBounds.lean`. -/

namespace Tests.X11.DisplayBounds
open LeanGtk LeanGtk.Bytes LeanGtk.X11 LeanGtk.X11.Wire

private def small : Limits := {Limits.default with eventQueue := 128}

/-- No packet and no output over 4 KiB. -/
private def tight : Limits := {small with displayReply := 4096}

variable {lim : Limits}

private def hello : ByteArray :=
  ⟨#[1,0,11,0,0,0,29,0, 7,0,0,0, 0,0,32,0, 255,255,31,0, 0,0,0,0, 3,0,255,255, 1,1,0,1,
     32,32,8,9, 0,0,0,0, 88,89,90,0, 24,32,32,0,0,0,0,0,
     42,0,0,0, 44,0,0,0, 255,255,255,0, 0,0,0,0, 0,0,0,0,
     0,4,0,3, 16,1,204,0, 1,0,1,0, 53,0,0,0, 0,1,24,1,
     24,0,1,0,0,0,0,0, 53,0,0,0, 4,8,0,1, 0,0,255,0, 0,255,0,0, 255,0,0,0, 0,0,0,0]⟩

private def packet (b : Array UInt8) : ByteArray := ⟨b ++ Array.replicate (32-b.size) 0⟩

/-- The windows beside the main one, by number. -/
private structure Panels where
  first : Nat := 0
  count : Nat := 0

private def panels : Program Panels Panels Nat Nat where
  init := ({},[])
  update next _ := (next,[])
  scene s := (List.range s.count).foldl
    (fun w i => w.addWindow (.number (s.first+i)) "B" (Spacer.onTap {}) {initial := some ⟨8,8⟩})
    (Window "A" (Spacer.onTap {}))

private structure World (lim : Limits) where
  client : X11.Multi.State Panels Panels Nat Nat lim
  serial : Nat := 0
  /-- Windows that the server has, and the most that it had. -/
  windows : List UInt32 := []
  output : Array ByteArray := #[]
  /-- The most changes that waited, the most requests in the session, and the largest output. -/
  staged : Nat := 0
  pending : Nat := 0
  bytes : Nat := 0
  /-- Bytes of pixels that the server got. -/
  pixels : Nat := 0
  /-- No change overtook another one or came while some still waited. -/
  ordered : Bool := true
  exit : Option UInt32 := none

private def World.request (s : World lim) (b : ByteArray) : Result (World lim) := do
  let n := s.serial + 1
  let (lo,hi) := (n.toUInt8,(n/256).toUInt8)
  let s := {s with serial := n}
  let say := fun b => {s with output := s.output.push b}
  match (b[0]?.getD (0 : UInt8)) with
  | 1 =>
    let .createWindow _ id .. ← WindowRequest.decode lim ⟨65535,none⟩ b | throw (.notFound "window")
    return {s with windows := id :: s.windows}
  | 4 =>
    let .destroyWindow id ← WindowRequest.decode lim ⟨65535,none⟩ b | throw (.notFound "window")
    return {s with windows := s.windows.erase id}
  | 72 => return {s with pixels := s.pixels + (b.size-24)}
  | 16 => return say (packet #[1,0,lo,hi,0,0,0,0,100+lo])
  | 20 | 43 | 98 | 119 => return say (packet #[1,0,lo,hi])
  | 101 => return say (packet #[1,2,lo,hi,4] |>.append (Values.ofList 0 [97,65,98,66]).words)
  | _ => return s

private def World.batch (s : World lim) (b : ByteArray) : Result (World lim) := do
  let mut s := s
  let mut pos := 0
  for _ in [:b.size] do
    if pos == b.size then return s
    let stop := pos + 4*(((b[pos+2]?).getD 0).toNat + 256*((b[pos+3]?).getD 0).toNat)
    if stop ≤ pos || stop > b.size then throw (.notFound "request")
    s ← s.request (b.extract pos stop)
    pos := stop
  return s

/-- One input and all its continuations. An error of the loop is the result. -/
private def World.input (s : World lim) (e : X11.Multi.Input Panels Nat) : Result (World lim) := do
  let mut s := s
  let mut e := e
  for _ in [:20000] do
    let (client,o) ← X11.Multi.step s.client e
    let old := s.client.staged
    let new := client.staged
    s ← World.batch {s with
      client,staged := max s.staged new.length
      ordered := s.ordered && (old.isEmpty || new.isSuffixOf old)
      pending := max s.pending (client.session.elim 0 (·.pending))
      bytes := max s.bytes o.display.size} o.display
    e := .pump
    if !o.more then return {s with exit := o.exit}
  throw (.notFound "end of the input")

private def World.settle (s : World lim) : Result (World lim) := do
  let mut s := s
  for _ in [:2000] do
    if s.output.isEmpty || s.exit.isSome then return s
    s ← World.input {s with output := #[]} (.display (s.output.foldl (· ++ ·) .empty))
  throw (.notFound "end of the answers")

private def World.show (s : World lim) (p : Panels) : Result (World lim) := do
  let some o := s.client.runtime.bind (·.state.roster.owner? .main) | throw (.notFound "main window")
  (← s.input (.service o p)).settle

private def opened (font : Face lim) (quantum : Nat) (side : Len := 32) : Result (World lim) := do
  let cfg : X11.Backend.Config Panels lim :=
    {startup := {title := "Test",size := ⟨side,side⟩},fonts := .single font,quantum}
  let (client,_) ← X11.Multi.start panels cfg
  (← World.input {client} (.display hello)).settle

/-- `a` windows are replaced by `b` others at once. -/
private def replaced (font : Face lim) (a b quantum : Nat) : Result (World lim) := do
  let s ← (← opened font quantum).show ⟨0,a⟩
  World.show {s with staged := 0,pending := 0,bytes := 0} ⟨1000,b⟩

/-- The table of resource names has place for 64 windows with their two names each. All changes of a
turn that replaces 63 of them wait at once: 63 closed, 63 new and 64 frames, and all are carried out. One
window more is refused with an error. -/
private def changes (font : Face small) : Bool := Option.isSome do
  let s ← (replaced font 63 63 1).toOption
  guard (s.staged == 190 && s.staged ≤ 2*small.eventQueue && s.ordered)
  guard (s.windows.length == 64 && s.client.staged.isEmpty && s.client.due == 0)
  guard (s.pending ≤ small.eventQueue)
  -- One key table for all windows, of one key code with two symbols. Only the newest keys are remembered.
  let wire ← s.client.session
  guard (wire.keyBytes > 0 && wire.monitorBytes == 0 && wire.remembered == 63)
  let .error (.limitExceeded .eventQueue 129 128) := replaced font 63 64 1 | none
  -- The same with many iterations to a step.
  let t ← (replaced font 63 63 64).toOption
  guard (t.windows.length == 64 && t.client.staged.isEmpty && t.serial == s.serial)

/-- A window of 200 by 200 pixels has 160 000 bytes. With 4 KiB for one output they leave in many
steps, none larger than the limit. With the usual limit one step has them all. -/
private def output (narrow : Face tight) (wide : Face small) : Bool := Option.isSome do
  let s ← (opened narrow 64 200).toOption
  guard (s.bytes ≤ 4096 && s.bytes > 3000 && s.pixels == 160000)
  let t ← (opened wide 64 200).toOption
  guard (t.bytes > 160000 && t.pixels == 160000)

/-- The driver before a server that takes `rate time` bytes of one write. -/
private structure Slow where
  batch : Driver.XHost.Batch Unit Panels Panels Nat Nat
  server : World .default
  time : Instant := 0
  writes : Nat := 0
  /-- Writes that ended before their output did, and outputs that were sent whole. -/
  short : Nat := 0
  steps : Nat := 0

private def second : Nat := 1000000000

/-- `count` writes, one each second. A short write must leave the display and its output alone. -/
private def Slow.run (rate : Nat → Nat) (s : Slow) : Nat → Result Slow
  | 0 => return s
  | count+1 => do
    let b := s.batch
    let left := b.out.display.size - b.loop.off
    let n := min left (rate s.writes)
    let s := {s with writes := s.writes+1,time := s.time+second}
    match ← b.write n none s.time with
    | .retry sent keep =>
      let next := keep sent
      if next.loop.off != b.loop.off+n || next.out.display != b.out.display then throw (.notFound "the rest")
      Slow.run rate {s with batch := next,short := s.short+1} count
    | .complete sent _ (.inr go) =>
      let server ← s.server.batch b.out.display
      let answers := server.output.foldl (· ++ ·) .empty
      let next ← go {sent with buf := sent.buf ++ answers} s.time
      Slow.run rate {s with batch := next,server := {server with output := #[]},steps := s.steps+1} count
    | .complete .. => throw (.notFound "the end of the run")

/-- The first output is the setup request, and the server has said hello. -/
private def Slow.start (font : Face .default) : Result Slow := do
  let cfg : X11.Backend.Config Panels .default :=
    {startup := {title := "Test",size := ⟨200,200⟩},fonts := .single font}
  let (client,out) ← X11.Multi.start panels cfg
  let first : Driver.XHost.Batch Unit Panels Panels Nat Nat := ⟨{},client,out⟩
  let .complete sent _ (.inr go) ← first.write out.display.size none 0 | throw (.notFound "setup")
  return {batch := ← go {sent with buf := hello} 0,server := {client}}

/-- A server that takes 4000 bytes each second gets the same bytes as a fast one, and the application
waits meanwhile. One that takes nothing for nine seconds is waited for. After ten seconds the run ends
with an error, and until then nothing was added to the output. -/
private def slow (font : Face .default) : Bool := Option.isSome do
  let s ← (Slow.start font).toOption
  let fast ← (s.run (fun _ => 1000000) 60).toOption
  guard (fast.server.pixels == 160000 && fast.short == 0)
  let slow ← (s.run (fun _ => 4000) 100).toOption
  guard (slow.server.pixels == 160000 && slow.short ≥ 40 && slow.server.serial == fast.server.serial)
  -- Every write from the twentieth to the last of the pause reports nothing.
  let pause := fun first last i => if first ≤ i && i < last then 0 else 4000
  let busy ← (s.run (fun _ => 4000) 30).toOption
  guard (0 < busy.batch.loop.off && busy.batch.loop.off < busy.batch.out.display.size)
  let waited ← (s.run (pause 30 39) 120).toOption
  guard (waited.server.pixels == 160000 && waited.server.serial == fast.server.serial)
  let held ← (s.run (pause 30 100) 39).toOption
  guard (held.steps == busy.steps && held.batch.loop.off == busy.batch.loop.off)
  -- The transfer has its own deadline. This fails if `Batch.write` takes it from the state after the exchange.
  let due ← busy.batch.loop.stallAt
  let .ok (.retry _ keep) := busy.batch.write 0 none (due-1) | none
  guard ((keep {}).loop.stallAt == some due && (keep {}).loop.off == busy.batch.loop.off)
  let .error (.protocol "X11" "display write stalled") := s.run (pause 30 100) 40 | none

/-- `count` windows with a hand, of which those with an even number live, and place for `most`. -/
private def pointed (count most : Nat) : List Nat :=
  let owner := fun n => (⟨.number n,n⟩ : WindowRoster.Owner)
  let s := (List.range count).foldl (fun (s : Pointer.State) n => s.point (owner n) .pointer) {}
  (s.keep (fun o => o.birth % 2 == 0) most).views.map (·.owner.birth)

/-- Changes of the windows, the output of a step and what is left of a write. -/
def suite : Suite where
  name := "x11.display-bounds"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf"
    let .ok wide := Face.parse small bytes | return ← expect "font" false
    let .ok usual := Face.parse .default bytes | return ← expect "font" false
    let .ok narrow := Face.parse tight bytes | return ← expect "font" false
    return (← expect "63 and 64 windows replaced in one turn" (changes wide)) +
      (← expect "a frame larger than the output limit" (output narrow wide)) +
      (← expect "a slow and a stopped server" (slow usual)) +
      (← expect "shapes of closed windows are forgotten, and of those over the limit"
        (pointed 10 20 == [0,2,4,6,8] && pointed 10 5 == [0,2,4,6,8] && pointed 10 3 == [0,2,4]))

end Tests.X11.DisplayBounds
