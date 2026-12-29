import LeanGtk.Backend.X11.Host
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Claims of the clipboard in the X11 loop (Plan.md §4.11 C-0, C-1)

The whole host loop runs against a scripted server with a simulated clock. The user presses a key,
the program copies a little later, and the server decides when its timestamp arrives. The writer of
the host can stall without a byte, or take a few bytes at a time. The server reads the byte stream
as requests, so a request that is lost or added shifts every later answer and ends the run with an
error.

Every denied path stands beside a permitted one that differs only in time or in the owner.
-/

namespace Tests.X11.ClaimLoop
open LeanGtk LeanGtk.Backend LeanGtk.Driver

private abbrev lim : Limits := .default
private def ms : Nat := 1000000
-- Keep large Nat literals in module initializers, including after constant folding.
@[noinline] private def epoch : Nat := 40000000000

private inductive Msg where
  | gesture (second : Bool) (event : Event) (act : UserActivation)
  | copy (second : Bool)
  | shut | fin

/-- One run: times are in milliseconds. -/
private structure Script where
  /-- From the start to the key. -/
  press : Nat := 100
  /-- From the key to the command. -/
  copy : Nat := 100
  /-- From the request for a timestamp to its event. -/
  delay : Nat := 0
  /-- Attempts at the claim that send nothing, and how long each one takes. -/
  zeros : Nat := 0
  stall : Nat := 0
  /-- The most bytes of a claim that one write takes, and how long it takes. -/
  chunk : Nat := 1000
  slow : Nat := 0
  /-- Another key comes just before the timestamp. The program draws for it, so that the claim
  shares its batch with drawing requests. -/
  mix : Bool := false
  /-- When the first window closes, and when the key goes to the second one. -/
  shut : Option Nat := none
  second : Option Nat := none
  /-- The host has the writer for claims. -/
  able : Bool := true
  stop : Nat := 9000

private structure Model where
  ticks : Nat := 0
  shut : Bool := false
  first : Option UserActivation := none
  other : Option UserActivation := none

private def program (x : Script) : Program Model Msg Nat Nat where
  init := ({},[.after (x.stop*ms) .fin] ++ (x.shut.map fun t => Cmd.after (t*ms) .shut).toList)
  update msg m := match msg with
    | .gesture second e act =>
      if !(e.raw matches .key _) then (m,[])
      else if (if second then m.other else m.first).isSome then ({m with ticks := m.ticks+1},[])
      else (if second then {m with other := some act} else {m with first := some act},
        [.after (x.copy*ms) (.copy second)])
    | .copy second => match if second then m.other else m.first with
      | some act => (m,[.clipboardWrite act (if second then "second" else "first")])
      | none => (m,[])
    | .shut => ({m with shut := true},[])
    | .fin => (m,[.quit])
  subscriptions m :=
    (if m.shut then [.every (3000*ms) .fin] else [.inWindow .main (.activated (.gesture false))]) ++
    [.inWindow (.named "aux") (.activated (.gesture true))]
  scene m :=
    let aux := Window "B" (Text "B")
    if m.shut then {aux with key := .named "aux"}
    else (Window "A" (Text s!"A{m.ticks % 10}")).addWindow (.named "aux") "B" (Text "B")

/-- What the server sends by itself: a key goes down in a window, or the answer to an empty change
of this property, by window and atom. -/
private inductive Notice where
  | key (window : UInt32) (code : UInt8 := 8)
  | stamp (window atom : UInt32)

private structure World where
  script : Script
  now : Nat := epoch
  greeted : Bool := false
  serial : Nat := 0
  /-- Bytes of a request that is not complete. -/
  part : ByteArray := .empty
  output : ByteArray := .empty
  /-- Events that the server will send, by time. -/
  due : List (Nat × Notice) := []
  windows : List UInt32 := []
  owner : UInt32 := 0
  requests : Array (UInt8 × ByteArray) := #[]
  registry : XHost.Registry Msg Nat Nat := {}
  /-- Per attempt at a claim: sample, offset, and the count, or none for a refusal. -/
  attempts : Array (Nat × Nat × Option Nat) := #[]
  /-- Bytes sent by the last plain write, and whether the batch went on after it. -/
  unfinished : Bool := false
  mixed : Bool := false
  pressed : Bool := false

private abbrev X := ExceptT Error (StateM World)
private def ended : Error := .protocol "test" "script did not end"

private def hello : ByteArray :=
  ⟨#[1,0,11,0,0,0,29,0, 7,0,0,0, 0,0,32,0, 255,255,31,0, 0,0,0,0, 3,0,255,255, 1,1,0,1,
     32,32,8,9, 0,0,0,0, 88,89,90,0, 24,32,32,0,0,0,0,0,
     42,0,0,0, 44,0,0,0, 255,255,255,0, 0,0,0,0, 0,0,0,0,
     0,4,0,3, 16,1,204,0, 1,0,1,0, 53,0,0,0, 0,1,24,1,
     24,0,1,0,0,0,0,0, 53,0,0,0, 4,8,0,1, 0,0,255,0, 0,255,0,0, 255,0,0,0, 0,0,0,0]⟩

private def packet (b : Array UInt8) : ByteArray := ⟨b ++ Array.replicate (32-b.size) 0⟩
private def w32 (n : UInt32) : Array UInt8 := (X11.Wire.Fields.w32 n).data

private def World.say (s : World) (b : ByteArray) : World := {s with output := s.output ++ b}
private def World.lo (s : World) : UInt8 := s.serial.toUInt8
private def World.hi (s : World) : UInt8 := (s.serial/256).toUInt8

private def World.send (s : World) : Notice → World
  | .key window code => s.say (packet (#[2,code,s.lo,s.hi] ++ w32 7 ++ w32 42 ++ w32 window ++ w32 0 ++
      #[5,0,5,0, 5,0,5,0, 0,0,1,0]))
  | .stamp window atom => s.say (packet (#[28,0,s.lo,s.hi] ++ w32 window ++ w32 atom ++ w32 1234))

private def World.request (s : World) (b : ByteArray) : World :=
  let s := {s with serial := s.serial+1,requests := s.requests.push (b[0]?.getD 0,b)}
  let reply := fun xs : Array UInt8 => s.say (packet (#[1,0,s.lo,s.hi] ++ xs))
  let word := fun i => (b.extract i (i+4)).data.foldr (fun x n => n*256 + x.toUInt32) (0 : UInt32)
  match b[0]?.getD 0 with
  | 1 =>
    {s with windows := s.windows ++ [word 4]}
  | 16 => reply (#[0,0,0,0] ++ w32 (1000+s.serial.toUInt32))
  | 18 =>
    -- Only the empty property of the backend asks for a timestamp.
    if word 20 != 0 then s
    else
      let t := s.now + s.script.delay*ms
      let key := if s.script.mix then [(t,Notice.key (word 4) 9)] else []
      {s with due := s.due ++ key ++ [(t,.stamp (word 4) (word 8))]}
  | 22 => {s with owner := word 4}
  | 23 => reply (#[0,0,0,0] ++ w32 s.owner)
  | 20 | 43 | 98 | 119 => reply #[]
  | 101 => s.say (packet #[1,2,s.lo,s.hi,4] ++
      (X11.Wire.Values.ofList 0 [0xff09,0xff09,32,32]).words)
  | _ => s

/-- The server reads whole requests and keeps the rest. -/
private def World.accept (s : World) (b : ByteArray) : World := Id.run do
  if !s.greeted then return {s with greeted := true,output := hello}
  let mut s := {s with part := s.part ++ b}
  for _ in [:s.part.size] do
    if s.part.size < 4 then return s
    let size := 4*((s.part[2]?.getD 0).toNat + 256*(s.part[3]?.getD 0).toNat)
    if size == 0 || s.part.size < size then return s
    s := {s.request (s.part.extract 0 size) with part := s.part.extract size s.part.size}
  return s

private def World.pass (s : World) (t : Nat) : World :=
  let now := max s.now t
  let (past,due) := s.due.partition (·.1 ≤ now)
  past.foldl (fun s e => s.send e.2) {s with now,due}

/-- The keys come after both windows exist. -/
private def World.user (s : World) : World :=
  if s.pressed then s else match s.windows with
    | [a,b] =>
      let first := (s.now + s.script.press*ms,Notice.key a)
      let second := s.script.second.map fun t => (s.now + t*ms,Notice.key b)
      {s with pressed := true,due := s.due ++ [first] ++ second.toList}
    | _ => s

private def sleep (writing : Bool) (ns : Option Nat) : X Posix.Ready := do
  let s := (← get).user
  let s := s.pass s.now
  if writing || !s.output.isEmpty then
    set {s with unfinished := writing}
    return .decode ((if writing then 2 else 0) + if s.output.isEmpty then 0 else 1)
  let some stop := [ns.map (s.now + ·),(s.due.map (·.1)).min?].reduceOption.min? | throw ended
  set (s.pass stop)
  return .decode 0

/-- One guarded write, with the clock and the stalls of the script. -/
private def claim (b : ByteArray) (off : Nat) (permit : Nat → Bool) :
    X (Posix.ClaimReport b off permit) := do
  let s ← get
  let x := s.script
  if s.attempts.isEmpty then modify fun s => {s with mixed := s.unfinished}
  let note := fun n => modify fun s : World => {s with attempts := s.attempts.push (s.now,off,n)}
  let zero := (s.attempts.filter fun a => a.2.2 == some 0).size < x.zeros
  let count := if zero then 0 else min x.chunk (b.size-off)
  if bound : off + count ≤ b.size then
    let answer : X (Posix.ClaimReport b off permit) :=
      if start : off = 0 then
        if ok : permit s.now then pure (.sent ⟨count,some s.now,bound,⟨start,ok⟩⟩)
        else pure (.refused s.now start (Bool.eq_false_iff.mpr ok))
      else pure (.sent ⟨count,none,bound,Nat.pos_of_ne_zero start⟩)
    let answer ← answer
    match answer with
    | .refused .. => note none
    | .sent _ =>
      note (some count)
      modify fun s => (s.accept (b.extract off (off+count))).pass
        (s.now + (if zero then x.stall else x.slow)*ms)
    return answer
  throw ended

/-- A host that does not say how to write a claim. -/
private def plain : XHost.Ops X Unit Msg Nat Nat Nat where
  checked r := match r with | .ok a => pure a | .error e => throw e
  attempt act := do try return .ok (← act) catch e => return .error e
  defaultDisplay := pure ""
  credentials _ _ := pure (.empty,.empty)
  startupFonts _ := throw ended
  display _ k := k ()
  clock := return (← get).now
  entropy := pure .empty
  read _ n := do
    let s ← get
    if s.output.isEmpty then return none
    set {s with output := s.output.extract n s.output.size}
    return some (s.output.extract 0 n)
  write _ b off := do
    let bytes := b.extract off b.size
    modify (·.accept bytes)
    return bytes.size
  checkedWrite _ _ _ _ := throw ended
  poll _ _ _ := throw ended
  pair _ _ _ _ _ := throw ended
  wait _ writing ns := sleep writing ns
  waitPair _ _ _ _ _ := throw ended
  close _ := pure ()
  peer _ _ := throw ended
  jobs := {effect := fun _ => pure none,launch := fun _ => pure 0,check := fun _ => pure none
           cancel := fun _ => pure ()}
  get := return (← getThe World).registry
  save r := modifyThe World fun s => {s with registry := r}
  drive initial step := do
    let mut s := initial
    for _ in [:20000] do
      match ← step s with
      | .inl stats => return stats
      | .inr next => s := next
    throw ended

private def ops : XHost.Ops X Unit Msg Nat Nat Nat :=
  {plain with claimReport := fun _ b off permit => claim b off permit}

private structure Ran where
  result : Except Error Stats
  world : World

private def run (fonts : LayoutFonts lim) (x : Script) : Ran :=
  let cfg : X11.Backend.Config Msg lim :=
    {startup := {title := "Claim",size := ⟨32,32⟩},fonts,controlMotion := false}
  let r : X Stats := XHost.run (if x.able then ops else plain) () (program x) cfg .empty .empty .ordinary none .display
  let (result,world) := StateT.run (ExceptT.run r) {script := x}
  ⟨result,world⟩

private def Ran.count (r : Ran) (op : UInt8) : Nat := (r.world.requests.filter (·.1 == op)).size

private def Ran.text (r : Ran) : String :=
  let last := match r.result with
    | .ok s => s!"{s.refused} refused {(s.refusal.map Error.toMessage).getD ""}"
    | .error e => e.toMessage
  s!"claims {r.count 22}, blanks {r.count 127}, checks {r.count 23}, owner {r.world.owner}, attempts {
    r.world.attempts.map fun (t,o,n) => ((t-epoch)/ms,o,n)}, mixed {r.world.mixed}, {last}"

/-- The claim arrived whole and once, and the program heard of no refusal. -/
private def Ran.owned (r : Ran) : Bool :=
  r.count 22 == 1 && r.count 127 == 0 && r.count 23 == 1 &&
  r.world.windows[0]? == some r.world.owner && r.world.owner != 0 &&
  (r.world.requests.find? (·.1 == 22)).any (·.2.size == 16) &&
  match r.result with
  | .ok s => s.code == 0 && s.refused == 0
  | .error _ => false

/-- No claim arrived. In its place is one empty request of the same length, and the backend asks for
no owner after that. The run goes on to its normal end, so the stream is in step. -/
private def Ran.denied (r : Ran) : Bool :=
  r.count 22 == 0 && r.count 127 == 1 && r.count 23 == 0 && r.world.owner == 0 &&
  (r.world.requests.find? (·.1 == 127)).any
    (·.2 == ⟨#[127,0,4,0] ++ Array.replicate 12 0⟩) &&
  -- Requests with answers come after it, in particular those of the end.
  ((r.world.requests.toList.dropWhile (·.1 != 127)).any (·.1 == 43)) &&
  match r.result with
  | .ok s => s.code == 0 && s.refused == 1 && s.refusal == some Cmd.denied
  | .error _ => false

private def Ran.ended (r : Ran) : Bool := r.result matches .ok {code := 0,..}

private def Ran.counts (r : Ran) : List (Nat × Option Nat) := r.world.attempts.toList.map (·.2)

private def check (fonts : LayoutFonts lim) : IO Nat := do
  let mut bad := 0
  let test := fun (name : String) (r : Ran) (good : Bool) =>
    expect s!"{name} ({r.text})" good
  let timely := run fonts {}
  bad := bad + (← test "a timely claim" timely
    (timely.owned && timely.counts == [(0,some 16)]))
  -- The deadline is 5 s after the key. The command itself is in time in both runs.
  let late := run fonts {copy := 3000,delay := 2500}
  bad := bad + (← test "a timestamp after the deadline" late
    (late.denied && late.counts == [(0,none)]))
  let soon := run fonts {copy := 3000,delay := 1500}
  bad := bad + (← test "a delayed timestamp before the deadline" soon soon.owned)
  -- Every attempt that sent nothing asks again.
  let expired := run fonts {copy := 3000,zeros := 2,stall := 1500}
  bad := bad + (← test "a deadline between attempts without a byte" expired
    (expired.denied && expired.counts == [(0,some 0),(0,some 0),(0,none)]))
  let retried := run fonts {copy := 3000,zeros := 2,stall := 500}
  bad := bad + (← test "attempts without a byte in time" retried
    (retried.owned && retried.counts == [(0,some 0),(0,some 0),(0,some 16)]))
  -- The first piece is in time, the others are not. The request must still be completed.
  let pieces := run fonts {copy := 3000,chunk := 5,slow := 1000}
  bad := bad + (← test "a started claim is finished after the deadline" pieces
    (pieces.owned && pieces.counts == [(0,some 5),(5,some 5),(10,some 5),(15,some 1)] &&
      pieces.world.attempts.toList.any (·.1 > epoch + 5100*ms)))
  -- Drawing goes on, so the claim follows other requests in its batch.
  let mixed := run fonts {copy := 3000,mix := true}
  bad := bad + (← test "a claim behind other requests" mixed (mixed.world.mixed && mixed.owned))
  let mixedLate := run fonts {copy := 3000,delay := 2500,mix := true}
  bad := bad + (← test "a denied claim behind other requests" mixedLate
    (mixedLate.world.mixed && mixedLate.denied))
  -- The first window goes away while its claim waits. The next claim is for the other window.
  let replaced := run fonts {delay := 1000,shut := some 700,second := some 900}
  bad := bad + (← test "a new owner while the first claim waits" replaced
    (replaced.count 22 == 1 && replaced.count 127 == 0 &&
      replaced.world.windows[1]? == some replaced.world.owner && replaced.ended))
  let both := run fonts {second := some 900}
  bad := bad + (← test "two owners in order" both
    (both.count 22 == 2 && both.count 127 == 0 && both.ended &&
      both.world.windows[1]? == some both.world.owner))
  let unable := run fonts {able := false}
  bad := bad + (← test "a host without the writer sends no claim" unable
    (unable.count 22 == 0 && unable.world.owner == 0 && unable.result matches .error (.unsupported _)))
  return bad

/-- The pieces of a batch with a handover at 4 and a claim at 12, and the replaced batch. -/
private def pieces (claim : Option X11.Multi.ClaimFrame) : List Nat :=
  let out : X11.Multi.Output Nat Nat := {
    display := .mk ((Array.range 28).map (fun n => UInt8.ofNat n)),claim,uploadedOwners := #[],outputs := #[]
    more := false,wakeAt := none,readLimit := 0,exit := none
    attach := [{offset := 4,segment := 9,size := 64}]}
  [0,4,8,12,16].map fun off => (out.piece off).1

private def replacement (offset : Nat) (long : Bool) : ByteArray :=
  let request : Array UInt8 := if long then #[22,0,0,0,5,0,0,0] ++ Array.replicate 12 7
    else #[22,0,4,0] ++ Array.replicate 12 7
  let out : X11.Multi.Output Nat Nat := {
    display := ⟨Array.replicate offset 5 ++ request⟩,claim := some ⟨offset,3⟩,uploadedOwners := #[]
    outputs := #[],more := false,wakeAt := none,readLimit := 0,exit := none}
  (out.withdraw ⟨offset,3⟩).display

/-- The writer for claims in the loop of the X11 driver. -/
def suite : Suite where
  name := "x11.claim-loop"
  run := do
    let a ← expect "a piece stops at the claim" (pieces (some ⟨12,1⟩) == [4,12,12,28,28])
    let b ← expect "without a claim it goes to the end" (pieces none == [4,28,28,28,28])
    let c ← expect "the replaced request keeps its length"
      (replacement 8 false == ⟨Array.replicate 8 5 ++ #[127,0,4,0] ++ Array.replicate 12 0⟩ &&
       replacement 0 true == ⟨#[127,0,0,0,5,0,0,0] ++ Array.replicate 12 0⟩)
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "claim loop font" false
    return a + b + c + (← check (.single face))

end Tests.X11.ClaimLoop
