import LeanGtk.Backend.X11.Portal
import LeanGtk.Backend.X11.Host
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Messages to the desktop service in the X11 loop (Plan.md §4.11 C-0, C-1)

The whole host loop runs with the portal service against two scripted peers with one simulated
clock: a display server, and a D-Bus service that reads the byte stream as a real one would. No
socket is opened. The user presses a key, the program asks for a notification a little later, and
the writer of the host can stall without a byte, take a few bytes at a time, or lose its peer.

The writer that only counts (`checkedWrite`) says that it sent everything. The loop must never ask
it, because such a count carries no permission.

Every denied path stands beside a permitted one that differs only in time, in the owner or in the
peer.
-/

namespace Tests.X11.PortalLoop
open LeanGtk LeanGtk.Backend LeanGtk.Driver LeanGtk.DBus LeanGtk.DBus.Wire

private abbrev lim : Limits := .default
private def ms : Nat := 1000000

/-- Later than the end of every script. A constant, so that it is made once and not at each call. -/
@[noinline] private def sixSeconds : Nat := 6000000000
-- Keep large Nat literals in module initializers, including after constant folding.
@[noinline] private def epoch : Nat := 40000000000

private inductive Msg where
  | gesture (event : Event) (act : UserActivation)
  | ask (second : Bool)
  | told (accepted : Bool)
  | shut | fin

/-- One run: times are in milliseconds. -/
private structure Script where
  /-- From the start to the key. -/
  press : Nat := 100
  /-- From the first key to the second one, which asks for a notification of its own. -/
  second : Option Nat := none
  /-- From a key to its command. -/
  ask : Nat := 100
  /-- Attempts at the first byte that send nothing, and how long each one takes. -/
  zeros : Nat := 0
  stall : Nat := 0
  /-- How long the writer waits for its lock before it reads the clock for a first byte. -/
  hold : Nat := 0
  /-- The most bytes of a notification that one write takes, and how long it takes. -/
  chunk : Nat := 1000000
  slow : Nat := 0
  /-- The peer goes away after an attempt at a notification, once it has this many bytes of it. -/
  drop : Option Nat := none
  /-- When the window that asked closes. Another one stays. -/
  shut : Option Nat := none
  /-- The host has the writer that reports, and it can report about a notification. -/
  able : Bool := true
  reports : Bool := true
  stop : Nat := 9000

private structure Model where
  shut : Bool := false
  first : Option UserActivation := none
  other : Option UserActivation := none

/-- The marks of the program are effects: 1 for an accepted notification, 2 for a denied one. -/
private def program (x : Script) : Program Model Msg Nat Nat where
  init := ({},[.after (x.stop*ms) .fin] ++ (x.shut.map fun t => Cmd.after (t*ms) .shut).toList)
  update msg m := match msg with
    | .gesture e act =>
      if !(e.raw matches .key _) then (m,[])
      else if m.first.isNone then ({m with first := some act},[.after (x.ask*ms) (.ask false)])
      else if m.other.isNone then ({m with other := some act},[.after (x.ask*ms) (.ask true)])
      else (m,[])
    | .ask second => match if second then m.other else m.first with
      | some act => (m,[.notify act {id := if second then "note-b" else "note-a",title := "T"}])
      | none => (m,[])
    | .told accepted => (m,[.app (if accepted then 1 else 2)])
    | .shut => ({m with shut := true},[])
    | .fin => (m,[.quit])
  subscriptions m := if m.shut then [.every sixSeconds .fin]
    else [.inWindow .main (.activated .gesture)]
  scene m :=
    if m.shut then {Window "B" (Text "B") with key := .named "aux"}
    else (Window "A" (Text "A")).addWindow (.named "aux") "B" (Text "B")

/-- What the user does: a key goes down in a window. -/
private structure Key where
  window : UInt32
  code : UInt8

/-- One attempt at a notification: when, from which byte, and the count, or none for a refusal. -/
private abbrev Attempt := Nat × Nat × Option Nat

private structure World where
  script : Script
  now : Nat := epoch
  greeted : Bool := false
  serial : Nat := 0
  output : ByteArray := .empty
  due : List (Nat × Key) := []
  windows : List UInt32 := []
  pressed : Bool := false
  registry : XHost.Registry Msg Nat Nat := {}
  effects : List Nat := []
  /-- All bytes that the desktop service got, and those that it has not read as a message. -/
  got : ByteArray := .empty
  part : ByteArray := .empty
  binary : Bool := false
  answer : ByteArray := .empty
  gone : Bool := false
  closed : Bool := false
  /-- The calls that arrived whole, with their bytes. -/
  calls : Array (String × ByteArray) := #[]
  attempts : Array Attempt := #[]
  /-- The offset of every write, whatever its message. -/
  offsets : Array Nat := #[]
  sent : Nat := 0
  counted : Nat := 0

private abbrev X := ExceptT Error (StateM World)
private def ended : Error := .protocol "test" "script did not end"
private def refused : Error := .protocol "test" "service write no longer authorized"

private def hello : ByteArray :=
  ⟨#[1,0,11,0,0,0,29,0, 7,0,0,0, 0,0,32,0, 255,255,31,0, 0,0,0,0, 3,0,255,255, 1,1,0,1,
     32,32,8,9, 0,0,0,0, 88,89,90,0, 24,32,32,0,0,0,0,0,
     42,0,0,0, 44,0,0,0, 255,255,255,0, 0,0,0,0, 0,0,0,0,
     0,4,0,3, 16,1,204,0, 1,0,1,0, 53,0,0,0, 0,1,24,1,
     24,0,1,0,0,0,0,0, 53,0,0,0, 4,8,0,1, 0,0,255,0, 0,255,0,0, 255,0,0,0, 0,0,0,0]⟩

private def packet (b : Array UInt8) : ByteArray := ⟨b ++ Array.replicate (32-b.size) 0⟩
private def w32 (n : UInt32) : Array UInt8 := (X11.Wire.Fields.w32 n).data


/-! ## The display server -/

private def World.say (s : World) (b : ByteArray) : World := {s with output := s.output ++ b}

private def World.press (s : World) (k : Key) : World :=
  s.say (packet (#[2,k.code,s.serial.toUInt8,(s.serial/256).toUInt8] ++ w32 7 ++ w32 42 ++
    w32 k.window ++ w32 0 ++ #[5,0,5,0, 5,0,5,0, 0,0,1,0]))

private def World.request (s : World) (b : ByteArray) : World :=
  let s := {s with serial := s.serial+1}
  let (lo,hi) := (s.serial.toUInt8,(s.serial/256).toUInt8)
  let reply := fun xs : Array UInt8 => s.say (packet (#[1,0,lo,hi] ++ xs))
  let word := fun i => (b.extract i (i+4)).data.foldr (fun x n => n*256 + x.toUInt32) (0 : UInt32)
  match b[0]?.getD 0 with
  | 1 => {s with windows := s.windows ++ [word 4]}
  | 16 => reply (#[0,0,0,0] ++ w32 (1000+s.serial.toUInt32))
  | 20 | 23 | 43 | 98 | 119 => reply #[]
  | 101 => s.say (packet #[1,2,lo,hi,4] ++ (X11.Wire.Values.ofList 0 [0xff09,0xff09,32,32]).words)
  | _ => s

private def World.accept (s : World) (b : ByteArray) : World := Id.run do
  if !s.greeted then return {s with greeted := true,output := hello}
  let mut s := s
  let mut pos := 0
  for _ in [:b.size] do
    let size := 4*((b[pos+2]?.getD 0).toNat + 256*(b[pos+3]?.getD 0).toNat)
    if pos ≥ b.size || size == 0 then return s
    s := s.request (b.extract pos (pos+size))
    pos := pos + size
  return s

/-! ## The desktop service -/

private def text (m : Message) (code : UInt8) : String := (Export.text m code).getD ""

private def reply (serial : UInt32) (value sender : String) : ByteArray :=
  let fields := [Message.field 5 "u" (.atom (.uint32 serial)),
    Message.field 7 "s" (.atom (.string sender)),Message.field 6 "s" (.atom (.string ":1.4"))]
  let (sig,body) := if value.isEmpty then ("",[]) else ("s",[Wire.Value.atom (.string value)])
  (Message.encode lim ⟨.little,2,1,91,Export.withSignature sig fields,body⟩).toOption.getD .empty

private def World.call (s : World) (m : Message) (b : ByteArray) : World :=
  let member := text m 3
  let s := {s with calls := s.calls.push (member,b)}
  let say := fun value sender => {s with answer := s.answer ++ reply m.serial value sender}
  match member with
  | "Hello" => say ":1.4" "org.freedesktop.DBus"
  | "GetNameOwner" => say ":1.8" "org.freedesktop.DBus"
  | "AddMatch" | "RemoveMatch" => say "" "org.freedesktop.DBus"
  | _ => say "" ":1.8"

/-- The length of the message at the start of these bytes, from its fixed header. -/
private def length? (b : ByteArray) : Option Nat := do
  guard (b.size ≥ 16)
  let word := fun i => (b.extract i (i+4)).data.foldr (fun x n => n*256 + x.toNat) 0
  return (16 + word 12 + 7)/8*8 + word 4

/-- Read the stream: lines of text until `BEGIN`, and messages after that. -/
private def World.serve (s : World) (b : ByteArray) : World := Id.run do
  let mut s := {s with got := s.got ++ b,part := s.part ++ b}
  for _ in [:s.part.size] do
    if s.binary then
      let some n := length? s.part | return s
      if s.part.size < n then return s
      let bytes := s.part.extract 0 n
      s := {s with part := s.part.extract n s.part.size}
      -- A service drops a peer whose stream is out of step.
      let .ok m := Message.decode lim bytes | return {s with gone := true}
      s := s.call m bytes
    else
      let some i := s.part.data.findIdx? (· == 10) | return s
      let line := s.part.extract 0 (i+1)
      s := {s with part := s.part.extract (i+1) s.part.size}
      if line == "BEGIN\r\n".toUTF8 then s := {s with binary := true}
      else if line.extract 0 6 == "\x00AUTH ".toUTF8 then
        s := {s with answer := s.answer ++ "OK 0123456789abcdef0123456789abcdef\r\n".toUTF8}
      else return {s with gone := true}
  return s

/-! ## The host -/

private def World.pass (s : World) (t : Nat) : World :=
  let now := max s.now t
  let (past,due) := s.due.partition (·.1 ≤ now)
  past.foldl (fun s e => s.press e.2) {s with now,due}

/-- The keys come after both windows exist. -/
private def World.user (s : World) : World :=
  if s.pressed then s else match s.windows with
    | [a,_] =>
      let first := s.now + s.script.press*ms
      {s with pressed := true,due := (first,⟨a,8⟩) ::
        (s.script.second.map fun t => (first + t*ms,⟨a,9⟩)).toList}
    | _ => s

/-- Wait for the display, and for the service if it is asked for. -/
private def sleep (bus wa wb : Bool) (ns : Option Nat) : X (Posix.Ready × Posix.Ready) := do
  let s := (← get).user
  let s := s.pass s.now
  let ready := fun s : World =>
    ((if wa then 2 else 0) + (if s.output.isEmpty then 0 else 1),
     if !bus then 0 else (if wb then 2 else 0) + (if s.answer.isEmpty then 0 else 1) +
       if s.gone then 5 else 0)
  let (a,b) := ready s
  if a != 0 || b != 0 then
    set s
    return (.decode a,.decode (if s.gone && !s.answer.isEmpty then b-1 else b))
  let some stop := [ns.map (s.now + ·),(s.due.map (·.1)).min?].reduceOption.min? | throw ended
  set (s.pass stop)
  return (.decode 0,.decode 0)

private def note (b : ByteArray) : Bool :=
  (Message.decode lim b).toOption.any fun m => text m 3 == "AddNotification"

/-- One reported write, with the clock, the stalls and the peer of the script. -/
private def write (b : ByteArray) (off : Nat) (permit : Nat → Bool) :
    X (Posix.WriteReport b off permit) := do
  let guarded := note b
  if guarded && off == 0 then modify fun s => s.pass (s.now + s.script.hold*ms)
  let s ← get
  let x := s.script
  modify fun s => {s with offsets := s.offsets.push off}
  if s.gone then throw (.protocol "test" "broken pipe")
  if guarded && !x.reports then throw refused
  let zero := guarded && off == 0 && (s.attempts.filter fun a => a.2.2 == some 0).size < x.zeros
  let count := if zero then 0 else if guarded then min x.chunk (b.size-off) else b.size-off
  let log := fun n => if guarded then
      modify fun s : World => {s with attempts := s.attempts.push (s.now,off,n)}
    else pure ()
  if fits : off + count ≤ b.size then
    let answer : X (Posix.WriteReport b off permit) :=
      if start : off = 0 then
        if ok : permit s.now then pure ⟨count,some s.now,fits,⟨start,ok⟩⟩
        else do
          log none
          throw refused
      else pure ⟨count,none,fits,Nat.pos_of_ne_zero start⟩
    let answer ← answer
    log (some count)
    modify fun s =>
      let s := s.serve (b.extract off (off+count))
      let s := if guarded then {s with sent := s.sent + count} else s
      let s := if guarded && x.drop.any (· ≤ s.sent) then {s with gone := true} else s
      s.pass (s.now + (if !guarded then 0 else if zero then x.stall else x.slow)*ms)
    return answer
  throw ended

/-- A host that can only count what it writes to the service. The display is `false`, the service
is `true`. -/
private def plain : XHost.Ops X Bool Msg Nat Nat Nat where
  checked r := match r with | .ok a => pure a | .error e => throw e
  attempt act := do try return .ok (← act) catch e => return .error e
  defaultDisplay := pure ""
  credentials _ _ := pure (.empty,.empty)
  startupFonts _ := throw ended
  display _ k := k false
  clock := return (← get).now
  entropy := pure ⟨Array.replicate 16 7⟩
  read bus n := do
    let s ← get
    if bus then
      if s.answer.isEmpty then return if s.gone then some .empty else none
      set {s with answer := s.answer.extract n s.answer.size}
      return some (s.answer.extract 0 n)
    if s.output.isEmpty then return none
    set {s with output := s.output.extract n s.output.size}
    return some (s.output.extract 0 n)
  write bus b off := do
    unless bus do modify (·.accept (b.extract off b.size))
    return b.size - off
  checkedWrite _ b off _ := do
    modify fun s => {s with counted := s.counted + 1}
    return b.size - off
  poll _ _ _ := throw ended
  pair _ _ _ _ _ := throw ended
  wait _ writing ns := return (← sleep false writing false ns).1
  waitPair _ _ wa wb ns := sleep true wa wb ns
  close bus := do if bus then modify fun s => {s with closed := true}
  peer _ k := k (.ok (true,1000))
  jobs := {
    effect := fun e => do
      modify fun s => {s with effects := s.effects ++ [e]}
      return none
    launch := fun _ => pure 0
    check := fun _ => pure none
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

private def ops : XHost.Ops X Bool Msg Nat Nat Nat :=
  {plain with checkedReport := fun _ b off permit => write b off permit}

private structure Ran where
  result : Except Error Stats
  world : World

private def run (fonts : LayoutFonts lim) (x : Script) : Ran :=
  let cfg : X11.Backend.Config Msg lim :=
    {startup := {title := "Portal",size := ⟨32,32⟩},fonts,controlMotion := false}
  let complete : LeanGtk.Portal.Dispatch.Completion → Option Msg
    | .notified _ => some (.told true)
    | .denied _ => some (.told false)
    | _ => none
  let r : X Stats := XHost.run (if x.able then ops else plain) false (program x) cfg .empty .empty
    .ordinary none (.desktop (Loop.portals Model Msg Nat ⟨.path "/nowhere".toUTF8,none⟩ complete))
  let (result,world) := StateT.run (ExceptT.run r) {script := x}
  ⟨result,world⟩

/-- The names of the notifications that arrived whole. -/
private def Ran.notes (r : Ran) : List String :=
  (r.world.calls.toList.filter (·.1 == "AddNotification")).map fun (_,b) =>
    let has := fun s : String => (List.range b.size).any fun i => b.extract i (i+6) == s.toUTF8
    if has "note-a" then "a" else if has "note-b" then "b" else "?"

private def Ran.stats (r : Ran) (good : Stats → Bool) : Bool := match r.result with
  | .ok s => s.code == 0 && good s
  | .error _ => false

private def Ran.text (r : Ran) : String :=
  let last := match r.result with
    | .ok s => s!"bus {(s.busError.map Error.toMessage).getD "fine"}"
    | .error e => e.toMessage
  s!"notes {r.notes}, told {r.world.effects}, attempts {
    r.world.attempts.map fun (t,o,n) => ((t-epoch)/ms,o,n)}, counted {r.world.counted}, {last}"

/-- These notifications arrived whole and once, the program heard so, and the connection lives. -/
private def Ran.delivered (r : Ran) (names : List String) : Bool :=
  r.notes == names && r.world.effects == names.map (fun _ => 1) && r.world.part.isEmpty &&
  r.world.counted == 0 && r.stats (·.busError.isNone)

/-- No notification arrived, the program heard one refusal for each, and the connection was closed
for this reason. Nothing is written after the refusal. -/
private def Ran.denied (r : Ran) (asked : Nat) (reason : Error) : Bool :=
  r.notes.isEmpty && r.world.effects == List.replicate asked 2 && r.world.closed &&
  r.world.counted == 0 && r.stats (·.busError == some reason)

private def Ran.counts (r : Ran) : List (Nat × Option Nat) := r.world.attempts.toList.map (·.2)

/-- The size of the notification that this run sent. -/
private def Ran.size (r : Ran) : Nat :=
  ((r.world.calls.find? (·.1 == "AddNotification")).map (·.2.size)).getD 0

/-- The connection began with the first byte of its own handshake. -/
private def Ran.greeted (r : Ran) : Bool :=
  r.world.offsets[0]? == some 0 && r.world.got.extract 0 6 == "\x00AUTH ".toUTF8

private def check (fonts : LayoutFonts lim) : IO Nat := do
  let mut bad := 0
  let test := fun (name : String) (r : Ran) (good : Bool) => expect s!"{name} ({r.text})" good
  let timely := run fonts {}
  let size := timely.size
  bad := bad + (← test "a timely notification" timely
    (timely.delivered ["a"] && size > 16 && timely.counts == [(0,some size)] && timely.greeted))
  -- The deadline is 5 s after the key. Every attempt that sent nothing asks again.
  let expired := run fonts {ask := 3000,zeros := 2,stall := 1500}
  bad := bad + (← test "a deadline between attempts without a byte" expired
    (expired.denied 1 refused && expired.counts == [(0,some 0),(0,some 0),(0,none)]))
  let retried := run fonts {ask := 3000,zeros := 2,stall := 500}
  bad := bad + (← test "attempts without a byte in time" retried
    (retried.delivered ["a"] && retried.counts == [(0,some 0),(0,some 0),(0,some size)]))
  -- The loop chose the write in time, but the writer got its lock later. Only its own sample counts.
  let held := run fonts {ask := 3000,hold := 2500}
  bad := bad + (← test "a deadline between the choice and the write" held
    (held.denied 1 refused && held.counts == [(0,none)]))
  let brief := run fonts {ask := 3000,hold := 1500}
  bad := bad + (← test "a short wait for the lock" brief
    (brief.delivered ["a"] && brief.counts == [(0,some size)]))
  -- The first piece is in time, the others are not. The message must still be completed.
  let pieces := run fonts {ask := 3000,chunk := size/4+1,slow := 1000}
  let q := size/4+1
  bad := bad + (← test "a started message is finished after the deadline" pieces
    (pieces.delivered ["a"] &&
      pieces.counts == [(0,some q),(q,some q),(2*q,some q),(3*q,some (size-3*q))] &&
      pieces.world.attempts.toList.any (·.1 > epoch + 5100*ms)))
  -- Two commands wait. The token of the second is good for longer, but it is not that of the first.
  let other := run fonts {ask := 3000,second := some 2500,zeros := 2,stall := 1500}
  bad := bad + (← test "the deadline of another command" other
    (other.denied 2 refused && other.counts == [(0,some 0),(0,some 0),(0,none)]))
  let both := run fonts {ask := 3000,second := some 2500,zeros := 2,stall := 500}
  bad := bad + (← test "two commands in order" both
    (both.delivered ["a","b"] && both.counts == [(0,some 0),(0,some 0),(0,some size),(0,some size)]))
  -- The window closes between two attempts. The key is still good, but its window is gone.
  let closed := run fonts {zeros := 2,stall := 1000,shut := some 700}
  bad := bad + (← test "the window that asked is gone" closed
    (closed.notes.isEmpty && closed.world.closed && closed.world.counted == 0 &&
      closed.counts == [(0,some 0),(0,none)] && closed.stats (·.busError == some refused)))
  let stays := run fonts {zeros := 2,stall := 1000}
  bad := bad + (← test "the window that asked stays" stays (stays.delivered ["a"]))
  -- The peer goes away before the first byte, and in the middle of the message.
  let before := run fonts {zeros := 1,drop := some 0}
  bad := bad + (← test "the peer is lost before the first byte" before
    (before.denied 1 (.protocol "D-Bus" "peer lost before dispatch") &&
      before.counts == [(0,some 0)]))
  let middle := run fonts {chunk := 20,drop := some 40}
  bad := bad + (← test "the peer is lost in the middle" middle
    (middle.notes.isEmpty && middle.world.effects == [2] && middle.world.closed &&
      middle.world.counted == 0 && middle.world.part.size == 40 &&
      middle.counts == [(0,some 20),(20,some 20)] && middle.stats (·.busError.isSome)))
  -- Only a new connection can go on. It starts with its own handshake and asks for itself.
  let fresh := run fonts {chunk := 20}
  bad := bad + (← test "a new connection starts at its first byte" fresh
    (fresh.delivered ["a"] && fresh.greeted && fresh.counts[0]? == some (0,some 20)))
  let stale := run fonts {ask := 3000,zeros := 1,stall := 2500,chunk := 20}
  bad := bad + (← test "a new connection has no approval of the old one" stale
    (stale.denied 1 refused && stale.greeted && stale.counts == [(0,some 0),(0,none)]))
  -- A count is there for everything, but no report. The notification must not count as sent.
  let forged := run fonts {reports := false}
  bad := bad + (← test "a count without a report is never taken" forged
    (forged.denied 1 refused && forged.counts.isEmpty))
  -- Without the writer that reports not even the handshake begins.
  let unable := run fonts {able := false}
  bad := bad + (← test "a host without reports has no service" unable
    (unable.world.got.isEmpty && unable.world.effects.isEmpty && unable.world.counted == 0 &&
      unable.world.closed && unable.stats (·.busError == some (.unsupported "missing checked service writer"))))
  return bad

/-- The writer for the desktop service in the loop of the X11 driver. -/
def suite : Suite where
  name := "x11.portal-loop"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "portal loop font" false
    check (.single face)

end Tests.X11.PortalLoop
