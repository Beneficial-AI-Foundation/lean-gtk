import LeanGtk.Backend.LateQueue
import LeanGtk.Backend.X11.Host
import LeanGtk.View.Primitives
import Tests.Backend.AuthElsewhere
import Tests.Kit.Suite

/-! # Late answers in the X11 loop against a scripted host (Plan.md §3.4, §4.11 C-2)

The host has a simulated clock. A wait sleeps until its time is over, until the server has bytes,
or, on a host with a bell, until another "thread" has answered. Every wait is written down with
its start and its limit, so a run can be compared with one that has nothing to wait for.
`scripts/x11-late-effect.sh` does the same with real threads and a real server.
-/

namespace Tests.X11.LateLoop
open LeanGtk LeanGtk.Backend LeanGtk.Driver

private abbrev lim : Limits := .default
private def ms : Nat := 1000000
-- Keep large Nat literals in module initializers, including after constant folding.
@[noinline] private def epoch : Nat := 40000000000

private inductive Msg where
  | ask | got (n : Nat) | frame | shut | fin

/-- What the program does while it waits. -/
private inductive Kind where
  | quiet
  /-- Frames all the time. -/
  | frames
  /-- The window that asked closes, and another one stays. -/
  | closes

private structure Model where
  frames : Nat := 0
  shut : Bool := false

/-- Asks after 100 ms. Effects: 7 is the question, 8 and 9 mark the message and the end. -/
private def program (kind : Kind) : Program Model Msg Nat Nat where
  init := ({},[.after (100*ms) .ask] ++ match kind with
    | .closes => [.after (150*ms) .shut]
    | _ => [.after (400*ms) .fin])
  update msg m := match msg with
    | .ask => (m,[.app 7])
    | .got n => (m,[.app (1000+n)])
    | .frame => ({m with frames := m.frames+1},[])
    | .shut => ({m with shut := true},[])
    | .fin => (m,if m.shut || !(kind matches .closes) then [.app 9,.quit] else [])
  onEffect _ reply := some (.got reply)
  subscriptions m := match kind with
    | .quiet => []
    | .frames => [.frames fun _ => .frame]
    | .closes => if m.shut then [.every (300*ms) .fin] else []
  scene m := if m.shut then {Window "B" (Text "B") with key := .named "aux"} else Window "A" (Text "A")

/-- When the host answers effect 7 after it was asked, and with which id: 0 adds to the true one. -/
private abbrev Plan := List (Nat × Nat × Option Nat)

private structure World where
  now : Nat := epoch
  plan : Plan := []
  greeted : Bool := false
  serial : Nat := 0
  output : ByteArray := .empty
  registry : XHost.Registry Msg Nat Nat := {}
  queue : LateQueue Nat lim := {phase := .running}
  rung : Bool := false
  /-- Answers that other threads will give, by time. -/
  due : List (Nat × EffectId × Option Nat) := []
  asked : Option Nat := none
  effects : List (Nat × Nat) := []
  /-- Start, limit, and whether the wait had to block. -/
  waits : Array (Nat × Option Nat) := #[]
  most : Nat := 0
  reports : Nat := 0
  legacyWrites : Nat := 0

private abbrev X := ExceptT Error (StateM World)
private def unfinished : Error := .protocol "test" "script did not end"

private def hello : ByteArray :=
  ⟨#[1,0,11,0,0,0,29,0, 7,0,0,0, 0,0,32,0, 255,255,31,0, 0,0,0,0, 3,0,255,255, 1,1,0,1,
     32,32,8,9, 0,0,0,0, 88,89,90,0, 24,32,32,0,0,0,0,0,
     42,0,0,0, 44,0,0,0, 255,255,255,0, 0,0,0,0, 0,0,0,0,
     0,4,0,3, 16,1,204,0, 1,0,1,0, 53,0,0,0, 0,1,24,1,
     24,0,1,0,0,0,0,0, 53,0,0,0, 4,8,0,1, 0,0,255,0, 0,255,0,0, 255,0,0,0, 0,0,0,0]⟩

private def packet (b : Array UInt8) : ByteArray := ⟨b ++ Array.replicate (32-b.size) 0⟩

private def World.request (s : World) (b : ByteArray) : World :=
  let n := s.serial + 1
  let s := {s with serial := n}
  let (lo,hi) := (n.toUInt8,(n/256).toUInt8)
  let reply := fun xs : Array UInt8 => {s with output := s.output ++ packet (#[1,0,lo,hi] ++ xs)}
  match b[0]?.getD 0 with
  | 16 => reply #[0,0,0,0,100+lo]
  | 20 | 43 | 98 | 119 => reply #[]
  | 101 => {s with output := s.output ++ packet #[1,2,lo,hi,4] ++
      (X11.Wire.Values.ofList 0 [0xff09,0xff09,32,32]).words}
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

/-- Time passes to `t`. The other threads answer meanwhile: first the queue, then the bell. -/
private def World.pass (s : World) (t : Nat) : World :=
  let (past,due) := s.due.partition (·.1 ≤ t)
  let queue := past.foldl (fun q (_,id,reply) => (q.put id reply).toOption.getD q) s.queue
  {s with now := max s.now t,due,queue,rung := s.rung || !past.isEmpty}

/-- Sleep on the display, and with `ear` also for the bell. True after a wake-up. -/
private def sleep (ear writing : Bool) (ns : Option Nat) : X (Posix.Ready × Bool) := do
  let s := (← get).pass (← get).now
  let woken := ear && s.rung
  let calm := {s with rung := s.rung && !ear}
  if writing || !s.output.isEmpty then
    set calm
    return (.decode ((if writing then 2 else 0) + if s.output.isEmpty then 0 else 1),woken)
  let s := {s with waits := s.waits.push (s.now,ns)}
  if woken || ns == some 0 then
    set {s with rung := s.rung && !ear}
    return (.decode 0,woken)
  let answer := if ear then (s.due.map (·.1)).min? else none
  let some stop := [ns.map (s.now + ·),answer].reduceOption.min? | throw unfinished
  let s := s.pass stop
  set {s with rung := s.rung && !ear}
  return (.decode 0,ear && s.rung)

/-- The display is `false`. `true` is a bus that takes everything and never says a word. -/
private def ops (ear : Bool) (defers : Bool := true) : XHost.Ops X Bool Msg Nat Nat Nat where
  checked r := match r with | .ok a => pure a | .error e => throw e
  attempt act := do try return .ok (← act) catch e => return .error e
  defaultDisplay := pure ""
  credentials _ := pure (.empty,.empty)
  startupFonts _ := throw unfinished
  display _ k := k false
  clock := return (← get).now
  entropy := pure .empty
  read bus n := do
    let s ← get
    if bus || s.output.isEmpty then return none
    set {s with output := s.output.extract n s.output.size}
    return some (s.output.extract 0 n)
  write bus b off := do
    let bytes := b.extract off b.size
    unless bus do modify (·.accept bytes)
    return bytes.size
  checkedWrite _ b off _ := do
    modify fun s => {s with legacyWrites := s.legacyWrites + 1}
    return b.size - off
  checkedReport _ b off permit := do
    if bound : off ≤ b.size then
      if start : off = 0 then
        let t := (← get).now
        if ok : permit t then
          modify fun s => {s with reports := s.reports + 1}
          return ⟨b.size-off,some t,by omega,⟨start,ok⟩⟩
        throw unfinished
      else return ⟨b.size-off,none,by omega, Nat.pos_of_ne_zero start⟩
    throw unfinished
  poll _ _ _ := throw unfinished
  pair _ _ _ _ _ := throw unfinished
  wait _ writing ns := return (← sleep false writing ns).1
  waitPair _ _ wa wb ns := return (← sleep false wa (if wb then some 0 else ns)).1 |> fun r => (r,.decode (if wb then 2 else 0))
  close _ := pure ()
  peer _ k := k (.ok (true,1000))
  jobs := {
    effect := fun e => do
      modify fun s => {s with effects := s.effects ++ [(e,s.now)]}
      return none
    launch := fun _ => pure 0
    check := fun _ => pure none
    cancel := fun _ => pure ()
    defer := if !defers then none else some fun id e => do
      let s ← get
      set {s with effects := s.effects ++ [(e,s.now)]}
      if e != 7 then return .now none
      modify fun s => {s with
        asked := some s.now,due := s.plan.map fun (t,k,reply) => (s.now+t,id+k,reply)}
      return .later
    arrived := if !defers then none else some do
      let s ← get
      let (found,queue) := s.queue.take
      set {s with queue}
      return found }
  get := return (← getThe World).registry
  save r := modifyThe World fun s => {s with registry := r,most := max s.most r.waiting.length}
  drive initial step := do
    let mut s := initial
    for _ in [:20000] do
      match ← step s with
      | .inl stats => return stats
      | .inr next => s := next
    throw unfinished
  bell := if !ear then none else some {
    wait := fun _ writing ns => sleep true writing ns
    waitPair := fun _ _ wa wb ns => do
      let (r,woken) ← sleep true wa (if wb then some 0 else ns)
      return ((r,.decode (if wb then 2 else 0)),woken) }

private structure Ran where
  result : Except Error Stats
  world : World

private def Ran.text (r : Ran) : String :=
  let last := match r.result with
    | .ok s => s!"{s.refused} refused, {s.frames} frames"
    | .error e => e.toMessage
  s!"effects {r.world.effects.map fun (e,t) => (e,(t-epoch)/ms)}, {last}, waiting at most {r.world.most}"

/-- The marks of the program in order: 7, then 1000 + reply for each message, then 9. -/
private def Ran.told (r : Ran) (marks : List Nat) (refused : Nat) : Bool :=
  r.world.effects.map (·.1) == marks && match r.result with
    | .ok s => s.code == 0 && s.refused == refused && s.refusal.isSome == (refused != 0)
    | .error _ => false

/-- The waits that began within this time after the question, with the time since it. -/
private def Ran.during (r : Ran) (length : Nat) : List (Nat × Option Nat) :=
  let asked := ((r.world.effects.find? (·.1 == 7)).map (·.2)).getD 0
  (r.world.waits.toList.filter fun w => asked ≤ w.1 && w.1 < asked + length).map
    fun (t,ns) => (t-asked,ns)

/-- Those of them that can block. A reply that is there at once is delivered without a pause. -/
private def Ran.blocking (r : Ran) (length : Nat) : List (Nat × Option Nat) :=
  (r.during length).filter (·.2 != some 0)

private def run (fonts : LayoutFonts lim) (kind : Kind) (ops : XHost.Ops X Bool Msg Nat Nat Nat)
    (plan : Plan) (bus : Bool := false) : Ran :=
  let cfg : X11.Backend.Config Msg lim :=
    {startup := {title := "Late",size := ⟨32,32⟩},fonts,controlMotion := false}
  let channel : XHost.Channel Model Msg Nat := if bus then
      .desktop (Loop.portals Model Msg Nat ⟨.path "/tmp/mute".toUTF8,none⟩ fun _ => none)
    else .display
  let r : X Stats := XHost.run ops false (program kind) cfg .empty .empty .ordinary none channel
  let (result,world) := StateT.run (ExceptT.run r) {plan}
  ⟨result,world⟩

private def check (fonts : LayoutFonts lim) : IO Nat := do
  let mut bad := 0
  let answer : Plan := [(200*ms,0,some 42)]
  let quiet := run fonts .quiet (ops true) answer
  bad := bad + (← expect s!"the message arrives once ({quiet.text})" (quiet.told [7,1042,9] 0))
  bad := bad + (← expect "at the time of the answer" ((quiet.world.effects.map (·.2-epoch)) ==
    [100*ms,300*ms,400*ms]))
  -- Only the timer of the program (300 ms from the question) limits the single wait.
  bad := bad + (← expect s!"one wait, not cut short ({quiet.during (200*ms)})"
    (quiet.during (200*ms) matches [_] && (quiet.during (200*ms)).all (·.2 == some (300*ms))))
  -- With frames the waits are exactly those of a run without late answers.
  let busy := run fonts .frames (ops true) answer
  let plain := run fonts .frames (ops false (defers := false)) []
  bad := bad + (← expect s!"the message arrives between frames ({busy.text})" (busy.told [7,1042,9] 0))
  bad := bad + (← expect s!"the same waits as without ({(busy.during (200*ms)).length})"
    (plain.told [7,9] 0 && (busy.during (200*ms)).length ≥ 11 &&
      busy.during (200*ms) == plain.blocking (200*ms)))
  -- One wake-up for all of these: the answer, a second one, an unknown id.
  let many := run fonts .quiet (ops true)
    [(200*ms,0,some 42),(200*ms,0,some 43),(200*ms,5000,some 44)]
  bad := bad + (← expect s!"a second answer and an unknown id are refused ({many.text})"
    (many.told [7,1042,9] 2))
  -- The refused one comes first and must not put the loop to sleep before the other.
  let behind := run fonts .quiet (ops true) [(200*ms,5000,some 44),(200*ms,0,some 42)]
  bad := bad + (← expect s!"the answer behind a refused one is not delayed ({behind.text})"
    (behind.told [7,1042,9] 1 && behind.world.effects.map (·.2) == quiet.world.effects.map (·.2)))
  let wrong := run fonts .quiet (ops true) [(100*ms,5000,some 44),(200*ms,0,none)]
  bad := bad + (← expect s!"an acknowledgement has no message ({wrong.text})" (wrong.told [7,9] 1))
  -- The window is gone at 150 ms, and the answer comes at 300 ms.
  let gone := run fonts .closes (ops true) answer
  bad := bad + (← expect s!"an answer for a closed window is refused ({gone.text})"
    (gone.told [7,9] 1 && gone.world.most == 1))
  -- After the end nobody fetches the answer.
  let after := run fonts .quiet (ops true) [(5000*ms,0,some 42)]
  bad := bad + (← expect s!"an answer after the end is dropped ({after.text})" (after.told [7,9] 0))
  -- A service that is still in its handshake: the loop waits on two connections and the bell.
  let bus := run fonts .quiet (ops true) answer (bus := true)
  bad := bad + (← expect s!"the same beside a bus ({bus.text}, {bus.during (200*ms)})"
    (bus.told [7,1042,9] 0 && (bus.during (200*ms)).length == 1))
  bad := bad + (← expect "service uses reported writes exclusively"
    (bus.world.reports > 0 && bus.world.legacyWrites == 0))
  -- A host that cannot wake the loop: the answer comes with the next frame, or with the timer.
  let deaf := run fonts .frames (ops false) answer
  bad := bad + (← expect s!"without a bell the next frame brings it ({deaf.text})"
    (deaf.told [7,1042,9] 0 && deaf.during (200*ms) == plain.blocking (200*ms)))
  -- A request for authentication on X11. The control is `plain`: without the door the host sees effect 7.
  let mute := ops false (defers := false)
  let door := run fonts .quiet
    {mute with jobs := {mute.jobs with effect := Backend.AuthElsewhere.door.elsewhere mute.jobs.effect}} []
  bad := bad + (← expect s!"no authentication service ({door.text})" (door.told Backend.AuthElsewhere.marks 0))
  return bad

/-- Late answers, the waits around them and refused answers in the loop of the X11 driver. -/
def suite : Suite where
  name := "x11.late-loop"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "late loop font" false
    check (.single face)

end Tests.X11.LateLoop
