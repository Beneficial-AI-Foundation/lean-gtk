import LeanGtk.Backend.Wayland.Loop
import LeanGtk.View.Primitives
import Tests.Backend.AuthElsewhere
import Tests.Kit.Suite

/-! # Late answers in the Wayland loop (Plan.md §3.4, §4.11 C-2, §4.14 S-7)

The loop against a compositor, a clock and threads that answer effects, all of them scripted. The
stand-in for `poll` ends a wait for a wake-up and says nothing about it, as `Driver.Wayland` does with the
bit of its ear. `scripts/test-wayland-driver.sh` does the same with real sockets and threads.
-/

namespace Tests.Wayland.Late
open LeanGtk LeanGtk.Wayland.Loop LeanGtk.Wayland.Wire

private def lim := {Limits.default with eventQueue := 128,displayReply := 2048}
-- Keep large Nat literals in module initializers, including after constant folding.
@[noinline] private def epoch : Nat := 71000000000
@[noinline] private def ms : Nat := 1000000

private inductive Msg where
  | ask | got (n : Nat) | input | fin

/-- Asks after 100 ms and ends after 400 ms. Effects: 7 is the question, 8 a key, 9 the end, and 1000 + n
the message of the reply n. -/
private def asker (questions : Nat) : Program Unit Msg Nat Nat where
  init := ((),[.after (100*ms) .ask,.after (400*ms) .fin])
  scene _ := Window "Late" (Text "A")
  update msg _ := ((),match msg with
    | .ask => .replicate questions (.app 7)
    | .got r => [.app (1000+r)]
    | .input => [.app 8]
    | .fin => [.app 9,.quit])
  onEffect _ r := some (.got r)
  subscriptions _ := [.activated fun _ _ => .input]

private def packet (s : Schema) (args : List Arg) := (Arguments.encode lim .little s args).toOption
private def word (id n : UInt32) := packet ⟨id,0,[.uint]⟩ [.uint n]
private def keymap :=
  "xkb_keymap { xkb_keycodes { <AC01>=38; }; xkb_symbols { key <AC01> {[a,A]}; }; };".toUTF8.push 0

-- The seat is 7 and the keyboard 12, as in `Tests/Wayland/Loop.lean`.
private def opening : Option (List (ByteArray × UInt32)) := do
  let mut globals := ByteArray.empty
  for (id,name) in [(41,"wl_compositor"),(42,"xdg_wm_base"),(43,"wl_shm"),(44,"wl_seat")] do
    globals := globals ++ (← packet ⟨2,0,[.uint,.string false,.uint]⟩ [.uint id,.string (some name),.uint 6])
  let configure := (← word 6 0) ++ (← word 7 3) ++ (← word 9 27)
  let header ← packet ⟨12,0,[.uint,.fd,.uint]⟩ [.uint 1,.fd 0,.uint keymap.size.toUInt32]
  let enter ← packet ⟨12,1,[.uint,.object false,.array]⟩ [.uint 2,.object 8,.array {}]
  return [(globals ++ (← word 3 100),0),(configure,0),(header ++ enter,1)]

private def press (serial : UInt32) : Option ByteArray := do
  let key := fun n state => packet ⟨12,3,[.uint,.uint,.uint,.uint]⟩ [.uint n,.uint 4,.uint 30,.uint state]
  return (← key serial 1) ++ (← key (serial+1) 0)

private structure Host where
  now : Nat := epoch
  /-- Bytes of the compositor with their descriptors, by time. -/
  input : List (Nat × ByteArray × UInt32) := []
  descriptors : Nat := 0
  /-- When the first question is answered, by the time since it, with a number added to its id. -/
  plan : List (Nat × Nat × Option Nat) := []
  due : List (Nat × EffectId × Option Nat) := []
  queue : LeanGtk.Backend.LateQueue Nat lim := {phase := .running}
  rung : Bool := false
  /-- Each effect with its time and the number of answers that were fetched before it. -/
  effects : List (Nat × Nat × Nat) := []
  /-- Start and limit of each wait. -/
  waits : Array (Nat × UInt32) := #[]
  /-- Questions for a late answer, and those that had one. -/
  fetches : Nat := 0
  found : Nat := 0

private abbrev M := EStateM String Host

/-- Time passes. The answering threads first queue and then wake. -/
private def Host.pass (s : Host) (t : Nat) : Host :=
  let (past,due) := s.due.partition (·.1 ≤ t)
  {s with
    now := max s.now t,due,rung := s.rung || !past.isEmpty
    queue := past.foldl (fun q (_,id,reply) => (q.put id reply).toOption.getD q) s.queue}

private def ops (defers wakes : Bool) : Ops M Msg Nat Nat Nat Nat where
  now := return (← get).now
  connect _ _ := pure 1
  close _ := pure ()
  poll _ writing limit := do
    if writing then return 2
    let mut s := (← get).pass (← get).now
    s := {s with waits := s.waits.push (s.now,limit)}
    let stop := s.now + limit.toNat*ms
    for _ in [:100] do
      let readable := s.input.any (·.1 ≤ s.now)
      if readable || (s.rung && wakes) || stop ≤ s.now then
        set {s with rung := false}
        return if readable then 1 else 0
      let next := [some stop,(s.input.map (·.1)).min?,(s.due.map (·.1)).min?].reduceOption.min?.getD stop
      s := s.pass next
    throw "a wait without an end"
  recv _ _ := do
    let s ← get
    let (_,bytes,n) :: input := s.input | throw "nothing to read"
    set {s with input,descriptors := s.descriptors+n.toNat}
    return some (bytes,(s.descriptors+n.toNat).toUInt32)
  take _ _ := do modify fun s => {s with descriptors := s.descriptors-1}; return keymap
  alloc _ _ _ := pure ()
  write _ _ _ _ := pure ()
  dispose _ _ := pure ()
  send _ _ _ length key := return if key == 0 then length else 1
  pipe _ _ := pure ()
  pipeRead _ _ _ := return .ok none
  pipeDrop _ _ := pure ()
  sink _ _ := return .error 9
  sinkWrite _ _ _ _ _ := return .error 9
  sinkClose _ _ := pure ()
  jobs := {
    effect := fun e => do
      modify fun s => {s with effects := s.effects ++ [(e,s.now,s.found)]}
      return none
    launch := fun _ => pure 0
    check := fun _ => pure none
    cancel := fun _ => pure ()
    defer := if !defers then none else some fun id e => do
      let s ← get
      let first := !s.effects.any (·.1 == 7)
      set {s with effects := s.effects ++ [(e,s.now,s.found)]}
      if e != 7 then return .now none
      if first then modify fun s => {s with
        due := s.plan.map fun (t,k,reply) => (s.now+t,id+k,reply)}
      return .later
    arrived := if !defers then none else some do
      let s ← get
      let (found,queue) := s.queue.take
      set {s with queue,fetches := s.fetches+1,found := s.found + if found.isSome then 1 else 0}
      return found}

private structure Ran where
  result : Except String Stats
  last : Host

private def Ran.text (r : Ran) : String :=
  let how := match r.result with
    | .ok s => s!"{s.refused} refused"
    | .error e => e
  s!"{r.last.effects.map fun (e,t,_) => (e,(t-epoch)/ms)}, {how}"

private def Ran.told (r : Ran) (marks : List Nat) (refused : Nat := 0) : Bool :=
  r.last.effects.map (·.1) == marks && match r.result with
    | .ok s => s.code == 0 && s.refused == refused && s.refusal.isSome == (refused != 0)
    | .error _ => false

private def Ran.time (r : Ran) (e : Nat) : Option Nat :=
  (r.last.effects.find? (·.1 == e)).map fun x => (x.2.1-epoch)/ms

/-- The waits that can block and began within 200 ms after the question, by the time since it. -/
private def Ran.during (r : Ran) : List (Nat × UInt32) :=
  let asked := (r.time 7).getD 0 * ms + epoch
  (r.last.waits.toList.filter fun w => asked ≤ w.1 && w.1 < asked+200*ms && w.2 != 0).map
    fun (t,n) => ((t-asked)/ms,n)

private def go (fonts : LayoutFonts lim) (plan : List (Nat × Nat × Option Nat)) (questions : Nat := 1)
    (keys : List Nat := []) (defers : Bool := true) (wakes : Bool := true)
    (door : Bool := false) : Ran := Id.run do
  let ops := ops defers wakes
  let ops := if door then
    {ops with jobs := {ops.jobs with effect := Backend.AuthElsewhere.door.elsewhere ops.jobs.effect}} else ops
  let some first := opening | return ⟨.error "packets",{}⟩
  let some typed := (keys.zipIdx.mapM fun (t,i) => do
    return (epoch+t*ms,← press (3+2*i).toUInt32,(0 : UInt32))) | return ⟨.error "keys",{}⟩
  let mut last : Host := {
    plan := plan.map fun (t,k,r) => (t*ms,k,r)
    input := (first.map fun (b,n) => (epoch,b,n)) ++ typed}
  let cfg : Config Msg lim := {
    backend := {fonts,width := 32,height := 32,controlMotion := false}
    path := "/tmp/wayland-test",poolBudget := 8192}
  let .ok s := (start (asker questions) cfg : Result (State Unit Msg Nat Nat Nat Nat lim))
    | return ⟨.error "start",last⟩
  let mut s := s
  for _ in [:20000] do
    match (perform ops s).run last with
    | .error e w => return ⟨.error e,w⟩
    | .ok (.error e) w => return ⟨.error e.toMessage,w⟩
    | .ok (.ok (.inl stats)) w => return ⟨.ok stats,w⟩
    | .ok (.ok (.inr next)) w => s := next; last := w
  return ⟨.error "no end",last⟩

private def checks (fonts : LayoutFonts lim) : List (String × Bool) :=
  let answer := [(200,0,some 42)]
  let quiet := go fonts answer
  let asleep := go fonts answer (wakes := false)
  let plain := go fonts [] (defers := false)
  let door := go fonts [] (defers := false) (door := true)
  let silent := go fonts [] (questions := 0)
  let typed := go fonts answer (keys := [150,200,250])
  let both := go fonts answer (keys := [300])
  let many := go fonts [(200,0,some 42),(200,0,some 43),(200,5000,some 44)]
  let behind := go fonts [(200,5000,some 44),(200,0,some 42)]
  let three := go fonts ([2,0,1].map fun k => (200,k,some k)) (questions := 3)
  let early := go fonts [(0,0,some 42)]
  let none' := go fonts [(200,0,none)]
  let after := go fonts [(5000,0,some 42)]
  let flood := go fonts ((List.range 100).map fun k => (200,5000+k,some k)) (keys := [300])
  let over := go fonts ((List.range 200).map fun k => (200,5000+k,some k))
  [(s!"the message of a late answer comes once, at its time ({quiet.text})",
      quiet.told [7,1042,9] && quiet.time 7 == some 100 && quiet.time 1042 == some 300),
    -- Fails if the loop looks at the clock for answers, as it does every 2 ms for tasks.
    (s!"one wait for it, not cut short ({quiet.during})",quiet.during == [(0,300)]),
    -- The control: the time above is that of the wake-up and not of a look at the clock.
    (s!"without the wake-up it does not come in time ({asleep.text})",asleep.told [7,9]),
    (s!"a host without late answers ({plain.text})",plain.told [7,9]),
    (s!"a host without a grant for authentication ({door.text})",door.told Backend.AuthElsewhere.marks),
    -- Fails if the loop asks a host that could answer `.later` and has not.
    (s!"without a question the host is never asked ({silent.last.fetches})",
      silent.told [9] && silent.last.fetches == 0 && quiet.last.fetches > 0),
    (s!"input goes on ({typed.text})",typed.told [7,8,8,8,1042,9]),
    -- Fails if a poll with something to read forgets the wake-up.
    (s!"a key at the moment of the answer ({both.text})",
      (both.told [7,8,1042,9] || both.told [7,1042,8,9]) && both.time 1042 == some 300 && both.time 8 == some 300),
    (s!"a second answer and an unknown id are refused ({many.text})",many.told [7,1042,9] 2),
    -- Fails if the loop sleeps after a refused answer. One wake-up stands for both.
    (s!"an answer behind a refused one is not delayed ({behind.text})",
      behind.told [7,1042,9] 1 && behind.time 1042 == some 300),
    (s!"three answers in their order ({three.text})",
      three.told [7,7,7,1002,1000,1001,9] && three.time 1001 == some 300),
    (s!"an answer before the wait ({early.text})",early.told [7,1042,9] && early.time 1042 == some 100),
    (s!"an acknowledgement has no message ({none'.text})",none'.told [7,9]),
    (s!"an answer after the end is dropped ({after.text})",after.told [7,9]),
    -- Fails if the loop fetches all answers before it looks at the socket.
    (s!"a hundred strangers do not hold up a key ({flood.last.effects})",flood.told [7,8,9] 100 &&
      flood.last.effects.any fun (e,_,found) => e == 8 && found ≤ 3),
    (s!"the queue holds 128 answers ({over.text})",over.told [7,9] 128)]

/-- Late answers: their time, their order, what is refused, and the waits of the loop. -/
def suite : Suite where
  name := "wayland.late"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "font" false
    let mut bad := 0
    for (what,ok) in checks (.single face) do bad := bad + (← expect what ok)
    return bad

end Tests.Wayland.Late
