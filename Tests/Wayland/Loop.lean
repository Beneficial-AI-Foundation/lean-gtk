import LeanGtk.Backend.Wayland.Loop
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives
import Tests.Kit.Backlog
import Tests.Kit.HeldButton
import Tests.Kit.Suite

/-! # Wayland worker transcripts over the native ABI (Plan.md §3.4, §4.10 B-9) -/

namespace Tests.Wayland.Loop
open LeanGtk LeanGtk.Wayland.Loop LeanGtk.Wayland.Wire

private def lim := {Limits.default with eventQueue := 128,displayReply := 2048}
private abbrev S := State Nat Nat Nat Nat Nat Nat lim
-- Keep large Nat literals in module initializers, including after constant folding.
@[noinline] private def epoch : Nat := 71000000000
@[noinline] private def oversizedBudget : Nat := 2^32
@[noinline] private def timeoutNs : Nat := 10000000000
private def program : Program Nat Nat Nat Nat where
  init := (0,[.task ⟨fun _ => 99⟩,.after 3000001 2])
  scene n := Window "Test" (Text (toString n))
  update m n := (m+n,[.app m])
  subscriptions _ := [.activated fun _ _ => 9]

private def config (fonts : LayoutFonts lim) : Config Nat lim := {
  backend := {fonts,width := 32,height := 32,controlMotion := false}
  path := "/tmp/wayland-test",poolBudget := 8192}

private def segments : Option Unit := do
  let bytes : ByteArray := ⟨Array.replicate 70000 17⟩
  for invalid in [[(0,0)],[(5,1),(5,2)],[(4,1),(3,2)],[(70000,1)]] do
    guard (!(batch bytes invalid).isOk)
  let b ← (batch bytes [(12,7),(32,42)]).toOption
  let some ⟨_,0,12,0⟩ := b.next | none
  guard (!(b.sent 13).isOk)
  let b ← (b.sent 12).toOption
  let some ⟨_,12,20,7⟩ := b.next | none
  let b ← (b.sent 0).toOption
  let some ⟨_,12,20,7⟩ := b.next | none
  let b ← (b.sent 1).toOption
  let some ⟨_,13,19,0⟩ := b.next | none
  let b ← (b.sent 19).toOption
  let some ⟨_,32,65536,42⟩ := b.next | none
  let b ← (b.sent 65536).toOption
  let some ⟨original,65568,4432,0⟩ := b.next | none
  let b ← (b.sent 4432).toOption
  guard (original == bytes && b.next.isNone && !(b.sent 0).isOk)

private def packet (s : Schema) (args : List Arg) := (Arguments.encode lim .little s args).toOption
private def word (id n : UInt32) := packet ⟨id,0,[.uint]⟩ [.uint n]
private def keymap :=
  "xkb_keymap { xkb_keycodes { <AC01>=38; }; xkb_symbols { key <AC01> {[a,A]}; }; };".toUTF8.push 0

private abbrev Packet := ByteArray × UInt32

-- No delete_id in this script, so the seat is 7, keyboard 12, pool 13,
-- its slots 14 and 15. Registry generations are independent of wire IDs.
private def packets (early : Bool) : Option (List Packet) := do
  let mut globals := ByteArray.empty
  for (id,name) in [(41,"wl_compositor"),(42,"xdg_wm_base"),(43,"wl_shm"),(44,"wl_seat")] do
    globals := globals ++ (← packet ⟨2,0,[.uint,.string false,.uint]⟩ [.uint id,.string (some name),.uint 6])
  let discovery := globals ++ (← word 3 100)
  let configure := (← word 6 0) ++ (← word 7 3) ++ (← word 9 27)
  let header ← packet ⟨12,0,[.uint,.fd,.uint]⟩ [.uint 1,.fd 0,.uint keymap.size.toUInt32]
  let enter ← packet ⟨12,1,[.uint,.object false,.array]⟩ [.uint 2,.object 8,.array {}]
  let key ← packet ⟨12,3,[.uint,.uint,.uint,.uint]⟩ [.uint 3,.uint 4,.uint 30,.uint 1]
  let release ← packet ⟨14,0,[]⟩ []
  let close ← packet ⟨10,1,[]⟩ []
  let first := if early then 3 else header.size
  return [(discovery.extract 0 5,0),(discovery.extract 5 discovery.size,0),(configure,0),
    (header.extract 0 first,if early then 1 else 0),
    (header.extract first header.size ++ enter ++ key,1),(release ++ close,0)]

private structure Trace where
  input : List Packet
  now : Instant := epoch
  waiting : Bool := false
  retried : Bool := false
  late : Bool := false
  hangup : Bool := false
  took : List UInt32 := []
  caps : List UInt32 := []
  calls : List String := []
  sends : List (UInt32 × UInt32 × UInt64) := []
  key : UInt64 := 0
  valid : Bool := true

private def note (name : String) : StateM Trace Unit :=
  modify fun t => {t with calls := t.calls ++ [name]}

private def check (ok : Bool) : StateM Trace Unit :=
  modify fun t => {t with valid := t.valid && ok}

private def ops : Ops (StateM Trace) Nat Nat Nat Nat Nat where
  now := return (← get).now
  connect path budget := do
    check (path == "/tmp/wayland-test".toUTF8 && budget == 8192)
    note "connect"
    return 37
  close e := do check (e == 37); note "close"
  poll e writing ms := do
    check (e == 37 && ms ≤ 60000)
    let t ← get
    if writing then return if t.waiting then 3 else 2
    if t.input.isEmpty then return 4
    if !t.took.isEmpty && !t.late && ms > 0 then
      -- Finish the one-shot timer across two task polls. A positive
      -- sub-millisecond remainder rounds up, never down.
      if t.now == epoch then
        check (ms == 2)
        modify fun t => {t with now := epoch+2500000}
      else
        check (ms == 1)
        modify fun t => {t with late := true,now := epoch+3000001}
      return 0
    if t.input.length == 1 && t.late && ms != 0 then
      modify fun t => {t with hangup := true}
      return 5
    return if ms == 0 then 0 else 1
  recv e cap := do
    let t ← get
    let (bytes,n)::rest := t.input | return some (.empty,0)
    check (e == 37 && bytes.size ≤ cap.toNat && cap.toNat ≤ lim.displayReply)
    if t.waiting then note "staged"
    modify fun t => {t with input := rest,caps := t.caps ++ [cap],waiting := false}
    return some (bytes,n)
  take e length := do
    check (e == 37 && length.toNat == keymap.size)
    modify fun t => {t with took := t.took ++ [length]}
    note "take"
    return keymap
  alloc e key size := do
    check (e == 37 && key != 0 && key != 13 && size == 8192)
    modify fun t => {t with key}
    note "alloc"
  write e key offset pixels := do
    check (e == 37 && key == (← get).key && offset == 0 && pixels.size == 4096)
    note "write"
  dispose e key := do
    check (e == 37 && key == (← get).key)
    note "dispose"
  send e bytes offset length key := do
    check (e == 37 && length > 0 && length ≤ 65536 && offset.toNat+length.toNat ≤ bytes.size)
    let t ← get
    if t.key != 0 && t.took.isEmpty then
      modify fun t => {t with sends := t.sends ++ [(offset,length,key)]}
    if key != 0 then
      check (key == t.key && offset == 12)
      let .ok (.done f _) := Frame.scan lim .little bytes offset.toNat | do check false; return 0
      let .ok [.newId 13,.fd 0,.int 8192] := Arguments.unpack lim .little
        ⟨6,0,[.newId,.fd,.int]⟩ f | do check false; return 0
      if !t.retried then
        modify fun t => {t with waiting := true,retried := true}
        note "blocked"
        return 0
      note "fd"
      return 1
    if t.calls.getLast? == some "dispose" then note "teardown"
    return length
  jobs := {
    effect := fun n => do note s!"effect {n}"; return none
    launch := fun f => do note "launch"; return f ()
    check := fun _ => pure none
    cancel := fun n => note s!"cancel {n}" }
  -- This compositor has no clipboard, so none of these is called.
  pipe _ _ := check false
  pipeRead _ _ _ := do check false; return .ok none
  pipeDrop _ _ := check false
  sink _ _ := do check false; return .error 9
  sinkWrite _ _ _ _ _ := do check false; return .error 9
  sinkClose _ _ := check false

private def replay (s : S) : StateM Trace (Option Stats) := do
  let mut s := s
  for _ in [:160] do
    match ← perform ops s with
    | .ok (.inr next) => s := next
    | .ok (.inl stats) => cleanup ops s; return some stats
    | .error _ => cleanup ops s; return none
  cleanup ops s
  return none

private def transcript (cfg : Config Nat lim) (early : Bool) : Option Unit := do
  let s ← (start program cfg).toOption
  let input ← packets early
  let (some stats,t) := (replay s).run {input} | none
  guard (stats == {frames := 1} && t.input.isEmpty && t.valid && t.hangup && t.late)
  guard (t.took == [keymap.size.toUInt32] && t.caps.take 2 == [2048,2043])
  let [(0,12,0),(12,n,k),(12,m,h),(13,r,0)] := t.sends | none
  guard (n == m && m == r+1 && k == t.key && h == k)
  guard (t.calls == ["connect","alloc","write","blocked","staged","fd","launch","take",
    "effect 9","effect 2","dispose","teardown","cancel 99","close"])

-- The compositor closes the window before it was ever configured. The program never starts.
private def closedEarly (cfg : Config Nat lim) : Option Unit := do
  let s ← (start program cfg).toOption
  let a::b::_ ← packets true | none
  let close ← packet ⟨10,1,[]⟩ []
  for input in [[a,b,(close,0)],[a,(b.1 ++ close,0)]] do
    let (some stats,t) := (replay s).run {input} | none
    guard (stats == {} && t.input.isEmpty && t.valid && t.calls == ["connect","close"])

private abbrev ClientState := LeanGtk.Wayland.Backend.State Nat Nat Nat Nat lim

-- Collect one input and all of its continuations in wire order.
private def drain (s : ClientState) (input : HostInput Nat Nat) :
    Option (ClientState × List Nat × ByteArray) := do
  let mut s := s
  let mut msgs := []
  let mut bytes := ByteArray.empty
  for i in [:32] do
    let (t,out) ← (LeanGtk.Wayland.Backend.step s (if i == 0 then input else .pump)).toOption
    s := t
    for o in out.outputs do
      guard o.errors.isEmpty
      msgs := msgs ++ o.processed
    bytes := bytes ++ out.display
    if !out.more then return (s,msgs,bytes)
  none

private def controls (cfg : Config Nat lim) : Option Unit := do
  let p := {program with init := (0,[.after 10 2,.after 20 3,.after 30 4,.after 40 5])
                         update := fun m _ => (m,[])}
  let binding : LeanGtk.Wayland.Backend.Controls Nat := {
    action := fun m => match m with
      | 2 => some .maximize
      | 3 => some .restore
      | 4 => some .minimize
      | 5 => some .close
      | _ => none
    confirmed := fun w =>
      if !w.canMaximize || !w.canMinimize || w.size.w != 32 || w.size.h != 32 then 0
      else if w.fullscreen then 12 else if w.maximized then 11 else 10 }
  let (s,_) ← (LeanGtk.Wayland.Backend.start p {cfg.backend with controls := some binding}).toOption
  let (a,_)::(b,_)::(c,_)::_ ← packets true | none
  let (s,[10],_) ← drain s (.display (a ++ b ++ c)) | none
  let (s,[2],req) ← drain s (.clock 10) | none
  guard (req == (← packet ⟨10,9,[]⟩ []))
  let hint := fun flags => packet ⟨10,0,[.int,.int,.array]⟩ [.int 32,.int 32,.array flags]
  let (s,[],_) ← drain s (.display (← hint ⟨#[1,0,0,0]⟩)) | none
  let (s,[11],ack) ← drain s (.display (← word 9 28)) | none
  guard (ack == (← packet ⟨9,4,[.uint]⟩ [.uint 28]))
  let (s,[3],req) ← drain s (.clock 20) | none
  guard (req == (← packet ⟨10,10,[]⟩ []))
  let (s,[],_) ← drain s (.display (← word 9 29)) | none
  let (s,[10],_) ← drain s (.display ((← hint {}) ++ (← word 9 30))) | none
  let (s,[4],req) ← drain s (.clock 30) | none
  guard (req == (← packet ⟨10,13,[]⟩ []))
  let (s,[5],req) ← drain s (.clock 40) | none
  guard (req.size == 0)
  let (_,[12],_) ← drain s (.display ((← hint ⟨#[2,0,0,0]⟩) ++ (← word 9 31))) | none
  pure ()

private def failures (cfg : Config Nat lim) : Option Unit := do
  let boot := fun cfg => (start program cfg : Result S)
  for path in ["","relative","/tmp/a".push (Char.ofNat 0),"/" ++ String.ofList (List.replicate 107 'a')] do
    guard (!(boot {cfg with path}).isOk)
  guard (!(boot {cfg with poolBudget := oversizedBudget}).isOk)
  let s ← (boot cfg).toOption
  guard (((cleanup ops s).run {input := []}).2.calls.isEmpty)
  let .connect _ _ connected ← (s.plan epoch).toOption | none
  let s ← (connected 37).toOption
  let .poll _ true 10000 ready ← (s.plan epoch).toOption | none
  guard (!(ready 8 epoch).isOk && !(ready 4 epoch).isOk)
  let blocked ← (ready 2 epoch).toOption
  let .send _ _ sent ← (blocked.plan epoch).toOption | none
  let blocked ← (sent 0 (epoch+1)).toOption
  guard (!(blocked.plan (epoch+timeoutNs)).isOk)
  let reading ← (ready 1 epoch).toOption
  let .recv _ 2048 recv ← (reading.plan epoch).toOption | none
  guard (!(recv (some (⟨#[1]⟩,29)) epoch).isOk && !(recv (some (.empty,0)) epoch).isOk)
  let retry ← (recv none epoch).toOption
  let .poll _ true _ _ ← (retry.plan epoch).toOption | none
  let (none,t) := (replay s).run {input := [(⟨#[1]⟩,1),(⟨#[2]⟩,0)]} | none
  guard (t.calls == ["close"])
  guard (timeout 0 none == 60000 && timeout 0 (some (2^50)) == 60000 && timeout 5 (some 4) == 0)

/-! ## The clipboard -/

namespace Clip

private def lim := {Limits.default with
  eventQueue := 128,displayReply := 8192,clipboard := 200000,activationWindow := 1000000000}

/-- A program that is told by keys what to do. Its effects say what it heard. -/
private inductive Msg where
  | key (code : UInt32) (token : UserActivation)
  | heard (text : String)
  | tick
  | press (k : KeyEvent)

private structure Texts where
  long : String
  /-- The program says every key event. -/
  keys : Bool := false
  onTick : List (Cmd Msg String) := []

private def readKey : UInt32 := 47
private def wordKey : UInt32 := 48
private def longKey : UInt32 := 49
private def emptyKey : UInt32 := 50
/-- Copies, reads and paints in one turn. -/
private def allKey : UInt32 := 51
/-- Keeps the approval of this key press for later. -/
private def keepKey : UInt32 := 52
/-- Copies twice in one turn: first with the approval that was kept, then with its own. -/
private def twoKey : UInt32 := 53

private def say (text : String) : String :=
  if text.utf8ByteSize < 20 then s!"text {text}" else s!"text of {text.utf8ByteSize}"

private structure Model where
  count : Nat := 0
  done : List Nat := []
  kept : Option UserActivation := none

private def program (texts : Texts) : Program Model Msg String Unit where
  init := ({},texts.onTick)
  scene n := Window "Test" (Text (toString n.count))
  update m n := match m with
    | .key code token => (
        if code == allKey then {n with count := n.count+1}
        else if code == keepKey then {n with kept := some token} else n,
        if code == readKey then [.clipboardRead .heard]
        else if code == wordKey then [.clipboardWrite token "word"]
        else if code == longKey then [.clipboardWrite token texts.long]
        else if code == emptyKey then [.clipboardWrite token ""]
        else if code == allKey then [.clipboardWrite token "word",.clipboardRead .heard]
        else if code == twoKey then (n.kept.toList.map (.clipboardWrite · "old")) ++ [.clipboardWrite token "word"]
        else [])
    | .heard text => (n,[.app (say text)])
    | .tick => ({n with count := n.count+1},[.app "tick"])
    | .press k => (n,[.app s!"{if !k.down then "up" else if k.repeat then "again" else "down"} {k.physical}"])
  subscriptions _ := (if texts.keys then [.rawKeys .press] else []) ++ [.activated fun e token => match e.raw with
    | .key k => .key k.physical token
    | _ => .key 0 token]

private def keymap := ("xkb_keymap { xkb_keycodes { <AB04>=55; <AB05>=56; <AB06>=57; <AB07>=58; <AB08>=59;" ++
  " <AB09>=60; <AB10>=61; };" ++
  " xkb_symbols { key <AB04> {[v,V]}; key <AB05> {[b,B]}; key <AB06> {[n,N]}; key <AB07> {[m,M]};" ++
  " key <AB08> {[comma,less]}; key <AB09> {[period,greater]};" ++
  " key <AB10> {[slash,question]}; }; };")
  |>.toUTF8.push 0

private abbrev S (l : Limits) := State Model Msg String Unit Nat Nat l

/-- The kernel, the compositor and the other programs. It refuses every call that names something that
is not open, and it stops the test at a poll for which there is no answer. -/
private structure Kernel where
  now : Instant := epoch
  polls : List UInt32 := []
  /-- The time that every answered poll takes. -/
  pace : Nat := 0
  packets : List (ByteArray × UInt32) := []
  /-- Answers of the pipe. -/
  reads : List (LeanGtk.Result (Option ByteArray)) := []
  /-- Answers for new sinks. Without one the lowest free slot. -/
  refuses : List UInt32 := []
  /-- Answers of `sinkWrite`. Without one everything is taken. -/
  takes : List (Except UInt32 UInt32) := []
  /-- How long the socket stays full at each poll for writing. Without an entry not at all. -/
  full : List Nat := []
  /-- How many bytes each `send` takes at most. Without an entry everything is taken. -/
  counts : List Nat := []
  /-- Every offer of `send`: where in the output of the turn it begins, and how long it is. -/
  offers : List (Nat × Nat) := []
  /-- The places in the stream of the bytes that carried a pipe. -/
  carried : List Nat := []
  sent : ByteArray := .empty
  log : List String := []
  wait : Option UInt32 := none
  queued : Nat := 0
  pipe : Option (UInt64 × Bool) := none
  lastPipe : UInt64 := 0
  sinks : List (UInt64 × UInt32) := []
  lastSink : UInt64 := 0
  faults : List String := []
  closes : Nat := 0
  /-- The numbers of the jobs that were launched, for programs whose jobs have one, and of those that end. -/
  jobs : List Nat := []
  ended : List Nat := []

private abbrev M := StateM Kernel
private def tell (what : String) : M Unit := modify fun k => {k with log := k.log ++ [what]}
private def must (what : String) (ok : Bool) : M Unit :=
  if ok then pure () else modify fun k => {k with faults := k.faults ++ [what]}

private def kernel : Ops M Msg String Unit Nat Nat where
  now := return (← get).now
  connect _ _ := return 1
  close _ := modify fun k => {k with closes := k.closes+1}
  poll _ writing ms := do
    if writing then
      modify fun k => {k with now := k.now+k.full.headD 0,full := k.full.drop 1}
      return 2
    match (← get).polls with
    | mask :: polls => modify fun k => {k with polls,now := k.now+k.pace}; tell "poll"; return mask
    | [] => modify fun k => {k with wait := some ms}; return 0
  recv _ _ := do
    let (bytes,n) :: packets := (← get).packets | must "recv" false; return none
    modify fun k => {k with packets,queued := k.queued+n.toNat}
    return some (bytes,(← get).queued.toUInt32)
  take _ length := do
    must "take" ((← get).queued > 0)
    modify fun k => {k with queued := k.queued-1}
    if length == 0 then tell "discard"
    return if length == 0 then .empty else keymap
  alloc _ key _ := must "pool key" (key < 0x8000000000000000)
  write _ _ _ _ := pure ()
  dispose _ _ := pure ()
  send _ bytes offset length key := do
    let k ← get
    let most := if key == 0 then length else 1
    let n := match k.counts with
      | [] => most
      | count :: _ => min most count.toUInt32
    set {k with
      counts := k.counts.drop 1,offers := k.offers ++ [(offset.toNat,length.toNat)]
      sent := k.sent ++ bytes.extract offset.toNat (offset.toNat+n.toNat)}
    if n != 0 && key ≥ 0x8000000000000000 then
      must "send a pipe" (k.pipe == some (key,true))
      modify fun k' => {k' with pipe := some (key,false),carried := k'.carried ++ [k.sent.size]}
      tell "send pipe"
    return n
  jobs := {
    effect := fun text => do tell text; return none
    launch := fun run => do
      let .heard text := run () | return 0
      let some n := text.toNat? | return 0
      modify fun k => {k with jobs := k.jobs ++ [n]}
      return n
    check := fun n => do
      tell "look"
      if !(← get).ended.contains n then return none
      modify fun k => {k with ended := k.ended.erase n}
      return some (.heard (toString n))
    cancel := fun _ => pure () }
  pipe _ key := do
    let k ← get
    must "pipe" (k.pipe.isNone && key > k.lastPipe && key > 0x8000000000000000)
    set {k with pipe := some (key,true),lastPipe := key}
    tell "pipe"
  pipeRead _ key cap := do
    let k ← get
    must "pipe read" (k.pipe.any (·.1 == key) && cap == 65536)
    tell "read"
    let answer :: reads := k.reads | return .ok none
    modify fun k => {k with reads}
    return answer
  pipeDrop _ key := do
    must "pipe drop" ((← get).pipe.any (·.1 == key))
    modify fun k => {k with pipe := none}
    tell "drop"
  sink _ key := do
    let k ← get
    must "sink" (k.queued > 0 && key > k.lastSink && k.sinks.length < 8)
    set {k with queued := k.queued-1}
    if let errno :: refuses := k.refuses then
      modify fun k => {k with refuses}
      tell "no sink"
      return .error errno
    let slot := ((List.range 8).map (·.toUInt32)).find? fun i => !k.sinks.any (·.2 == i)
    modify fun k => {k with sinks := k.sinks ++ [(key,slot.getD 9)],lastSink := key}
    tell s!"sink {key}"
    return .ok (slot.getD 9)
  sinkWrite _ key data offset length := do
    let k ← get
    must "sink write" (k.sinks.any (·.1 == key) && length > 0 && length ≤ 65536 &&
      offset.toNat+length.toNat ≤ data.size)
    tell s!"write {key} at {offset}"
    let answer :: takes := k.takes | return .ok length
    modify fun k => {k with takes}
    return answer
  sinkClose _ key := do
    must "sink close" ((← get).sinks.any (·.1 == key))
    modify fun k => {k with sinks := k.sinks.filter (·.1 != key)}
    tell s!"close {key}"

private structure Run (l : Limits) where
  s : S l
  k : Kernel := {}
  stats : Option Stats := none

private abbrev Check := Except String
private def need (what : String) (ok : Bool) : Check Unit := if ok then .ok () else .error what

/-- Go on until the loop waits and the script has no answer. That poll is then not taken. -/
private def Run.go {l : Limits} (r : Run l) : Check (Run l) := do
  let mut s := r.s
  let mut k := {r.k with wait := none}
  for _ in [:4000] do
    -- `plan` is pure, so the state before a poll without an answer can be used again.
    let before := if k.polls.isEmpty then some s else none
    let (turn,next) := (perform kernel s).run k
    k := next
    need s!"calls {k.faults}" k.faults.isEmpty
    match turn with
    | .error e => throw s!"the loop failed: {e}"
    | .ok (.inl stats) => return {s := before.getD r.s,k,stats := some stats}
    | .ok (.inr t) =>
      if k.wait.isSome then return {s := before.getD t,k}
      s := t
  throw "endless"

private def Run.logs {l : Limits} (r : Run l) (what : String) (log : List String) : Check (Run l) := do
  need s!"{what}: {r.k.log}" (r.k.log == log)
  return {r with k.log := []}

private def Run.show {l : Limits} (r : Run l) (bytes : ByteArray) (fds : UInt32 := 0) : Check (Run l) :=
  {r with k.packets := [(bytes,fds)],k.polls := [1]}.go

/-- Pipes that are ready, one poll after another. -/
private def Run.pipes {l : Limits} (r : Run l) (masks : List UInt32) : Check (Run l) :=
  {r with k.polls := masks}.go

private def packet (id : UInt32) (op : UInt16) (types : List ArgType) (args : List Arg) : Check ByteArray :=
  (Arguments.encode lim .little ⟨id,op,types⟩ args).mapError toString

/-- What a compositor reads: every whole request with the interface of its receiver, its place in the stream
and its opcode, and the objects that were made, newest first. Bytes that are no whole request are a fault,
and so is a request to an object that does not live. -/
private def Run.read {l : Limits} (r : Run l) :
    Check (List (Nat × Nat × String × UInt16) × List (UInt32 × String)) := do
  let mut names : List (UInt32 × String) := [(2,"wl_registry")]
  let mut at_ := 0
  let mut requests := []
  let mut dead : List UInt32 := []
  for _ in [:400] do
    if at_ == r.k.sent.size then break
    let .ok (.done f stop) := Frame.scan lim .little r.k.sent at_ | throw "broken request"
    let args := fun types => Arguments.unpack lim .little ⟨f.objectId,f.opcode,types⟩ f
    if dead.contains f.objectId then throw "a request to a dead object"
    requests := (at_,stop,(names.lookup f.objectId).getD (if f.objectId ≥ 0xff000000 then "wl_data_offer" else ""),f.opcode) :: requests
    match names.lookup f.objectId,f.opcode with
    | some "wl_registry",0 =>
      if let .ok [_,.string (some name),_,.newId id] := args [.uint,.string false,.uint,.newId] then
        names := (id,name) :: names
    | some "wl_seat",0 => if let .ok [.newId id] := args [.newId] then names := (id,"wl_pointer") :: names
    | some "wl_seat",1 => if let .ok [.newId id] := args [.newId] then names := (id,"wl_keyboard") :: names
    | some "wl_compositor",0 => if let .ok [.newId id] := args [.newId] then names := (id,"wl_surface") :: names
    | some "xdg_wm_base",2 =>
      if let .ok (.newId id :: _) := args [.newId,.object false] then names := (id,"xdg_surface") :: names
    | some "xdg_surface",1 => if let .ok [.newId id] := args [.newId] then names := (id,"xdg_toplevel") :: names
    | some "wl_data_device_manager",0 =>
      if let .ok [.newId id] := args [.newId] then names := (id,"wl_data_source") :: names
    | some "wl_data_device_manager",1 =>
      if let .ok (.newId id :: _) := args [.newId,.object false] then names := (id,"wl_data_device") :: names
    | some "wp_fractional_scale_manager_v1",1 =>
      if let .ok (.newId id :: _) := args [.newId,.object false] then names := (id,"wp_fractional_scale_v1") :: names
    | some "wl_surface",3 => if let .ok [.newId id] := args [.newId] then names := (id,"wl_callback") :: names
    | some "wl_data_source",1 => dead := f.objectId :: dead
    | _,_ => pure ()
    at_ := stop
  need "the whole stream" (at_ == r.k.sent.size)
  return (requests.reverse,names)

/-- The newest object of an interface, from the requests that made it. -/
private def Run.id {l : Limits} (r : Run l) (iface : String) : Check UInt32 := do
  match (← r.read).2.find? (·.2 == iface) with
  | some x => return x.1
  | none => throw s!"no {iface}"

private def Run.key {l : Limits} (r : Run l) (code : UInt32) (serial : UInt32 := 9) : Check (Run l) := do
  let id ← r.id "wl_keyboard"
  let one := fun state => packet id 3 [.uint,.uint,.uint,.uint] [.uint serial,.uint 9,.uint code,.uint state]
  r.show ((← one 1) ++ (← one 0))

private def utf8 := "text/plain;charset=utf-8"

private def Run.offer {l : Limits} (r : Run l) (n : UInt32) : Check (Run l) := do
  let device ← r.id "wl_data_device"
  let id := 0xff000000 + n
  r.show ((← packet device 0 [.newId] [.newId id]) ++
    (← packet id 0 [.string false] [.string (some utf8)]) ++
    (← packet device 5 [.object true] [.object id]))

private def Run.sending {l : Limits} (r : Run l) (type : String := utf8) : Check ByteArray := do
  packet (← r.id "wl_data_source") 1 [.string false,.fd] [.string (some type),.fd 0]

/-- So many readers at once. -/
private def Run.readers {l : Limits} (r : Run l) (n : Nat) : Check (Run l) := do
  let one ← r.sending
  r.show ((List.replicate n one).foldl (· ++ ·) .empty) n.toUInt32

/-- A window with the keyboard, on a compositor with a clipboard. -/
private def boot {l : Limits} (fonts : LayoutFonts l) (texts : Texts := {long := ""})
    (p : Program Model Msg String Unit := program texts) (host : Host.Config Msg l := {}) (devices : UInt32 := 2)
    (width height : Nat := 32) (more : List (UInt32 × String) := []) (motion := false) : Check (Run l) := do
  let cfg : Config Msg l := {
    backend := {fonts,width,height,controlMotion := motion,host}
    path := "/tmp/wayland-test",poolBudget := 8*width*height}
  let s ← (start p cfg).mapError toString
  let r ← Run.go {s}
  let mut globals := ByteArray.empty
  for (id,name) in [(41,"wl_compositor"),(42,"xdg_wm_base"),(43,"wl_shm"),(44,"wl_seat"),
      (45,"wl_data_device_manager")] ++ more do
    globals := globals ++ (← packet 2 0 [.uint,.string false,.uint]
      [.uint id,.string (some name),.uint (if id == 45 then 3 else if id > 45 then 1 else 6)])
  let r ← r.show (globals ++ (← packet 3 0 [.uint] [.uint 0]))
  let r ← r.show ((← packet (← r.id "wl_shm") 0 [.uint] [.uint 0]) ++
    (← packet (← r.id "wl_seat") 0 [.uint] [.uint devices]) ++
    (← packet (← r.id "xdg_surface") 0 [.uint] [.uint 27]))
  let keyboard ← r.id "wl_keyboard"
  let r ← r.show ((← packet keyboard 0 [.uint,.fd,.uint] [.uint 1,.fd 0,.uint keymap.size.toUInt32]) ++
    (← packet keyboard 1 [.uint,.object false,.array]
      [.uint 2,.object (← r.id "wl_surface"),.array {}])) 1
  return {r with k.log := []}

/-- Close the window. Nothing may be left but the endpoint, which closes the rest. -/
private def Run.ends {l : Limits} (r : Run l) (what : String) (refused : Nat) (log : List String := []) :
    Check Stats := do
  let r ← r.show (← packet (← r.id "xdg_toplevel") 1 [] [])
  let some stats := r.stats | throw s!"{what}: still running"
  need s!"{what}: {repr stats}, {r.k.log}" (stats.refused == refused && r.k.log == "poll" :: log)
  need s!"{what}: one close" (((cleanup kernel r.s).run r.k).2.closes == 1)
  return stats

/-- §5.8: the pipe is made before its request is sent, everything up to the end is one text, and an
empty one is a text too. -/
private def reads (fonts : LayoutFonts lim) : Check Unit := do
  let r ← (← boot fonts).offer 0
  let r ← (← r.key readKey).logs "a request" ["poll","poll","pipe","send pipe"]
  need "the time of the read" (r.k.wait == some 1000)
  let r ← {r with k.reads := [.ok (some "wo".toUTF8),.ok none,.ok (some "rd".toUTF8),.ok (some .empty)]}.pipes
    [8,8,8,8]
  let r ← r.logs "a text" ["poll","read","poll","read","poll","read","poll","read","drop","text word"]
  need "no more time" (r.k.wait == some 60000)
  let r ← (← r.key readKey).logs "a second pipe" ["poll","pipe","send pipe"]
  let r ← {r with k.reads := [.ok (some .empty)]}.pipes [8]
  let r ← r.logs "an empty text" ["poll","read","drop","text "]
  let _ ← r.ends "reads" 0

/-- Every end of a read without a text is one refusal, and the next read works. -/
private def failedReads (fonts : LayoutFonts lim) : Check Unit := do
  let half : LeanGtk.Result (Option ByteArray) := .ok (some ⟨Array.replicate 65536 97⟩)
  let start ← (← (← boot fonts).offer 0).key readKey
  let start := {start with k.log := []}
  let one := fun (what : String) (reads : List _) => do
    let r ← {start with k.reads := reads}.pipes (reads.map fun _ => 8)
    let r ← r.logs what ((reads.flatMap fun _ => ["poll","read"]) ++ ["drop"])
    let r ← r.key readKey
    let r ← {r with k.reads := [.ok (some "x".toUTF8),.ok (some .empty)]}.pipes [8,8]
    let r ← r.logs s!"after {what}"
      ["poll","pipe","send pipe","poll","read","poll","read","drop","text x"]
    let _ ← r.ends what 1
  one "too many bytes" [half,half,half,half]
  one "a failed call" [.ok (some "x".toUTF8),.error (.protocol "Wayland" "pipe")]
  one "no UTF-8" [.ok (some ⟨#[255]⟩),.ok (some .empty)]
  -- A byte now and then does not move the latest time.
  let r ← {start with k.now := epoch+900000000,k.reads := [.ok (some "x".toUTF8)]}.pipes [8]
  let r ← r.logs "a slow byte" ["poll","read"]
  need "the time that is left" (r.k.wait == some 100)
  let r ← {r with k.now := epoch+1000000000}.pipes []
  let r ← r.logs "too late" ["drop"]
  need "nothing to wait for" (r.k.wait == some 60000)
  let r ← (← r.key readKey).logs "after the slow one" ["poll","pipe","send pipe"]
  -- The window goes with an open read.
  let stats ← r.ends "an open read" 2 ["drop"]
  need "why" (stats.refusal == some (.protocol "Wayland" "clipboard transfer timed out"))

/-- Two readers and a read of the same program. Each poll serves everything that was ready, the program
runs only for its own timer, and nobody waits for another. -/
private def together (fonts : LayoutFonts lim) : Check Unit := do
  let long := String.ofList (List.replicate 150000 'a')
  let r ← boot fonts {long,onTick := [.after 100000000 .tick]}
  let r ← (← (← r.key longKey).offer 0).key readKey
  let r ← (← {r with k.log := []}.readers 2).logs "two readers" ["poll","sink 1","sink 2"]
  -- Even with 150000 bytes remaining only the offered count can be accepted.
  let branch ← (← boot fonts {long}).key longKey
  let branch ← (← {branch with k.log := []}.readers 2).logs "sinks" ["poll","sink 1","sink 2"]
  let bad ← {branch with k.takes := [.ok 65537,.ok 65536]}.pipes [48,32,32]
  let bad ← bad.logs "over the offered chunk" ["poll","write 1 at 0","close 1","write 2 at 0",
    "poll","write 2 at 65536","poll","write 2 at 131072","close 2"]
  let stats ← bad.ends "one impossible count" 1
  need "oversize count" (stats.refusal ==
    some (.invalidArgument "clipboard write count exceeds the offered chunk"))
  let chunk : LeanGtk.Result (Option ByteArray) := .ok (some ⟨Array.replicate 65536 97⟩)
  let r ← {r with k.reads := [chunk,chunk],k.takes := [.ok 65536,.ok 100,.ok 0]}.pipes [56,56]
  let r ← r.logs "all at once" ["poll","read","write 1 at 0","write 2 at 0",
    "poll","read","write 1 at 65536","write 2 at 100"]
  -- Pipes that are always ready do not keep the timer of the program from its time.
  let r ← {r with k.now := epoch+100000000,k.takes := [.ok 0]}.pipes [16]
  let r ← r.logs "the timer" ["poll","write 1 at 65536","tick"]
  need "the time of all three" (r.k.wait == some 900)
  let r ← {r with k.reads := [.ok (some ⟨Array.replicate 18928 97⟩),.ok (some .empty)]}.pipes [40,24,32,16]
  let r ← r.logs "the ends" ["poll","read","write 2 at 65636","poll","read","drop","write 1 at 65536",
    "text of 150000","poll","write 2 at 131172","close 2","poll","write 1 at 131072","close 1"]
  let _ ← r.ends "together" 0

/-- Every end of a write. The program goes on, and only a text that was not taken counts. -/
private def sinks (fonts : LayoutFonts lim) : Check Unit := do
  let r ← (← boot fonts).key wordKey
  let r := {r with k.log := []}
  -- The reader takes all, goes away, or never reads.
  let r ← r.readers 3
  let r ← {r with k.takes := [.ok 4,.error 32,.ok 0]}.pipes [112]
  let r ← r.logs "three ends" ["poll","sink 1","sink 2","sink 3","poll","write 1 at 0","close 1",
    "write 2 at 0","close 2","write 3 at 0"]
  need "one waits" (r.k.wait == some 1000)
  let r ← {r with k.now := epoch+1000000000}.pipes []
  let r ← r.logs "late" ["close 3"]
  -- A descriptor that cannot be written, a type that was not offered, and an empty text.
  let r ← {r with k.refuses := [9]}.readers 1
  let r ← r.logs "no sink" ["poll","no sink"]
  let r ← (← r.show (← r.sending "image/png") 1).logs "another type" ["poll","discard"]
  let r ← (← r.key emptyKey).readers 1
  let r ← r.logs "an empty text" ["poll","poll","discard"]
  -- A late copy does not change what an open sink writes.
  let r ← (← r.key wordKey).readers 1
  let r ← (← r.key emptyKey).pipes [16]
  let r ← r.logs "the old text" ["poll","poll","sink 4","poll","poll","write 4 at 0","close 4"]
  let stats ← r.ends "sinks" 3
  need "why" (stats.refusal == some (.protocol "Wayland" "clipboard reader, error 32"))

/-- The ninth reader gets nothing, and the slots are used again. The window can go at any time. -/
private def nine (fonts : LayoutFonts lim) : Check Unit := do
  let r ← (← boot fonts).key wordKey
  let r ← {r with k.log := []}.readers 9
  let opened := (List.range 8).map fun i => s!"sink {i+1}"
  let r ← r.logs "nine" (["poll"] ++ opened ++ ["discard"])
  let r ← (← r.pipes [32]).logs "the second" ["poll","write 2 at 0","close 2"]
  let r ← (← r.readers 1).logs "again" ["poll","sink 9"]
  let r ← (← r.pipes [32]).logs "the same slot" ["poll","write 9 at 0","close 9"]
  let _ ← r.ends "nine" 1
  -- Without a window's end: the compositor goes away.
  let r ← {r with k.polls := [4]}.go
  need "the compositor is gone" (r.stats.any fun s => s.disconnected && s.refused == 1)

/-- Only bits of open transfers are answers, and the wait is that of the first latest time. -/
private def masks (fonts : LayoutFonts lim) : Check Unit := do
  let r ← (← boot fonts).key wordKey
  let answer := fun (r : Run lim) (mask : UInt32) => do
    let .ok (.poll _ false _ resume) := r.s.plan r.k.now | throw "no poll"
    return (resume mask r.k.now).isOk
  let accepted := fun r masks => masks.mapM (answer r)
  need "idle" ((← accepted r [0,1,8,16,32,4096]) == [true,true,false,false,false,false])
  let r ← (← r.offer 0).key readKey
  need "a read" ((← accepted r [8,9,16,24]) == [true,true,false,false])
  let r ← {r with k.now := epoch+300000000}.readers 1
  need "a read and a sink" ((← accepted r [8,16,24,32,2048,2]) == [true,true,true,false,false,false])
  need "the read is first" (r.k.wait == some 700)
  let r ← {r with k.now := epoch+1000000000}.pipes []
  need "then the sink" (r.k.wait == some 300)
  need "only the sink" ((← accepted r [8,16]) == [false,true])

/-- 16 MiB in pieces of 64 KiB into the program: the buffer of the read has one owner. -/
private def large (fonts : LayoutFonts Limits.default) : Check Unit := do
  let r ← (← boot fonts).offer 0
  let r ← r.key readKey
  let chunk : ByteArray := ⟨Array.replicate 65536 97⟩
  let r ← {r with k.log := [],k.reads := (List.replicate 256 (some chunk) ++ [some ByteArray.empty]).map .ok}.pipes
    (List.replicate 257 8)
  need "16 MiB" (r.k.log.getLast? == some "text of 16777216")

/-- A held key repeats in the loop. The kernel says when, and what has arrived by then. -/
private def heldKey (fonts : LayoutFonts lim) : Check Unit := do
  let second : Nat := 1000000000
  let ms := fun (n : Nat) => n*1000000
  let r ← boot fonts {long := "",keys := true}
  need "an idle program sleeps" (r.k.wait == some 60000)
  let keyboard ← r.id "wl_keyboard"
  let one := fun code state => packet keyboard 3 [.uint,.uint,.uint,.uint] [.uint 9,.uint 9,.uint code,.uint state]
  let at_ := fun (r : Run lim) (time : Nat) (polls : List UInt32) => {r with k.now := epoch+time,k.polls := polls}.go
  let held ← (← r.show (← one 47 1)).logs "a press" ["poll","down 47"]
  need "the delay before repeat_info" (held.k.wait == some 660)
  let r ← at_ held (ms 659) []
  need "the rest of the delay" (r.k.wait == some 1)
  -- The second poll of each repeat is for the end of the effect.
  -- The time has come. Before the repeat the loop asks what has arrived, without waiting.
  let r ← at_ r (ms 660) []
  need "the look before the repeat" (r.k.wait == some 0 && r.k.log.isEmpty)
  let r ← (← at_ r (ms 660) [0,0]).logs "a repeat" ["poll","again 47","poll"]
  need "the rate before repeat_info" (r.k.wait == some 40)
  -- Late by many repeats, there is one.
  let r ← (← at_ r second [0,0]).logs "a late repeat" ["poll","again 47","poll"]
  need "the next one counts from now" (r.k.wait == some 40)
  -- What has arrived wins, however late it is.
  let late := {r with k.now := epoch+3*second}
  let ended ← (← late.show (← one 47 0)).logs "a waiting release" ["poll","up 47"]
  need "nothing repeats after the release" (ended.k.wait == some 60000)
  let ended ← (← at_ ended (4*second) [0,0,0]).logs "after the release" ["poll","poll","poll"]
  -- This key asks for the clipboard, which has no text. Only the press did, not the repeats.
  let _ ← ended.ends "a held key" 1
  let leave ← packet keyboard 2 [.uint,.object false] [.uint 3,.object (← r.id "wl_surface")]
  let left ← late.show leave
  need "nothing repeats without the focus" (left.k.wait == some 60000 && !left.k.log.contains "again 47")
  let gone ← late.show (← packet (← r.id "wl_seat") 0 [.uint] [.uint 0])
  need "nor without a keyboard" (gone.k.wait == some 60000 && !gone.k.log.contains "again 47")
  -- Another event in front of the repeat: it is handled, then the loop looks again.
  let other ← (← late.show (← one 48 1)).logs "another key" ["poll","down 48"]
  need "the last key repeats" (other.k.wait == some 660)
  -- The rate and the delay of the compositor.
  let info := fun rate delay => packet keyboard 5 [.int,.int] [.int rate,.int delay]
  let r ← (← boot fonts {long := "",keys := true}).show ((← info 10 200) ++ (← one 47 1))
  need "the delay" (r.k.wait == some 200)
  let r ← at_ r (ms 200) [0,0]
  need "the rate" (r.k.wait == some 100 && r.k.log == ["poll","down 47","poll","again 47","poll"])
  let r ← r.show (← info 0 200)
  need "rate 0" (r.k.wait == some 60000)
  -- A program that is slower than the repeats still gets its tasks, and the task does not stop the key.
  let r ← boot fonts {long := "",keys := true,onTick := [.task ⟨fun _ => .tick⟩]}
  let r ← r.show (← one 47 1)
  let r ← {r with k.now := epoch+second,k.pace := ms 50,k.log := [],k.polls := List.replicate 12 0}.go
  need s!"turns {r.k.log}" (r.k.log.count "look" ≥ 4 && r.k.log.count "again 47" ≥ 4)
  -- The window goes with a held key.
  let _ ← late.ends "a window with a held key" 1

/-- Two old sinks and one replacement for identical bytes. The transport
timeout starts later than the activation, so a refusal at offset zero
cannot be attributed to the ordinary pipe timeout. -/
private def deadline (fonts : LayoutFonts lim) : Check Unit := do
  let initial ← (← boot fonts).key wordKey
  let pending ← {initial with k.now := epoch+500000000,k.log := []}.readers 2
  let pending ← pending.logs "two old sinks" ["poll","sink 1","sink 2"]
  let replaced ← {pending with k.now := epoch+750000000}.key wordKey
  let replaced ← (← replaced.readers 1).logs "same bytes" ["poll","poll","sink 3"]
  -- At the inclusive deadline one old sink stalls and the other starts.
  let live ← {replaced with k.now := epoch+1000000000,k.takes := [.ok 0,.ok 1]}.pipes [48]
  let live ← live.logs "inclusive" ["poll","write 1 at 0","write 2 at 0"]
  -- A rollback after the deadline cannot revive the first sink.
  let late ← {live with k.now := epoch+1000000001}.pipes [0]
  let late ← {late with k.now := epoch+900000000}.pipes [112]
  let late ← late.logs "expired, continuation, fresh" ["poll","poll","close 1",
    "write 2 at 1","close 2","write 3 at 0","close 3"]
  let stats ← late.ends "expired retry" 1
  need "activation" (stats.refusal == some (.protocol "Wayland" "clipboard activation missing or expired"))
  let delayed ← {initial with k.now := epoch+1000000001,k.log := []}.readers 1
  let delayed ← (← delayed.pipes [16]).logs "late first attempt" ["poll","sink 1","poll","close 1"]
  let _ ← delayed.ends "late first attempt" 1

/-! ### The first byte of `set_selection` -/

private def second : Nat := 1000000000

/-- The clipboard requests in the bytes that were sent after `mark`, by name. -/
private def Run.asked {l : Limits} (r : Run l) (mark : Nat) : Check (List String) := do
  return (← r.read).1.filterMap fun (at_,_,iface,op) => if at_ < mark then none else
    match iface,op with
    | "wl_data_device_manager",0 => some "source"
    | "wl_data_source",0 => some "offer"
    | "wl_data_source",1 => some "end"
    | "wl_data_device",1 => some "select"
    | _,_ => none

private def made := ["source","offer","offer","offer","offer","offer"]

/-- Where the newest `set_selection` stands behind `mark`. -/
private def Run.place {l : Limits} (r : Run l) (mark : Nat) : Check (Nat × Nat) := do
  let some x := (← r.read).1.reverse.find? fun (_,_,iface,op) => iface == "wl_data_device" && op == 1
    | throw "no selection"
  return (x.1-mark,x.2.1-mark)

private def unapproved := Error.protocol "Wayland" "clipboard activation missing or expired"

/-- One key with this script of the socket. It tells the clipboard requests that went out because of it. -/
private def Run.copies {l : Limits} (r : Run l) (what : String) (code : UInt32) (full counts : List Nat)
    (expected : List String) (serial : UInt32 := 9) : Check (Run l) := do
  let mark := r.k.sent.size
  let r ← {r with k.full := full,k.counts := counts,k.offers := []}.key code serial
  let asked ← r.asked mark
  need s!"{what}: {asked}" (asked == expected)
  return {r with k.log := []}

/-- Each script runs up to the deadline, which is inclusive, and one nanosecond past it. The first run
fails if the check is too strict or always refuses, the second if there is no check, if it compares with a
time from before the wait, or if it is made only once. -/
private def firstByte (fonts : LayoutFonts lim) (code : UInt32) : Check Unit := do
  let start ← boot fonts
  let mark := start.k.sent.size
  let plain ← start.copies "at once" code [] [] (made ++ ["select"])
  let (first,stop) ← plain.place mark
  need "a mixed segment" (first > 0 && plain.k.offers.any fun (a,n) => a < first && first < a+n)
  let run := fun (what : String) (counts : List Nat) (last : Nat) (sent : Bool) => do
    -- The time passes before the last attempt.
    let full := List.replicate counts.length 0 ++ [last]
    let r ← start.copies what code full counts (made ++ [if sent then "select" else "end"])
    let _ ← r.ends what (if sent then 0 else 1)
    return r
  for (what,counts) in [("a late socket",[]),("no byte taken",[0]),("no byte taken twice",[0,0]),
      ("a part before the request",[5]),("all before the request",[first]),
      ("no byte of the request",[first,0])] do
    let live ← run what counts second true
    need s!"{what}: the same bytes" (live.k.sent == plain.k.sent)
    let late ← run s!"{what}, expired" counts (second+1) false
    -- Everything before the request is as it was, and behind it stands only the end of the source.
    need s!"{what}: the rest" (late.k.sent.extract 0 (mark+first) == plain.k.sent.extract 0 (mark+first))
    let stats ← late.ends what 1
    need s!"{what}: why" (stats.refusal == some unapproved)
  -- A request that has begun is completed. This fails if the check looks at later bytes too.
  for count in [first+1,stop-1] do
    let r ← run s!"a part of the request, {count}" [count] (2*second) true
    need "the whole request" (r.k.sent == plain.k.sent)
  -- A clock that goes back revives nothing.
  let back ← start.copies "a clock that goes back" code [0,second+1,0] [0] (made ++ ["end"])
  let _ ← back.ends "a clock that goes back" 1

/-- A denied source is gone. The next copy has the same serial, and makes a new source that is selected.
Without the end of the source it would only change the text of a source that nobody can ask. -/
private def afterDenial (fonts : LayoutFonts lim) : Check Unit := do
  let r ← (← boot fonts).copies "denied" wordKey [second+1] [] (made ++ ["end"])
  let old ← r.id "wl_data_source"
  let r ← r.copies "again" wordKey [] [] (made ++ ["select"])
  let r ← (← (← r.readers 1).pipes [16]).logs "the text" ["poll","sink 1","poll","write 1 at 0","close 1"]
  -- The number of the old source is still in use, because the compositor has not freed it.
  need "a new number" ((← r.id "wl_data_source") != old)
  let _ ← r.ends "after a denial" 1
  -- With a source before it: a denied request still ends the older one, as the copy asked for.
  let r ← (← boot fonts).copies "a first copy" wordKey [] [] (made ++ ["select"])
  let live ← r.copies "a new serial" emptyKey [second] [] (made ++ ["select","end"]) 10
  let _ ← live.ends "a new serial" 0
  let late ← r.copies "a new serial, expired" emptyKey [second+1] [] (made ++ ["end","end"]) 10
  let _ ← late.ends "a new serial, expired" 1

/-- A copy with the serial of the living source sends nothing, so no socket can delay it. After a denial in
the same input the later copy is lost with its source, and is counted. -/
private def replacement (fonts : LayoutFonts lim) : Check Unit := do
  let r ← (← boot fonts).copies "a first copy" wordKey [] [] (made ++ ["select"])
  let same ← r.copies "the same serial" emptyKey [2*second] [] []
  let same ← (← same.readers 1).logs "the new text" ["poll","discard"]
  let _ ← same.ends "the same serial" 0
  let two := fun (r : Run lim) => do
    let keyboard ← r.id "wl_keyboard"
    let one := fun code state => packet keyboard 3 [.uint,.uint,.uint,.uint] [.uint 9,.uint 9,.uint code,.uint state]
    let mark := r.k.sent.size
    let r ← r.show ((← one wordKey 1) ++ (← one wordKey 0) ++ (← one emptyKey 1) ++ (← one emptyKey 0))
    return ({r with k.log := []},← r.asked mark)
  let start ← boot fonts
  let (live,asked) ← two start
  need s!"both: {asked}" (asked == made ++ ["select"])
  let _ ← live.ends "both" 0
  let (late,asked) ← two {start with k.full := [second+1]}
  need s!"both denied: {asked}" (asked == made ++ ["end"])
  let _ ← late.ends "both denied" 2
  let late ← late.copies "after both" wordKey [] [] (made ++ ["select"])
  let _ ← late.ends "after both" 2

/-- Two copies in one turn with the same serial and different deadlines. The first uses an approval that the
program kept, the second one of its own turn. The one request on the wire is that of the first copy, so it
waits no longer than the first deadline allows, although the text in the source is approved for longer. This
fails if the request is checked with the approval of the latest copy. -/
private def twoDeadlines (fonts : LayoutFonts lim) : Check Unit := do
  let half := second/2
  let kept ← (← boot fonts).key keepKey
  let r := {kept with k.now := epoch+half,k.log := []}
  let live ← r.copies "the first deadline" twoKey [half] [] (made ++ ["select"])
  let _ ← live.ends "the first deadline" 0
  let late ← r.copies "past the first deadline" twoKey [half+1] [] (made ++ ["end"])
  let stats ← late.ends "past the first deadline" 2
  need "why" (stats.refusal == some unapproved)
  -- At this time the approval of the second copy still holds: alone it is sent, up to its own deadline.
  for (time,sent) in [(half+1,true),(second,true),(second+1,false)] do
    let r ← r.copies s!"the second alone, {time}" wordKey [time] [] (made ++ [if sent then "select" else "end"])
    let _ ← r.ends "the second alone" (if sent then 0 else 1)

/-- A copy, a read and an image in one turn. Without the request the pipe still goes with the first byte of
its own request, and the frame is counted. This fails if the descriptors are not moved with the bytes. -/
private def mixed (fonts : LayoutFonts lim) : Check Unit := do
  let start ← (← boot fonts).offer 0
  -- The compositor asks for the next image, so that it goes out in the same turn.
  let start ← start.show (← packet (← start.id "wl_callback") 0 [.uint] [.uint 0])
  let start := {start with k.log := []}
  let one := fun (what : String) (time : Nat) (expected : List String) (refused : Nat) => do
    let mark := start.k.sent.size
    let r ← {start with k.full := [time]}.key allKey
    let asked ← r.asked mark
    need s!"{what}: {asked}" (asked == expected)
    need s!"{what}: {r.k.log}" (r.k.log == ["poll","pipe","send pipe"])
    let reads := (← r.read).1.filter fun (at_,_,iface,op) => at_ ≥ mark && iface == "wl_data_offer" && op == 1
    need s!"{what}: the pipe goes with {reads.map (·.1)}, not {r.k.carried}"
      (reads.length == 1 && r.k.carried == reads.map (·.1))
    let r ← {r with k.log := [],k.reads := [.ok (some "x".toUTF8),.ok (some .empty)]}.pipes [8,8]
    let r ← r.logs what ["poll","read","poll","read","drop","text x"]
    r.ends what refused
  let live ← one "all" second (made ++ ["select"]) 0
  let late ← one "all, expired" (second+1) (made ++ ["end"]) 1
  need s!"the same frames {live.frames} {late.frames}" (live.frames == late.frames && live.frames == 2)

/-! ### A protected button (Plan.md §4.6 H-8, H-9; `Spec.wayland_native`, `Spec.native_device_loss`) -/

/-- One secure view over the whole window. Every press that it accepts says "pressed". -/
private def guarded : Program Model Msg String Unit where
  init := ({},[])
  scene _ := Window "Secure" (.emit {
    kind := .custom "Key"
    props := {minimum := ⟨.ofPx 32,.ofPx 32⟩}
    handlers := {onTap := some (.heard "pressed")}})
  update m n := match m with
    | .heard text => (n,[.app text])
    | _ => (n,[])

/-- What the compositor sends at one moment. A list of lists of these is a list of pointer frames. -/
private inductive Sent where
  | enter | move (x : Nat) | leave | button (down : Bool) | devices (mask : UInt32)

/-- The message that says this. `stamp` is the time of the compositor in ms. -/
private def Run.encode {l : Limits} (r : Run l) (stamp : UInt32) (e : Sent) : Check ByteArray := do
  let at_ := fun (n : Nat) => Arg.fixed (n*256).toUInt32.toInt32
  match e with
  | .devices mask => packet (← r.id "wl_seat") 0 [.uint] [.uint mask]
  | .enter => packet (← r.id "wl_pointer") 0 [.uint,.object false,.fixed,.fixed] <|
      [.uint 5,.object (← r.id "wl_surface"),at_ 8,at_ 8]
  | .move x => packet (← r.id "wl_pointer") 2 [.uint,.fixed,.fixed] [.uint stamp,at_ x,at_ 8]
  | .leave => packet (← r.id "wl_pointer") 1 [.uint,.object false] [.uint 6,.object (← r.id "wl_surface")]
  | .button down => packet (← r.id "wl_pointer") 3 [.uint,.uint,.uint,.uint] <|
      [.uint 70,.uint stamp,.uint 0x110,.uint (if down then 1 else 0)]

/-- Play these groups. Each has the time at which the program reads it and the stamp of its events, both in
ms. How often was the button pressed with success? -/
private def stamped (fonts : LayoutFonts lim) (script : List (Nat × UInt32 × List Sent)) : Check Nat := do
  let host : Host.Config Msg lim := {routing := {secure := fun id => id.kind == .custom "Key"}}
  let mut r ← boot fonts (p := guarded) (host := host) (devices := 3)
  for (time,stamp,group) in script do
    let mut bytes := ByteArray.empty
    for e in group do bytes := bytes ++ (← r.encode stamp e)
    unless group.any (· matches .devices _) do
      bytes := bytes ++ (← packet (← r.id "wl_pointer") 5 [] [])
    -- The clock moves only here. The loop has to read it for itself.
    r ← {r with k.now := epoch+time*1000000}.show bytes
  return r.k.log.count "pressed"

/-- Every event is read at the moment at which it was made. -/
private def pressed (fonts : LayoutFonts lim) (script : List (Nat × List Sent)) : Check Nat :=
  stamped fonts (script.map fun (time,group) => (time,time.toUInt32,group))

/-- Each refusal stands beside a script that differs in one place and succeeds. -/
private def protectedPress (fonts : LayoutFonts lim) : Check Unit := do
  let expect := fun what script count => do
    let n ← pressed fonts script
    need s!"{what}: {n}" (n == count)
  let click : List Sent := [.button true,.button false]
  -- The time of the loop, not that of the last event.
  let rest := fun time => [(100,[Sent.enter]),(time,click)]
  expect "a rest that is too short" (rest 599) 0
  expect "a rest that is long enough" (rest 600) 1
  -- One group has one time, so a rest cannot begin and be over in it.
  expect "all in one group" [(100,[.enter,.move 9,.button true,.button false])] 0
  expect "a group after the rest" [(100,[.enter]),(600,[.move 9,.button true,.button false])] 1
  -- Leaving inside of one group is seen, although the group ends where it began.
  let around := fun group => [(100,[Sent.enter]),(300,group),(600,click)]
  expect "away and back in one group" (around [.leave,.enter]) 0
  expect "a move in its place" (around [.move 9,.move 8]) 1
  -- The pointing device goes while the button is held. A new one does not complete the press.
  let lost := fun mask => [(100,[Sent.enter]),(600,[.button true]),(610,[.devices mask]),(620,[.devices 3]),
    (630,if mask == 3 then [.button false] else [.enter,.button false])]
  expect "the device goes during a press" (lost 2) 0
  expect "the device stays" (lost 3) 1
  -- The rest of a lost device is gone too.
  let again := fun time => [(100,[Sent.enter]),(300,[.devices 2]),(310,[.devices 3]),(320,[.enter]),(time,click)]
  expect "the rest of a lost device" (again 819) 0
  expect "a new rest" (again 820) 1

/-! ### A protected button that is held (`Tests/Kit/HeldButton.lean`) -/

/-- As `Kit.HeldButton.program`. A press is an effect again. -/
private def Held.program (s : Kit.HeldButton.Story) : Program Model Msg String Unit where
  init := ({},Kit.HeldButton.timers (fun n => .heard (toString n)) s)
  scene m :=
    let face := (Kit.HeldButton.shows s m.count).getD .plain
    Window "Held" (Kit.HeldButton.view (fun n => .heard (toString n)) face)
  update m n := match m with
    | .heard text => if text.length == 3 then ({n with count := (text.toNat?).getD 0},[]) else (n,[.app text])
    | _ => (n,[])

private def Held.play (fonts : LayoutFonts lim) (story : Kit.HeldButton.Story) : Check Kit.HeldButton.Played := do
  let host : Host.Config Msg lim := {routing := {
    secure := Kit.HeldButton.secure,recognizers := Kit.HeldButton.recognizers story
    onGesture := fun _ _ => Kit.HeldButton.recognized (fun n => .heard (toString n)) story}}
  let mut r ← boot fonts (p := Held.program story) (host := host) (devices := 3) (width := 80) (height := 60)
    (more := [(46,"wp_viewporter"),(47,"wp_fractional_scale_manager_v1")]) (motion := story.motion)
  -- A window that gets the keyboard later does not have it at first.
  if (story.acts.find? fun a => a.2 matches .focus _).any (·.2 == .focus true) then
    r ← r.show (← packet (← r.id "wl_keyboard") 2 [.uint,.object false] [.uint 3,.object (← r.id "wl_surface")])
  let mut taps := []
  let mut ends := []
  let mut x := 20
  let holds := fun (r : Run lim) => (r.s.program.runtime.bind (·.host.route.grab)).isSome
  let clock := fun t => epoch + story.clock t
  let mut now := 0
  let finish := (story.acts.foldl (fun n a => max n (story.read a.1)) 0) + 1000*Kit.HeldButton.ms
  for (made,act) in story.acts.map (fun (t,a) => (t,some a)) ++ [(finish,none)] do
    let t := if act.isSome then story.read made else made
    -- The loop sleeps as long as it asked for. Then nothing has come, and it goes on.
    for _ in [:2000] do
      let some wait := r.k.wait | break
      if now + wait.toNat*Kit.HeldButton.ms ≥ t then break
      now := now + wait.toNat*Kit.HeldButton.ms
      let before := holds r
      r ← {r with k.now := clock now,k.polls := [0]}.go
      if before && !holds r then ends := ends ++ [now]
      taps := taps ++ r.k.log.filterMap fun a => a.toNat?.map (now,·)
      r := {r with k.log := []}
    now := t
    let some act := act | break
    if let .move n := act then x := n
    let stamp := Kit.HeldButton.stamp made
    let pointer := fun (op : UInt16) types (args : List Arg) => do
      return (← packet (← r.id "wl_pointer") op types args) ++ (← packet (← r.id "wl_pointer") 5 [] [])
    let at_ := fun (n : Nat) => Arg.fixed (n*256).toUInt32.toInt32
    let button := fun (b : Nat) (down : UInt32) => pointer 3 [.uint,.uint,.uint,.uint]
      [.uint 70,.uint stamp,.uint (if b == 1 then 0x110 else 0x111),.uint down]
    let surface := Arg.object (← r.id "wl_surface")
    let bytes ← match act with
      | .enter => pointer 0 [.uint,.object false,.fixed,.fixed] [.uint 5,surface,at_ x,at_ 30]
      | .leave => pointer 1 [.uint,.object false] [.uint 6,surface]
      | .move n => pointer 2 [.uint,.fixed,.fixed] [.uint stamp,at_ n,at_ 30]
      | .down b => button b 1
      | .up b => button b 0
      | .focus true => packet (← r.id "wl_keyboard") 1 [.uint,.object false,.array] [.uint 2,surface,.array {}]
      | .focus false => packet (← r.id "wl_keyboard") 2 [.uint,.object false] [.uint 3,surface]
      | .scale n => packet (← r.id "wp_fractional_scale_v1") 0 [.uint] [.uint (120*n).toUInt32]
      | .width n =>
        let size ← packet (← r.id "xdg_toplevel") 0 [.int,.int,.array] [.int n.toUInt32.toInt32,.int 60,.array {}]
        pure (size ++ (← packet (← r.id "xdg_surface") 0 [.uint] [.uint 28]))
      | .visible _ => throw "Wayland tells no such thing"
    let before := holds r
    r ← {r with k.now := clock now}.show bytes
    if before && !holds r then ends := ends ++ [now]
    taps := taps ++ r.k.log.filterMap fun a => a.toNat?.map (now,·)
    r := {r with k.log := []}
  return {taps,ends}

private def heldButton (fonts : LayoutFonts lim) : IO Nat := do
  let run := fun stories => Kit.HeldButton.checks "wayland" [.scale,.width] (Held.play fonts) stories
  -- The compositor says that the pointer has left only when it is no longer ours. That ends the press.
  let left := (Kit.HeldButton.ways.filter (·.needs.contains .capture)).map fun s => {s with taps := [],needs := []}
  return (← run left) + (← run Kit.HeldButton.stories)

/-! ### A published tree whose picture waits (docs/publications.md §8) -/

/-- Each click puts another protected view of another color into the window. -/
private def replacing : Program Model Msg String Unit := {guarded with
  scene := fun m =>
    let key : View Msg := .emit {
      kind := .custom "Key"
      props := {minimum := ⟨.ofPx 32,.ofPx 32⟩}
      handlers := {onTap := some (.heard s!"pressed {m.count}")}}
    Window "Secure" (key |>.id m.count |>.background (Rgba.ofRgb (if m.count % 2 == 0 then 200 else 0) 0 0))
  update := fun m n => match m with
    | .heard text => ({n with count := n.count+1},[.app text])
    | _ => (n,[])}

/-- The compositor has shown one picture and does not ask for the next one. The published tree goes on, and
input belongs to it. `asks` is the only difference: with it the compositor asks before the first click. -/
private def unasked (fonts : LayoutFonts lim) : Check Unit := do
  let host : Host.Config Msg lim := {routing := {secure := fun id => id.kind == .custom "Key"}}
  let start ← boot fonts (p := replacing) (host := host) (devices := 3)
  let group := fun (r : Run lim) (time : Nat) (sent : List Sent) => do
    let mut bytes := ByteArray.empty
    for e in sent do bytes := bytes ++ (← r.encode time.toUInt32 e)
    let frame ← packet (← r.id "wl_pointer") 5 [] []
    {r with k.now := epoch+time*1000000}.show (bytes ++ frame)
  let attached := fun (r : Run lim) => do
    return ((← r.read).1.filter fun (_,_,iface,op) => iface == "wl_surface" && op == 1).length
  let ask := fun (r : Run lim) => do r.show (← packet (← r.id "wl_callback") 0 [.uint] [.uint 0])
  let said := fun (r : Run lim) => r.k.log.filter (·.startsWith "pressed")
  let click : List Sent := [.button true,.button false]
  let pictures ← attached start
  for asks in [false,true] do
    let r ← if asks then ask start else pure start
    let r ← group r 100 [.enter]
    let r ← group r 600 click
    need s!"the first button: {said r}" (said r == ["pressed 0"])
    need s!"its picture ({asks})" ((← attached r) == pictures + if asks then 1 else 0)
    -- The rest counts from the publication, also if nobody has seen it.
    let early ← group r 1099 click
    need s!"before the threshold: {said early}" (said early == ["pressed 0"])
    let due ← group r 1100 click
    need s!"at the threshold: {said due}" (said due == ["pressed 0","pressed 1"])
    if !asks then
      -- No picture was sent for either publication. The next answer brings only the last one.
      need "no picture so far" ((← attached due) == pictures)
      let shown ← ask due
      need "the picture that is asked for" ((← attached shown) == pictures+1)
      need "and no other" ((← attached (← ask shown)) == pictures+1)

/-- A press that waited while the program was busy counts from when it was made (`Spec.wayland_made`). The
rest begins at 100 and lasts 500. -/
private def latePress (fonts : LayoutFonts lim) : Check Unit := do
  let expect := fun what script count => do
    let n ← stamped fonts script
    need s!"{what}: {n}" (n == count)
  let click : List Sent := [.button true,.button false]
  -- `origin` is what the clock of the compositor shows when ours shows 0.
  let after := fun (origin : UInt32) (read made : Nat) =>
    [(100,origin+100,[Sent.enter,.move 9]),(read,origin+made.toUInt32,click)]
  for origin in [0,5000,0xffffff00,0x7fffff00] do
    expect s!"{origin}: made after 10 ms, read after 600" (after origin 700 110) 0
    expect s!"{origin}: made one ms too early" (after origin 700 599) 0
    expect s!"{origin}: made after the rest, read later" (after origin 700 600) 1
    expect s!"{origin}: read at once" (after origin 700 700) 1
  -- The old rule stays: a stamp from the future does not help.
  expect "read too early with a late stamp" (after 0 599 5000) 0
  -- One frame can hold the move and the press.
  expect "a late frame with a move first" [(100,100,[.enter,.move 9]),(700,110,[.move 8,.button true,.button false])] 0
  expect "a prompt frame with a move first" [(100,100,[.enter,.move 9]),(700,700,[.move 8,.button true,.button false])] 1
  -- The denied press is over. The same user presses again after a new rest.
  expect "a new press" (after 0 700 110 ++ [(1201,1201,click)]) 1
  expect "a new press that is too early" (after 0 700 110 ++ [(1199,1199,click)]) 0
  -- The rest begins with the arrival, which has no stamp. The earlier move tells how far the clocks are apart.
  let arrival := fun made => [(100,100,[Sent.enter,.move 9]),(200,200,[.leave]),(300,300,[.enter]),(900,made,click)]
  expect "after an arrival, made early" (arrival 799) 0
  expect "after an arrival, made late" (arrival 800) 1
  -- A display whose clock stands still keeps the old rule, once it is clear that it does.
  let still := fun n => (100,7,[Sent.enter]) :: (List.range n).map (fun i => (101+i,7,[Sent.move (9 + i%2)])) ++
    [(1000,7,click)]
  expect "a clock that stands still" (still 64) 1
  expect "a clock that only seems to" (still 8) 0
  -- The clock of the display is set back. That is forgotten after ten seconds of use.
  let back := fun wait => [(100,50000,[Sent.enter,.move 9])] ++
    (List.range (wait+1)).map (fun i => (1000+1000*i,(1000+1000*i).toUInt32,[Sent.move (9+i%2)])) ++
    [(1700+1000*wait,(1700+1000*wait).toUInt32,click)]
  expect "a clock that was set" (back 25) 1

/-! ### The key behind a field paste (Plan.md §4.11 C-1; `Spec.wayland_paste_key`) -/

/-- A text field that is always empty, so each paste says its own text. Any other message reads the clipboard for
the program itself. -/
private def fielded : Program Model Msg String Unit where
  init := ({},[])
  scene _ := Window "Field" (TextField "Field" ⟨"",.heard⟩)
  update m n := match m with
    | .heard text => (n,[.app (say text)])
    | .tick => (n,[.clipboardRead fun text => .heard ("for the program: " ++ text)])
    | _ => (n,[])
  subscriptions _ := [.rawKeys fun k => if k.physical == wordKey && k.down then .tick else .press k]

/-- What the user does at the field. -/
private inductive Typed where
  /-- A key goes down and up, with Control or without it. -/
  | key (code : UInt32) (control : Bool)
  /-- The pointer moves. A whole frame of it is one budget. -/
  | move (x : Nat)
  /-- The pointing device goes away. -/
  | lose

/-- Click into the field if `focus`, and play these. How many reads began, how many were answered with a text for
the field, and with one for the program? The clipboard always has the text "p". -/
private def pastes (fonts : LayoutFonts lim) (script : List Typed) (focus : Bool := true) :
    Check (Nat × Nat × Nat) := do
  let r ← (← boot fonts (p := fielded) (devices := 3)).offer 0
  let frame := fun (r : Run lim) (events : List Sent) => do
    let mut bytes := ByteArray.empty
    for e in events do bytes := bytes ++ (← r.encode 0 e)
    r.show (bytes ++ (← packet (← r.id "wl_pointer") 5 [] []))
  let mut r ← if focus then frame r [.enter,.button true,.button false] else frame r [.enter]
  for typed in script do
    r := {r with k.reads := [.ok (some "p".toUTF8),.ok (some .empty)]}
    match typed with
    | .move x => r ← frame r [.move x]
    | .lose => r ← r.show (← r.encode 0 (.devices 2))
    | .key code control =>
      let id ← r.id "wl_keyboard"
      let modifiers := fun (mask : UInt32) => packet id 4 [.uint,.uint,.uint,.uint,.uint]
        [.uint 8,.uint mask,.uint 0,.uint 0,.uint 0]
      r ← r.show (← modifiers (if control then 4 else 0))
      r ← r.key code
      r ← r.show (← modifiers 0)
    if r.k.pipe.isSome then r ← r.pipes [8,8]
  return (r.k.log.count "pipe",r.k.log.count "text p",r.k.log.count "text for the program: p")

/-- Each script stands beside one that differs in one place. -/
private def pasteKeys (fonts : LayoutFonts lim) : Check Unit := do
  let expect := fun what script counts focus => do
    let n ← pastes fonts script focus
    need s!"{what}: {n}" (n == counts)
  expect "the key" [.key readKey true] (1,1,0) true
  expect "the letter" [.key readKey false] (0,0,0) true
  expect "another key with Control" [.key longKey true] (0,0,0) true
  expect "a field without the keyboard" [.key readKey true] (0,0,0) false
  -- One press is one read, whatever comes after it.
  expect "other input after the key" [.key readKey true,.move 9,.move 8,.key longKey true,.lose] (1,1,0) true
  expect "the key twice" [.key readKey true,.move 9,.key readKey true] (2,2,0) true
  -- A read of the program is not one of the field.
  expect "a read of the program" [.key wordKey true] (1,0,1) true
  expect "both" [.key wordKey true,.key readKey true] (2,1,1) true

/-! ### What a program can pile up (review/PLAN.md §7b) -/

/-- The orders of the shared script as commands of this program. A job is its number. -/
private def orders (l : List Kit.Backlog.Order) : List (Cmd Msg String) :=
  l.flatMap (Kit.Backlog.Order.commands (fun n => .heard (toString n)) .heard)

private def piles (script : Kit.Backlog.Script) : Program Model Msg String Unit where
  init := ({},[])
  scene n := Window "Test" (script.content n.count (fun i => Msg.heard (toString i)))
  update m n := match m with
    | .key .. => ({n with count := n.count+1},orders (script.lines[n.count]?.getD []))
    | .heard text => ({n with done := n.done ++ text.toNat?.toList},[])
    | .tick => (n,orders script.farewell)
    | .press _ => (n,[])
  subscriptions n := .activated (fun _ token => .key 0 token) :: .windowEvents (fun
    | .closed | .disconnected => .tick
    | _ => .heard "") :: script.more n.count (fun i => Msg.heard (toString i))

private def pile {l : Limits} (fonts : LayoutFonts l) : Kit.Backlog.Rig (Run l) where
  start script := boot fonts (p := piles script)
  -- After each input come polls for which nothing has arrived. They give the loop time for its jobs.
  press r := do
    let r ← r.key 47
    {r with k.polls := .replicate 8 0}.go
  finish n r := {r with k.ended := r.k.ended ++ [n],k.polls := .replicate 16 0}.go
  pass ns r := {r with k.now := r.k.now+ns,k.polls := .replicate 8 0}.go
  lose r := {r with k.polls := [4]}.go
  view r :=
    let b := r.s.program
    {waiting := b.deferred.length
     live := (b.runtime.map (·.host.route.activation.size)).getD 0
     jobs := r.k.jobs
     done := (b.runtime.map (·.model.done)).getD []
     exit := r.stats.map (·.code)}

private def backlog (bytes : ByteArray) : IO Nat := do
  let base := {lim with displayReply := 65536}
  let .ok font := Face.parse (Kit.Backlog.limits base) bytes | return ← expect "font" false
  let .ok narrow := Face.parse (Kit.Backlog.narrow base) bytes | return ← expect "font" false
  let .ok few := Face.parse (Kit.Backlog.limits base (activations := 4)) bytes | return ← expect "font" false
  Kit.Backlog.checks (pile (.single font)) (pile (.single few)) (pile (.single narrow)) base.activationWindow

private def tests (fonts : LayoutFonts lim) : List (String × Check Unit) := [
  ("a published button whose picture waits",unasked fonts),
  ("the key behind a field paste",pasteKeys fonts),
  ("a press that waited",latePress fonts),
  ("a protected button",protectedPress fonts),
  ("one read after another",reads fonts),("every end of a read",failedReads fonts),
  ("two readers and a read together",together fonts),("every end of a write",sinks fonts),
  ("deferred write activation",deadline fonts),
  ("the first byte of a selection request",firstByte fonts wordKey),
  ("the first byte with an empty text",firstByte fonts emptyKey),
  ("a copy after a denied one",afterDenial fonts),("a text for the same source",replacement fonts),
  ("two copies with two deadlines",twoDeadlines fonts),
  ("a copy, a read and an image",mixed fonts),("nine readers",nine fonts),("a held key",heldKey fonts),("answers of poll",masks fonts)]

end Clip

/-- Drive real startup, rendering, key delivery, timing and cleanup with
a mock endpoint. Neither a socket nor a native descriptor is opened. -/
def suite : Suite where
  name := "wayland.loop"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "Wayland loop font" false
    let cfg := config (.single face)
    let a ← expect "bounded sends and descriptor offsets" segments.isSome
    let b ← expect "early keymap, staged read, positive short write" (transcript cfg true).isSome
    let c ← expect "late keymap, timer, readable hangup, ordered shutdown" (transcript cfg false).isSome
    let d ← expect "ABI bounds, retry, stalls and cleanup" (failures cfg).isSome
    let e ← expect "live controls and compositor-confirmed state" (controls cfg).isSome
    let f ← expect "close before the first configure ends with 0" (closedEarly cfg).isSome
    let .ok small := Face.parse Clip.lim bytes | return ← expect "Wayland clipboard font" false
    let .ok whole := Face.parse .default bytes | return ← expect "Wayland clipboard font" false
    let mut g := 0
    for (name,result) in Clip.tests (.single small) ++ [("16 MiB",Clip.large (.single whole))] do
      if let .error why := result then IO.eprintln s!"{name}: {why}"
      g := g + (← expect s!"clipboard: {name}" result.isOk)
    return a+b+c+d+e+f+g+(← Clip.backlog bytes)+(← Clip.heldButton (.single small))

end Tests.Wayland.Loop
