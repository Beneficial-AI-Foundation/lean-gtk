import LeanGtk.Backend.Wayland.Loop
import LeanGtk.View.Primitives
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
    return a+b+c+d+e+f

end Tests.Wayland.Loop
