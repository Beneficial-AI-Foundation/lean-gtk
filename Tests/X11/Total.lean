import LeanGtk.Backend.X11.Host
import LeanGtk.Spec.Stability.Total
import LeanGtk.View.Builder
import LeanGtk.View.Primitives
import Tests.Kit.Gen
import Tests.Kit.Suite

/-! # The sum of everything that a program on X11 keeps (Plan.md §4.1 S-4, S-6, S-7, review/PLAN.md §7b)

A program that opens and closes windows, changes its view, and starts timers and effects runs against a server that
answers each request, for some hundred random turns. After each step of the loop the sums of
`Spec/Stability/Total.lean` are taken from the state and compared with their bounds. -/

namespace Tests.X11.Total
open LeanGtk LeanGtk.Bytes LeanGtk.X11
open LeanGtk.Spec.Total
open WindowRoster (Owner)
open Tests.Kit

variable {lim : Limits}

/-! ## The server -/

private def packet (p : Array UInt8) : ByteArray := ⟨p ++ Array.replicate (32-p.size) 0⟩

private def reply (op lo hi : UInt8) : Option ByteArray :=
  match op with
  | 16 => some (packet #[1,0,lo,hi,0,0,0,0,100+lo])
  | 101 => some (packet #[1,2,lo,hi,4] ++ (Wire.Values.ofList 0 [97,65,98,66]).words)
  | 20 | 43 | 98 | 119 => some (packet #[1,0,lo,hi])
  | _ => none

private def hello : ByteArray :=
  ⟨#[1,0,11,0,0,0,29,0, 7,0,0,0, 0,0,32,0, 255,255,31,0, 0,0,0,0, 3,0,255,255, 1,1,0,1,
     32,32,8,9, 0,0,0,0, 88,89,90,0, 24,32,32,0,0,0,0,0,
     42,0,0,0, 44,0,0,0, 255,255,255,0, 0,0,0,0, 0,0,0,0,
     0,4,0,3, 16,1,204,0, 1,0,1,0, 53,0,0,0, 0,1,24,1,
     24,0,1,0,0,0,0,0, 53,0,0,0, 4,8,0,1, 0,0,255,0, 0,255,0,0, 255,0,0,0, 0,0,0,0]⟩

/-- `n` bytes of events that nobody asked for. The loop decodes one in each step. -/
private def flood (n : Nat) : ByteArray := ⟨Array.ofFn fun i : Fin n => if i.val % 32 == 0 then 34 else 0⟩

/-! ## The program -/

private inductive Msg where
  | windows (n : Nat)
  | rows (n : Nat)
  | later
  | ask
  | nothing

private structure Model where
  windows : Nat := 0
  rows : Nat := 1

private def busy : Program Model Msg Unit Unit where
  init := ({},[])
  update
    | .windows n,m => ({m with windows := n},[])
    | .rows n,m => ({m with rows := n},[])
    | .later,m => (m,[.after 1000000000 .nothing])
    | .ask,m => (m,[.app ()])
    | .nothing,m => (m,[])
  scene m := (List.range m.windows).foldl
    (fun s i => s.addWindow (.number (i+7)) s!"Window {i}" (Text s!"Number {i}") {initial := some ⟨24,20⟩})
    (Window "Main" (VStack do for i in List.range m.rows do Text s!"Row {i}"))

/-! ## The comparison -/

/-- The five sums, each at most the other. -/
private def fits (parts most : List Part) : Bool := ((sums parts).zip (sums most)).all fun x => x.1 ≤ x.2

/-- The parts that exceed the bound beside them. A list of another shape has no such order. -/
private def above (parts most : List Part) : List String :=
  if parts.map (fun p => (p.unit,p.name)) != most.map (fun p => (p.unit,p.name)) then ["other parts"] else
    (parts.zip most).filterMap fun x => if x.1.size ≤ x.2.size then none else some x.1.name

/-- Everything that is wrong with this state: a sum above its bound, or a single part above its own. -/
private def wrong {σ μ ε ρ : Type} (s : X11.Multi.State σ μ ε ρ lim) : List String :=
  (if fits (x11Parts s) (x11Most lim) then [] else ["a sum"]) ++ above (connectionParts s) (connectionMost lim) ++
  ((s.session.map fun w => above (sessionParts w) (sessionMost lim)).getD []) ++
  ((s.runtime.map fun m => above (sharedParts m) (sharedMost lim) ++
    m.state.windows.toList.flatMap fun x => above (windowParts x.2) (windowMost lim)).getD [])

/-- The size of all parts with this name and unit. -/
private def size {σ μ ε ρ : Type} (unit : Quantity) (name : String) (s : X11.Multi.State σ μ ε ρ lim) : Nat :=
  total unit ((x11Parts s).filter (·.name == name))

/-! ## The run -/

private structure World (lim : Limits) where
  client : X11.Multi.State Model Msg Unit Unit lim
  serial : Nat := 0
  output : Array ByteArray := #[]
  /-- Steps of the loop, and what was wrong after one of them. -/
  steps : Nat := 0
  faults : List String := []
  /-- The largest value of each sum. -/
  most : List Nat := [0,0,0,0,0]

private def World.batch (s : World lim) (b : ByteArray) : Result (World lim) := do
  let mut s := s
  let mut pos := 0
  for _ in [:b.size] do
    if pos == b.size then return s
    let stop := pos + 4*(((b[pos+2]?).getD 0).toNat + 256*((b[pos+3]?).getD 0).toNat)
    if stop ≤ pos || stop > b.size then throw (.notFound "request")
    let n := s.serial+1
    s := {s with serial := n}
    if let some r := reply ((b[pos]?).getD 0) n.toUInt8 (n/256).toUInt8 then s := {s with output := s.output.push r}
    pos := stop
  return s

/-- One step of the loop. The state after it is compared. -/
private def World.step (s : World lim) (e : X11.Multi.Input Msg Unit) : Result (World lim × Bool) := do
  let (client,o) ← X11.Multi.step s.client e
  let s ← World.batch {s with
    client,steps := s.steps+1,faults := s.faults ++ wrong client
    most := (s.most.zip (sums (x11Parts client))).map fun x => max x.1 x.2} o.display
  return (s,o.more)

private def World.input (s : World lim) (e : X11.Multi.Input Msg Unit) : Result (World lim) := do
  let mut s := s
  let mut e := e
  for _ in [:2000] do
    let (next,more) ← s.step e
    s := next
    e := .pump
    if !more then return s
  throw (.notFound "end of the input")

/-- Give the server's answers until there are none. -/
private def World.settle (s : World lim) : Result (World lim) := do
  let mut s := s
  for _ in [:200] do
    if s.output.isEmpty then return s
    s ← World.input {s with output := #[]} (.display (s.output.foldl (· ++ ·) .empty))
  throw (.notFound "end of the answers")

private def begun (font : Face lim) : Result (World lim) := do
  let cfg : X11.Backend.Config Msg lim :=
    {startup := {title := "Test",size := ⟨60,40⟩},fonts := .single font,quantum := 1}
  let (client,_) ← X11.Multi.start busy cfg
  (← World.input {client} (.display hello)).settle

private def World.owners (s : World lim) : List Owner :=
  (s.client.runtime.map fun m => m.state.roster.order.filterMap m.state.roster.owner?).getD []

/-- One of the things that can happen to a program. -/
private def World.random (s : World lim) (now : Nat) : Gen (X11.Multi.Input Msg Unit) := do
  let owners := s.owners
  let owner := owners.getD (← Gen.nat (owners.length-1)) ⟨.number 0,0⟩
  match ← Gen.nat 9 with
  | 0 | 1 => return .service owner (.windows (← Gen.nat 3))
  | 2 | 3 => return .service owner (.rows (← Gen.natRange 1 5))
  | 4 => return .service owner .later
  | 5 => return .service owner .ask
  | 6 | 7 => return .display (flood (32*(← Gen.natRange 1 40)))
  | 8 => return .clock now
  | _ => return .pump

/-- `turns` random turns. The clock goes on by a third of a second in each. -/
private def session (seed turns : Nat) (font : Face lim) : Result (World lim) := do
  let mut s ← begun font
  let mut rng := Rng.ofSeed seed
  for i in [:turns] do
    let (e,next) := s.random ((i+1)*333000000) rng
    rng := next
    s ← (← s.input e).settle
  return s

/-- Small enough that the bounds are near, large enough for the program. -/
private def small : Limits :=
  {Limits.default with side := 128,nodes := 4096,children := 64,paragraphBytes := 4096,undo := 4,eventQueue := 512
                       displayReply := 262144,clipboard := 4096,commands := 64,commandBytes := 4096,activations := 64}

/-- A random session with these limits. An error of the loop ends it. -/
private def bounded (seed turns : Nat) (bytes : ByteArray) : Result (World small) := do
  session seed turns (← Face.parse small bytes)

/-- What each input adds is in the sum, in its own part and with the right amount. -/
private def grows (bytes : ByteArray) : Bool := Option.isSome do
  let font ← (Face.parse small bytes).toOption
  let s ← (begun font).toOption
  let owner ← s.owners.head?
  let value (unit) (t : World small) := total unit (x11Parts t.client)
  -- Input that waits. The rest of 100 events and the one that was decoded are in one array.
  let (more,_) ← (s.step (.display (flood 3200))).toOption
  guard (size .bytes "input with what was not decoded" s.client == 0)
  guard (size .bytes "input with what was not decoded" more.client == 3200 && more.client.buffered < 3200)
  guard (value .bytes more ≥ value .bytes s + 3200)
  -- A timer and an effect of the program, one record each.
  let later ← (s.input (.service owner .later)).toOption
  let twice ← (later.input (.service owner .later)).toOption
  guard (size .records "timers" s.client == 0 && size .records "timers" later.client == 1)
  guard (size .records "timers" twice.client == 2 && value .records twice == value .records s + 2)
  let asked ← (s.input (.service owner .ask)).toOption
  guard (size .records "effects without an answer" asked.client == 1 && value .records asked == value .records s + 1)
  -- More rows: more nodes and more glyph records.
  let rows ← ((s.input (.service owner (.rows 5))).bind World.settle).toOption
  guard (value .nodes rows > value .nodes s && value .glyphs rows > value .glyphs s)
  -- A new window has a picture of its own, and it goes with the window.
  let second ← ((s.input (.service owner (.windows 1))).bind World.settle).toOption
  let gone ← ((second.input (.service owner (.windows 0))).bind World.settle).toOption
  guard (size .records "window states" s.client == 1 && size .records "window states" second.client == 2)
  guard (value .pixels second ≥ value .pixels s + 4*(24*20) && value .pixels gone == value .pixels s)
  guard (size .records "window states" gone.client == 1)

/-- The comparison itself finds a part that is one over its bound, for every part, and it accepts the bound. A
state over the bounds of smaller limits is found too. -/
private def noticed (bytes : ByteArray) : Bool := Option.isSome do
  let lists := [connectionMost small,sessionMost small,sharedMost small,windowMost small]
  guard (lists.all fun most => above most most == [] && fits most most)
  guard (lists.all fun most => (List.range most.length).all fun i =>
    let more := most.modify i fun p => {p with size := p.size+1}
    !(above more most).isEmpty && !fits more most)
  guard (lists.all fun most => above (most.drop 1) most == ["other parts"])
  let font ← (Face.parse small bytes).toOption
  let s ← (begun font).toOption
  guard (fits (x11Parts s.client) (x11Most small))
  guard (!fits (x11Parts s.client) (x11Most {small with side := 1}))

/-! ## Input that the driver has read -/

/-- `n` bytes, made of blocks. -/
private def zeros (n : Nat) : ByteArray := Id.run do
  let mut b : ByteArray := ⟨#[0]⟩
  for _ in [:25] do if b.size < n then b := b ++ b
  return b.extract 0 n

private abbrev Batch := Driver.XHost.Batch Unit Model Msg Unit Unit

/-- What the driver may read with `n` bytes in its buffer, or in the input that is ready, before and after the
output was written. The session has nothing left to decode. -/
private def readable (first : Batch) (n : Nat) (staged written : Bool) : Nat :=
  let bytes := zeros n
  let loop := if staged then {first.loop with staged := some (.display bytes)} else {first.loop with buf := bytes}
  let loop := {loop with off := if written then first.out.display.size else 0}
  (loop.plan first.display first.out false 0).readLimit

/-- While an output waits, the buffer has place for the rest of `displayReply` and for nothing over it. After the
output nothing is read before the buffer is empty. -/
private def room (bytes : ByteArray) : Bool := Option.isSome do
  let font ← (Face.parse .default bytes).toOption
  let cfg : X11.Backend.Config Msg .default := {startup := {title := "Test",size := ⟨60,40⟩},fonts := .single font}
  let (client,out) ← (X11.Multi.start busy cfg).toOption
  let first : Batch := ⟨{},client,out⟩
  let most := Limits.default.displayReply
  guard (out.display.size > 0 && client.buffered == 0)
  for staged in [false,true] do
    guard (readable first 0 staged false == most && readable first (most-1) staged false == 1)
    guard (readable first most staged false == 0 && readable first (most+1) staged false == 0)
  guard (readable first 0 false true == min out.readLimit most && readable first 32 false true == 0)

/-- A server that takes `piece` bytes of a write and sends events all the time, with a key among them that comes when
`after` of them are left. -/
private structure Noisy where
  piece : Nat
  events : Nat
  after : Nat := 0
  /-- The key came while a write waited. -/
  early : Bool := false
  /-- It gives one byte more than it was asked for. -/
  greedy : Bool := false
  now : Instant := 1
  greeted : Bool := false
  serial : Nat := 0
  /-- What it got and has not taken apart, and the first window. -/
  input : ByteArray := .empty
  window : ByteArray := .empty
  output : ByteArray := .empty
  pressed : Bool := false
  effects : Nat := 0
  /-- Bytes that were read while a write waited. -/
  ahead : Nat := 0
  writing : Bool := false
  registry : Driver.XHost.Registry Msg Unit Unit := {}

private abbrev N := ExceptT Error (StateM Noisy)

private def Noisy.take (s : Noisy) (b : ByteArray) : Noisy := Id.run do
  if !s.greeted then return {s with greeted := true,output := hello}
  let mut s := {s with input := s.input ++ b}
  for _ in [:s.input.size] do
    let size := 4*((s.input[2]?.getD 0).toNat + 256*(s.input[3]?.getD 0).toNat)
    if size == 0 || size > s.input.size then return s
    let n := s.serial+1
    if s.input[0]? == some 1 && s.window.isEmpty then s := {s with window := s.input.extract 4 8}
    let answer := (reply (s.input[0]?.getD 0) n.toUInt8 (n/256).toUInt8).getD .empty
    s := {s with serial := n,output := s.output ++ answer,input := s.input.extract size s.input.size}
  return s

private def Noisy.key (s : Noisy) : ByteArray :=
  packet (#[2,8,s.serial.toUInt8,(s.serial/256).toUInt8,1,0,0,0,42,0,0,0] ++ s.window.data ++
    #[0,0,0,0,1,0,1,0,1,0,1,0,0,0,1])

private def lost : Error := .protocol "test" "script did not end"

private def noisy : Driver.XHost.Ops N Unit Msg Unit Unit Unit where
  checked r := match r with | .ok a => pure a | .error e => throw e
  attempt act := do try return .ok (← act) catch e => return .error e
  defaultDisplay := pure ""
  credentials _ := pure (.empty,.empty)
  startupFonts _ := throw lost
  display _ k := k ()
  clock := return (← get).now
  entropy := pure .empty
  read _ n := do
    let s ← get
    let b := if s.greedy && s.writing then zeros (n+1) else s.output.extract 0 n
    set {s with output := s.output.extract n s.output.size,ahead := s.ahead + if s.writing then b.size else 0}
    return if b.isEmpty then none else some b
  write _ b off := do
    let s ← get
    let n := if s.greeted then min s.piece (b.size-off) else b.size-off
    set ({s with writing := off+n < b.size}.take (b.extract off (off+n)))
    return n
  checkedWrite _ _ _ _ := throw lost
  poll _ _ _ := throw lost
  pair _ _ _ _ _ := throw lost
  wait _ writing ns := do
    let s ← get
    let s := {s with now := s.now+1000000}
    if !s.window.isEmpty && !s.pressed && s.events ≤ s.after && (writing || s.events == 0) then
      set {s with pressed := true,early := writing,output := s.output ++ s.key}
    else if !s.window.isEmpty && s.events > 0 then
      set {s with output := s.output ++ flood 320,events := s.events-10}
    else set {s with now := if writing || !s.output.isEmpty then s.now else s.now+ns.getD 0}
    return .decode ((if writing then 2 else 0) + if (← get).output.isEmpty then 0 else 1)
  close _ := pure ()
  peer _ _ := throw lost
  jobs := {effect := fun _ => do modify fun s => {s with effects := s.effects+1}; return none
           launch := fun _ => pure (),check := fun _ => pure none,cancel := fun _ => pure ()}
  get := return (← getThe Noisy).registry
  save r := modify fun s => {s with registry := r}
  drive initial step := do
    let mut s := initial
    for _ in [:20000] do
      match ← step s with
      | .inl stats => return stats
      | .inr next => s := next
    throw lost

/-- The key makes one effect and ends the program. -/
private def quits : Program Model Msg Unit Unit :=
  {busy with subscriptions := fun _ => [.activated fun _ _ => .ask],update := fun
    | .ask,m => (m,[.app (),.quit])
    | _,m => (m,[])}

private def listen (font : Face .default) (host : Noisy) : Except Error Driver.Stats × Noisy :=
  let cfg : X11.Backend.Config Msg .default := {startup := {title := "Test",size := ⟨60,40⟩},fonts := .single font}
  let act : N Driver.Stats := Driver.XHost.run noisy () quits cfg .empty .empty .ordinary none .display
  act.run host

/-- Events that come while a write waits are read and kept, and none is lost: the key among them ends the
program. A host that gives one byte more than it was asked for ends the run instead. -/
private def flooded (bytes : ByteArray) : IO Nat := do
  let .ok font := Face.parse .default bytes | expect "font" false
  let (quick,q) := listen font {piece := 1000000,events := 1000}
  let (slow,s) := listen font {piece := 40,events := 1000,after := 900}
  let (over,_) := listen font {piece := 400,events := 1000,greedy := true}
  let ends := fun (r : Except Error Driver.Stats) => r matches .ok {code := 0,..}
  return (← expect "events and a key" (ends quick && q.effects == 1)) +
    (← expect s!"events during slow writes: {s.ahead} bytes, {s.effects} effects"
      (ends slow && s.effects == 1 && s.early && s.events < 900 && s.ahead ≥ 3200)) +
    (← expect "a host that gives more than was asked for"
      (over matches .error (.protocol "X11" "display read passed its limit")))

/-- The sums of a random session, and the growth of the parts. -/
def suite : Suite where
  name := "x11.total"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf"
    let mut failed := (← expect "a growing part is in the sum" (grows bytes)) +
      (← expect "a part over its bound is noticed" (noticed bytes)) +
      (← expect "place for input while an output waits" (room bytes)) + (← flooded bytes)
    for seed in [1,2,3] do
      match bounded seed 200 bytes with
      | .error e => failed := failed + (← expect s!"seed {seed}: {repr e}" false)
      | .ok s =>
        failed := failed + (← expect s!"seed {seed}: over a bound: {s.faults.eraseDups}" s.faults.isEmpty)
        failed := failed + (← expect s!"seed {seed}: only {s.steps} steps, sums {s.most}"
          (s.steps ≥ 1000 && s.most.all (· > 0)))
    return failed

end Tests.X11.Total
