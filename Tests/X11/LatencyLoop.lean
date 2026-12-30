import LeanGtk.Backend.X11.Multi
import LeanGtk.Backend.X11.PresentExt
import LeanGtk.View.Primitives
import LeanGtk.View.Modifiers
import LeanGtk.View.Gesture
import LeanGtk.View.Builder
import Tests.Kit.HeldButton
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Late latching in the X11 loop, on against off (Plan.md §4.1 S-7, §4.6 H-3, H-8, H-9)

Two loops get the same bytes from a scripted server, one with the switch. They must send the same
messages and end with the same pixels, model, hover, focus and button state. Only pointer motion may
be missing with the switch.

Two limits: pixels are compared only after all fades have ended, because a button that was merely
crossed lights up in one loop alone. Random scripts that overflow a tiny queue without the switch are
skipped, as there is nothing to compare with.
-/

namespace Tests.X11.LatencyLoop
open LeanGtk LeanGtk.Bytes LeanGtk.X11 LeanGtk.X11.Wire

private def ms : Nat := 1000000
private abbrev Model := Array Nat
private abbrev App := Program Model Nat Nat Nat
private abbrev S (lim : Limits) := X11.Multi.State Model Nat Nat Nat lim

private def hello : ByteArray :=
  ⟨#[1,0,11,0,0,0,29,0, 7,0,0,0, 0,0,32,0, 255,255,31,0, 0,0,0,0, 3,0,255,255, 1,1,0,1,
     32,32,8,9, 0,0,0,0, 88,89,90,0, 24,32,32,0,0,0,0,0,
     42,0,0,0, 44,0,0,0, 255,255,255,0, 0,0,0,0, 0,0,0,0,
     0,4,0,3, 16,1,204,0, 1,0,1,0, 53,0,0,0, 0,1,24,1,
     24,0,1,0,0,0,0,0, 53,0,0,0, 4,8,0,1, 0,0,255,0, 0,255,0,0, 255,0,0,0, 0,0,0,0]⟩

private def packet (b : Array UInt8) : ByteArray := ⟨b ++ Array.replicate (32-b.size) 0⟩

/-- What the first window contains besides its two buttons. -/
private inductive Kind where
  | plain | drag | hover
  deriving BEq

/-- Two windows of buttons. The model is the list of all messages. The second label changes with
it. With `frames` an animation records that many frames as message 7. -/
private def app (kind : Kind := .plain) (frames : Nat := 0) : App where
  init := (#[],[])
  update msg m := (m.push msg,[])
  subscriptions m := [.every (20*ms) 3,.rawKeys fun k => if k.down then 4 else 5] ++
    if m.count 7 < frames then [.frames fun _ => 7] else []
  scene m :=
    let first : View Nat := match kind with
      | .plain => Button "a" 1
      | .drag => (Button "a" 1).gesture
          {changed := fun p => 1000 + p.x.units.toNat,ended := some fun p => 100000 + p.x.units.toNat}
      | .hover => (Button "a" 1).onHover fun b => if b then 11 else 12
    (Window "A" (HStack do first; Button (if m.size % 2 == 0 then "b" else "c") 2)).addWindow
      (.named "aux") "B" (Button "d" 6) {initial := some ⟨60,40⟩}

private structure World (lim : Limits) where
  client : S lim
  serial : Nat := 0
  now : Nat := 0
  windows : Array UInt32 := #[]
  /-- Event contexts with their windows, once the client uses the Present extension. -/
  contexts : List (UInt32 × UInt32) := []
  output : Array ByteArray := #[]
  sent : Array ByteArray := #[]
  events : Array (WindowRoster.Owner × Event) := #[]
  uploads : Nat := 0
  /-- Presentations of a window, also those that change no pixel. -/
  frames : Nat := 0
  completions : Nat := 0
  wake : Option Nat := none

variable {lim : Limits}

/-- Answer one request. Present notifications complete at once. -/
private def World.request (s : World lim) (b : ByteArray) : Option (World lim) := do
  let n := s.serial + 1
  let (lo,hi) := (n.toUInt8,(n/256).toUInt8)
  let s := {s with serial := n,sent := s.sent.push b}
  let caps : Request.Caps := ⟨65535,none⟩
  let say := fun (b : ByteArray) => {s with output := s.output.push b}
  let reply := fun xs : Array UInt8 => say (packet (#[1,0,lo,hi] ++ xs))
  match ← b[0]? with
  | 1 =>
    let .createWindow _ id .. ← (WindowRequest.decode lim caps b).toOption | none
    return {s with windows := s.windows.push id}
  | 16 => return reply #[0,0,0,0,100+lo]
  | 20 | 43 | 119 => return reply #[]
  | 98 =>
    let .queryExtension name ← (GraphicsRequest.decode lim caps b).toOption | none
    return reply (if name == "Present".toUTF8 then #[0,0,0,0,1,140,0,0] else #[])
  | 101 =>
    -- The two keys are Tab and space.
    return say (packet #[1,2,lo,hi,4] ++ (Values.ofList 0 [0xff09,0xff09,32,32]).words)
  | 140 =>
    match ← (PresentExt.Operation.decode lim caps ⟨140⟩ b).toOption with
    | .queryVersion => return say (⟨#[1,0,lo,hi,0,0,0,0]⟩ ++ (⟨1,2⟩ : PresentExt.Version).body.bytes)
    | .select context window true => return {s with contexts := (context,window) :: s.contexts}
    | .select context window false => return {s with contexts := s.contexts.erase (context,window)}
    | .notify q =>
      let some (context,_) := s.contexts.find? (·.2 == q.window) | return s
      let body := PresentExt.Complete.body ⟨1,0,context,q.window,q.serial,5,3⟩
      return {say (⟨#[35,140,lo,hi,2,0,0,0,1,0]⟩ ++ body) with completions := s.completions + 1}
  | _ => return s

private def World.batch (s : World lim) (b : ByteArray) : Option (World lim) := do
  let mut s := s
  let mut pos := 0
  for _ in [:b.size] do
    if pos == b.size then return s
    let stop := pos + 4*((← b[pos+2]?).toNat + 256*(← b[pos+3]?).toNat)
    guard (pos < stop && stop ≤ b.size)
    s ← s.request (b.extract pos stop)
    pos := stop
  return s

/-- One input and all its continuations. -/
private def World.input (s : World lim) (e : X11.Multi.Input Nat Nat) : Option (World lim) := do
  let mut s := s
  let mut e := e
  for _ in [:20000] do
    let (client,o) ← (X11.Multi.step s.client e).toOption
    guard (o.outputs.all (·.errors.isEmpty))
    s ← World.batch {s with client} o.display
    s := {s with
      uploads := s.uploads + o.uploaded
      frames := o.outputs.foldl (fun n x => n + x.frames.size) s.frames
      events := o.outputs.foldl (fun es x => es ++ x.events.toArray) s.events}
    e := .pump
    if !o.more then return {s with wake := o.wakeAt}
  none

private def World.settle (s : World lim) : Option (World lim) := do
  let mut s := s
  for _ in [:3000] do
    if s.output.isEmpty then return s
    s ← World.input {s with output := #[]} (.display (s.output.foldl (· ++ ·) .empty))
  none

/-- Bytes that wait together in the socket. -/
private def World.read (s : World lim) (xs : List ByteArray) : Option (World lim) := do
  (← s.input (.display (xs.foldl (· ++ ·) .empty))).settle

private def opening (fonts : LayoutFonts lim) (p : App) (latching : Bool) (vsync : Bool := false) :
    Option (World lim) := do
  let cfg : X11.Backend.Config Nat lim :=
    {startup := {title := "Test",size := ⟨160,60⟩},fonts,quantum := 5}
  let (s,_) ← (X11.Multi.start p cfg).toOption
  let s ← World.read {client := (s.pace vsync).latch latching} [hello]
  guard (s.windows.size == 2)
  return s

/-! ## Events of the server -/

private def word (n : UInt32) : Array UInt8 := (Fields.w32 n).data

private def located (code detail : UInt8) (x : Nat) (window : Nat := 0) (state : UInt8 := 0)
    (tail : Array UInt8 := #[1]) (s : World lim) : ByteArray :=
  let y := 20 + (x % 20).toUInt8
  packet (#[code,detail,s.serial.toUInt8,(s.serial/256).toUInt8] ++ word (1+x.toUInt32) ++ word 42 ++
    word (s.windows.getD window 0) ++ word 0 ++ #[x.toUInt8,0,y,0,x.toUInt8,0,y,0,state,0] ++ tail)

private def move (x : Nat) (window : Nat := 0) (state : UInt8 := 0) : World lim → ByteArray :=
  located 6 0 x window state
private def press (x : Nat) (window : Nat := 0) (button : UInt8 := 1) : World lim → ByteArray :=
  located 4 button x window
private def release (x : Nat) (window : Nat := 0) (button : UInt8 := 1) : World lim → ByteArray :=
  located 5 button x window
private def cross (into : Bool) (x : Nat) (window : Nat := 0) : World lim → ByteArray :=
  located (if into then 7 else 8) 0 x window 0 #[0,2]
private def focus (gains : Bool) (window : Nat := 0) (s : World lim) : ByteArray :=
  packet (#[if gains then 9 else 10,3,s.serial.toUInt8,(s.serial/256).toUInt8] ++
    word (s.windows.getD window 0))

private def World.send (s : World lim) (xs : List (World lim → ByteArray)) : Option (World lim) :=
  s.read (xs.map (· s))

/-- Three quarters are motion. In the first window the buttons end at 25 and 58, the second window is
one button. -/
private def act (n : Nat) : List (World lim → ByteArray) :=
  let x := n / 64 % 70
  let window := if n / 4480 % 5 == 0 then 1 else 0
  let key := 8 + (x % 2).toUInt8
  match n % 64 with
  | 0 => [press x window]
  | 1 => [release x window]
  | 2 | 3 | 4 => [press x window,release x window]
  | 5 => [cross true x window]
  | 6 => [cross false x window]
  | 7 => [focus true window]
  | 8 => [focus false window]
  | 9 | 10 => [located 2 key x window,located 3 key x window]
  | 11 => [located 2 key x window]
  | 12 => [located 3 key x window]
  | 13 => [press x window 5,release x window 5]
  | 14 => [press x window 3,release x window 3]
  | 15 | 16 => [move x window 4]
  | _ => [move x window]

private def motion (e : Event) : Bool := match e.raw with
  | .pointer p => p.action == .move
  | _ => false

/-- Everything that must not depend on the switch. -/
private def same (on off : World lim) : Bool := Option.isSome do
  let a ← on.client.runtime
  let b ← off.client.runtime
  guard (a.state.model == b.state.model && on.now == off.now)
  guard (on.events.filter (!motion ·.2) == off.events.filter (!motion ·.2))
  guard (on.events.toList.isSublist off.events.toList)
  for o in a.state.roster.owners do
    let v ← a.state.windows[o]?
    let w ← b.state.windows[o]?
    guard ((← v.front).surface.bytes == (← w.front).surface.bytes)
    let r := v.host.route
    let t := w.host.route
    guard (r.stream == t.stream && r.pointer == t.pointer && r.focus == t.focus &&
      r.keyboard == t.keyboard && r.hover.map (·.target.id) == t.hover.map (·.target.id) &&
      r.grab.map (·.recipient.target.id) == t.grab.map (·.recipient.target.id))

private abbrev Script (lim : Limits) := List (List (World lim → ByteArray))

private def play (s : World lim) (script : Script lim) : Option (World lim) :=
  script.foldlM (init := s) fun s xs => do
    let s ← s.send xs
    let s := {s with now := s.now + 9*ms}
    (← s.input (.clock s.now)).settle

private def single (fonts : LayoutFonts lim) (p : App) (latching : Bool) (script : Script lim) :
    Option (World lim) := do
  let s ← play (← opening fonts p latching) script
  -- A button that the pointer only crossed fades out in one loop and never lit up in the other.
  -- Let every fade end before the pixels are compared.
  play s (List.replicate 60 [])

/-- Both loops over one script. -/
private def pair (fonts : LayoutFonts lim) (p : App) (script : Script lim) :
    Option (World lim × World lim) := do
  let on ← single fonts p true script
  let off ← single fonts p false script
  guard (same on off)
  return (on,off)

/-- Split a list of numbers into reads. -/
private def reads (xs : List Nat) : Script lim :=
  let (last,all) := xs.foldr (init := (([] : List (World lim → ByteArray)),([] : Script lim)))
    fun n (now,all) => if n % 11 == 0 then (act n,now :: all) else (act n ++ now,all)
  last :: all

/-- Whatever works without the switch works with it and gives the same. Without it a tiny queue can
overflow, because this server answers only after a whole read. -/
private def random (fonts : LayoutFonts lim) (kind : Kind) (xs : List Nat) : Bool :=
  let script := [cross true 5,focus true] :: reads xs
  match single fonts (app kind) false script with
  | none => lim.eventQueue < Limits.default.eventQueue
  | some off => (single fonts (app kind) true script).any fun on =>
    -- Motion for the second window may be skipped even if the first has a hover handler.
    let main := fun (s : World lim) => s.events.filter (·.1.key == .main)
    same on off && (kind != .hover || main on == main off)

private def flood (n : Nat) (window : Nat := 0) : List (World lim → ByteArray) :=
  (List.range n).map fun i => move (if i % 2 == 0 then 45 else 10) window

/-- Many samples are one frame, and without the switch each one that changes the picture has
its own. The click and the key behind them follow at their places. -/
private def floods (fonts : LayoutFonts lim) : Option Unit := do
  let start := [cross true 5,focus true]
  let (on,off) ← pair fonts (app) [start,flood 200 ++ [press 10,release 10,located 2 8 1],flood 50]
  guard (off.events.size == on.events.size + 199 + 49)
  guard (on.frames + 200 ≤ off.frames)
  let (on,off) ← pair fonts (app) [start ++ [cross true 5 1],flood 30 ++ flood 30 1 ++ flood 30]
  guard (off.events.size == on.events.size + 3*29)

/-- While the button is held, and in a window with a hover handler, every sample arrives. -/
private def protect (fonts : LayoutFonts lim) : Option Unit := do
  let drag := press 10 :: (List.range 40).map (fun i => move (12+3*i)) ++ [release 130]
  let (on,off) ← pair fonts (app .drag) [[cross true 5],drag]
  guard (on.events == off.events)
  guard ((on.client.runtime.map (·.state.model)).any fun m => (m.filter (· ≥ 1000)).size ≥ 30)
  let (on,off) ← pair fonts (app .hover) [[cross true 5],flood 40]
  guard (on.events == off.events)

/-- The keyboard focus goes away and comes back while the pointer rests (task 19.8). The first
sample enters again, and that crossing is not skipped. -/
private def resting (fonts : LayoutFonts lim) : Option Unit := do
  let (on,off) ← pair fonts (app) [[cross true 5,focus true],[focus false,focus true],flood 60]
  guard (off.events.size == on.events.size + 59)
  let (on,_) ← pair fonts (app) [[cross true 5,focus true],focus false :: flood 60 ++ [press 10,release 10]]
  guard ((on.client.runtime.map (·.state.model)).any (·.contains 1))

/-- With a tiny queue a flood takes several frames of at most `eventQueue` samples. A packet
that does not fit is read again, so nothing fails that works without the switch. -/
private def full (fonts : LayoutFonts lim) : Option Unit := do
  let n := 10*lim.eventQueue
  let (on,off) ← pair fonts (app) [[cross true 5,focus true],flood n ++ [located 2 8 1,press 10,release 10]]
  guard (off.events.size == on.events.size + n - 10)

/-- Both switches together, during an animation. -/
private def both (fonts : LayoutFonts lim) : Option Unit := do
  for vsync in [false,true] do
    let run := fun latching => do
      let mut s ← opening fonts (app .plain 40) latching vsync
      s ← s.send [cross true 5,focus true]
      for i in [:90] do
        s ← s.send (flood 20 ++ if i % 7 == 0 then [press 10,release 10] else [])
        s := {s with now := max (s.now + 5*ms) ((s.wake.getD 0).min (s.now + 17*ms))}
        s ← (← s.input (.clock s.now)).settle
      return s
    let on ← run true
    let off ← run false
    guard (vsync == (on.completions > 10) && on.client.latching && !off.client.latching)
    let a ← on.client.runtime
    let b ← off.client.runtime
    guard (a.state.model == b.state.model && a.state.model.count 7 == 40 && a.state.model.count 1 == 13)
    guard (on.events.filter (!motion ·.2) == off.events.filter (!motion ·.2))
    guard (on.events.size + 90*19 == off.events.size)

/-- Requests, frames, messages and events of a fixed script. -/
private def digest (s : World lim) : UInt64 :=
  mixHash (hash (s.sent.foldl (· ++ ·) .empty)) (mixHash (hash s.uploads)
    (mixHash (hash ((s.client.runtime.map (·.state.model)).getD #[]).toList)
      (hash (reprStr (s.events.toList.map (·.2))))))

/-- Recorded at commit 55e84d4, before this switch, with the same script. The third is newer: since a button
acts on every release over it, that script has one click more. -/
private def golden : List UInt64 :=
  [6553979506719328090,8772401093298559725,3590935241943501580]

private def fixed (seed : Nat) : List Nat := Id.run do
  let mut r := Kit.Rng.ofSeed seed
  let mut out := []
  for _ in [:150] do
    let (n,next) := r.next
    out := (n.toNat % 1000000) :: out
    r := next
  return out

private def digests (fonts : LayoutFonts lim) : List UInt64 :=
  [Kind.plain,.drag,.hover].zipIdx.map fun (kind,i) =>
    ((opening fonts (app kind) false).bind fun s =>
      play s ([cross true 5,focus true] :: reads (fixed (194+i)))).elim 0 digest

/-! ## A press that waited (Plan.md §4.6 H-8; `Spec.press_made_reachable`)

The secure view fills the first window. Its rest lasts 500 ms. Both settings of the switch count, as a late
move can be skipped. -/

private def guarded : App where
  init := (#[],[])
  update msg m := (m.push msg,[])
  subscriptions _ := []
  scene _ := (Window "A" (.emit {
      kind := .custom "Key",props := {minimum := ⟨.ofPx 160,.ofPx 60⟩},handlers := {onTap := some 1}})).addWindow
    (.named "aux") "B" (Button "d" 6) {initial := some ⟨60,40⟩}

/-- The same event with this stamp of the server, in ms. -/
private def made (stamp : UInt32) (e : World lim → ByteArray) (s : World lim) : ByteArray :=
  let b := e s
  b.extract 0 4 ++ ⟨word stamp⟩ ++ b.extract 8 b.size

/-- How often the secure view was pressed. A group is read at its first number. Its events carry the second. -/
private def pressed (fonts : LayoutFonts lim) (latching : Bool)
    (script : List (Nat × UInt32 × List (World lim → ByteArray))) : Option Nat := do
  let cfg : X11.Backend.Config Nat lim :=
    {startup := {title := "Test",size := ⟨160,60⟩},fonts,quantum := 5
     host := {routing := {secure := fun id => id.kind == .custom "Key"}}}
  let (s,_) ← (X11.Multi.start guarded cfg).toOption
  let mut s ← World.read {client := s.latch latching} [hello]
  guard (s.windows.size == 2)
  for (time,stamp,group) in script do
    s ← (← s.input (.clock (time*ms))).settle
    s ← s.send (group.map (made stamp))
  return (← s.client.runtime).state.model.count 1

private def latePress (fonts : LayoutFonts lim) : List (String × Bool) :=
  let click : List (World lim → ByteArray) := [press 10,release 10]
  let start : List (World lim → ByteArray) := [cross true 5,move 6]
  let after := fun (origin : UInt32) (read made : Nat) =>
    [(100,origin+100,start),(read,origin+made.toUInt32,click)]
  let cases := (([0,5000,0xffffff00,0x7fffff00] : List UInt32).flatMap fun origin => [
      (s!"{origin}: made after 10 ms, read after 600",after origin 700 110,0),
      (s!"{origin}: made one ms too early",after origin 700 599,0),
      (s!"{origin}: made after the rest, read later",after origin 700 600,1),
      (s!"{origin}: read at once",after origin 700 700,1)]) ++ [
    ("read too early with a late stamp",after 0 599 5000,0),
    ("a late move and a press in one read",[(100,100,start),(700,110,move 7 :: click)],0),
    ("a prompt move and a press in one read",[(100,100,start),(700,700,move 7 :: click)],1),
    ("a new press",after 0 700 110 ++ [(1201,1201,click)],1),
    ("a new press that is too early",after 0 700 110 ++ [(1199,1199,click)],0),
    -- The other window tells the clock as well.
    ("a move in the other window",[(50,50,[cross true 5 1,move 6 1,cross false 6 1]),(300,300,[cross true 5]),
      (900,799,click)],0),
    ("a prompt press after it",[(50,50,[cross true 5 1,move 6 1,cross false 6 1]),(300,300,[cross true 5]),
      (900,800,click)],1)]
  cases.flatMap fun (name,script,count) => [false,true].map fun latching =>
    (s!"{name}, latching {latching}: {pressed fonts latching script}",pressed fonts latching script == some count)

private def small : Limits := {Limits.default with eventQueue := 24}

/-! ## Protected buttons in two windows of the session (Plan.md §4.6 H-4, H-8; review/PLAN.md §6)

The same stories with the ordinary launch and with the default restricted one, both with latching on and
off. The two buttons are protected. -/

namespace Guarded

/-- A message from 100 on puts another button into the first window, up to x = 25. It says 1, 2, 3 … -/
private def program : App where
  init := (#[],[])
  update msg m := (m.push msg,[])
  scene m :=
    let n := (m.filter (· ≥ 100)).size
    (Window "A" (HStack do (Button "a" (n+1) |>.id n); Button "b" 70)).addWindow (.named "aux") "B" (Button "d" 60) {initial := some ⟨60,40⟩}

private inductive Do where
  /-- The clock says this time. -/
  | at (time : Nat)
  /-- The server sends these events in one read. -/
  | read (events : List (World .default → ByteArray))
  /-- The program gets this message. -/
  | say (n : Nat)

private structure Mode where
  limited : Bool
  latching : Bool
  safe : Bool := true
  quantum : Nat := 5

private def start (fonts : LayoutFonts .default) (mode : Mode) : Option (World .default) := do
  let cfg : X11.Backend.Config Nat .default := {
    startup := {title := "Test",size := ⟨160,60⟩},fonts,quantum := mode.quantum,controlMotion := false
    host.routing.secure := fun id => mode.safe && id.kind == .button}
  let profile ← (Windows.Restricted.profile ⟨[.display,.scheduling,.shutdown]⟩).toOption
  let (s,_) ← (if mode.limited then X11.Multi.startProfile profile (.scoped (.standard profile)) program cfg
    else X11.Multi.start program cfg).toOption
  let s ← World.read {client := s.latch mode.latching} [hello]
  guard (s.windows.size == 2)
  return s

private def play (fonts : LayoutFonts .default) (mode : Mode) (script : List Do) : Option (World .default) := do
  script.foldlM (init := ← start fonts mode) fun s act => match act with
    | .at now => do (← World.input {s with now} (.clock now)).settle
    | .read events =>
      -- The server stamps an event of the pointer when it is made. That of the focus has no stamp.
      let prompt := fun e (s : World .default) =>
        if (e s).toList.take 1 == [9] || (e s).toList.take 1 == [10] then e s else made (s.now/ms).toUInt32 e s
      s.send (events.map prompt)
    | .say n => do (← s.input (.service ⟨.main,1⟩ n)).settle

private def taps (s : World .default) : List Nat :=
  ((s.client.runtime.map (·.state.model)).getD #[]).toList.filter (· < 90)

private def click (window : Nat := 0) : Do := .read [press 10 window,release 10 window]

private def stories (fonts : LayoutFonts .default) (mode : Mode) : List (String × Bool) :=
  let rest := Limits.default.secureDelay
  let half := rest/2
  let heard (script : List Do) (said : List Nat) : Bool := (play fonts mode script).any (taps · == said)
  -- The rest starts at `since`.
  let opens (before : List Do) (since said : Nat) (window : Nat := 0) : Bool :=
    heard (before ++ [.at (since+rest-1),click window]) [] && heard (before ++ [.at (since+rest),click window]) [said]
  let both := [Do.at 0,.read [cross true 10,cross true 10 1]]
  let held (between : List Do) := both ++ [.at rest,.read [press 10]] ++ between ++ [.read [release 10]]
  let moves := fun window => Do.read ((List.range 40).map fun i => move (8 + i % 5) window)
  [ ("the threshold in the first window",opens both 0 1),
    ("and in the second",opens both 0 60 1),
    ("a rest in one window is none in the other",
      opens [.at 0,.read [cross true 10],.at half,.read [cross false 10,cross true 10 1]] half 60 1),
    ("another button in one window restarts its rest",opens (both ++ [.at half,.say 100]) half 2),
    ("and not that of the other window",opens (both ++ [.at half,.say 100]) 0 60 1),
    ("a message that changes nothing keeps it",opens (both ++ [.at half,.say 90]) 0 1),
    ("a short departure in one read restarts it",
      opens (both ++ [.at half,.read [cross false 10,cross true 10]]) half 1),
    -- Catches a skip of samples that restarts the rest without need, or that hides a departure.
    ("many moves over the button keep it",opens (both ++ [.at half,moves 0,moves 1]) 0 1),
    ("many moves with one beside the button do not",
      opens (both ++ [.at half,.read [move 9,move 11,move 45,move 9,move 10]]) half 1),
    ("a held press is released, also late",heard (held [.at (20*rest),moves 0]) [1]),
    ("and beside another view",heard (held [.say 90]) [1]),
    ("a held press ends with its button",heard (held [.say 100]) []),
    ("a press that came early stays refused",
      heard (both ++ [.at (rest-1),.read [press 10],.at (20*rest),.read [release 10]]) []),
    ("the loss of the focus ends rest and press",heard (held [.read [focus true,focus false]]) []) ]

/-- Latching skips no sample while a protected button is there. Without protection it does. -/
private def samples (fonts : LayoutFonts .default) (limited safe : Bool) : Option Bool := do
  let script := [Do.at 0,.read [cross true 10],.read (flood 50)]
  let on ← play fonts {limited,latching := true,safe} script
  let off ← play fonts {limited,latching := false,safe} script
  return on.events.size == off.events.size

/-- The connection ends behind a publication and before its upload. The new tree was installed and its
picture never left. The same turn with a connection sends it. -/
private def unsent (fonts : LayoutFonts .default) (limited lost : Bool) : Option (Nat × Bool × Bool) := do
  let s ← play fonts {limited,latching := false,quantum := 1} [.at 0,.read [cross true 10]]
  let button := fun (s : World .default) => do
    let w ← (← s.client.runtime).state.windows[(⟨.main,1⟩ : WindowRoster.Owner)]?
    let root ← w.host.route.root
    return (HitTarget.paintOrder root).map HitTarget.id
  let mut client := s.client
  let mut input := X11.Multi.Input.service ⟨.main,1⟩ 100
  let mut uploads := 0
  let mut shown := false
  for _ in [:200] do
    let (next,o) ← (X11.Multi.step client input).toOption
    client := next
    uploads := uploads+o.uploaded
    if !shown && (button {s with client}) != button s then
      shown := true
      -- Nothing has left for the server yet.
      guard (uploads == 0)
      if lost then
        let (next,o) ← (X11.Multi.step client .disconnected).toOption
        return (uploads+o.uploaded,shown,o.exit.isSome || next.closing)
    input := .pump
    if !o.more then return (uploads,shown,client.closing)
  none

private def suite (fonts : LayoutFonts .default) : IO Nat := do
  let mut bad := 0
  for limited in [false,true] do
    let launch := if limited then "restricted" else "ordinary"
    for latching in [false,true] do
      for (name,ok) in stories fonts {limited,latching} do
        bad := bad + (← expect s!"protected, {launch}{if latching then ", latching" else ""}: {name}" ok)
    bad := bad + (← expect s!"protected, {launch}: no sample is skipped" (samples fonts limited true == some true))
    bad := bad + (← expect s!"unprotected, {launch}: samples are skipped" (samples fonts limited false == some false))
    bad := bad + (← expect s!"{launch}: a tree whose picture is never sent" (unsent fonts limited true == some (0,true,true)))
    bad := bad + (← expect s!"{launch}: the picture is sent" ((unsent fonts limited false).any fun x => x.1 > 0 && x.2 == (true,false)))
  return bad

end Guarded

/-! ## A protected button that is held (`Tests/Kit/HeldButton.lean`) -/

namespace Held
open Kit.HeldButton

private def ms : Nat := Kit.HeldButton.ms

/-- The first window shows the story. The second one has a button that says 60, and it shows how many messages came. -/
private def program (story : Story) : App where
  init := (#[],timers id story)
  update msg m := (m.push msg,[])
  scene m :=
    let face := (m.toList.reverse.findSome? (shows story)).getD .plain
    (Window "A" (view id face)).addWindow (.named "aux") "B" (Button (toString m.size) 60) {initial := some ⟨60,40⟩}

/-- An event of the pointer in the middle of the window. -/
private def middle (e : World .default → ByteArray) (s : World .default) : ByteArray :=
  ((e s).set! 22 30).set! 26 30

/-- Unmapped and mapped: the window is hidden and shown. -/
private def mapping (on : Bool) (s : World .default) : ByteArray :=
  let w := word (s.windows.getD 0 0)
  packet (#[if on then 19 else 18,0,s.serial.toUInt8,(s.serial/256).toUInt8] ++ w ++ w)

private def resize (width : Nat) (s : World .default) : ByteArray :=
  let w := word (s.windows.getD 0 0)
  packet (#[22,0,s.serial.toUInt8,(s.serial/256).toUInt8] ++ w ++ w ++ word 0 ++ #[0,0,0,0,width.toUInt8,0,60,0])

private def bytes (x : Nat) : Act → List (World .default → ByteArray)
  | .enter => [middle (cross true x)]
  | .leave => [middle (cross false x)]
  | .move _ => [middle (move x)]
  | .down b => [middle (press x 0 b.toUInt8)]
  | .up b => [middle (release x 0 b.toUInt8)]
  | .focus has => [focus has]
  | .visible on => [mapping on]
  | .width n => [resize n]
  | .scale _ => []

private def holds (s : World .default) : Bool := (do
  let w ← (← s.client.runtime).state.windows[(⟨.main,1⟩ : WindowRoster.Owner)]?
  w.host.route.grab).isSome

/-- `more` is what the server sends besides the story, by time. -/
private def run (fonts : LayoutFonts .default) (mode : Guarded.Mode) (story : Story)
    (more : List (Nat × List (World .default → ByteArray)) := []) : Option (World .default × Played) := do
  let cfg : X11.Backend.Config Nat .default := {
    startup := {title := "Test",size := ⟨80,60⟩},fonts,quantum := mode.quantum,controlMotion := story.motion
    host.routing.secure := secure,host.routing.recognizers := recognizers story
    host.routing.onGesture := fun _ _ => recognized id story}
  let profile ← (Windows.Restricted.profile ⟨[.display,.scheduling,.shutdown]⟩).toOption
  let (s,_) ← (if mode.limited then X11.Multi.startProfile profile (.scoped (.standard profile)) (program story) cfg
    else X11.Multi.start (program story) cfg).toOption
  let mut s ← World.read {client := s.latch mode.latching} [hello]
  guard (s.windows.size == 2)
  let mut x := 20
  -- An event of the focus, of a map and of a size has no stamp.
  let stamped := fun t (e : World .default → ByteArray) (s : World .default) =>
    let code : UInt8 := (e s)[0]?.getD 0
    if 4 ≤ code && code ≤ 8 then made (story.base + (story.clock t/ms).toUInt32) e s else e s
  let mut script : List (Nat × List (World .default → ByteArray)) := []
  for (t,act) in story.acts do
    if let .move n := act then x := n
    script := script ++ [(story.read t,(bytes x act).map (stamped t))]
  let others := more.map fun ((t,events) : Nat × List (World .default → ByteArray)) => (t,events.map (stamped t))
  script := (script ++ others).mergeSort (·.1 ≤ ·.1)
  let finish := script.foldl (fun n a => max n a.1) 0 + 1000*ms
  let said := fun (s : World .default) => ((s.client.runtime.map (·.state.model)).getD #[]).toList.filter (· < 90)
  let mut ends := []
  let mut taps := []
  let mut now := 0
  for (t,events) in script ++ [(finish,[])] do
    -- The driver sleeps until the time that the loop asked for.
    for _ in [:2000] do
      let some wake := s.wake | break
      if wake ≥ t then break
      -- A time that has passed means at once.
      now := max now wake
      let before := s
      s ← (← s.input (.clock (story.clock now))).settle
      if holds before && !holds s then ends := ends ++ [now]
      taps := taps ++ ((said s).drop (said before).length).map (now,·)
    now := t
    let before := s
    s ← (← s.input (.clock (story.clock t))).settle
    s ← s.send events
    if holds before && !holds s then ends := ends ++ [now]
    taps := taps ++ ((said s).drop (said before).length).map (now,·)
  return (s,⟨taps,ends⟩)

/-- What two windows can do to a press in the first one. -/
private def windows (fonts : LayoutFonts .default) (mode : Guarded.Mode) : List (String × Bool) :=
  let limit := 11000*ms
  let story := fun release => ({name := "",acts := [(100*ms,.enter),(1000*ms,.down),(release,.up)],taps := []} : Story)
  let heard := fun release more => (run fonts mode (story release) more).map fun r => r.2.taps.map (·.2)
  let other := (List.range 9).flatMap fun i => [((1500+1000*i)*ms,[move (5+i) 1])]
  [ ("a click in the other window during the press",
      heard (6000*ms) [(100*ms,[cross true 10 1]),(5000*ms,[press 10 1,release 10 1])] == some [60,1]),
    ("and it does not begin the time anew",
      heard limit [(100*ms,[cross true 10 1]),(5000*ms,[press 10 1,release 10 1])] == some [60]),
    ("movement in the other window does no harm",heard (limit-1) ((100*ms,[cross true 10 1]) :: other) == some [1]),
    ("and does not begin the time anew",heard limit ((100*ms,[cross true 10 1]) :: other) == some []),
    ("a release in the other window is none in the first",
      ((run fonts mode {story limit with acts := [(100*ms,.enter),(1000*ms,.down)]}
        [(100*ms,[cross true 10 1]),(2000*ms,[release 10 1])]).map fun r => r.2.taps.map (·.2)) == some []),
    ("the focus goes from the other window",heard (6000*ms) [(5000*ms,[focus false 1])] == some [1]),
    ("and from this one to the other",heard (6000*ms) [(5000*ms,[focus false,focus true 1])] == some []) ]

/-- The part of the picture inside the frame of the protected button. -/
private def area (s : World .default) : Option (List UInt8) := do
  let w ← (← s.client.runtime).state.windows[(⟨.main,1⟩ : WindowRoster.Owner)]?
  let f := (← w.front).surface
  return (List.range 26).flatMap fun y => (List.range 24).flatMap fun x =>
    (List.range 4).map fun c => (f.bytes[((y+17)*80+x+8)*4+c]?).getD 0

/-- Whether the face changes the picture of the button. -/
private def onButton (fonts : LayoutFonts .default) (f : Face) : Option Bool := do
  let shown := fun f => do
    let story : Story := {name := "",faces := [(100*ms,f)],acts := [(200*ms,.focus true)],taps := []}
    area (← run fonts {limited := false,latching := false} story).1
  return (← shown f) != (← shown .plain)

/-- All stories, with both launches and with latching on and off. -/
def suite (fonts : LayoutFonts .default) : IO Nat := do
  let mut bad := 0
  for limited in [false,true] do
    for latching in [false,true] do
      let name := s!"x11{if limited then ", restricted" else ""}{if latching then ", latching" else ""}"
      let play := fun s => match run fonts {limited,latching} s with
        | some r => .ok r.2
        | none => .error "the loop failed"
      bad := bad + (← checks name [.hide,.width,.capture] play)
      for (what,ok) in windows fonts {limited,latching} do
        bad := bad + (← expect s!"{name}: a held button and two windows: {what}" ok)
  bad := bad + (← expect "the accents are painted on the button" (onButton fonts .ink == some true))
  bad := bad + (← expect "a layer that paints nothing is not" (onButton fonts .glass == some false))
  return bad

end Held

/-- The switch off, random streams, floods, protected windows, a full queue and both switches. -/
def suite : Suite where
  name := "x11.latencyLoop"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "loop font" false
    let fonts : LayoutFonts .default := .single face
    let .ok face := Face.parse small bytes | return ← expect "small loop font" false
    let tiny : LayoutFonts small := .single face
    let a ← expect "switched off: every packet, frame and event as before" (digests fonts == golden)
    let b ← expect "one frame for a flood" (floods fonts).isSome
    let c ← expect "drags and hover handlers get every sample" (protect fonts).isSome
    let d ← expect "a resting pointer after a focus loss" (resting fonts).isSome
    let e ← expect "a full queue" (full tiny).isSome
    let f ← expect "latching and vsync together" (both fonts).isSome
    let gen := Kit.Gen.listOf 80 (.nat 999999)
    let g ← Kit.check "random streams" gen (random fonts .plain) 60
    let h ← Kit.check "random streams with a drag gesture" gen (random fonts .drag) 30
    let i ← Kit.check "random streams with a hover handler" gen (random fonts .hover) 30
    let j ← Kit.check "random streams through a tiny queue" gen (random tiny .plain) 30
    let k ← Guarded.suite fonts
    let mut l := 0
    for (name,ok) in latePress fonts do l := l + (← expect s!"a protected button: {name}" ok)
    return a+b+c+d+e+f+g+h+i+j+k+l+(← Held.suite fonts)

end Tests.X11.LatencyLoop
