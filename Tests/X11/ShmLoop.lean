import LeanGtk.Backend.X11.Multi
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives
import LeanGtk.View.Builder
import LeanGtk.Widgets.PixelView
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # The X11 loop with shared memory against a scripted server (Plan.md §4.10 B-3, B-8)

The server executes the client's bytes: it keeps a picture for every window, the segments it
has attached, and the replies and events that the client has not read yet. The host keeps the
memory. Two animated windows are drawn, and each picture is compared with the application's
own surface after every frame.
-/

namespace Tests.X11.ShmLoop
open LeanGtk LeanGtk.Bytes LeanGtk.X11 LeanGtk.X11.Wire

private def lim : Limits := .default
private abbrev S := X11.Multi.State Nat Nat Nat Nat lim
private def ext : Shm.Extension := ⟨130,65,128⟩

private def hello : ByteArray :=
  ⟨#[1,0,11,0,0,0,29,0, 7,0,0,0, 0,0,32,0, 255,255,31,0, 0,0,0,0, 3,0,255,255, 1,1,0,1,
     32,32,8,9, 0,0,0,0, 88,89,90,0, 24,32,32,0,0,0,0,0,
     42,0,0,0, 44,0,0,0, 255,255,255,0, 0,0,0,0, 0,0,0,0,
     0,4,0,3, 16,1,204,0, 1,0,1,0, 53,0,0,0, 0,1,24,1,
     24,0,1,0,0,0,0,0, 53,0,0,0, 4,8,0,1, 0,0,255,0, 0,255,0,0, 255,0,0,0, 0,0,0,0]⟩

private def packet (b : Array UInt8) : ByteArray := ⟨b ++ Array.replicate (32-b.size) 0⟩

private def animated : Program Nat Nat Nat Nat where
  init := (0,[])
  update _ n := (n+1,[])
  subscriptions _ := [.frames fun _ => 0]
  scene n :=
    let picture := fun k => PixelView (.rgb24 ⟨(Array.range 192).map fun i => (i*k + n*37).toUInt8⟩ 8 8)
    (Window "A" (picture 3)).addWindow (.named "aux") "B" (picture 5) {initial := some ⟨24,20⟩}

/-- How this server and host behave. -/
private structure Policy where
  share : Bool := true
  extension : Bool := true
  attach : Bool := true
  put : Bool := true
  copies : Bool := true
  /-- Whether the server says that it has read a segment. -/
  completes : Bool := true

private structure Win where
  id : UInt32
  w : Nat
  h : Nat
  pixels : ByteArray

private structure World where
  policy : Policy
  client : S
  serial : Nat := 0
  windows : List Win := []
  /-- Segments known to the server. -/
  mapped : List UInt32 := []
  /-- Memory made by the host. -/
  memory : List (UInt32 × ByteArray) := []
  /-- Puts whose completion the client has not read, with the bytes they were given. -/
  inFlight : List (Nat × UInt32 × ByteArray) := []
  /-- Unread server output, one packet each. -/
  output : Array ByteArray := #[]
  sent : Array ByteArray := #[]
  /-- The most segments that the host had at any time. -/
  most : Nat := 0
  shared : Nat := 0
  chunks : Nat := 0
  detached : Nat := 0
  exit : Option UInt32 := none

private def blit (win : Win) (x y w h : Nat) (src : ByteArray) : Option Win := do
  guard (4*w*h ≤ src.size)
  -- A client that has not read its resize yet draws past the edge. The server clips.
  let mut p := win.pixels
  for row in [:min h (win.h - y)] do
    p := src.copySlice (4*row*w) p (4*((y+row)*win.w + x)) (4*min w (win.w - x))
  return {win with pixels := p}

private def World.draw (s : World) (id : UInt32) (x y : Int16) (w h : UInt16) (src : ByteArray) :
    Option World := do
  let win ← s.windows.find? (·.id == id)
  guard (x ≥ 0 && y ≥ 0)
  let new ← blit win x.toInt.toNat y.toInt.toNat w.toNat h.toNat src
  return {s with windows := s.windows.map fun v => if v.id == id then new else v}

private def World.say (s : World) (b : ByteArray) : World := {s with output := s.output.push b}

/-- Execute one request. The descriptor of an attach packet comes as `handed`. -/
private def World.request (s : World) (b : ByteArray) (handed : Option UInt32) : Option World := do
  let n := s.serial + 1
  let (lo,hi) := (n.toUInt8,(n/256).toUInt8)
  let s := {s with serial := n,sent := s.sent.push b}
  let caps : Request.Caps := ⟨65535,none⟩
  let reply := fun xs : Array UInt8 => s.say (packet (#[1,0,lo,hi] ++ xs))
  match ← b[0]? with
  | 1 =>
    let .createWindow _ id _ _ _ w h .. ← (WindowRequest.decode lim caps b).toOption | none
    let (w,h) := (w.toNat,h.toNat)
    return {s with windows := ⟨id,w,h,⟨Array.replicate (4*w*h) 7⟩⟩ :: s.windows}
  | 16 => return reply #[0,0,0,0,100+lo]
  | 20 | 43 | 119 => return reply #[]
  | 98 =>
    let .queryExtension name ← (GraphicsRequest.decode lim caps b).toOption | none
    let known := s.policy.extension && name == "MIT-SHM".toUTF8
    return reply (if known then #[0,0,0,0,1,130,65,128] else #[])
  | 101 =>
    return s.say (packet #[1,2,lo,hi,4] ++ (Values.ofList 0 [97,65,98,66]).words)
  | 72 =>
    let .putImage _ d _ w h x y _ _ pixels ← (GraphicsRequest.decode lim caps b).toOption | none
    return {← s.draw d x y w h pixels with chunks := s.chunks + 1}
  | 130 =>
    let refuse := fun (code minor : UInt8) (id : UInt32) => s.say (packet
      (#[0,code,lo,hi] ++ (Fields.w32 id).data ++ #[minor,0,130]))
    match ← (Shm.Operation.decode lim caps ext b).toOption with
    | .queryVersion =>
      let v : Shm.Version := ⟨0,1,2,0,0,2⟩
      return s.say (⟨#[1,0,lo,hi,0,0,0,0]⟩ ++ v.body.bytes)
    | .attachFd id =>
      guard (!s.mapped.contains id)
      if s.policy.attach && handed == some id then return {s with mapped := id :: s.mapped}
      return refuse 8 6 0
    | .detach id =>
      if !s.mapped.contains id then return refuse 128 2 id
      return {s with mapped := s.mapped.erase id,detached := s.detached + 1}
    | .putImage p =>
      if !s.policy.put || !s.mapped.contains p.segment then return refuse 128 3 p.segment
      guard (p.srcX == 0 && p.srcY == 0 && p.totalWidth == p.width && p.offset == 0)
      let bytes ← s.memory.lookup p.segment
      let t ← s.draw p.drawable p.x p.y p.width p.height bytes
      let event := (⟨#[65,0,lo,hi]⟩ : ByteArray) ++ Shm.Completion.body ext ⟨p.drawable,p.segment,0⟩
      return {if s.policy.completes then t.say event else t with
        shared := s.shared + 1,inFlight := (n,p.segment,bytes) :: s.inFlight}
  | _ => return s

/-- Every whole request in a piece of output. -/
private def World.requests (s : World) (b : ByteArray) (handed : Option UInt32) : Option World := do
  let mut s := s
  let mut pos := 0
  let mut handed := handed
  for _ in [:b.size] do
    if pos == b.size then return s
    let stop := pos + 4*((← b[pos+2]?).toNat + 256*(← b[pos+3]?).toNat)
    guard (pos < stop && stop ≤ b.size)
    s ← s.request (b.extract pos stop) handed
    handed := none
    pos := stop
  return s

private def World.flush (s : World) (o : X11.Multi.Output Nat Nat) (setup : Bool) : Option World := do
  if setup || o.display.isEmpty then return s
  let mut s := s
  let mut pos := 0
  for _ in [:o.attach.length+1] do
    let (stop,block) := o.piece pos
    guard (pos < stop)
    if let some x := block then
      s := {s with memory := (x.segment,⟨Array.replicate x.size 0⟩) :: s.memory.filter (·.1 != x.segment)}
      s := {s with most := max s.most s.memory.length}
    s ← s.requests (o.display.extract pos stop) (block.map (·.segment))
    pos := stop
    if pos == o.display.size then return s
  none

/-- The host's part of a turn. A copy to a segment that the server still reads is a failure. -/
private def World.input (s : World) (e : X11.Multi.Input Nat Nat) : Option World := do
  let mut s := s
  let mut e := e
  for _ in [:400] do
    let (client,o) ← (X11.Multi.step s.client e).toOption
    s ← World.flush {s with client} o false
    guard (o.released.all fun id => s.memory.any (·.1 == id))
    s := {s with memory := s.memory.filter fun x => !o.released.contains x.1}
    e := .pump
    if !o.fills.isEmpty then
      guard (o.more && o.readLimit == 0)
      for f in o.fills do
        guard (s.inFlight.all (·.2.1 != f.segment))
        let old ← s.memory.lookup f.segment
        guard (f.offset + f.bytes.size ≤ old.size)
        if s.policy.copies then
          s := {s with memory := s.memory.map fun x =>
            if x.1 == f.segment then (x.1,f.bytes.copySlice 0 x.2 f.offset f.bytes.size) else x}
      e := .filled s.policy.copies
    if !o.more then return {s with exit := o.exit}
  none

/-- Let the client read everything, until neither side has anything to say. -/
private def World.settle (s : World) : Option World := do
  let mut s := s
  for _ in [:200] do
    if s.output.isEmpty || s.exit.isSome then return s
    let bytes := s.output.foldl (· ++ ·) .empty
    s ← World.input {s with output := #[],inFlight := if s.policy.completes then [] else s.inFlight} (.display bytes)
  none

private abbrev Fonts := LayoutFonts lim

private def opening (fonts : Fonts) (policy : Policy) : Option World := do
  let cfg : X11.Backend.Config Nat lim :=
    {startup := {title := "Test",size := ⟨32,32⟩},fonts,host.interval := 20}
  let (s,out) ← (X11.Multi.start animated cfg).toOption
  guard (out.attach.isEmpty && out.fills.isEmpty)
  (← World.input {policy,client := s.share policy.share} (.display hello)).settle

/-- One animation step. The server's answers stay unread. -/
private def World.tick (s : World) (n : Nat) : Option World := s.input (.clock (20*n))

/-- The server's picture of each window is the application's surface, byte for byte. -/
private def World.exact (s : World) : Option Unit := do
  let rt ← s.client.runtime
  let wire ← s.client.session
  guard (wire.slots.length == 2)
  for slot in wire.slots do
    let front ← (← rt.state.lookup slot.owner.key).front
    let win ← s.windows.find? (·.id == slot.window.id)
    guard (win.w == front.surface.w && win.h == front.surface.h &&
      win.pixels == PixelFormat.bgrx.toServerRow front.surface.bytes)

private def World.frames (s : World) (first count : Nat) (read := true) : Option World := do
  let mut s := s
  for i in [:count] do
    s ← s.tick (first+i)
    if read then s ← s.settle
    s.exact
  return s

private def quit (s : World) : Option World := do
  let t ← (← s.input .quit).settle
  guard (t.exit == some 0)
  return t

private def isShm (b : ByteArray) : Bool :=
  b[0]? == some 130 || (GraphicsRequest.decode lim ⟨65535,none⟩ b).toOption.any fun
    | .queryExtension name => name == "MIT-SHM".toUTF8
    | _ => false

private def ordinary (fonts : Fonts) : Option Unit := do
  let s ← opening fonts {}
  s.exact
  guard (s.shared == 0 && s.mapped.isEmpty && s.memory.isEmpty)
  let s ← s.frames 1 10
  -- Two windows, two segments each, and nothing but shared frames from then on.
  guard (s.mapped.length == 4 && s.memory.length == 4 && s.shared ≥ 14)
  let t ← s.frames 11 5
  guard (t.chunks == s.chunks && t.shared == s.shared + 10)
  -- Forty bytes for each frame in place of its pixels.
  guard ((t.sent.extract s.sent.size t.sent.size).all (·.size == 40))
  let t ← quit t
  guard (t.mapped.isEmpty && t.memory.isEmpty && t.detached == 4)

/-- Off, absent and refused give the reference packets for the same frames. -/
private def fallback (fonts : Fonts) : Option Unit := do
  let run := fun (policy : Policy) => do quit (← (← opening fonts policy).frames 1 8)
  let off ← run {share := false}
  guard (!off.sent.any isShm && off.shared == 0 && off.chunks ≥ 16)
  let absent ← run {extension := false}
  guard (absent.sent.filter (!isShm ·) == off.sent &&
    (absent.sent.filter isShm).size == 1)
  let refused ← run {attach := false}
  let images := fun (s : World) => s.sent.filter (·[0]? == some 72)
  guard (images refused == images off && refused.memory.isEmpty && refused.detached == 0)
  -- Both windows had asked before the first answer came. Each used one round trip. No other
  -- packet differs, and nothing is tried again.
  guard ((refused.sent.filter isShm).size == 6 &&
    (refused.sent.filter (!isShm ·)).size == off.sent.size + 2)

/-- With unread completions the segments run out, PutImage takes over, then they return. -/
private def busy (fonts : Fonts) : Option Unit := do
  let s ← (← opening fonts {}).frames 1 8
  let t ← s.frames 9 5 false
  guard (t.shared == s.shared + 4 && t.chunks == s.chunks + 6 && t.inFlight.length == 4)
  -- The two windows' completions may come in any order.
  guard (t.output.size == 4)
  let u ← World.settle {t with output := t.output.reverse}
  let u ← u.frames 14 3
  guard (u.shared == t.shared + 6 && u.chunks == t.chunks)
  let u ← quit u
  guard u.mapped.isEmpty

private def World.resize (s : World) (w h : Nat) : Option World := do
  let slot ← (← s.client.session).slots.head?
  let id := slot.window.id
  let n := s.serial
  let event := packet (#[22,0,n.toUInt8,(n/256).toUInt8] ++ (Fields.w32 id).data ++
    (Fields.w32 id).data ++ #[0,0,0,0,0,0,0,0,w.toUInt8,0,h.toUInt8,0])
  return World.say {s with windows := s.windows.map fun v =>
    if v.id == id then ⟨id,w,h,⟨Array.replicate (4*w*h) 9⟩⟩ else v} event

/-- A resize gives up busy segments, draws with PutImage and gets new segments later. -/
private def resizing (fonts : Fonts) : Option Unit := do
  let s ← (← opening fonts {}).frames 1 8
  let s ← s.frames 9 1 false
  guard (s.inFlight.length == 2 && s.detached == 0)
  let s ← (← s.resize 40 37).settle
  let s ← s.frames 10 1
  guard (s.detached == 2 && s.mapped.length == 2 && s.memory.length == 2)
  -- Every new size starts again.
  let s ← (← (← s.resize 41 30).settle).frames 11 1
  let s ← (← (← s.resize 50 30).settle).frames 12 1
  guard (s.mapped.length == 2)
  let s ← s.frames 13 6
  guard (s.mapped.length == 4 && s.memory.length == 4 && s.detached == 2)
  let t ← s.frames 19 2
  guard (t.chunks == s.chunks && t.shared == s.shared + 4)
  let t ← quit t
  guard (t.mapped.isEmpty && t.memory.isEmpty)

/-- Twelve sizes of one window with six frames each. A server that never says that it has read a segment
gets each first picture through one and all later ones by PutImage. The host has two segments for each window
at any time, as with a server that answers, and gives all of them back at the end. -/
private def silent (fonts : Fonts) (completes : Bool) : Option World := do
  let mut s ← (← opening fonts {completes}).frames 1 8
  for i in [:12] do
    s ← (← s.resize (30+i) 30).settle
    s ← s.frames (9+6*i) 6
    guard (s.memory.length == 4 && s.mapped.length == 4)
  s ← quit s
  guard (s.most == 4 && s.memory.isEmpty && s.mapped.isEmpty)
  return s

/-- A failed copy and a refused put cost one repaint each and end the sharing. -/
private def failures (fonts : Fonts) : Option Unit := do
  let s ← (← opening fonts {}).frames 1 8
  let a ← World.frames {s with policy.copies := false} 9 4
  guard (a.shared == s.shared && a.memory.isEmpty)
  let _ ← quit a
  let b ← (← World.tick {s with policy.put := false} 9).settle
  b.exact
  let b ← b.frames 10 4
  guard (b.shared == s.shared && b.memory.isEmpty && b.client.session.any (!·.sharing))
  let _ ← quit b

/-- Every error that is not about shared memory still ends the connection. -/
private def foreign (fonts : Fonts) : Option Unit := do
  let s ← (← opening fonts {}).frames 1 8
  let s ← s.frames 9 1 false
  let t ← s.frames 10 3 false
  -- The last request is a PutImage, as all segments are busy.
  guard (t.sent.back?.bind (·[0]?) == some 72)
  let n := t.serial
  let error := fun major => packet #[0,8,n.toUInt8,(n/256).toUInt8,0,0,0,0,0,0,major]
  guard !(X11.Multi.step t.client (.display (error 72))).isOk
  guard !(X11.Multi.step t.client (.display (error 130))).isOk

/-- Any mix of frames, unread output, resizes and failures keeps the pictures exact. -/
private def script (fonts : Fonts) (xs : List Nat) : Bool := Option.isSome do
  let mut s ← opening fonts {}
  let mut n := 0
  for x in xs do
    n := n + 1
    match x % 10 with
    | 0 => s ← (← s.resize (20 + x/10 % 40) (20 + x/7 % 30)).settle
    | 1 | 2 | 3 => s ← s.settle
    | 4 => if x > 960 then s := {s with policy.put := false}
    | 5 => if x > 960 then s := {s with policy.copies := false}
    | _ => pure ()
    s ← s.tick n
    if s.policy.put then s.exact
  s ← s.settle
  s.exact
  let t ← quit s
  guard t.memory.isEmpty

/-! ## A picture that the server refuses (docs/publications.md §8) -/

/-- The label counts the messages. One from 100 on replaces the protected button, which says 1, 2, 3 … -/
private def replacing : Program (Array Nat) Nat Nat Nat where
  init := (#[],[])
  update msg m := (m.push msg,[])
  scene m :=
    let n := (m.filter (· ≥ 100)).size
    (Window "A" (Button (toString m.size) (n+1) |>.id n)).addWindow (.named "aux") "B" (Button "B" 60)
      {initial := some ⟨24,20⟩}

/-- What the program heard after a click `early` nanoseconds before the end of the rest, and whether the server
had the right picture after the publication and just before the click. `refuses` is the only difference: the
server then does not take the first picture of the new button. If `reads`, the client learns of that before
the click, and paints again. -/
private def refused (fonts : Fonts) (refuses reads : Bool) (early : Nat) :
    Option (List Nat × Bool × Bool) := do
  let cfg : X11.Backend.Config Nat lim :=
    {startup := {title := "Test",size := ⟨32,32⟩},fonts,controlMotion := false
     host.routing.secure := fun id => id.kind == .button}
  let (client,_) ← (X11.Multi.start replacing cfg).toOption
  -- The server knows the program only by its bytes. The client in this world is not used.
  let mut client := client.share true
  let mut world : World := {policy := {},client := (← opening fonts {share := false}).client}
  let turn := fun (client : X11.Multi.State (Array Nat) Nat Nat Nat lim) (world : World)
      (input : X11.Multi.Input Nat Nat) => do
    let mut client := client
    let mut s := world
    let mut e := input
    for _ in [:400] do
      let (next,o) ← (X11.Multi.step client e).toOption
      client := next
      s ← s.flush o false
      s := {s with memory := s.memory.filter fun x => !o.released.contains x.1}
      e := .pump
      if !o.fills.isEmpty then
        for f in o.fills do
          s := {s with memory := s.memory.map fun x =>
            if x.1 == f.segment then (x.1,f.bytes.copySlice 0 x.2 f.offset f.bytes.size) else x}
        e := .filled true
      if !o.more then return (client,s)
    none
  let settle := fun client world => do
    let mut client := client
    let mut world : World := world
    for _ in [:200] do
      if world.output.isEmpty then return (client,world)
      let bytes := world.output.foldl (· ++ ·) .empty
      (client,world) ← turn client {world with output := #[],inFlight := []} (.display bytes)
    none
  let exact := fun (client : X11.Multi.State (Array Nat) Nat Nat Nat lim) (world : World) => do
    let front ← (← (← client.runtime).state.lookup .main).front
    let win ← world.windows.find? (·.w == 32)
    return win.pixels == PixelFormat.bgrx.toServerRow front.surface.bytes
  -- An event is made at this time.
  let event := fun (world : World) (code detail : UInt8) (time : Nat) => do
    let win ← world.windows.find? (·.w == 32)
    let n := world.serial
    return packet (#[code,detail,n.toUInt8,(n/256).toUInt8] ++ (Fields.w32 (time/1000000).toUInt32).data ++
      #[42,0,0,0] ++ (Fields.w32 win.id).data ++ #[0,0,0,0,16,0,16,0,16,0,16,0,0,0] ++ if code == 7 then #[0,2] else #[1])
  let rest := lim.secureDelay
  let main : WindowRoster.Owner := ⟨.main,1⟩
  (client,world) ← turn client world (.display hello)
  (client,world) ← settle client world
  -- A few frames, until the pictures go through shared memory.
  for _ in [:8] do
    (client,world) ← turn client world (.service main 90)
    (client,world) ← settle client world
  guard (world.shared > 2 && (← exact client world))
  (client,world) ← turn client world (.display (← event world 7 0 0))
  -- The new button is published at `rest`.
  (client,world) ← turn client world (.clock rest)
  world := {world with policy.put := !refuses}
  (client,world) ← turn client world (.service main 100)
  let first ← exact client world
  (client,world) ← turn client world (.clock (2*rest-early))
  if reads then (client,world) ← settle client world
  let last ← exact client world
  -- The wire keeps the order, so the refusal comes before the click, here in the same read.
  let click := (← event world 4 1 (2*rest-early)) ++ (← event world 5 1 (2*rest-early))
  let unread := world.output.foldl (· ++ ·) .empty
  (client,world) ← turn client {world with output := #[],inFlight := []} (.display (unread ++ click))
  return ((← client.runtime).state.model.toList.filter (· < 90),first,last)

private def refusals (fonts : Fonts) : IO Nat := do
  let run := refused fonts
  let a ← expect "a shown button needs its rest from the publication on"
    (run false true 1 == some ([],true,true) && run false true 0 == some ([2],true,true))
  -- The clock reading draws the button again as one with the pointer over it. That picture arrives.
  let b ← expect "a refused picture and a later frame: the rest does not start with that frame"
    (run true false 1 == some ([],false,true) && run true false 0 == some ([2],false,true))
  let c ← expect "a refused picture and its repair: the rest does not start with the repair"
    (run true true 1 == some ([],false,true) && run true true 0 == some ([2],false,true))
  return a+b+c

/-- Shared frames, every fallback, busy segments, resizes and errors. -/
def suite : Suite where
  name := "x11.shmLoop"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "loop font" false
    let fonts := LayoutFonts.single face
    let a ← expect "two windows through segments, exact pictures, nothing left" (ordinary fonts).isSome
    let b ← expect "off, no extension and refused attach send the reference" (fallback fonts).isSome
    let c ← expect "all segments busy, completions late and reordered" (busy fonts).isSome
    let d ← expect "resize while the server reads" (resizing fonts).isSome
    let i ← expect "completions that never come" (Option.isSome do
      let quiet ← silent fonts false
      let usual ← silent fonts true
      guard (quiet.shared == 28 && quiet.inFlight.length == 28 && usual.shared > 100))
    let e ← expect "failed copy and refused put" (failures fonts).isSome
    let f ← expect "an unrelated error still closes" (foreign fonts).isSome
    let g ← Kit.check "random schedules" (.listOf 40 (.nat 999)) (script fonts) 40
    let h ← refusals fonts
    return a+b+c+d+e+f+g+h+i

end Tests.X11.ShmLoop
