import LeanGtk.Backend.Wayland.Loop
import LeanGtk.View.Primitives
import LeanGtk.View.Builder
import Tests.Kit.Suite

/-! # What waits for the Wayland compositor (Plan.md §4.1 S-7, review/PLAN.md §7b)

The checks run the pure loop against a scripted compositor that can stop reading, read slowly or keep every
buffer. A run over a limit stands beside one that just meets it. The names of the statements are in
`Spec/Stability/WaylandDisplayBounds.lean`. No socket and no display is opened. -/

namespace Tests.Wayland.DisplayBounds
open LeanGtk LeanGtk.Wayland LeanGtk.Wayland.Wire

private def base : Limits := {Limits.default with eventQueue := 128,displayReply := 4096}

-- Large numbers of nanoseconds stay constants of the module.
@[noinline] private def second : Nat := 1000000000
@[noinline] private def patience : Nat := 10000000000

variable {lim : Limits}

private abbrev Check := Except String
private def need (what : String) (ok : Bool) : Check Unit := if ok then .ok () else .error what

/-- Every tick is a new picture. -/
private def ticks : Program Nat Nat Nat Nat where
  init := (0,[])
  scene n := Window "Test" (Text (toString n))
  update m n := (m+n,[])
  subscriptions _ := [.every second 1]

private abbrev S (lim : Limits) := Loop.State Nat Nat Nat Nat Nat Nat lim

private structure World (lim : Limits) where
  s : S lim
  now : Nat := second
  /-- Messages of the compositor that the loop has not read. -/
  inbox : List ByteArray := []
  /-- Bytes that came from the loop, and those that are no whole request yet. -/
  got : ByteArray := .empty
  rest : ByteArray := .empty
  /-- The compositor takes at most so many bytes at once, and has room again after so much time. -/
  takes : Nat := 1000000
  delay : Nat := 0
  /-- When it was last offered bytes. -/
  taken : Nat := 0
  /-- It gives a buffer back when the next one is attached. -/
  releases : Bool := true
  kinds : List (UInt32 × String) := []
  attached : List UInt32 := []
  /-- Images that came. The first commit of a surface has none and does not count. -/
  frames : Nat := 0
  maps : List (UInt64 × Nat) := []
  /-- The most mappings, mapped bytes, work and bytes of output in this run. -/
  pools : Nat := 0
  mapped : Nat := 0
  work : Nat := 0
  output : Nat := 0
  stopped : Option Error := none

private def packet (id : UInt32) (op : UInt16) (types : List ArgType) (args : List Arg) : Check ByteArray :=
  (Arguments.encode .default .little ⟨id,op,types⟩ args).mapError toString

private def firstWord (b : ByteArray) : UInt32 :=
  (List.range 4).foldr (fun i n => n*256 + (b[i]?.getD 0).toUInt32) 0

private def World.tell (w : World lim) (b : ByteArray) : World lim := {w with inbox := w.inbox ++ [b]}

private def World.deleted (w : World lim) (id : UInt32) : Check (World lim) := do
  return {w with kinds := w.kinds.filter (·.1 != id)}.tell (← packet 1 1 [.uint] [.uint id])

private def World.request (w : World lim) (f : Wire.Frame) : Check (World lim) := do
  let n := firstWord f.body
  let add := fun kind => {w with kinds := (n,kind) :: w.kinds}
  match (w.kinds.lookup f.objectId).getD "",f.opcode with
  | "display",0 => return (add "").tell (← packet n 0 [.uint] [.uint 1])
  | "wm",2 => return add "xdg"
  | "xdg",1 => return add "toplevel"
  | "compositor",0 => return add "surface"
  | "shm",0 => return add "pool"
  | "pool",0 => return add "buffer"
  | "pool",1 | "buffer",0 => w.deleted f.objectId
  | "surface",1 =>
    let back := if w.releases then w.attached else []
    let mut v := {w with frames := w.frames+1,attached := if w.releases then [n] else n :: w.attached}
    for id in back do
      if w.kinds.lookup id == some "buffer" then v := v.tell (← packet id 0 [] [])
    return v
  | "surface",3 => return (← ({w with kinds := (n,"callback") :: w.kinds}.tell
      (← packet n 0 [.uint] [.uint 1])).deleted n)
  | _,_ => return w

private def World.requests (w : World lim) : Nat → Check (World lim)
  | 0 => .error "too many requests"
  | fuel+1 => do
    match Wire.Frame.scan Limits.default .little w.rest 0 with
    | .ok (.done f next) => ({← w.request f with rest := w.rest.extract next w.rest.size}).requests fuel
    | .ok _ => return w
    | .error e => throw s!"broken request: {e}"

private def World.next (w : World lim) (r : Result (S lim)) : World lim :=
  match r with
  | .error e => {w with stopped := some e}
  | .ok s => {w with
      s,work := max w.work s.unfinished.length,output := max w.output s.pending.data.size}

/-- One action of the loop, with the answer of this compositor. -/
private def World.step (w : World lim) : Check (World lim) := do
  match w.s.plan w.now with
  | .error e => return {w with stopped := some e}
  | .ok action => match action with
    | .connect _ _ resume => return w.next (resume 37)
    | .advance r => return w.next r
    | .mutate _ op r =>
      let maps := match op with
        | .alloc key size => (key,size.toNat) :: w.maps
        | .dispose key => w.maps.filter (·.1 != key)
        | _ => w.maps
      return {w.next r with
        maps,pools := max w.pools maps.length,mapped := max w.mapped (maps.map (·.2)).sum}
    | .poll _ writing ms resume =>
      let input : UInt32 := if w.inbox.isEmpty then 0 else 1
      if writing then
        let now := max w.now (w.taken+w.delay)
        return {w.next (resume (input ||| 2) now) with now}
      if input == 1 then return w.next (resume 1 w.now)
      let now := w.now + ms.toNat*1000000
      return {w.next (resume 0 now) with now}
    | .recv _ cap resume =>
      match w.inbox with
      | [] => return w.next (resume none w.now)
      | b :: rest =>
        need "the loop asks for enough" (b.size ≤ cap.toNat)
        return {w.next (resume (some (b,0)) w.now) with inbox := rest}
    | .send _ seg resume =>
      let n := min w.takes seg.length.toNat
      let bytes := seg.bytes.extract seg.offset.toNat (seg.offset.toNat+n)
      let v := {w.next (resume n.toUInt32 w.now) with taken := w.now,got := w.got ++ bytes,rest := w.rest ++ bytes}
      v.requests 1000
    | _ => throw "an action that this program never needs"

private def World.run (w : World lim) (until_ : World lim → Bool) : Nat → Check (World lim)
  | 0 => .error "the run does not get there"
  | fuel+1 => do if w.stopped.isSome || until_ w then return w else (← w.step).run until_ fuel

private def open_ (fonts : LayoutFonts lim) (budget : Nat := 1000000) : Check (World lim) := do
  let cfg : Loop.Config Nat lim := {
    backend := {fonts,width := 32,height := 32,controlMotion := false},path := "/tmp/none",poolBudget := budget}
  let s ← ((Loop.start ticks cfg : Result (S lim))).mapError toString
  let mut inbox := []
  let globals := [("wl_compositor",6),("xdg_wm_base",6),("wl_shm",1)]
  for ((name,version),i) in globals.zipIdx do
    inbox := inbox ++ [← packet 2 0 [.uint,.string false,.uint] [.uint (i+41).toUInt32,.string (some name),.uint version]]
  return {s,inbox,kinds := [(1,"display"),(4,"compositor"),(5,"wm"),(6,"shm")],output := s.pending.data.size}

/-- A size and its confirmation. -/
private def World.resize (w : World lim) (width height : Int32) (serial : UInt32) : Check (World lim) := do
  let some top := w.kinds.find? (·.2 == "toplevel") | throw "no window"
  let some xdg := w.kinds.find? (·.2 == "xdg") | throw "no window"
  let size ← packet top.1 0 [.int,.int,.array] [.int width,.int height,.array {}]
  return w.tell (size ++ (← packet xdg.1 0 [.uint] [.uint serial]))

private def configured (fonts : LayoutFonts lim) (budget : Nat := 1000000) : Check (World lim) := do
  let w ← (← open_ fonts budget).run (·.kinds.any (·.2 == "toplevel")) 200
  (← w.tell (← packet 6 0 [.uint] [.uint 0]) |>.resize 32 32 1).run (·.frames ≥ 1) 500

private def lively (w : World lim) : Check Unit :=
  need s!"stopped: {(w.stopped.map toString).getD ""}" w.stopped.isNone

private def says (what : String) (w : World lim) (text : String) : Check Unit :=
  need s!"{what}: {(w.stopped.map toString).getD "goes on"}"
    (match w.stopped with | some e => ((toString e).splitOn text).length > 1 | none => false)

/-- What `Session.mostChanges` allows, and the pipe. -/
private def most (lim : Limits) : Nat := Session.mostChanges lim + 1

/-- A compositor that keeps every buffer. Two frames go out, and then one image waits, however long it takes. A
second size gets a second pool, and a third one waits. When the buffers come back the last image goes out. -/
private def unreleased (fonts : LayoutFonts lim) : Check Unit := do
  let start ← configured fonts
  lively start
  let minute := start.now + 60*second
  let free ← start.run (·.now ≥ minute) 5000
  lively free
  need s!"a frame for every tick: {free.frames}" (free.frames ≥ 50 && free.maps.length == 1)
  let kept ← {start with releases := false}.run (·.now ≥ minute) 5000
  lively kept
  need s!"two frames: {kept.frames}" (kept.frames == 2 && kept.maps == start.maps)
  need "nothing piles up" (kept.work ≤ most lim && kept.s.unfinished.isEmpty && kept.s.pending.next.isNone)
  need "all of the ticks reached the program" (free.got.size > 5*kept.got.size)
  let mut w := kept
  for i in [0:20] do
    w ← (← w.resize (40+i).toInt32 32 (i+2).toUInt32).run (·.inbox.isEmpty) 500
    w ← w.run (·.now ≥ w.now + 2*second) 500
    lively w
  need s!"two pools: {w.pools}, {w.mapped}" (w.pools == 2 && w.mapped ≤ 1000000 && w.maps.length == 2)
  let before := w.frames
  need s!"two frames of the second size: {before}" (before == 4)
  let mut back := {w with releases := true,attached := []}
  for id in w.attached do
    if w.kinds.lookup id == some "buffer" then back := back.tell (← packet id 0 [] [])
  let last ← back.run (·.frames > before) 500
  lively last
  need "the last size has a pool" (last.maps.any (·.2 == 2*4*59*32))

/-- The budget of the shared memory: 32 × 32 pixels need 8192 bytes for two buffers, and 40 × 32 need 10240
more while the first pool is in use. -/
private def budget (fonts : LayoutFonts lim) : Check Unit := do
  says "one byte less" (← configured fonts 8191) "pool budget exceeded"
  for more in [0,1] do
    let w ← configured fonts (8192+more)
    lively w
    need "one pool" (w.mapped == 8192 && w.frames == 1)
  let two : Nat → Check (World lim) := fun n => do
    let w ← configured fonts n
    let w ← {w with releases := false}.run (·.frames == 2) 1000
    (← w.resize 40 32 2).run (·.frames == 3) 1000
  says "two pools, one byte less" (← two 18431) "pool budget exceeded"
  for more in [0,1] do
    let w ← two (18432+more)
    lively w
    need "two pools" (w.mapped == 18432 && w.pools == 2)

/-- The state in which bytes wait for the compositor. -/
private def writing (w : World lim) : Bool := w.s.pending.next.isSome && w.s.unfinished.isEmpty

/-- A compositor that stops reading. The run ends ten seconds after the last byte, not before, and an answer
without a byte does not move that time. -/
private def stalled (fonts : LayoutFonts lim) : Check Unit := do
  let w ← (← configured fonts).run writing 2000
  lively w
  let some deadline := w.s.sendBy | throw "no deadline"
  need "ten seconds" (deadline ≤ w.now + patience && w.now < deadline)
  for ahead in [0,1] do need "late" !(w.s.plan (deadline+ahead)).isOk
  need "just in time" (w.s.plan (deadline-1)).isOk
  let none_ ← {w with taken := w.now,takes := 0,delay := second}.run (fun v => v.now ≥ deadline-second) 100
  lively none_
  need "no byte, no time" (none_.s.sendBy == some deadline && none_.s.pending.data == w.s.pending.data &&
    none_.got == w.got)
  says "at the deadline" (← none_.run (fun v => v.now > deadline + 2*second) 100) "timeout"

/-- A compositor that takes one byte just before each deadline. It gets the bytes of a fast one, the output
that waits does not grow, and the program is not stopped. One that is a nanosecond slower is. -/
private def slow (fonts : LayoutFonts lim) : Check Unit := do
  let w ← (← configured fonts).run writing 2000
  let target := w.got.size + w.s.pending.data.size - w.s.pending.cursor
  let fast ← w.run (·.got.size ≥ target) 100
  let v ← {w with taken := w.now,takes := 1,delay := patience-1}.run (·.got.size ≥ target) 5000
  lively v
  need "the same bytes" (v.got == fast.got.extract 0 v.got.size && v.got.size == target)
  need "no more output" (v.output == w.output && v.work == w.work)
  says "too slow" (← {w with taken := w.now,takes := 1,delay := patience}.run (·.got.size ≥ target) 5000) "timeout"

/-- One answer of the socket: the loop takes what it asked for, and at most 28 descriptors wait. -/
private def input (fonts : LayoutFonts lim) : Check Unit := do
  let w ← configured fonts
  let w ← (w.tell .empty).run (fun v => match v.s.plan v.now with | .ok (.recv ..) => true | _ => false) 500
  let .ok (.recv _ cap resume) := w.s.plan w.now | throw "no read"
  need "room" (w.s.arrived.size + cap.toNat ≤ lim.displayReply && cap.toNat > 100)
  let answer := fun bytes n => resume (some (⟨Array.replicate bytes 0⟩,n)) w.now
  need "as many bytes as asked" ((answer (cap.toNat-1) 0).isOk && (answer cap.toNat 0).isOk)
  need "one more" !(answer (cap.toNat+1) 0).isOk
  need "28 descriptors" ((answer 1 27).isOk && (answer 1 28).isOk && !(answer 1 29).isOk)

/-- The largest output of a run just fits `displayReply`. One byte less ends the run with that limit. -/
private def output (bytes : ByteArray) : Check Unit := do
  let go := fun (n : Nat) => do
    let .ok face := Face.parse {base with displayReply := n} bytes | throw "font"
    let w ← open_ (.single face)
    let w ← w.run (·.kinds.any (·.2 == "toplevel")) 200
    if w.stopped.isSome then return (w.output,w.stopped)
    let w ← (← w.tell (← packet 6 0 [.uint] [.uint 0]) |>.resize 32 32 1).run (·.frames ≥ 3) 2000
    return (w.output,w.stopped)
  let (n,none) ← go 4096 | throw "the plain run"
  for more in [0,1] do
    let (m,none) ← go (n+more) | throw s!"{n} and {more} bytes"
    need "the same output" (m == n)
  let (_,why) ← go (n-1)
  need s!"one less than {n}: {(why.map toString).getD "goes on"}"
    (match why with | some (.limitExceeded .displayReply _ m) => m == n-1 | _ => false)

/-- Names of globals, objects, and numbers that were given back. -/
private def objects (nodes : Nat) : Check Unit := do
  let lim := {Limits.default with nodes}
  let lift {α : Type} (x : Result α) : Check α := x.mapError toString
  let (s,_) ← lift (Registry.start lim .little)
  let mut r := s
  for i in [0:nodes] do
    need "room for a global" (r.globals.length == i)
    r := (← lift (r.announce i.toUInt32 "wl_output" 1)).1
  need "one global too many" !(r.announce nodes.toUInt32 "wl_output" 1).isOk
  let mut handles := []
  for _ in [2:nodes] do
    let (t,h) ← lift (r.allocate "wl_surface" 1)
    r := t; handles := h :: handles
  need "one object too many" (r.objects == nodes && !(r.allocate "wl_surface" 1).isOk)
  -- Give everything back and take it again. No number is lost and none is new.
  for _ in [0:5] do
    for h in handles do r ← lift (r.retire h)
    need "the end is not confirmed" (r.objects == nodes && !(r.allocate "wl_surface" 1).isOk)
    for h in handles do r ← lift (r.deleteId h.id)
    need "all free" (r.objects == 2 && r.spare == nodes-2)
    handles := []
    for _ in [2:nodes] do
      let (t,h) ← lift (r.allocate "wl_surface" 1)
      need "an old number" (h.id.toNat ≤ nodes)
      r := t; handles := h :: handles
    need "none free" (r.spare == 0)

/-- A stalled, a slow and a greedy compositor, and each limit from both sides. -/
def suite : Suite where
  name := "wayland.display-bounds"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse base bytes | return ← expect "font" false
    let fonts := LayoutFonts.single face
    let mut failures := 0
    for (what,result) in [("a compositor that keeps every buffer",unreleased fonts),
        ("the budget of the shared memory",budget fonts),("a compositor that stops reading",stalled fonts),
        ("a compositor that reads slowly",slow fonts),("bytes and descriptors that come in",input fonts),
        ("the largest output",output bytes),("the table of objects",objects 40)] do
      if let .error why := result then IO.eprintln s!"{what}: {why}"
      failures := failures + (← expect what result.isOk)
    return failures

end Tests.Wayland.DisplayBounds
