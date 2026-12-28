import LeanGtk.Backend.Wayland.Backend
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives
import Tests.Fuzz.Wayland.Keymap
import Tests.Fuzz.Wayland.Wire

/-!
# Whole Wayland sessions with a hostile compositor (Plan.md §3.4, §4.10 B-4 to B-9, §9)

One part of `lake exe fuzz wayland`. Here the harness is the compositor of a small program that
runs on `Wayland.Backend.step`. A case is a list of things that the compositor does: it announces
and withdraws globals, configures and closes the window, moves the pointer, presses keys, passes
keymaps, answers frames, releases buffers, reuses identifiers, speaks for objects that are gone
or never existed, and sends damaged or random bytes. Some cases start at the first byte, the
others at a window that shows its first image.

**The compositor** (`World`) reads every request of the client with the second reader of
`Tests/Fuzz/Wayland/Wire.lean` and enforces the rules of
[the core protocol](https://wayland.freedesktop.org/docs/html/apa.html) and of xdg-shell: a new
object takes the lowest free place or a deleted one, only living objects are used, an image needs
an acknowledged configure, roles go before their surfaces, buffers lie inside their pools. It
keeps the shared memory, refuses writes to a buffer that it still holds, and looks at every pixel
of an image when it is committed.

**The model** says for every message what the client must do: the events that reach the window
(with the repairs for lost buttons and focus), the requests that answer it, or the end of the
session with a refusal of the right kind. Between two messages an idle client must show its
current size and content. The program itself must receive the same keys.

**The mouse pointer.** The program names a shape by the place of the pointer and by its model. Most
conversations offer `wp_cursor_shape_manager_v1`, in versions 1 and 2 and in odd ones, early or late,
more than once, and take it back. The compositor follows
`staging/cursor-shape/cursor-shape-v1.xml`: a device is made for the living pointer, only one at a
time, and goes before its pointer and before the manager; a shape is in the enumeration of the
version that was bound. The model gives for every message the one `set_shape` that must follow, with
its serial and its value, or none (`World.point`). At the end the clock moves on, and the idle client
must send nothing. The window that shows its first image comes from a compositor without this global,
and a case announces it itself. So the identifiers stay the same, and with them the meaning of kept
conversations.

**Cuts.** The same bytes are then sent in the largest reads, in the generated pieces and byte by
byte. They must give the same events, requests, writes and end.

`set_shape` is the only exception, by design: the client sends it when it has read everything that
arrived, so of several changes in one read only the last one is sent. If `wl_pointer.enter` and the
`wl_pointer.frame` that completes it come in two reads, the client sends the old shape and then the
new one, and in one read only the new one. So these requests are taken out before the comparison. But
they are not free: the model knows after every message what the compositor should show (`Aim`), and
from that follows for every read of every cut the one `set_shape` that must end it, or none. After
each read the last shape is therefore the same as message by message.

**Fixed findings (21.8).** Two flags could switch the checks for them off again.

* `earlyCloseFails`: xdg-shell lets the compositor close a window at any time. If it did so
  before the first configure, `Backend.step` failed with "input before configure". It leaves now.
* `backlogFails`: a compositor need not answer the frames of a window that nobody sees. The client
  kept every image that it drew in the meantime, and ended the session with "frame backlog" when
  they exceeded a bound. Now only the newest one waits, and the model asks for exactly that one. An
  image that differs from the one shown must be damaged as a whole, since one colour fills it.
-/

namespace Tests.Fuzz.Wayland.Session
open LeanGtk Tests.Kit Tests.Fuzz.Common
open LeanGtk.Wayland.Wire (ArgType Arg)

/-- Low bounds, so that messages reach them, and small images. -/
def limits : Limits :=
  { Limits.default with displayReply := 4096, side := 128, eventQueue := 128 }

/-- The client failed when the window was closed before its first configure. This is fixed, see the
module doc. -/
def earlyCloseFails : Bool := false

/-- The client failed when it drew too many images while the compositor did not ask for one. This
is fixed, see the module doc. If false, the newest image takes the place of all older ones. -/
def backlogFails : Bool := false

/-! ## The program -/

private def colors : Rgba × Rgba := (.ofRgb 10 20 30, .ofRgb 200 100 50)

/-- What the program shows at a place of the window: nothing of its own at the top, and below that
columns of four pixels. Every press of the key 30 moves them. -/
private def shapeAt (n : Nat) (p : Point) : Option PointerShape :=
  if p.y < .ofPx 3 then none else
    [.arrow, .pointer, .text, .crosshair, .move, .wait, .help, .horizontal, .vertical, .northWest,
      .northEast, .southWest, .southEast][((p.x.units / 256).toNat + 6 * (n % 2)) % 13]?

/-- One colour fills the window. Every press of the key 30 changes it, and the shapes of the mouse
pointer. -/
private def program : Program Nat KeyEvent Nat Nat where
  init := (0, [])
  update k n := (if k.down && k.physical == 30 then n + 1 else n, [])
  scene n := Window "fuzz" <|
    (View.Spacer.background (if n % 2 == 0 then colors.1 else colors.2)).pointerAt (shapeAt n)
  subscriptions _ := [.rawKeys fun k => k]

private abbrev S := LeanGtk.Wayland.Backend.State Nat KeyEvent Nat Nat limits

private def firstSize : Nat × Nat := (24, 16)

/-! ## The compositor -/

/-- An object of the connection. -/
private structure Thing where
  iface : String
  version : Nat
  alive : Bool := true

private structure Pool where
  id : Nat
  memory : ByteArray

private structure Buffer where
  id : Nat
  pool : Nat
  offset : Nat
  size : Nat × Nat
  /-- The compositor may read it. -/
  busy : Bool := false

/-- What a commit showed. -/
private structure Image where
  size : Nat × Nat
  /-- The size on the desktop, if the client has given one. -/
  target : Option (Nat × Nat)
  /-- Which of the two colours. -/
  second : Bool
  deriving BEq, Repr

private def shaperName : String := "wp_cursor_shape_manager_v1"
private def shapeDevice : String := "wp_cursor_shape_device_v1"

/-- What the compositor should show for the mouse pointer. -/
private structure Aim where
  /-- How often the pointer has entered the window. After each time the shape is undefined. -/
  crossing : Nat := 0
  /-- The serial of the last time. -/
  serial : Nat := 0
  /-- The value of the shape. None if the pointer is outside or the client has no device for it. -/
  shape : Option Nat := none
  deriving BEq, Repr

/-- The compositor, and what it knows of the client. -/
private structure World where
  big : Bool
  things : List (Nat × Thing) := [(1, ⟨"wl_display", 1, true⟩)]
  /-- The highest identifier so far. -/
  top : Nat := 1
  /-- Name, interface and version of the globals, by name. -/
  globals : List (Nat × String × Nat) := []
  /-- Configures without an answer. -/
  serials : List Nat := []
  serial : Nat := 100
  acked : Option Nat := none
  pools : List Pool := []
  buffers : List Buffer := []
  attached : Option Nat := none
  /-- The damage of the next commit: whether it counts pixels of the buffer, two corners. -/
  damaged : Option (Bool × Int × Int × Int × Int) := none
  wantsFrame : Option Nat := none
  /-- The frame callback that waits. -/
  waiting : Option Nat := none
  target : Option (Nat × Nat) := none
  shown : Option Image := none
  images : Nat := 0
  /-- Images that a newer one replaced before they were shown. -/
  replaced : Nat := 0
  -- What the client should know.
  ready : Bool := false
  extended : Bool := false
  argb : Bool := false
  hint : Nat × Nat := (0, 0)
  size : Nat × Nat := firstSize
  preferred : Nat := 120
  seat : Option Nat := none
  hover : Bool := false
  focus : Bool := false
  held : List UInt8 := []
  inside : Bool := false
  last : Point := ⟨0, 0⟩
  masks : Nat × Nat × Nat := (0, 0, 0)
  group : Nat := 0
  keys : List Nat := []
  table : Option Keymap.Table := none
  second : Bool := false
  /-- Pointer events since the last end of a group. -/
  grouped : Nat := 0
  /-- The name of the global for the shapes that the client has bound. -/
  shaper : Option Nat := none
  /-- The living devices for the shapes, with their pointers. -/
  shaped : List (Nat × Nat) := []
  /-- Where the program knows the pointer: where it was at the last end of a group. -/
  known : Option Point := none
  aim : Aim := {}
  /-- The number of the crossing and the value of the last `set_shape`. -/
  told : Option (Nat × Nat) := none
  -- Counters.
  shapes : Nat := 0
  shapers : Nat := 0
  /-- Images that the program has drawn and the client has not sent yet, the next one first. -/
  queue : List Image := []
  /-- Files of keymaps on their way, and those that the client has mapped, the last first. -/
  files : List ByteArray := []
  mappings : List ByteArray := []

private def World.living (w : World) (iface : String) : Option Nat :=
  (w.things.find? fun (_, t) => t.iface == iface && t.alive).map (·.1)

private def World.kill (w : World) (id : Nat) : World :=
  { w with things := w.things.map fun (i, t) => (i, if i == id then { t with alive := false } else t) }

/-- The client makes an object. -/
private def World.create (w : World) (id : UInt32) (iface : String) (version : Nat) :
    Except String World := do
  let id := id.toNat
  if id < 2 || id > w.top + 1 || id ≥ 0xff000000 then throw s!"{iface} gets the identifier {id}"
  if (w.things.lookup id).isSome then throw s!"{iface} gets the used identifier {id}"
  return { w with things := (id, ⟨iface, version, true⟩) :: w.things, top := max w.top id }

/-- The arguments of the requests that the client may use. -/
private def signature (iface : String) (opcode version : Nat) : Option (List ArgType) :=
  match iface, opcode with
  | "wl_display", 0 | "wl_display", 1 | "wl_compositor", 0 | "xdg_surface", 1 | "wl_surface", 3
  | "wl_seat", 0 | "wl_seat", 1 => some [.newId]
  | "wl_registry", 0 => some [.uint, .dynamicId]
  | "xdg_wm_base", 2 | "wp_viewporter", 1 | "wp_fractional_scale_manager_v1", 1
  | "wp_cursor_shape_manager_v1", 1 => some [.newId, .object false]
  | "wp_cursor_shape_device_v1", 1 => some [.uint, .uint]
  | "xdg_wm_base", 3 | "xdg_surface", 4 => some [.uint]
  | "xdg_toplevel", 2 | "xdg_toplevel", 3 => some [.string false]
  | "wl_surface", 1 => some [.object true, .int, .int]
  | "wl_surface", 2 => some [.int, .int, .int, .int]
  | "wl_surface", 9 => if version ≥ 4 then some [.int, .int, .int, .int] else none
  | "wl_shm", 0 => some [.newId, .fd, .int]
  | "wl_shm_pool", 0 => some [.newId, .int, .int, .int, .int, .uint]
  | "wp_viewport", 2 => some [.int, .int]
  | "wl_seat", 3 => if version ≥ 5 then some [] else none
  | "wl_pointer", 1 => if version ≥ 3 then some [] else none
  | "wl_keyboard", 0 => if version ≥ 3 then some [] else none
  | "wl_surface", 0 | "wl_surface", 6 | "xdg_wm_base", 0 | "xdg_surface", 0 | "xdg_toplevel", 0
  | "wl_shm_pool", 1 | "wl_buffer", 0 | "wp_viewporter", 0 | "wp_viewport", 0
  | "wp_fractional_scale_manager_v1", 0 | "wp_fractional_scale_v1", 0
  | "wp_cursor_shape_manager_v1", 0 | "wp_cursor_shape_device_v1", 0 => some []
  | _, _ => none

/-- The colour that fills these pixels, if it is one of the two. -/
private def onlyColor (b : ByteArray) (start size : Nat) : Option Bool := Id.run do
  let px (c : Rgba) := [c.b.toNat, c.g.toNat, c.r.toNat, 255]
  let first := [0, 1, 2, 3].map fun i => byte b (start + i)
  let second := first == px colors.2
  if !second && first != px colors.1 then return none
  for i in [start + 4 : start + size] do
    if b[i]? != b[i - 4]? then return none
  return some second

/-- Applies one request. The answers that the model predicts come back as text. -/
private def World.request (w : World) (iface : String) (version self opcode : Nat)
    (args : List Arg) : Except String (World × Option String) := do
  let quiet (w : World) := (w, none)
  let need (id : UInt32) (iface : String) : Except String Unit := do
    unless w.living iface == some id.toNat do throw s!"{id} is not the living {iface}"
  let gone (w : World) := (w.kill self, some s!"{iface}.destroy")
  match iface, opcode, args with
  | "wl_display", 0, [.newId id] => return (← w.create id "wl_callback" 1, some "sync")
  | "wl_display", 1, [.newId id] => return (← w.create id "wl_registry" 1, some "registry")
  | "wl_registry", 0, [.uint name, .dynamicId iface v id] =>
    let some (offer, most) := w.globals.lookup name.toNat | throw s!"binds the unknown global {name}"
    if offer != iface || v.toNat > most then throw s!"binds {offer} {most} as {iface} {v}"
    return (← w.create id iface v.toNat, some s!"bind {name} {iface} {v}")
  | "wl_compositor", 0, [.newId id] => return (← w.create id "wl_surface" version, some "surface")
  | "xdg_wm_base", 2, [.newId id, .object s] =>
    need s "wl_surface"
    return (← w.create id "xdg_surface" version, some "shell")
  | "xdg_surface", 1, [.newId id] => return (← w.create id "xdg_toplevel" version, some "toplevel")
  | "xdg_toplevel", 2, [.string (some s)] => return (w, some s!"title {s}")
  | "xdg_toplevel", 3, [.string (some s)] => return (w, some s!"app {s}")
  | "xdg_wm_base", 3, [.uint n] => return (w, some s!"pong {n}")
  | "xdg_surface", 4, [.uint n] =>
    unless w.serials.contains n.toNat do throw s!"acknowledges {n}, which was not sent"
    -- An answer covers all configures before it.
    return ({ w with serials := (w.serials.dropWhile (· != n.toNat)).drop 1, acked := some n.toNat },
      some s!"ack {n}")
  | "wp_viewporter", 1, [.newId id, .object s] =>
    need s "wl_surface"
    return (← w.create id "wp_viewport" 1, some "viewport")
  | "wp_fractional_scale_manager_v1", 1, [.newId id, .object s] =>
    need s "wl_surface"
    return (← w.create id "wp_fractional_scale_v1" 1, some "fractional")
  | "wl_seat", 0, [.newId id] => return (← w.create id "wl_pointer" version, some "pointer")
  | "wl_seat", 1, [.newId id] => return (← w.create id "wl_keyboard" version, some "keyboard")
  | "wp_viewport", 2, [.int x, .int y] =>
    if x.toInt ≤ 0 || y.toInt ≤ 0 then throw "sets an empty destination"
    return quiet { w with target := some (x.toInt.toNat, y.toInt.toNat) }
  | "wl_shm", 0, [.newId id, .fd _, .int n] =>
    let some pool := w.pools.find? (·.id == id.toNat) | throw "a pool without a file"
    unless pool.memory.size == n.toInt.toNat && n.toInt > 0 do throw "a pool of another size"
    return quiet (← w.create id "wl_shm_pool" 1)
  | "wl_shm_pool", 0, [.newId id, .int offset, .int x, .int y, .int stride, .uint format] =>
    let some pool := w.pools.find? (·.id == self) | throw "a buffer without a pool"
    unless w.argb && format == 0 do throw s!"a buffer of the format {format}"
    unless offset.toInt ≥ 0 && x.toInt > 0 && y.toInt > 0 && stride.toInt == 4 * x.toInt &&
        offset.toInt + stride.toInt * y.toInt ≤ pool.memory.size do throw "a buffer outside its pool"
    let buffer : Buffer := ⟨id.toNat, self, offset.toInt.toNat, (x.toInt.toNat, y.toInt.toNat), false⟩
    if w.buffers.any fun b => b.pool == self && b.offset < buffer.offset + 4 * buffer.size.1 * buffer.size.2
        && buffer.offset < b.offset + 4 * b.size.1 * b.size.2 then throw "buffers overlap"
    return quiet { ← w.create id "wl_buffer" 1 with buffers := buffer :: w.buffers }
  | "wl_buffer", 0, [] =>
    if w.buffers.any fun b => b.id == self && b.busy then throw "destroys a busy buffer"
    return quiet { w.kill self with buffers := w.buffers.filter (·.id != self) }
  | "wl_shm_pool", 1, [] => return quiet (w.kill self)
  | "wl_surface", 1, [.object b, .int 0, .int 0] =>
    let some buffer := w.buffers.find? (·.id == b.toNat) | throw s!"attaches {b}, which is no buffer"
    if buffer.busy then throw "attaches a busy buffer"
    return quiet { w with attached := some buffer.id }
  | "wl_surface", 2, [.int x, .int y, .int a, .int b]
  | "wl_surface", 9, [.int x, .int y, .int a, .int b] =>
    if a.toInt ≤ 0 || b.toInt ≤ 0 then throw "damages nothing"
    return quiet { w with
      damaged := some (opcode == 9, x.toInt, y.toInt, x.toInt + a.toInt, y.toInt + b.toInt) }
  | "wl_surface", 3, [.newId id] =>
    return quiet { ← w.create id "wl_callback" 1 with wantsFrame := some id.toNat }
  | "wl_surface", 6, [] =>
    let some id := w.attached | return (w, some "commit")
    if w.acked.isNone then throw "an image before the first configure"
    if w.waiting.isSome then throw "an image before the last frame was done"
    let some b := w.buffers.find? (·.id == id) | throw "commits a destroyed buffer"
    let some pool := w.pools.find? (·.id == b.pool) | throw "commits a buffer without memory"
    let some second := onlyColor pool.memory b.offset (4 * b.size.1 * b.size.2)
      | throw "an image with wrong pixels"
    let some (buffer, x0, y0, x1, y1) := w.damaged | throw "an image without damage"
    unless w.wantsFrame.isSome do throw "an image without callback"
    let image : Image := ⟨b.size, w.target, second⟩
    let whole := if buffer then b.size else w.target.getD b.size
    if w.shown != some image && (x0 > 0 || y0 > 0 || x1 < whole.1 || y1 < whole.2) then
      throw s!"shows {repr image} after {repr w.shown}, but damages only {(x0, y0, x1, y1)}"
    let left := if backlogFails then w.queue else w.queue.drop (w.queue.length - 1)
    let next :: queue := left | throw s!"shows {repr image}, but nothing has changed"
    unless image == next do throw s!"shows {repr image}, not {repr next}"
    let buffers := w.buffers.map fun x => if x.id == id then { x with busy := true } else x
    return quiet { w with
      buffers, attached := none, damaged := none, waiting := w.wantsFrame, wantsFrame := none
      shown := some image, images := w.images + 1, queue
      replaced := w.replaced + (w.queue.length - left.length) }
  | "wl_surface", 0, [] =>
    if (w.living "xdg_surface").isSome then throw "destroys a surface before its role"
    return gone w
  | "xdg_surface", 0, [] =>
    if (w.living "xdg_toplevel").isSome then throw "destroys an xdg_surface before its role"
    return gone w
  | "xdg_wm_base", 0, [] =>
    if (w.living "xdg_surface").isSome then throw "destroys the shell before its surfaces"
    return gone w
  | "wp_viewport", 0, [] | "wp_fractional_scale_v1", 0, [] =>
    if (w.living "wl_surface").isNone then throw "destroys an extension after its surface"
    return gone w
  | "wp_cursor_shape_manager_v1", 1, [.newId id, .object p] =>
    need p "wl_pointer"
    if w.shaped.any (·.2 == p.toNat) then throw s!"a second device for the shapes of the pointer {p}"
    return ({ ← w.create id shapeDevice version with shaped := (id.toNat, p.toNat) :: w.shaped },
      some "device")
  | "wp_cursor_shape_device_v1", 1, [.uint serial, .uint shape] =>
    if (w.shaped.lookup self).isNone then throw "a shape for a pointer that is gone"
    -- Version 2 adds two values.
    if shape == 0 || shape.toNat > (if version < 2 then 34 else 36) then throw s!"the shape {shape}"
    return ({ w with shapes := w.shapes + 1 }, some s!"shape {serial} {shape}")
  | "wp_cursor_shape_device_v1", 0, [] =>
    return gone { w with shaped := w.shaped.filter (·.1 != self) }
  | "wp_cursor_shape_manager_v1", 0, [] =>
    unless w.shaped.isEmpty do throw "destroys the manager of the shapes before its devices"
    return gone w
  | "wl_pointer", 1, [] =>
    if w.shaped.any (·.2 == self) then throw "destroys a pointer before the device for its shapes"
    return gone w
  | "xdg_toplevel", 0, [] | "wp_viewporter", 0, [] | "wp_fractional_scale_manager_v1", 0, []
  | "wl_seat", 3, [] | "wl_keyboard", 0, [] => return gone w
  | _, _, _ => throw s!"{iface} gets the request {opcode} with odd arguments"

/-! ## Running the client -/

/-- One yield of the backend. -/
private structure Turn where
  display : ByteArray
  operations : Array LeanGtk.Wayland.Operation
  events : List Event
  keys : List KeyEvent
  exit : Bool

/-- Nothing but a part of a message was read, or one without consequences. -/
private def Turn.quiet (t : Turn) : Bool :=
  t.display.isEmpty && t.operations.isEmpty && t.events.isEmpty && t.keys.isEmpty

private structure Live where
  state : S
  readLimit : Nat
  files : List ByteArray := []
  exit : Bool := false

/-- A file of exactly this size, as the host maps it. -/
private def mapped (files : List ByteArray) (n : Nat) : ByteArray :=
  let b := (files.headD ByteArray.empty).extract 0 n
  b ++ fill (n - b.size) 0

private def turnOf (s : S) (o : LeanGtk.Backend.Output KeyEvent Nat) : Except String Turn := do
  if let some e := o.outputs.toList.flatMap (·.errors) |>.head? then
    throw s!"the runtime reports '{e}'"
  unless s.session.display == o.display do throw "the bytes to send differ from the session"
  unless o.display.size ≤ limits.displayReply do throw "too many bytes to send at once"
  return { display := o.display, operations := s.session.operations, events := s.session.events
           keys := o.outputs.toList.flatMap (·.processed), exit := o.exit.isSome }

/-- One input and everything that follows without another one. -/
private def settle (l : Live) (input : HostInput KeyEvent Nat) :
    Except String (Array Turn × Except Error Live) := do
  let mut turns := #[]
  let mut l := l
  let mut next := LeanGtk.Wayland.Backend.step l.state input
  for _ in [:20000] do
    match next with
    | .error e => return (turns, .error e)
    | .ok (s, o) =>
      turns := turns.push (← turnOf s o)
      l := { l with state := s, readLimit := o.readLimit, exit := o.exit.isSome }
      if l.exit then return (turns, .ok l)
      if let some n := s.keymapBytes then
        if o.more || o.readLimit != 0 then throw "goes on without the file of a keymap"
        let file := mapped l.files n
        l := { l with files := l.files.drop 1 }
        if (LeanGtk.Wayland.Backend.keymap s (file.push 0)).isOk then
          throw "takes a keymap of another size"
        next := LeanGtk.Wayland.Backend.keymap s file
      else if o.more then next := LeanGtk.Wayland.Backend.step s .pump
      else return (turns, .ok l)
  throw "the client never waits for input"

/-- Sends bytes, never more at once than the client asks for. `each` gets for every read its size,
what the client did, and whether it waits for more now. -/
private def send {α : Type} (l : Live) (b : ByteArray) (start : α)
    (each : α → Nat → Array Turn → Bool → Except String α) :
    Except String (α × Except Error Live) := do
  let mut seen := start
  let mut l := l
  let mut p := 0
  for _ in [:b.size] do
    if p ≥ b.size || l.exit then break
    if l.readLimit == 0 then throw "the client reads no more"
    let n := min l.readLimit (b.size - p)
    let (turns, r) ← settle l (.display (b.extract p (p + n)))
    seen ← each seen n turns (r matches .ok { exit := false, .. })
    p := p + n
    match r with
    | .error e => return (seen, .error e)
    | .ok next => l := next
  return (seen, .ok l)

/-- Takes over what one yield does: files, writes, requests, then files that go. -/
private def World.turn (w : World) (t : Turn) : Except String (World × List String) := do
  let mut w := w
  for op in t.operations do
    match op with
    | .allocate h size offset =>
      if w.pools.any (·.id == h.id.toNat) then throw "allocates a pool twice"
      if size > 8 * limits.side * limits.side then throw s!"allocates {size} bytes"
      let (_, opcode, _) := Wire.head w.big t.display offset
      unless opcode == 0 && number w.big t.display (offset + 8) 4 == h.id.toNat do
        throw "the file does not go with its request"
      w := { w with pools := ⟨h.id.toNat, fill size 7⟩ :: w.pools }
    | .write h offset pixels =>
      let some pool := w.pools.find? (·.id == h.id.toNat) | throw "writes to no pool"
      let stop := offset + pixels.size
      if stop > pool.memory.size then throw "writes behind the end of a pool"
      if w.buffers.any fun b => b.pool == pool.id && b.busy && offset < b.offset + 4 * b.size.1 * b.size.2
          && b.offset < stop then throw "writes to a busy buffer"
      let memory := pool.memory.extract 0 offset ++ pixels ++ pool.memory.extract stop pool.memory.size
      w := { w with pools := w.pools.map fun x => if x.id == pool.id then { x with memory } else x }
    | .dispose _ => pure ()
    | .receive _ => throw "asks for the text of the clipboard"
  let mut answers := #[]
  let mut p := 0
  for _ in [:t.display.size] do
    if p ≥ t.display.size then break
    let (id, opcode, size) := Wire.head w.big t.display p
    if size < 8 || p + size > t.display.size then throw "sends half a request"
    let some thing := w.things.lookup id | throw s!"a request for the unknown object {id}"
    unless thing.alive do throw s!"a request for the destroyed {thing.iface} {id}"
    let some types := signature thing.iface opcode thing.version
      | throw s!"{thing.iface} {thing.version} gets the request {opcode}"
    let .ok args := Wire.arguments w.big t.display types (p + 8) (p + size)
      | throw s!"{thing.iface} gets the malformed request {opcode}"
    let (next, answer) ← w.request thing.iface thing.version id opcode args
    w := next
    if let some a := answer then answers := answers.push a
    p := p + size
  for op in t.operations do
    if let .dispose h := op then
      if w.living "wl_shm_pool" == some h.id.toNat || w.buffers.any (·.pool == h.id.toNat) then
        throw "unmaps a pool in use"
      w := { w with pools := w.pools.filter (·.id != h.id.toNat) }
  return (w, answers.toList)

/-! ## The model of the client -/

/-- What one message should do. -/
private inductive Fate where
  /-- The events and the answers. -/
  | goes (events : List Event) (answers : List String)
  /-- The window closes. -/
  | exits (events : List Event)
  /-- The session ends with an error. -/
  | dies (why : Refusal)

private abbrev Act := StateT World (Except Refusal)

private def bad {α : Type} : Act α := throw .bad

private def real (e : RawEvent) : Event := ⟨e, false⟩

/-- Lengths have 64 units, `wl_fixed` has 256. The side of the window bounds both signs. -/
private def len (x : Int32) : Len :=
  let most : Int := 64 * limits.side
  ⟨max (-most) (min most (x.toInt.fdiv 4))⟩

private def World.modifiers (w : World) : Modifiers :=
  let (d, l, k) := w.masks
  Keymap.modifiers (d ||| l ||| k)

private def World.pointer (w : World) (a : PointerAction) (p : Point) (time : Option UInt32) : Event :=
  real (.pointer { action := a, position := p, modifiers := w.modifiers, gestureTimeMs := time })

/-- Releases all buttons and leaves, in the name of a pointer that is lost. -/
private def repair : Act (List Event) := do
  let w ← get
  let made (a : PointerAction) : Event := ⟨.pointer { action := a, position := w.last }, true⟩
  set { w with held := [], inside := false }
  return w.held.map (made ∘ .up) ++ if w.inside then [made .leave] else []

private def depart (lost : Bool) : Act (List Event) := do
  let w ← get
  if !w.hover then return []
  let out ← if lost || !w.held.isEmpty then repair
    else if w.inside then pure [real (.pointer { action := .leave, position := w.last })] else pure []
  modify fun w => { w with hover := false, held := [], inside := false, last := ⟨0, 0⟩ }
  return out

private def blur : Act (List Event) := do
  let w ← get
  if !w.focus then return []
  -- The loss of the focus also ends the stream of the pointer.
  let out ← if w.hover then repair else pure []
  modify fun w => { w with focus := false, keys := [], masks := (0, 0, 0), group := 0 }
  return out ++ [real (.window (.focus false))]

/-- An event of the pointer in the window. After a loss of the focus it enters again first. -/
private def over (e : World → List Event × World) : Act (List Event) := do
  let w ← get
  if !w.hover then return []
  let again := if w.inside then [] else [w.pointer .enter w.last none]
  let (out, w) := e { w with inside := true }
  set w
  return again ++ out

/-- The first global of an interface that is new enough. -/
private def World.offer (w : World) (iface : String) (least : Nat := 1) : Option (Nat × Nat) :=
  let all := w.globals.filter fun (_, i, v) => i == iface && v ≥ least
  all.foldl (fun best (n, _, v) => match best with
    | some (m, _) => if n < m then some (n, v) else best
    | none => some (n, v)) none

private def takeSeat : Act (List String) := do
  let w ← get
  if w.seat.isSome then return []
  let some (name, _) := w.offer "wl_seat" 5 | return []
  set { w with seat := some name }
  return [s!"bind {name} wl_seat 5"]

/-- Binds the global for the shapes. A pointer that exists gets its device at once. -/
private def takeShaper : Act (List String) := do
  let w ← get
  if w.shaper.isSome then return []
  let some (name, _) := w.offer shaperName | return []
  set { w with shaper := some name, shapers := w.shapers + 1 }
  return s!"bind {name} {shaperName} 1" ::
    if (w.living "wl_pointer").isSome then ["device"] else []

/-- The devices of the seat change to those in the mask. -/
private def devices (mask : Nat) : Act (List Event × List String) := do
  let w ← get
  let shapes (s : String) : List String := if w.shaper.isSome then [s] else []
  let (e, a, last) ← match mask.testBit 0, (w.living "wl_pointer").isSome with
    | true, false => pure ([], ["pointer"], shapes "device")
    | false, true =>
      pure (← depart true, shapes s!"{shapeDevice}.destroy" ++ ["wl_pointer.destroy"], [])
    | _, _ => pure ([], [], [])
  match mask.testBit 1, (w.living "wl_keyboard").isSome with
  | true, false => return (e, a ++ ["keyboard"] ++ last)
  | false, true =>
    let more ← blur
    modify fun w => { w with keys := [], masks := (0, 0, 0), group := 0, table := none }
    return (e ++ more, a ++ ["wl_keyboard.destroy"] ++ last)
  | _, _ => return (e, a ++ last)

/-- Everything that the client asks for after the first list of globals. -/
private def opening : Act (List String) := do
  let w ← get
  let some (compositor, v) := w.offer "wl_compositor" | throw .unsupported
  let some (shell, _) := w.offer "xdg_wm_base" | throw .unsupported
  let some (shm, _) := w.offer "wl_shm" | throw .unsupported
  let seat ← takeSeat
  let scale := match w.offer "wp_viewporter", w.offer "wp_fractional_scale_manager_v1" with
    | some (a, _), some (b, _) => [s!"bind {a} wp_viewporter 1",
        s!"bind {b} wp_fractional_scale_manager_v1 1", "viewport", "fractional",
        "wp_viewporter.destroy", "wp_fractional_scale_manager_v1.destroy"]
    | _, _ => []
  modify fun w => { w with ready := true, extended := !scale.isEmpty }
  return [s!"bind {compositor} wl_compositor {min v 4}", s!"bind {shell} xdg_wm_base 1",
    s!"bind {shm} wl_shm 1"] ++ seat ++
    ["surface", "shell", "toplevel", "title fuzz", "app org.leangtk.Fuzz", "commit"] ++ scale ++
    (← takeShaper)

private def nameOK (s : String) : Bool :=
  0 < s.length && s.utf8ByteSize ≤ 255 && s.toList.all fun c =>
    ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '_'

/-- The size of an image: the preferred scale if it fits, else one pixel for each unit. -/
private def World.pixels (w : World) : Nat × Nat :=
  let scaled (n : Nat) := (2 * n * w.preferred + 120) / 240
  let (x, y) := (scaled w.size.1, scaled w.size.2)
  if w.extended && 0 < x && x ≤ limits.side && 0 < y && y ≤ limits.side then (x, y) else w.size

/-- The program draws. What waits for the compositor may take as much as two buffers of the largest
size, each of them double. -/
private def draw : Act Unit := do
  let w ← get
  let image : Image := ⟨w.pixels, if w.extended then some w.size else none, w.second⟩
  let queue := w.queue ++ [image]
  if backlogFails && (queue.length > limits.eventQueue ||
      (queue.map fun x => 4 * x.size.1 * x.size.2).sum > 8 * limits.side * limits.side) then bad
  set { w with queue }

private def mapFile (size : Nat) : Act ByteArray := do
  let w ← get
  let file := mapped w.files size
  set { w with files := w.files.drop 1, mappings := file :: w.mappings }
  return file

/-- What a message from this object does. -/
private def react (id : Nat) (thing : Thing) (opcode : Nat)
    (args : List ArgType → Act (List Arg)) : Act (List Event × List String) := do
  let w ← get
  let mine (o : UInt32) : Bool := w.living "wl_surface" == some o.toNat && w.acked.isSome
  let file ← if thing.iface == "wl_keyboard" && opcode == 0 then
      let [.uint format, .fd 0, .uint size] ← args [.uint, .fd, .uint] | bad
      if size.toNat > limits.displayReply then throw (.limit .displayReply)
      pure (some (format, ← mapFile size.toNat))
    else pure none
  match id, opcode with
  | 1, 1 =>
    let [.uint gone] ← args [.uint] | bad
    let some t := w.things.lookup gone.toNat | bad
    if t.alive then bad
    modify fun w => { w with things := w.things.filter (·.1 != gone.toNat) }
    return ([], [])
  | 2, 0 =>
    let [.uint name, .string (some iface), .uint version] ← args [.uint, .string false, .uint] | bad
    if !nameOK iface || iface == "wl_display" || iface == "wl_registry" || version == 0 ||
        (w.globals.lookup name.toNat).isSome then bad
    if (w.globals.map (·.2.1.utf8ByteSize)).sum + iface.utf8ByteSize > limits.displayReply then
      throw (.limit .displayReply)
    modify fun w => { w with globals := (name.toNat, iface, version.toNat) :: w.globals }
    unless w.ready do return ([], [])
    return ([], (← takeSeat) ++ (← takeShaper))
  | 2, 1 =>
    let [.uint name] ← args [.uint] | bad
    if (w.globals.lookup name.toNat).isNone then bad
    modify fun w => { w with globals := w.globals.filter (·.1 != name.toNat) }
    if w.shaper == some name.toNat then
      modify fun w => { w with shaper := none }
      let device := if (w.living "wl_pointer").isSome then [s!"{shapeDevice}.destroy"] else []
      return ([], device ++ [s!"{shaperName}.destroy"] ++ (← takeShaper))
    if w.seat != some name.toNat then return ([], [])
    let (events, answers) ← devices 0
    modify fun w => { w with seat := none }
    return (events, answers ++ ["wl_seat.destroy"] ++ (← takeSeat))
  | 1, _ | 2, _ => bad
  | _, _ => pure ()
  unless thing.alive do return ([], [])
  match thing.iface, opcode with
  | "wl_callback", 0 =>
    let [.uint _] ← args [.uint] | bad
    modify (·.kill id)
    if !w.ready then return ([], ← opening)
    modify fun w => { w with waiting := none }
    return ([], [])
  | "xdg_wm_base", 0 =>
    let [.uint n] ← args [.uint] | bad
    return ([], [s!"pong {n}"])
  | "xdg_toplevel", 0 =>
    let [.int x, .int y, .array states] ← args [.int, .int, .array] | bad
    if x.toInt < 0 || y.toInt < 0 || states.size % 4 != 0 then bad
    if max x.toInt y.toInt > limits.side then throw (.limit .side)
    modify fun w => { w with hint := (x.toInt.toNat, y.toInt.toNat) }
    return ([], [])
  | "xdg_toplevel", 1 =>
    let [] ← args [] | bad
    return ([real (.window .closeRequested)], [])
  | "xdg_surface", 0 =>
    let [.uint n] ← args [.uint] | bad
    if w.acked == some n.toNat then bad
    let (x, y) := w.hint
    let size := (if x == 0 then w.size.1 else x, if y == 0 then w.size.2 else y)
    -- The model counts it as acknowledged when the answer comes.
    set { w with serials := w.serials ++ [n.toNat], size }
    if w.acked.isNone || size != w.size then draw
    return ([], [s!"ack {n}"])
  | "wl_shm", 0 =>
    let [.uint format] ← args [.uint] | bad
    modify fun w => { w with argb := w.argb || format == 0 }
    return ([], [])
  | "wl_buffer", 0 =>
    let [] ← args [] | bad
    unless w.buffers.any fun b => b.id == id && b.busy do bad
    modify fun w => { w with
      buffers := w.buffers.map fun b => if b.id == id then { b with busy := false } else b }
    return ([], [])
  | "wp_fractional_scale_v1", 0 =>
    let [.uint n] ← args [.uint] | bad
    if n == 0 then bad
    set { w with preferred := n.toNat }
    if w.acked.isSome && w.preferred != n.toNat then draw
    return ([], [])
  | "wl_seat", 0 =>
    let [.uint mask] ← args [.uint] | bad
    devices mask.toNat
  | "wl_seat", 1 => discard (args [.string false]); return ([], [])
  | "wl_seat", _ => return ([], [])
  | "wl_pointer", 0 =>
    let [.uint n, .object o, .fixed x, .fixed y] ← args [.uint, .object false, .fixed, .fixed] | bad
    if !mine o then return ([], [])
    if w.hover then bad
    let p : Point := ⟨len x, len y⟩
    set { w with hover := true, inside := true, held := [], last := p
                 aim := { crossing := w.aim.crossing + 1, serial := n.toNat } }
    return ([w.pointer .enter p none], [])
  | "wl_pointer", 1 =>
    let [.uint _, .object o] ← args [.uint, .object false] | bad
    return (← if mine o then depart false else pure [], [])
  | "wl_pointer", 2 =>
    let [.uint time, .fixed x, .fixed y] ← args [.uint, .fixed, .fixed] | bad
    let p : Point := ⟨len x, len y⟩
    return (← over fun w => ([w.pointer .move p (some time)], { w with last := p }), [])
  | "wl_pointer", 3 =>
    let [.uint _, .uint time, .uint code, .uint value] ← args [.uint, .uint, .uint, .uint] | bad
    let some (_, b) := [(0x110, (1 : UInt8)), (0x111, 3), (0x112, 2), (0x113, 8), (0x114, 9)].find?
      (·.1 == code.toNat) | return ([], [])
    if value > 1 then return ([], [])
    let down := value == 1
    return (← over fun w =>
      -- A second press, or a release without a press, is no event.
      if w.held.contains b == down then ([], w) else
        ([w.pointer (if down then .down b else .up b) w.last (some time)],
          { w with held := if down then b :: w.held else w.held.filter (· != b) }), [])
  | "wl_pointer", 4 =>
    let [.uint _, .uint axis, .fixed d] ← args [.uint, .uint, .fixed] | bad
    if axis > 1 then return ([], [])
    let delta : Point := if axis == 0 then ⟨⟨0⟩, len d⟩ else ⟨len d, ⟨0⟩⟩
    return (← over fun w => ([real (.scroll
      { position := w.last, delta, modifiers := w.modifiers, precise := true })], w), [])
  | "wl_pointer", 5 => discard (args []); return ([], [])
  | "wl_pointer", 6 => discard (args [.uint]); return ([], [])
  | "wl_pointer", 7 => discard (args [.uint, .uint]); return ([], [])
  | "wl_pointer", 8 => discard (args [.uint, .int]); return ([], [])
  | "wl_pointer", _ => return ([], [])
  | "wl_keyboard", 0 =>
    let some (format, b) := file | bad
    if format != 1 then
      set { ← get with table := none }
      return ([], [])
    -- The bound of this session is lower than the one of the keymap part.
    match Keymap.judge b with
    | .ok table => set { ← get with table := some table }; return ([], [])
    | .error why => throw why
  | "wl_keyboard", 1 =>
    let [.uint _, .object o, .array pressed] ← args [.uint, .object false, .array] | bad
    if pressed.size % 4 != 0 then bad
    let keys := (List.range (pressed.size / 4)).map fun i => number w.big pressed (4 * i) 4
    if keys.length > limits.eventQueue then throw (.limit .eventQueue)
    if keys.eraseDups.length != keys.length then bad
    if !mine o then return ([], [])
    if w.focus then bad
    set { w with focus := true, keys }
    return ([real (.window (.focus true))], [])
  | "wl_keyboard", 2 =>
    let [.uint _, .object o] ← args [.uint, .object false] | bad
    return (← if mine o then blur else pure [], [])
  | "wl_keyboard", 3 =>
    let [.uint _, .uint _, .uint code, .uint value] ← args [.uint, .uint, .uint, .uint] | bad
    let code := code.toNat
    if !w.focus || value > 1 || w.keys.contains code == (value == 1) then return ([], [])
    let down := value == 1
    if down && w.keys.length ≥ limits.eventQueue then throw (.limit .eventQueue)
    let (d, l, k) := w.masks
    let events := match w.table with
      | some t => Keymap.events t (d ||| l ||| k) w.group code down false
      | none => []
    let flips := down && code == 30 && !events.isEmpty
    set { w with
      keys := if down then code :: w.keys else w.keys.filter (· != code)
      second := w.second != flips }
    -- Every message to the program gives an image, even if it is the same again.
    unless events.isEmpty do draw
    return (events.map real, [])
  | "wl_keyboard", 4 =>
    let [.uint _, .uint d, .uint l, .uint k, .uint g] ← args [.uint, .uint, .uint, .uint, .uint] | bad
    set { w with masks := (d.toNat, l.toNat, k.toNat), group := g.toNat }
    return ([], [])
  | "wl_keyboard", 5 =>
    let [.int rate, .int delay] ← args [.int, .int] | bad
    if rate.toInt < 0 || delay.toInt < 0 then bad
    return ([], [])
  | "wl_keyboard", _ => return ([], [])
  -- No output is ever bound, so a surface cannot enter one.
  | _, _ => bad

/-- The values of the shapes of `shapeAt`, in its order, from the table of the protocol: default,
pointer, text, crosshair, move, wait, help, ew_resize, ns_resize, nw_resize, ne_resize, sw_resize and
se_resize. -/
private def shapeValues : List Nat := [1, 4, 9, 8, 13, 6, 3, 26, 27, 21, 20, 24, 23]

/-- The value of the shape that the program names now. The arrow stands for no answer, and for a
pointer that the program takes to be outside. -/
private def World.shape (w : World) : Nat :=
  match w.known with
  | none => 1
  | some p =>
    let (x, y) := (p.x.units, p.y.units)
    if x < 0 || x ≥ 64 * w.size.1 || y < 64 * 3 || y ≥ 64 * w.size.2 then 1 else
      shapeValues[(x.toNat / 256 + if w.second then 6 else 0) % 13]?.getD 0

/-- What follows for the shape when the client has read a message. While a group of the pointer is
open, the program does not know its events yet, but the serial of a new crossing counts already. The
client says what the compositor has not heard since the pointer entered, and nothing twice. -/
private def World.point (w : World) (grouping : Bool) : World × List String :=
  let w := if grouping then w else { w with known := if w.inside then some w.last else none }
  let shape := if w.hover && w.shaper.isSome then some w.shape else none
  let w := { w with aim.shape := shape }
  match shape with
  | none => (w, [])
  | some x =>
    if w.told == some (w.aim.crossing, x) then (w, []) else
      ({ w with told := some (w.aim.crossing, x) }, [s!"shape {w.aim.serial} {x}"])

/-- What the whole message at the start of `b` should do. -/
private def World.expect (w : World) (b : ByteArray) : World × Fate := Id.run do
  let (id, opcode, size) := Wire.head w.big b 0
  let some thing := w.things.lookup id | return (w, .dies .bad)
  let args (types : List ArgType) : Act (List Arg) := Wire.arguments w.big b types 8 size
  match (react id thing opcode args).run w with
  | .error why =>
    -- The client has mapped the file of a refused keymap, too.
    let mappings := if thing.iface == "wl_keyboard" && opcode == 0 && size == 16 &&
        number w.big b 12 4 ≤ limits.displayReply then
        mapped w.files (number w.big b 12 4) :: w.mappings
      else w.mappings
    return ({ w with mappings }, .dies why)
  | .ok ((events, answers), w) =>
    -- The events of the pointer wait for the end of their group.
    let grouping := thing.iface == "wl_pointer" && thing.alive && opcode != 5
    if grouping && w.grouped + events.length > limits.eventQueue then
      return (w, .dies (.limit .eventQueue))
    let w := { w with grouped := if grouping then w.grouped + events.length else 0 }
    if events.any (·.raw matches .window .closeRequested) then
      return (w, if earlyCloseFails && w.acked.isNone then .dies .bad else .exits events)
    let (w, shape) := w.point grouping
    return (w, .goes events (answers ++ shape))

/-! ## Cases -/

/-- Who speaks. -/
private inductive From where
  | living (iface : String)
  /-- The object with this number among the destroyed ones, the oldest first. -/
  | dead (n : Nat)
  | busyBuffer (n : Nat)
  | id (n : Nat)
  deriving Repr

/-- An argument: a value, or the identifier of a living object. -/
private inductive Piece where
  | plain (x : Arg)
  | living (iface : String)

private instance : Coe Arg Piece := ⟨.plain⟩

/-- One thing that the compositor does. -/
private inductive Deed where
  | event (sender : From) (opcode : Nat) (args : List Piece)
  /-- A keymap of this format in a file of this content. The size may be wrong. -/
  | keymap (format : Nat) (file : ByteArray) (off : Nat)
  | configure (width height : Nat) (states : ByteArray) (fresh : Bool)
  /-- The identifier of a destroyed object is free again. -/
  | deleted (n : Nat)
  /-- The last image is done, and the buffers come back. -/
  | shown (time : Nat)
  /-- The same event many times. -/
  | often (count : Nat) (sender : From) (opcode : Nat) (args : List Piece)
  | noise (b : ByteArray)
  /-- Offers the global for the shapes under this name, if no global has it. -/
  | offers (name version : Nat)
  /-- Takes a global for the shapes back: the one that is bound for 0, else one of all. -/
  | withdraws (n : Nat)
  /-- These bytes, with new files in the queue of descriptors. Kept conversations use only this. -/
  | sent (files : List ByteArray) (b : ByteArray)

private structure Step where
  deed : Deed
  /-- Changed bytes. -/
  edits : List (Nat × Nat) := []

/-- One conversation. -/
structure Case where
  private mk ::
  /-- The byte order of both sides. -/
  big : Bool := false
  /-- From the first byte, not from the first image. -/
  early : Bool := false
  private steps : List Step := []
  /-- The sizes of the reads. -/
  reads : List Nat := []

private def World.speaker (w : World) : From → Option Nat
  | .living iface => w.living iface
  | .dead n =>
    let all := (w.things.filter fun (_, t) => !t.alive).map (·.1)
    all[n % max 1 all.length]?
  | .busyBuffer n =>
    let all := (w.buffers.filter (·.busy)).map (·.id)
    all[n % max 1 all.length]?
  | .id n => some n

private def World.packet (w : World) (sender : From) (opcode : Nat) (args : List Piece) :
    ByteArray :=
  match w.speaker sender with
  | none => ByteArray.empty
  | some id =>
    let args := args.map fun
      | .plain x => x
      | .living iface => .object (UInt32.ofNat ((w.living iface).getD 0x7777))
    Wire.packet w.big id opcode (Wire.bodyOf w.big args)

private def word (n : Nat) : Piece := .plain (.uint (UInt32.ofNat n))
private def whole (n : Int) : Piece := .plain (.int (Int32.ofInt n))
private def fixed (n : Int) : Piece := .plain (.fixed (Int32.ofInt n))

/-- The bytes of a step. Things that cannot happen now give none. -/
private def World.perform (w : World) (s : Step) : World × ByteArray :=
  let (w, b) := match s.deed with
    | .event sender opcode args => (w, w.packet sender opcode args)
    | .keymap format file off =>
      let b := w.packet (.living "wl_keyboard") 0 [word format, word (file.size + off)]
      (if b.isEmpty then w else { w with files := w.files ++ [file] }, b)
    | .configure x y states fresh =>
      let w := if fresh then { w with serial := w.serial + 1 } else w
      (w, w.packet (.living "xdg_toplevel") 0 [whole x, whole y, .plain (.array states)] ++
        w.packet (.living "xdg_surface") 0 [word w.serial])
    | .deleted n => (w, match w.speaker (.dead n) with
      | some id => w.packet (.id 1) 1 [word id]
      | none => ByteArray.empty)
    | .shown time =>
      let done := match w.waiting with
        | some id => w.packet (.id id) 0 [word time]
        | none => ByteArray.empty
      (w, (w.buffers.filter (·.busy)).foldl (fun b x => b ++ w.packet (.id x.id) 0 []) done)
    | .often count sender opcode args =>
      let one := w.packet sender opcode args
      (w, (List.range count).foldl (fun b _ => b ++ one) ByteArray.empty)
    | .noise b => (w, b)
    | .offers name version =>
      (w, if (w.globals.lookup name).isSome then ByteArray.empty else
        w.packet (.id 2) 0 [word name, .plain (.string (some shaperName)), word version])
    | .withdraws n =>
      let all := w.shaper.toList ++ (w.globals.filter (·.2.1 == shaperName)).map (·.1)
      (w, match all[n % max 1 all.length]? with
        | some name => w.packet (.id 2) 1 [word name]
        | none => ByteArray.empty)
    | .sent files b => ({ w with files := w.files ++ files }, b)
  (w, edit b s.edits)

/-! ## Checking -/

/-- How many conversations ended how, and what happened in them. -/
structure Stats where
  /-- Checked conversations. -/
  cases : Nat := 0
  /-- Conversations from the first byte. -/
  early : Nat := 0
  /-- Messages that the client took. -/
  messages : Nat := 0
  /-- Conversations up to the end of the connection. -/
  survived : Nat := 0
  /-- Windows closed by the user. -/
  closed : Nat := 0
  /-- Conversations that ended with a protocol error. -/
  bad : Nat := 0
  /-- Conversations that ended at a limit. -/
  limits : Nat := 0
  /-- Conversations without a global that the client needs. -/
  unsupported : Nat := 0
  /-- Conversations that ended because too many images waited for the compositor. -/
  backlog : Nat := 0
  /-- Real events of the pointer. -/
  pointer : Nat := 0
  /-- Events of the client in the name of a lost pointer. -/
  repairs : Nat := 0
  /-- Keys and texts. -/
  keys : Nat := 0
  /-- Changes of the focus. -/
  focus : Nat := 0
  /-- Answers other than images. -/
  answers : Nat := 0
  /-- Images. -/
  images : Nat := 0
  /-- Images that a newer one replaced before they were shown. -/
  replaced : Nat := 0
  /-- Windows closed before their first configure. -/
  neverShown : Nat := 0
  /-- Keymaps that were taken. -/
  keymaps : Nat := 0
  /-- Identifiers that became free. -/
  deleted : Nat := 0
  /-- Shapes that the client set for the mouse pointer. -/
  shapes : Nat := 0
  /-- Globals for the shapes that the client bound. -/
  shapers : Nat := 0
  /-- Shapes that a device set at once, because the pointer was in the window before it. -/
  lateShapes : Nat := 0
  /-- Globals for the shapes that went while the client used them. -/
  lostShapers : Nat := 0
  /-- Shapes that the largest reads made unnecessary. -/
  skipped : Nat := 0
  deriving Repr

/-- Every outcome was reached. -/
def Stats.covered (s : Stats) (count : Nat) : Bool :=
  s.cases == count && (count < 5000 ||
    (4 * s.survived ≥ count && s.messages ≥ 4 * count && 4 * s.images ≥ count &&
      4 * s.shapers ≥ count && 4 * s.shapes ≥ count &&
      (s.backlog > 0) == backlogFails &&
      [s.early, s.closed, s.bad, s.limits, s.unsupported, s.pointer, s.repairs, s.keys,
        s.focus, s.answers, s.keymaps, s.deleted, s.replaced, s.neverShown,
        s.lateShapes, s.lostShapers, s.skipped].all (0 < ·)))

/-- A client and its compositor. -/
private structure Pair where
  world : World
  live : Live

/-- The conversations that cases start from. -/
structure Prepared where
  private mk ::
  /-- Before the first byte, for both byte orders. -/
  private early : Pair × Pair
  /-- After the first image. -/
  private late : Pair × Pair

private inductive End where
  | open_
  | exited
  | failed (e : Error)
  deriving BEq

private def End.show : End → String
  | .open_ => "waits for input"
  | .exited => "exits"
  | .failed e => s!"fails with '{e}'"

/-- Everything that happened in a run, without the turns. -/
private structure Record where
  events : List Event := []
  keys : List KeyEvent := []
  sent : ByteArray := ByteArray.empty
  /-- Allocations with their place in the stream, writes and disposals. -/
  changes : List (Nat × Nat × Nat × UInt64) := []
  finish : End := .open_
  /-- The objects of the client for the shapes of the pointer. -/
  manager : Option Nat := none
  device : Option Nat := none
  deriving BEq

/-- Takes `set_shape` out of the requests, and gives the serials and values. -/
private def Record.sift (r : Record) (big : Bool) (b : ByteArray) :
    Record × ByteArray × List (Nat × Nat) := Id.run do
  let mut r := r
  let mut shapes := []
  let mut kept := ByteArray.empty
  let mut start := 0
  let mut p := 0
  for _ in [:b.size] do
    if p ≥ b.size then break
    let (id, opcode, size) := Wire.head big b p
    if size < 8 then break
    if id == 2 && opcode == 0 then
      if let .ok [_, .dynamicId iface _ made] :=
          Wire.arguments big b [.uint, .dynamicId] (p + 8) (p + size) then
        if iface == shaperName then r := { r with manager := some made.toNat }
    else if r.device == some id then
      if opcode == 0 then r := { r with device := none }
      else
        shapes := shapes ++ [(Wire.four big b (p + 8), Wire.four big b (p + 12))]
        kept := kept ++ b.extract start p
        start := p + size
    else if r.manager == some id then
      r := if opcode == 0 then { r with manager := none }
        else { r with device := some (Wire.four big b (p + 8)) }
    p := p + size
  return (r, if start == 0 then b else kept ++ b.extract start b.size, shapes)

/-- Also gives the shapes that the client set, which are not part of the record. -/
private def Record.add (r : Record) (big : Bool) (ts : Array Turn) : Record × List (Nat × Nat) :=
  ts.foldl (fun (r, shapes) t =>
    if t.quiet then (r, shapes) else
    let changes := t.operations.toList.map fun
      | .allocate h size offset => (h.id.toNat, r.sent.size + offset, size, 0)
      | .write h offset pixels => (h.id.toNat, offset, pixels.size, hash pixels)
      | .dispose h => (h.id.toNat, 0, 0, 1)
      | .receive offset => (0, r.sent.size + offset, 0, 2)
    let (r, sent, more) := r.sift big t.display
    ({ r with events := r.events ++ t.events, keys := r.keys ++ t.keys
              sent := r.sent ++ sent, changes := r.changes ++ changes }, shapes ++ more)) (r, [])

/-- The client keeps up: with nothing to wait for it shows its current state. -/
private def World.settled (w : World) : Except String Unit := do
  if w.acked.isNone || !w.argb || w.waiting.isSome || (w.buffers.filter (·.busy)).length > 1 then
    return
  if w.shown.isNone then throw "no image after the first configure"
  unless w.queue.isEmpty do throw s!"does not show {repr w.queue}"

/-- Sends the bytes `new`, the end of `b`, and compares what happens with the model. `b` is one
message, or the beginning of one if it is not `complete`. -/
private def Pair.message (p : Pair) (b new : ByteArray) (complete : Bool) (r : Record)
    (stats : Stats) : Except String (Pair × Record × Stats) := do
  let (sender, _, size) := Wire.head p.world.big b 0
  let (w, fate) := if complete then p.world.expect b
    else if b.size < 8 then (p.world, .goes [] [])
    else if sender == 0 then (p.world, .dies .bad)
    else if size < 8 || size % 4 != 0 then (p.world, .dies .bad)
    else if size > limits.displayReply then (p.world, .dies (.limit .displayReply))
    else (p.world, .goes [] [])
  let (turns, next) ← send { p.live with files := p.world.files } new #[] fun all _ turns _ =>
    return all ++ turns
  let mut w := w
  let mut answers := #[]
  for t in turns do
    let (after, more) ← w.turn t
    w := after
    answers := answers ++ more
  let (r, _) := r.add w.big turns
  let events := turns.toList.flatMap (·.events)
  let same (expected : List Event) : Except String Unit := do
    unless events == expected do
      throw s!"expected the events {repr expected}, but got {repr events}"
    let keys (es : List Event) := es.filterMap fun e => match e.raw with
      | .key k => some k
      | _ => none
    unless turns.toList.flatMap (·.keys) == keys expected do throw "the program got other keys"
  let count (f : Event → Bool) := events.countP f
  let stats := { stats with
    messages := stats.messages + if complete then 1 else 0
    pointer := stats.pointer + count fun e => !e.synthetic && (e.raw matches .pointer _ | .scroll _)
    repairs := stats.repairs + count (·.synthetic)
    keys := stats.keys + count (·.raw matches .key _ | .text _)
    focus := stats.focus + count (·.raw matches .window (.focus _))
    answers := stats.answers + answers.size
    deleted := stats.deleted + if complete && sender == 1 && next.isOk then 1 else 0
    images := stats.images + (w.images - p.world.images)
    replaced := stats.replaced + (w.replaced - p.world.replaced)
    shapes := stats.shapes + (w.shapes - p.world.shapes)
    shapers := stats.shapers + (w.shapers - p.world.shapers)
    lateShapes := stats.lateShapes +
      if answers.contains "device" then w.shapes - p.world.shapes else 0
    lostShapers := stats.lostShapers +
      if next.isOk && answers.contains s!"{shaperName}.destroy" then 1 else 0 }
  unless fate matches .goes .. do
    if w.shapes != p.world.shapes then throw "sets a shape at the end of the session"
  match fate, next with
  | .goes expected replies, .ok live =>
    if live.exit then throw "exits without a reason"
    same expected
    unless answers.toList == replies do throw s!"expected the answers {replies}, but got {answers}"
    w.settled
    return (⟨w, live⟩, r, stats)
  | .exits expected, .ok live =>
    unless live.exit do throw "does not close the window"
    same expected
    let left := w.things.filter fun (_, t) => t.alive && !["wl_display", "wl_registry",
      "wl_compositor", "wl_shm", "wl_shm_pool", "wl_buffer", "wl_callback"].contains t.iface
    unless left.isEmpty do throw s!"leaves {left.map (·.2.iface)} behind"
    if (LeanGtk.Wayland.Backend.step live.state .pump).isOk then throw "goes on after the exit"
    return (⟨w, live⟩, { r with finish := .exited },
      { stats with neverShown := stats.neverShown + if w.acked.isNone then 1 else 0 })
  | .dies why, .error e =>
    unless refusal e == why && sound limits.displayReply e do
      throw s!"expected a refusal ({repr why}), but got '{e}'"
    unless events.isEmpty do throw s!"the events {repr events} before the error '{e}'"
    return ({ p with world := w }, { r with finish := .failed (unplaced e) }, stats)
  | .goes .., .error e =>
    throw s!"a good message was refused: '{e}'"
  | .exits _, .error e => throw s!"closing the window fails: '{e}'"
  | .dies why, .ok _ => throw s!"accepted, but expected a refusal ({repr why})"

/-- What the compositor should show for the pointer from a place in the stream on. -/
private abbrev Aims := Array (Nat × Aim)

/-- The whole conversation, message by message. Also gives the bytes that were sent, and every change
of what the compositor should show for the pointer. -/
private def Case.converse (p : Pair) (c : Case) (stats : Stats) :
    Except String (Pair × Record × Stats × ByteArray × Aims) := do
  let mut p := p
  let mut aims := #[]
  let mut r : Record := {}
  let mut stats := stats
  let mut sent := ByteArray.empty
  let mut rest := ByteArray.empty
  for (step, i) in c.steps.zipIdx do
    let (w, b) := p.world.perform step
    p := { p with world := w }
    let mut todo := b
    for _ in [:b.size] do
      if todo.isEmpty || !(r.finish matches .open_) then break
      -- Send up to the end of the message that has begun.
      let joined := rest ++ todo
      let (_, _, size) := Wire.head w.big joined 0
      let wellSized := joined.size ≥ 8 && size ≥ 8 && size % 4 == 0 && size ≤ limits.displayReply &&
        (Wire.head w.big joined 0).1 != 0
      let stop := if joined.size < 8 then joined.size else if wellSized then min size joined.size else 8
      let new := todo.extract 0 (max 1 (stop - rest.size))
      todo := todo.extract new.size todo.size
      sent := sent ++ new
      let whole := rest ++ new
      let complete := wellSized && whole.size == size
      -- The client has the beginning already, so only the new bytes go out.
      let (next, r', s) ← match p.message whole new complete r stats with
        | .ok x => pure x
        | .error e => throw s!"step {i}, byte {sent.size - new.size}: {e}"
      if next.world.aim != p.world.aim then aims := aims.push (sent.size, next.world.aim)
      p := next
      r := r'
      stats := s
      rest := if complete then ByteArray.empty else whole
    unless r.finish matches .open_ do break
  return (p, r, stats, sent, aims)

/-- The clock moves on, but nothing has happened. -/
private def idle (l : Live) : Except String Unit := do
  match ← settle l (.clock 1000000000) with
  | (_, .error e) => throw s!"the clock gives '{e}'"
  | (turns, .ok l) =>
    if l.exit then throw "exits without a reason"
    unless turns.all fun t => t.display.isEmpty && t.operations.isEmpty && t.events.isEmpty do
      throw "an idle client has something to say"

/-- The end of the connection, which every open session must survive. -/
private def hangUp (l : Live) (big : Bool) (r : Record) : Except String Record := do
  match ← settle l (.native (.window .disconnected)) with
  | (_, .error e) => throw s!"the end of the connection gives '{e}'"
  | (turns, .ok l) =>
    unless l.exit do throw "goes on without a connection"
    let (r, shapes) := r.add big turns
    unless shapes.isEmpty do throw "sets a shape without a connection"
    return { r with finish := .exited }

/-- A run without the model. -/
private structure Replay where
  record : Record := {}
  /-- The place in the stream. -/
  place : Nat := 0
  /-- The next change of the aim. -/
  next : Nat := 0
  aim : Aim
  /-- As in `World`. -/
  told : Option (Nat × Nat)
  /-- How many shapes the client set. -/
  shapes : Nat := 0

private def Replay.settled (s : Replay) : Bool :=
  s.aim.shape.all fun x => s.told == some (s.aim.crossing, x)

/-- One read. If the client then waits, it has set the shape that the compositor should show at this
place and has not heard yet since the pointer entered. Else it has set none. -/
private def Replay.read (big : Bool) (aims : Aims) (s : Replay) (size : Nat) (turns : Array Turn)
    (rests : Bool) : Except String Replay := do
  let place := s.place + size
  -- Most reads of single bytes end within a message, and nothing is missing then.
  if turns.all (·.quiet) && (aims[s.next]?.all fun (start, _) => place < start) && s.settled then
    return { s with place }
  let mut next := s.next
  let mut aim := s.aim
  for _ in [s.next : aims.size] do
    let some (start, new) := aims[next]? | break
    if start > place then break
    aim := new
    next := next + 1
  let (record, shapes) := s.record.add big turns
  let missing := if rests && !{ s with aim }.settled then aim.shape else none
  unless shapes == (missing.map (aim.serial, ·)).toList do
    throw s!"at byte {place} it sets the shapes {shapes}, but the model has {repr aim} after {s.told}"
  return { record, place, next, aim, told := (missing.map (aim.crossing, ·)) <|> s.told
           shapes := s.shapes + shapes.length }

/-- The same bytes in these reads. Also gives the number of shapes that the client set. -/
private def replay (p : Pair) (l : Live) (parts : List ByteArray) (aims : Aims) :
    Except String (Record × Nat) := do
  let mut l := l
  let mut s : Replay := { aim := p.world.aim, told := p.world.told }
  for part in parts do
    let (more, next) ← send l part s (Replay.read p.world.big aims)
    s := more
    match next with
    | .error e => return ({ s.record with finish := .failed (unplaced e) }, s.shapes)
    | .ok next => l := next
    if l.exit then return ({ s.record with finish := .exited }, s.shapes)
  return (← hangUp l p.world.big s.record, s.shapes)

private def Case.start (c : Case) (from_ : Prepared) : Pair :=
  let two := if c.early then from_.early else from_.late
  if c.big then two.2 else two.1

/-- Checks one conversation against everything the module doc lists. -/
def Case.check (from_ : Prepared) (c : Case) (stats : Stats) : Except String Stats := do
  let p := c.start from_
  let before := stats.shapes
  let (q, r, stats, sent, aims) ← c.converse p stats
  let whole ← if r.finish matches .open_ then idle q.live; hangUp q.live c.big r else pure r
  let shapes := stats.shapes - before
  let mut fewest := shapes
  let live := { p.live with files := q.world.mappings.reverse }
  let single := (List.range sent.size).map fun i => sent.extract i (i + 1)
  for (name, parts) in [("in one piece", [sent]), ("in pieces", pieces sent c.reads),
      ("byte by byte", single)] do
    let (o, count) ← match replay p live parts aims with
      | .ok o => pure o
      | .error e => throw s!"{name}: {e}"
    unless o.finish == whole.finish do
      throw s!"{name}: {o.finish.show}, but message by message it {whole.finish.show}"
    unless o.events == whole.events do
      throw s!"{name}: other events, {repr o.events}, not {repr whole.events}"
    unless o == whole do throw s!"{name}: other keys, requests or writes"
    fewest := min fewest count
  let stats := { stats with
    cases := stats.cases + 1
    early := stats.early + if c.early then 1 else 0
    skipped := stats.skipped + (shapes - fewest)
    keymaps := stats.keymaps + if q.world.table.isSome && !q.world.mappings.isEmpty then 1 else 0 }
  return match r.finish with
    | .open_ => { stats with survived := stats.survived + 1 }
    | .exited => { stats with closed := stats.closed + 1 }
    | .failed e => match refusal e with
      | .unsupported => { stats with unsupported := stats.unsupported + 1 }
      | .limit _ => { stats with limits := stats.limits + 1 }
      | .bad =>
        if (toString e).endsWith "frame backlog" then { stats with backlog := stats.backlog + 1 }
        else { stats with bad := stats.bad + 1 }

/-- The bytes that the compositor sends, as far as the client follows. -/
def Case.bytes (from_ : Prepared) (c : Case) : ByteArray :=
  match c.converse (c.start from_) {} with
  | .ok (_, _, _, sent, _) => sent
  | .error _ =>
    -- The shortest conversation that fails is told by its steps.
    let good := (List.range c.steps.length).findSome? fun k =>
      match { c with steps := c.steps.take (c.steps.length - 1 - k) }.converse (c.start from_) {} with
      | .ok (p, _, _, sent, _) =>
        some (sent ++ ((c.steps[c.steps.length - 1 - k]?.map (p.world.perform · |>.2)).getD
          ByteArray.empty))
      | .error _ => none
    good.getD ByteArray.empty

/-! ## Keeping -/

/-- The same conversation as plain bytes: nothing in it depends on the generator any more. It stops
where the client has left. -/
def Case.plain (from_ : Prepared) (c : Case) : Case := Id.run do
  let mut steps := #[]
  for (step, k) in c.steps.zipIdx do
    let .ok (p, r, _) := { c with steps := c.steps.take k }.converse (c.start from_) {} | break
    unless r.finish matches .open_ do break
    let (w, b) := p.world.perform step
    steps := steps.push ⟨.sent (w.files.drop p.world.files.length) b, []⟩
  return { c with steps := steps.toList }

/-- Blocks for a file: for every step the number of its files, the files and the bytes. None if the
conversation is not plain. -/
def Case.blocks (c : Case) : Option (List ByteArray) :=
  c.steps.foldlM (fun out s => match s with
    | ⟨.sent files b, []⟩ => some (out ++ [put false 4 files.length] ++ files ++ [b])
    | _ => none) []

/-- The conversation of these blocks. -/
def Case.ofBlocks (big early : Bool) (reads : List Nat) (blocks : List ByteArray) : Option Case :=
  let rec go : Nat → List ByteArray → List Step → Option (List Step)
    | _, [], steps => some steps.reverse
    | 0, _, _ => none
    | fuel + 1, count :: rest, steps => do
      let n := number false count 0 4
      guard (count.size == 4 && n < rest.length)
      let b ← rest[n]?
      go fuel (rest.drop (n + 1)) (⟨.sent (rest.take n) b, []⟩ :: steps)
  return { big, early, reads, steps := ← go blocks.length blocks [] }

/-! ## Generating -/

private def event (iface : String) (opcode : Nat) (args : List Piece := []) : Step :=
  ⟨.event (.living iface) opcode args, []⟩

private def announce (name : Nat) (iface : String) (version : Nat) : Step :=
  event "wl_registry" 0 [word name, .plain (.string (some iface)), word version]

private def globals : List (String × Nat) :=
  [("wl_compositor", 6), ("xdg_wm_base", 6), ("wl_shm", 2), ("wl_seat", 9), ("wp_viewporter", 1),
   ("wp_fractional_scale_manager_v1", 1), ("wl_output", 4)]

private def firstDone : Step := event "wl_callback" 0 [word 0]

/-- A keymap in which the key 30 is a letter. -/
private def goodKeymap : ByteArray :=
  "xkb_keymap { xkb_keycodes { <AC01>=38; <AC02>=39; <AB01>=52; <SPCE>=65; <KP7>=79; <LEFT>=113; };
    xkb_symbols { key <AC01> {[a,A]}; key <AC02> {[s,S,ssharp,section]}; key <AB01> {[z,Z]};
      key <SPCE> {[space]}; key <KP7> {[KP_Home,KP_7]}; key <LEFT> {[Left]}; }; };".toUTF8.push 0

private def opened : List Step :=
  globals.zipIdx.map (fun ((iface, v), i) => announce (i + 1) iface v) ++
    [firstDone, event "wl_shm" 0 [word 0], event "wl_seat" 0 [word 3],
      ⟨.keymap 1 goodKeymap 0, []⟩, ⟨.configure 0 0 ByteArray.empty true, []⟩]

private def someInt : Gen Int := do
  Gen.oneOf (Gen.intRange (-300) 8000) [pick 0 [1, -1, 3, -5, 2147483647, -2147483648, 32768, -32769]]

private def someTime : Gen Piece := return word ((← Gen.uint64).toUInt32.toNat)

private def surface : Piece := .living "wl_surface"

private def someKey : Gen Nat := pick 30 [30, 30, 31, 44, 57, 71, 105, 1, 700, 0xffffffff]

private def button (code value : Nat) : Gen Step := do
  return event "wl_pointer" 3 [word 7, ← someTime, word code, word value]

private def key (code value : Nat) : Gen Step := do
  return event "wl_keyboard" 3 [word 8, ← someTime, word code, word value]

private def enter : Gen Step := do
  let serial ← if ← Gen.bool then pure (word 1) else someTime
  return event "wl_pointer" 0 [serial, surface, fixed (← someInt), fixed (← someInt)]

private def motion : Gen Step := do
  return event "wl_pointer" 2 [← someTime, fixed (← someInt), fixed (← someInt)]

private def endOfGroup : Step := event "wl_pointer" 5

private def words (big : Bool) (xs : List Nat) : ByteArray :=
  xs.foldl (fun b x => b ++ put big 4 x) ByteArray.empty

private def focusIn (big : Bool) : Gen Step := do
  let keys ← pick [] [[30], [30, 31], [29, 42, 56], [30, 30], List.range 128, List.range 129]
  let bytes := words big (← if ← oneIn 2 then pure [] else pure keys)
  let bytes ← if ← oneIn 25 then pure (bytes.push 0) else pure bytes
  return event "wl_keyboard" 1 [word 2, surface, .plain (.array bytes)]

private def focusOut : Step := event "wl_keyboard" 2 [word 3, surface]

private def configure (big : Bool) : Gen Step := do
  let size := Gen.oneOf (Gen.natRange 1 40) [pick 0 [0, 24, 16, 32]]
  let (x, y) ← if ← oneIn 25 then pick (129, 9) [(9, 129), (128, 2), (2 ^ 31, 9), (9, 2 ^ 32 - 1)]
    else Gen.pair size size
  let states ← pick [] [[4], [1, 4], [2], [3, 4], [9, 0]]
  let fresh ← if ← oneIn 25 then pure false else pure true
  return ⟨.configure x y (words big states) fresh, []⟩

private def shown : Gen Step := return ⟨.shown (← Gen.nat 99999), []⟩

private def someFile : Gen ByteArray := do
  if ← Gen.bool then return goodKeymap
  let b := (← Keymap.gen).bytes
  return if b.size > 5000 then goodKeymap else b

private def leave : Step := event "wl_pointer" 1 [word 9, surface]

/-- Offers the global for the shapes. -/
private def offered : Gen Step := do
  return ⟨.offers (← pick 60 [61, 62, 0, 2 ^ 32 - 1]) (← pick 1 [2, 2, 1, 3, 2 ^ 32 - 1]), []⟩

private def withdrawn : Gen Step := return ⟨.withdraws (← pick 0 [0, 1, 2]), []⟩

/-- Something that a compositor may do, in one to a few steps. -/
private def someDeed (big : Bool) : Gen (List Step) := do
  match ← Gen.nat 27 with
  | 0 => return [← enter, endOfGroup]
  | 1 =>
    let code ← pick 0x110 [0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0]
    return [← enter, ← button code 1, ← motion, endOfGroup, ← button code 0, endOfGroup]
  | 2 => return [← motion, endOfGroup]
  | 3 => return [← button (← pick 0x110 [0x111, 0x112]) (← pick 1 [0, 1, 0, 2]), endOfGroup]
  | 4 =>
    let axis := event "wl_pointer" 4 [← someTime, word (← pick 0 [1, 0, 1, 2]), fixed (← someInt)]
    let extra ← pick [] [[event "wl_pointer" 6 [word 0], event "wl_pointer" 8 [word 0, whole 1]],
      [event "wl_pointer" 7 [word 5, word 0]]]
    return [axis] ++ extra ++ [endOfGroup]
  | 5 => return [leave, endOfGroup]
  | 6 | 7 =>
    let code ← someKey
    return [← focusIn big, ← key code 1, ← shown, ← key code 0]
  | 8 | 9 =>
    let code ← someKey
    let steps := [← key code 1, ← key code (← pick 0 [1, 2])]
    return if ← Gen.bool then steps else steps.take 1
  | 10 => return [focusOut]
  | 11 =>
    let mask := pick 0 [1, 2, 4, 8, 16, 64, 128]
    return [event "wl_keyboard" 4 [word 1, word (← mask), word (← mask), word (← mask),
      word (if ← oneIn 5 then 1 else 0)]]
  | 12 =>
    let off ← if ← oneIn 9 then pick 1 [5000, 2 ^ 32 - 1, 262145] else pure 0
    return [⟨.keymap (← pick 1 [1, 1, 1, 0]) (← someFile) off, []⟩]
  | 13 => return [event "wl_seat" 0 [word (← pick 3 [0, 1, 2, 7])]]
  | 14 | 15 | 16 =>
    let resize ← configure big
    let steps := [resize, ← shown]
    return if ← Gen.bool then steps else steps.take 1
  | 17 =>
    if ← Gen.bool then return [← shown]
    -- Large images one after the other, more than the client may keep.
    let sizes ← Gen.vector (← Gen.natRange 2 9) (Gen.pair (Gen.natRange 90 128) (Gen.natRange 90 128))
    return sizes.map fun (x, y) => ⟨.configure x y ByteArray.empty true, []⟩
  | 18 => return [event "xdg_wm_base" 0 [word (← Gen.nat 999)]]
  | 19 => return [event "wp_fractional_scale_v1" 0 [word (← pick 120 [180, 240, 60, 150, 100, 131, 1, 640, 2 ^ 32 - 1])]]
  | 20 => return [⟨.deleted (← Gen.nat 9), []⟩, ⟨.deleted (← Gen.nat 9), []⟩]
  | 21 =>
    let name ← Gen.natRange 4 9
    let (iface, v) ← pick ("wl_seat", 9) [("wl_seat", 5), ("wl_seat", 4), ("wl_output", 4), ("zwp_x_v1", 1)]
    return [event "wl_registry" 1 [word 4], announce (if name < 8 then 4 else name) iface v,
      event "wl_seat" 0 [word 3]]
  | 22 =>
    -- For something that is gone, or that says this only once.
    return [⟨.event (.dead (← Gen.nat 9)) (← Gen.nat 3) [word 1], []⟩]
  | 23 =>
    -- The pointer crosses places with different shapes.
    let steps := [leave, ← enter, endOfGroup, ← motion]
    return if ← Gen.bool then steps ++ [endOfGroup] else steps
  | 24 =>
    -- The shape changes, but the pointer rests.
    return [leave, ← enter, endOfGroup, focusOut, ← focusIn big, ← key 30 1]
  | 25 => return [← offered]
  | 26 =>
    let steps := [← offered, ← withdrawn]
    return if ← Gen.bool then steps else steps.reverse
  | _ => return [event "wl_seat" 1 [.plain (.string (some "seat0"))],
      event "wl_keyboard" 5 [whole 25, whole 600], event "wl_shm" 0 [word (← Gen.nat 2)]]

private def interfaces : List String :=
  ["wl_display", "wl_registry", "wl_compositor", "xdg_wm_base", "wl_shm", "wl_seat", "wl_surface",
   "xdg_surface", "xdg_toplevel", "wl_pointer", "wl_keyboard", "wp_viewport",
   "wp_fractional_scale_v1", "wl_shm_pool", "wl_buffer", "wl_callback",
   "wp_cursor_shape_manager_v1", "wp_cursor_shape_device_v1"]

/-- Something that a compositor must not do, or that ends the conversation. -/
private def someHarm : Gen Step := do
  match ← Gen.nat 14 with
  | 0 => return event (← pick "wl_seat" interfaces) (← Gen.nat 9) []
  | 1 | 2 =>
    let args ← Gen.vector (← Gen.nat 4) (return word (← pick 0 [1, 2, 3, 9, 0xffffffff]))
    return event (← pick "wl_seat" interfaces) (← Gen.nat 9) args
  | 3 => return ⟨.event (.id (← pick 0 [99, 0xff000000, 0xffffffff])) 0 [], []⟩
  | 4 => return event "xdg_toplevel" 1
  | 5 => return event "wl_display" 0 [.living "wl_surface", word 3, .plain (.string (some "no"))]
  | 6 => return event "wl_display" 1 [.living (← pick "wl_surface" interfaces)]
  | 7 =>
    let name ← pick "" ["wl_display", "wl_registry", "a b", "ä", "a-b", "wl_output",
      String.ofList (List.replicate 255 'a'), String.ofList (List.replicate 256 'a')]
    return announce (← pick 3 [50, 51, 52]) name (← pick 1 [1, 1, 0])
  | 8 => return event "wl_registry" 1 [word (← pick 77 [1, 2, 3, 4, 5])]
  | 9 => return event "wl_keyboard" 5 [whole (← pick (-1) [0]), whole (← pick (-1) [0])]
  | 10 => return ⟨.event (.busyBuffer 0) (← Gen.nat 1) [], []⟩
  | 11 =>
    -- As many events in one group as the queue holds, or one more.
    return ⟨.often (← Gen.natRange 126 130) (.living "wl_pointer") 2 [word 1, fixed 5, fixed 6], []⟩
  | 12 =>
    return ⟨.noise (← noise (← Gen.natRange 1 24)), []⟩
  | 13 => return event "wp_fractional_scale_v1" 0 [word 0]
  | _ =>
    let states ← noise (← Gen.nat 9)
    return event "xdg_toplevel" 0 [whole (← pick 5 [-1]), whole (← pick 5 [-1]), .plain (.array states)]

/-- The announcements at the beginning, mostly complete. -/
private def someOpening (big : Bool) : Gen (List Step) := do
  let mut out := #[]
  for ((iface, v), i) in globals.zipIdx do
    if ← oneIn 25 then continue
    let v ← if ← oneIn 6 then Gen.natRange 1 v else pure v
    out := out.push (announce (← pick (i + 1) [i + 11, 30 - i]) iface v)
  if ← oneIn 6 then out := out.push (announce 40 "wl_seat" 7)
  if ← oneIn 6 then
    -- The names of all globals share one bound.
    let long := String.ofList (List.replicate 250 'a')
    let count ← Gen.natRange 14 17
    out := out ++ ((List.range count).map fun i => announce (100 + i) long 1).toArray
  let early ← if ← oneIn 6 then pure [event "wl_shm" 0 [word 0]] else pure []
  -- The window may also close before it was ever shown.
  let close ← if ← oneIn 25 then pure [event "xdg_toplevel" 1] else pure []
  let shapes ← if ← Gen.bool then pure [← offered] else pure []
  return out.toList ++ shapes ++ early ++ [firstDone] ++ close ++
    [event "wl_shm" 0 [word (if ← oneIn 9 then 1 else 0)], event "wl_seat" 0 [word 3], ⟨.keymap 1 goodKeymap 0, []⟩, ← configure big]

/-- A random conversation. -/
def gen : Gen Case := do
  let big ← Gen.bool
  let early ← oneIn 8
  let first ← if early then someOpening big else if ← oneIn 3 then pure [] else pure [← offered]
  let deeds ← Gen.vector (← Gen.natRange 1 9) (someDeed big)
  let mut steps := first ++ deeds.flatten
  if ← oneIn 3 then
    let i ← Gen.nat steps.length
    let harm ← if ← Gen.bool then someHarm else do
      -- A good message with changed bytes.
      let s := (← someDeed big).headD endOfGroup
      pure { s with edits := ← someEdits 32 }
    steps := steps.take i ++ [harm] ++ steps.drop i
  return { big, early, steps, reads := ← someCuts }

/-- Simpler cases: with fewer steps, reads and less damage. -/
def Case.shrink (c : Case) : List Case :=
  (if c.big then [{ c with big := false }] else []) ++
    (shrinkList (fun s => (shrinkList (fun _ => []) s.edits).map ({ s with edits := · })) c.steps).map
      ({ c with steps := · }) ++
    (shrinkList (fun _ => []) c.reads).map ({ c with reads := · })

/-- Starts the client in both byte orders and leads it to its first image. -/
def prepare (face : Face limits) : Except String Prepared := do
  let start (big : Bool) : Except String (Pair × Pair) := do
    let cfg : LeanGtk.Wayland.Backend.Config KeyEvent limits :=
      { fonts := .single face, width := firstSize.1, height := firstSize.2, title := "fuzz"
        appId := "org.leangtk.Fuzz", endian := Wire.endian big, controlMotion := false }
    let (state, out) ← match LeanGtk.Wayland.Backend.start program cfg with
      | .ok x => pure x
      | .error e => throw s!"the client does not start: '{e}'"
    let (world, answers) ← ({ big } : World).turn (← turnOf state out)
    unless answers == ["registry", "sync"] do throw s!"the client starts with {answers}"
    let early : Pair := ⟨world, { state, readLimit := out.readLimit }⟩
    let (late, r, _) ← { big, early := true, steps := opened : Case }.converse early {}
    unless (r.finish matches .open_) && late.world.images == 1 && late.world.table.isSome do
      throw "the client does not open its window"
    return (early, { late with world := { late.world with mappings := [] } })
  let little ← start false
  let big ← start true
  return ⟨(little.1, big.1), (little.2, big.2)⟩

end Tests.Fuzz.Wayland.Session
