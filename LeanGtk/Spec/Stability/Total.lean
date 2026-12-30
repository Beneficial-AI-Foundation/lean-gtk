import LeanGtk.Backend.X11.SourceHistory
import LeanGtk.Spec.Correctness.LateEffects
import LeanGtk.Spec.Stability.AppKeptBounds
import LeanGtk.Spec.Stability.AudioKeptBounds
import LeanGtk.Spec.Stability.PulseClient
import LeanGtk.Spec.Stability.ListBounds
import LeanGtk.Spec.Stability.PulseLoop
import LeanGtk.Spec.Stability.ServiceKeptBounds
import LeanGtk.Spec.Stability.TextKeptBounds
import LeanGtk.Spec.Stability.X11KeptBounds

/-! # Everything that a program keeps, added up (Plan.md §4.1 S-4, S-6, S-7, review/PLAN.md §7b)

The other groups bound one part each. Here the parts are listed with a name and a size, taken from the state
itself, and their sum is at most a number that depends only on the limits. For each list of parts there is
a second list with the same names and the bounds: `windowParts` and `windowMost`, and so on. The sum has
one value for each unit (`Quantity`), because a record, a node and a byte cannot be added.

The rule of the count is one for each reference. An object that two parts refer to is counted twice, so a sum can be
more than what is kept and never less. The places where this happens are in `docs/resource-bounds.md`.

These sums are not the size of the process. A record or a node is a Lean object of some size, and the allocator, the
stack, the code, mapped libraries and the buffers of the system are not here. Neither is what has no size that
can be measured or no statement: the document lists it. -/

namespace LeanGtk.Spec
namespace Total

/-! ## Parts and their sum -/

/-- What one unit of a part is. -/
inductive Quantity where
  /-- An entry of a list or table: a message, a command, a window, a descriptor, a level of a key. -/
  | records
  /-- A node of a tree or a command of a drawing. -/
  | nodes
  /-- The record of one glyph in a paragraph. -/
  | glyphs
  /-- A byte of text, of a request or of a message of a protocol. -/
  | bytes
  /-- A byte of a picture. A pixel has four. -/
  | pixels
  deriving DecidableEq, Repr

/-- One quantity that is kept between two turns. -/
structure Part where
  /-- The unit. -/
  unit : Quantity
  /-- What it is, as in `docs/resource-bounds.md`. -/
  name : String
  /-- How much of it there is. -/
  size : Nat
  deriving DecidableEq, Repr

/-- The sum of the parts with this unit. -/
def total (unit : Quantity) (parts : List Part) : Nat :=
  (parts.map fun p => if p.unit = unit then p.size else 0).sum

/-- The same parts `n` times. -/
def times (n : Nat) (parts : List Part) : List Part := parts.map fun p => {p with size := n * p.size}

/-- In every unit the parts have at most the sum of the others. -/
def AtMost (parts most : List Part) : Prop := ∀ unit, total unit parts ≤ total unit most

/-- Bytes of a full surface with the largest side. -/
def fullSurface (lim : Limits) : Nat := 4 * (lim.side * lim.side)

/-! ## One window -/

/-- What one window keeps: its queue and tables, its trees and drawings, its text and its pictures. The host of a
single window has one, and a set of windows has one for each. -/
def windowParts {σ μ : Type} {lim : Limits} (s : Runtime.State σ μ lim) : List Part :=
  [⟨.records,"messages in the queue",s.host.queue.items.size⟩,
   ⟨.records,"timers",s.host.commands.timers.entries.length⟩,
   ⟨.records,"tasks without a result",s.host.commands.jobs.length⟩,
   ⟨.records,"effects without an answer",s.host.commands.effects.length⟩,
   ⟨.records,"user activations",s.host.route.activation.size⟩,
   ⟨.records,"subscriptions",Sub.total s.subscriptions⟩,
   ⟨.records,"tracks of transitions",s.transitions.incoming.size + s.transitions.ghosts.size⟩,
   ⟨.records,"targets of animations",(s.animation.targets.map (·.entries.length)).getD 0⟩,
   ⟨.records,"tracks of animations",s.animation.tracks.length⟩,
   ⟨.records,"targets of controls",s.animation.controls.targets.length⟩,
   ⟨.records,"controls that move",s.animation.controls.live.length⟩,
   ⟨.records,"scroll views that move",s.animation.scroll.tracks.length⟩,
   ⟨.records,"corrected scroll positions",s.scrollFix.length⟩,
   ⟨.records,"drawn layers",((s.front.map Runtime.Cache.layerCache).getD []).length⟩,
   ⟨.nodes,"tree for the next view",(s.tree.map Nested.nodes).getD 0⟩,
   ⟨.nodes,"tree on the screen",(s.host.route.root.map Nested.nodes).getD 0⟩,
   ⟨.nodes,"drawing on the screen",(s.front.map (·.displayList.nodes)).getD 0⟩,
   ⟨.nodes,"paint of the views",((s.front.bind Runtime.Cache.capture).map (Nested.nodes ·.painted.root)).getD 0⟩,
   ⟨.nodes,"drawing of the views",((s.front.bind Runtime.Cache.capture).map (·.painted.displayList.nodes)).getD 0⟩,
   ⟨.nodes,"departed drawings",(s.transitions.ghosts.toList.map (·.drawing.nodes)).sum⟩,
   ⟨.glyphs,"paragraphs on the screen",(s.host.route.root.map glyphRecords).getD 0⟩,
   ⟨.bytes,"editors",stringBytes (fieldStrings s.host.route)⟩,
   ⟨.pixels,"picture on the screen",(s.front.map (·.surface.bytes.size)).getD 0⟩,
   ⟨.pixels,"pictures of the layers",Layers.bytes ((s.front.map Runtime.Cache.layerCache).getD [])⟩]

/-- The bounds of `windowParts`, in the same order. -/
def windowMost (lim : Limits) : List Part :=
  [⟨.records,"messages in the queue",lim.eventQueue⟩,
   ⟨.records,"timers",lim.eventQueue⟩,
   ⟨.records,"tasks without a result",lim.eventQueue⟩,
   ⟨.records,"effects without an answer",lim.eventQueue⟩,
   ⟨.records,"user activations",lim.activations⟩,
   ⟨.records,"subscriptions",lim.nodes⟩,
   ⟨.records,"tracks of transitions",lim.nodes⟩,
   ⟨.records,"targets of animations",lim.nodes⟩,
   ⟨.records,"tracks of animations",lim.nodes⟩,
   ⟨.records,"targets of controls",lim.nodes⟩,
   ⟨.records,"controls that move",lim.nodes⟩,
   ⟨.records,"scroll views that move",lim.nodes⟩,
   ⟨.records,"corrected scroll positions",lim.nodes⟩,
   ⟨.records,"drawn layers",lim.nodes⟩,
   ⟨.nodes,"tree for the next view",lim.nodes⟩,
   ⟨.nodes,"tree on the screen",lim.nodes⟩,
   ⟨.nodes,"drawing on the screen",lim.nodes⟩,
   ⟨.nodes,"paint of the views",lim.nodes⟩,
   ⟨.nodes,"drawing of the views",lim.nodes⟩,
   ⟨.nodes,"departed drawings",lim.nodes⟩,
   ⟨.glyphs,"paragraphs on the screen",lim.nodes * lim.paragraphBytes⟩,
   ⟨.bytes,"editors",(lim.nodes + 1) * ((2 * lim.undo + 3) * lim.paragraphBytes)⟩,
   ⟨.pixels,"picture on the screen",fullSurface lim⟩,
   ⟨.pixels,"pictures of the layers",fullSurface lim⟩]

/-! ## A set of windows -/

/-- What a set of windows keeps for all of them together. The application has timers and tables of its own beside those
of its windows. -/
def sharedParts {σ μ ε ρ : Type} {lim : Limits} (m : Windows.Machine σ μ ε ρ lim) : List Part :=
  [⟨.records,"window states",m.state.windows.size⟩,
   ⟨.records,"declared windows",m.state.declared.windows.length⟩,
   ⟨.records,"windows in order",m.state.roster.order.length⟩,
   ⟨.records,"turns that wait",m.todo.length⟩,
   ⟨.records,"new windows",m.added.length⟩,
   ⟨.records,"windows to open again",m.reopen.length⟩,
   ⟨.records,"pointer shapes",m.pointed.length⟩,
   ⟨.records,"pastes without a text",m.pastes.length⟩,
   ⟨.records,"messages outside the queues",(m.todo.map fun x => x.2.unread.length).sum⟩,
   ⟨.records,"subscriptions of the application",Sub.total m.state.subscriptions⟩,
   ⟨.records,"messages of the application",m.state.global.queue.items.size⟩,
   ⟨.records,"timers of the application",m.state.global.commands.timers.entries.length⟩,
   ⟨.records,"tasks of the application",m.state.global.commands.jobs.length⟩,
   ⟨.records,"effects of the application",m.state.global.commands.effects.length⟩,
   ⟨.records,"commands that wait",m.waiting.length⟩,
   ⟨.bytes,"text of the commands that wait",(m.waiting.map fun x => Commands.bytes x.2).sum⟩,
   ⟨.records,"command in the clipboard slot",m.clipboard.toList.length⟩,
   ⟨.bytes,"text in the clipboard slot",(m.clipboard.map fun x => Commands.bytes x.2.command).getD 0⟩]

/-- The bounds of `sharedParts`, in the same order. -/
def sharedMost (lim : Limits) : List Part :=
  [⟨.records,"window states",2 * lim.children⟩,
   ⟨.records,"declared windows",lim.children⟩,
   ⟨.records,"windows in order",lim.children⟩,
   ⟨.records,"turns that wait",2 * lim.children + 1⟩,
   ⟨.records,"new windows",lim.children⟩,
   ⟨.records,"windows to open again",1⟩,
   ⟨.records,"pointer shapes",lim.children⟩,
   ⟨.records,"pastes without a text",lim.children + 1⟩,
   ⟨.records,"messages outside the queues",max 1 lim.nodes⟩,
   ⟨.records,"subscriptions of the application",lim.nodes⟩,
   ⟨.records,"messages of the application",lim.eventQueue⟩,
   ⟨.records,"timers of the application",lim.eventQueue⟩,
   ⟨.records,"tasks of the application",lim.eventQueue⟩,
   ⟨.records,"effects of the application",lim.eventQueue⟩,
   ⟨.records,"commands that wait",lim.commands⟩,
   ⟨.bytes,"text of the commands that wait",lim.commandBytes⟩,
   ⟨.records,"command in the clipboard slot",1⟩,
   ⟨.bytes,"text in the clipboard slot",lim.clipboard⟩]

/-- Everything of a set of windows: the shared parts, and those of each window. -/
def applicationParts {σ μ ε ρ : Type} {lim : Limits} (m : Windows.Machine σ μ ε ρ lim) : List Part :=
  sharedParts m ++ m.state.windows.toList.flatMap fun x => windowParts x.2

/-- The bounds of `applicationParts`. A closed window stays until the next view, so there are at most twice `children`
windows. -/
def applicationMost (lim : Limits) : List Part := sharedMost lim ++ times (2 * lim.children) (windowMost lim)

/-! ## The connection to X11 -/

/-- Bytes of the shared memory that the pools of all windows have. -/
def mappedBytes {lim : Limits} (wire : X11.MultiSession.State lim) : Nat :=
  (wire.shares.map fun x => (x.2.pool.map fun p => p.slots.length * p.bytes).getD 0).sum

/-- What the session with the display server keeps. -/
def sessionParts {lim : Limits} (wire : X11.MultiSession.State lim) : List Part :=
  [⟨.records,"requests not sent",wire.pending⟩,
   ⟨.records,"requests without an answer",wire.awaited⟩,
   ⟨.records,"events that wait for keys",wire.postponed⟩,
   ⟨.records,"windows of the session",wire.slots.length⟩,
   ⟨.records,"remembered keys of windows",wire.remembered⟩,
   ⟨.records,"segments of shared memory",wire.segments.length⟩,
   ⟨.records,"contents of transfers",(x11Contents wire).length⟩,
   ⟨.records,"windows that take files",wire.drops.advertised⟩,
   ⟨.records,"targets of a drag",wire.client.xdnd.targets⟩,
   ⟨.records,"numbers of objects",wire.client.ids.rows.length⟩,
   ⟨.records,"serials without an answer",wire.client.seq.count⟩,
   ⟨.records,"names of atoms",wire.client.atoms.entries.length + wire.client.atoms.pending.length⟩,
   ⟨.bytes,"names of atoms",X11.Atoms.nameBytes wire.client.atoms.entries wire.client.atoms.pending⟩,
   ⟨.bytes,"requests not sent",wire.pendingBytes⟩,
   ⟨.bytes,"key table",wire.keyBytes⟩,
   ⟨.bytes,"answers for the next key table",wire.answerBytes⟩,
   ⟨.bytes,"monitors",wire.monitorBytes⟩,
   ⟨.bytes,"contents of transfers",((x11Contents wire).map (·.size)).sum⟩,
   ⟨.pixels,"uploads to shared memory",wire.sharedPixels⟩,
   ⟨.pixels,"shared memory",mappedBytes wire⟩]

/-- The bounds of `sessionParts`, in the same order. -/
def sessionMost (lim : Limits) : List Part :=
  [⟨.records,"requests not sent",lim.eventQueue⟩,
   ⟨.records,"requests without an answer",lim.eventQueue⟩,
   ⟨.records,"events that wait for keys",lim.eventQueue⟩,
   ⟨.records,"windows of the session",2 * lim.children⟩,
   ⟨.records,"remembered keys of windows",lim.eventQueue⟩,
   ⟨.records,"segments of shared memory",2 * (2 * lim.children)⟩,
   ⟨.records,"contents of transfers",8⟩,
   ⟨.records,"windows that take files",2 * lim.eventQueue⟩,
   ⟨.records,"targets of a drag",lim.eventQueue⟩,
   ⟨.records,"numbers of objects",lim.eventQueue⟩,
   ⟨.records,"serials without an answer",65535⟩,
   ⟨.records,"names of atoms",2 * lim.eventQueue⟩,
   ⟨.bytes,"names of atoms",lim.displayReply⟩,
   ⟨.bytes,"requests not sent",lim.eventQueue * lim.displayReply⟩,
   ⟨.bytes,"key table",lim.displayReply⟩,
   ⟨.bytes,"answers for the next key table",2 * lim.displayReply⟩,
   ⟨.bytes,"monitors",lim.displayReply⟩,
   ⟨.bytes,"contents of transfers",8 * lim.clipboard⟩,
   ⟨.pixels,"uploads to shared memory",2 * lim.children * fullSurface lim⟩,
   ⟨.pixels,"shared memory",2 * lim.children * fullSurface lim⟩]

/-- What the loop of the connection keeps between the application and the session. -/
def connectionParts {σ μ ε ρ : Type} {lim : Limits} (s : X11.Multi.State σ μ ε ρ lim) : List Part :=
  [⟨.records,"inputs that wait",s.waiting.length⟩,
   ⟨.records,"changes of windows",s.staged.length⟩,
   ⟨.records,"cursors",s.pointer.cursors.length⟩,
   ⟨.records,"shapes of windows",s.pointer.views.length⟩,
   ⟨.records,"keys at the input method",(s.inputMethod?.map (·.undecided)).getD 0⟩,
   ⟨.records,"texts of the input method",(s.inputMethod?.map (·.undelivered)).getD 0⟩,
   ⟨.bytes,"input with what was not decoded",s.retained⟩,
   ⟨.pixels,"frames that wait",s.stagedPixels⟩,
   ⟨.pixels,"frame that is copied",s.copyingPixels⟩]

/-- The bounds of `connectionParts`, in the same order. -/
def connectionMost (lim : Limits) : List Part :=
  [⟨.records,"inputs that wait",lim.eventQueue⟩,
   ⟨.records,"changes of windows",2 * lim.eventQueue⟩,
   ⟨.records,"cursors",13⟩,
   ⟨.records,"shapes of windows",lim.children⟩,
   ⟨.records,"keys at the input method",lim.eventQueue⟩,
   ⟨.records,"texts of the input method",2 * lim.eventQueue⟩,
   ⟨.bytes,"input with what was not decoded",lim.displayReply⟩,
   ⟨.pixels,"frames that wait",lim.eventQueue * fullSurface lim⟩,
   ⟨.pixels,"frame that is copied",2 * fullSurface lim⟩]

/-- Everything that a program with a connection to X11 keeps in the state of its loop: the connection, the session, the
application and all its windows. -/
def x11Parts {σ μ ε ρ : Type} {lim : Limits} (s : X11.Multi.State σ μ ε ρ lim) : List Part :=
  connectionParts s ++ (s.session.map sessionParts).getD [] ++ (s.runtime.map applicationParts).getD []

/-- The bounds of `x11Parts`. -/
def x11Most (lim : Limits) : List Part := connectionMost lim ++ sessionMost lim ++ applicationMost lim

end Total
open Total

/-- PRIMARY SPEC
S-4, S-6, S-7. All windows of a program and its connection to X11 together. After every finite run of the loop, from
every start, ordinary, restricted, with its own grant for each read of the clipboard or with an input method,
whatever the server and the program do, until the last output, also after the connection is lost: the
records, the nodes, the
glyph records, the bytes and the bytes of pictures that are kept are at most the sums of `x11Most`. These depend
on the limits alone. The turn with the last output is not checked, so the activations and subscriptions that it leaves
have no bound here. The program gets no turn after it (`last_output_final`). -/
def x11_total_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s t : X11.Multi.State σ μ ε ρ lim) reports,
    X11.Multi.Kept.Opened s → X11.Multi.Turns s reports t → t.running = true → AtMost (x11Parts t) (x11Most lim)

namespace Total

/-- A driver at its start: a connection that was just opened, in any way and with any switches of the host, its first
output, and nothing that waits. -/
def DriverStarted {β σ μ ε ρ : Type} (b : Driver.XHost.Batch β σ μ ε ρ) : Prop :=
  (∃ s : X11.Multi.State σ μ ε ρ .default, (∃ shared paced latched,
      b.display = ((s.share shared).pace paced).latch latched) ∧
    ((∃ (p : Program σ μ ε ρ), ∃ cfg name data mode now,
        X11.Multi.start p cfg name data mode now = .ok (s,b.out)) ∨
      (∃ (p : Program σ μ ε ρ), ∃ cfg address uid name data mode now timeout,
        X11.Multi.startWithInputMethod p cfg address uid name data mode now timeout = .ok (s,b.out)) ∨
      (∃ profile access, ∃ (p : Program σ μ ε ρ), ∃ cfg name data mode now,
        X11.Multi.startProfile profile access p cfg name data mode now = .ok (s,b.out)))) ∧
  b.loop.off = 0 ∧ b.loop.notices = [] ∧ b.loop.buf = .empty ∧ b.loop.staged = none ∧ b.loop.replies = [] ∧
  ∀ service, b.loop.service = some service → service.queue = #[] ∧ service.excess = none ∧ service.cost = 0

/-- What the driver of X11 has beside the state of its loop: the one output with the rest of a cut write, what was read
from the display and from the input method for the next turns, messages of the bus service for the program, and
commands for that service. -/
def driverParts {β σ μ ε ρ : Type} (b : Driver.XHost.Batch β σ μ ε ρ) : List Part :=
  [⟨.bytes,"output",b.out.display.size⟩,
   ⟨.bytes,"input of the display that was read",b.loop.waiting⟩,
   ⟨.bytes,"input of the input method that was read",b.loop.typed⟩,
   ⟨.records,"inputs that are ready",b.loop.staged.toList.length + b.loop.replies.length⟩,
   ⟨.records,"messages of the bus service",b.loop.notices.length⟩,
   ⟨.records,"commands for the bus service",(b.loop.service.map (·.queue.size)).getD 0⟩,
   ⟨.bytes,"commands for the bus service",(b.loop.service.map (·.cost)).getD 0⟩]

/-- The bounds of `driverParts`, in the same order. -/
def driverMost (lim : Limits) : List Part :=
  [⟨.bytes,"output",lim.displayReply⟩,
   ⟨.bytes,"input of the display that was read",lim.displayReply⟩,
   ⟨.bytes,"input of the input method that was read",65536⟩,
   ⟨.records,"inputs that are ready",2⟩,
   ⟨.records,"messages of the bus service",lim.eventQueue⟩,
   ⟨.records,"commands for the bus service",lim.eventQueue⟩,
   ⟨.bytes,"commands for the bus service",lim.displayReply⟩]

end Total
open Total

/-- PRIMARY SPEC
S-7. What the driver of X11 has read from the display and not given to the session, together with what the session has
not decoded, is at most `displayReply` bytes, in every state of every run of the driver, also while an output waits,
after the last output and after the connection is lost, whatever the host reports. The driver does not read what has no
place, so nothing of the stream is dropped, and a host that returns more than it was asked for ends the run. Beside this
at most one read of the input method and one reply are ready. -/
def x11_driver_input_bounded : Prop :=
  ∀ (β σ μ ε ρ : Type) (stop : Option Duration) (initial current : Driver.XHost.Batch β σ μ ε ρ),
    DriverStarted initial → Driver.XHost.Batch.Reached stop initial current →
    current.loop.waiting + current.display.buffered ≤ Limits.default.displayReply ∧
    current.loop.typed ≤ 65536 ∧ current.loop.staged.toList.length + current.loop.replies.length ≤ 2

/-- PRIMARY SPEC
S-4, S-6, S-7. The same with what the driver of X11 has beside its loop, in every state of a run of the driver, whatever
the socket and the services report. The driver uses the default limits. A service that got more commands than its budget
is not meant: it keeps the batch that went over only until its next turn, which ends it. -/
def x11_driver_total_bounded : Prop :=
  ∀ (β σ μ ε ρ : Type) (stop : Option Duration) (initial current : Driver.XHost.Batch β σ μ ε ρ),
    DriverStarted initial →
    Driver.XHost.Batch.Reached stop initial current → current.display.running = true →
    (∀ b, current.loop.service = some b → b.excess = none) →
    AtMost (x11Parts current.display ++ driverParts current) (x11Most .default ++ driverMost .default)

namespace Total

/-! ## The hosts of one window -/

/-- What the hosts of one window keep for the program: its window, the commands that wait and the messages that found no
room in the queue. -/
def nativeParts {σ μ ε : Type} {lim : Limits} (s : Runtime.State σ μ lim) (waiting : List (Cmd μ ε))
    (left : List (Host.Pending μ)) : List Part :=
  windowParts s ++
  [⟨.records,"messages outside the queues",left.length⟩,
   ⟨.records,"commands that wait",waiting.length⟩,
   ⟨.bytes,"text of the commands that wait",(waiting.map Commands.bytes).sum⟩]

/-- The bounds of `nativeParts`, in the same order. -/
def nativeMost (lim : Limits) : List Part :=
  windowMost lim ++
  [⟨.records,"messages outside the queues",lim.nodes⟩,
   ⟨.records,"commands that wait",lim.commands⟩,
   ⟨.bytes,"text of the commands that wait",lim.commandBytes⟩]

end Total
open Total

/-- PRIMARY SPEC
S-4, S-6, S-7. The window of a program on Wayland, Win32 and AppKit, in every state that their loops reach from their
start until the last output, also after the window is gone: in every unit the sum is at most that of
`nativeMost`. What a loop keeps beside
it is in the next statements. -/
def native_total_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ) (rt : Runtime.State σ μ lim) waiting left,
    NativeWindow p true rt waiting left → AtMost (nativeParts rt waiting left) (nativeMost lim)

namespace Total

/-- Bytes of the text that a read of the clipboard got so far, and of a finished one until the program has it. -/
def readBytes {lim : Limits} : Wayland.Loop.Reading lim → Nat
  | .flowing _ data => data.bytes.size
  | .ended (.ok text) => text.size
  | _ => 0

/-- What the loop of Wayland keeps beside the window. The mapped pools and the descriptors are in the state of the
system, `Desk`. -/
def waylandParts {σ μ ε ρ τ δ : Type} {lim : Limits} (s : Wayland.Loop.State σ μ ε ρ τ δ lim)
    (d : Wayland.Loop.Desk) : List Part :=
  let session := s.program.session
  let registry := session.client.registry
  [⟨.records,"work on shared memory",s.unfinished.length⟩,
   ⟨.records,"events of a group of the pointer",s.program.samples.length⟩,
   ⟨.records,"events not delivered",s.program.undelivered.length⟩,
   ⟨.records,"pools",d.mapped.length⟩,
   ⟨.records,"descriptors",d.held.length⟩,
   ⟨.records,"objects",registry.objects⟩,
   ⟨.records,"free numbers",registry.spare⟩,
   ⟨.records,"globals",registry.globals.length⟩,
   ⟨.records,"keys that are down",(session.seat.map (·.keysDown)).getD 0⟩,
   ⟨.records,"buttons that are down",(session.seat.map (·.stream.held.length)).getD 0⟩,
   ⟨.records,"keys of the keymap",((session.seat.bind (·.keymap)).map (·.size)).getD 0⟩,
   ⟨.records,"levels of the keymap",((session.seat.bind (·.keymap)).map (·.cells)).getD 0⟩,
   ⟨.records,"writes to other programs",s.transfers.writes.entries.length⟩,
   ⟨.records,"reads that wait",s.program.waiting.readers.length⟩,
   ⟨.bytes,"output",s.pending.data.size⟩,
   ⟨.bytes,"input that was read",s.arrived.size⟩,
   ⟨.bytes,"input before the clock",(s.reading.map (·.size)).getD 0⟩,
   ⟨.bytes,"input in the decoder",s.program.unread.1.size⟩,
   ⟨.bytes,"names of the globals",(registry.globals.map (·.iface.utf8ByteSize)).sum⟩,
   ⟨.bytes,"text of the read",readBytes s.transfers.reading⟩,
   ⟨.bytes,"texts of the writes",(s.transfers.writes.entries.map (·.2.payload.bytes.size)).sum⟩,
   ⟨.bytes,"text that was copied",(session.clipboard.source.map (·.payload.bytes.size)).getD 0⟩,
   ⟨.pixels,"writes to shared memory",(s.unfinished.map (·.pixels)).sum⟩,
   ⟨.pixels,"picture that waits",(session.waiting.map (·.image.bytes.size)).getD 0⟩,
   ⟨.pixels,"shared memory",(d.mapped.map (·.2)).sum⟩]

/-- The bounds of `waylandParts`, in the same order. The memory of the pools has a limit of its own, which the host
gives. -/
def waylandMost (lim : Limits) (poolBudget : Nat) : List Part :=
  [⟨.records,"work on shared memory",3 + max 1 (min 16 lim.eventQueue) * lim.side + 1⟩,
   ⟨.records,"events of a group of the pointer",lim.eventQueue⟩,
   ⟨.records,"events not delivered",lim.eventQueue + max 1 lim.eventQueue⟩,
   ⟨.records,"pools",2⟩,
   ⟨.records,"descriptors",40⟩,
   ⟨.records,"objects",lim.nodes⟩,
   ⟨.records,"free numbers",lim.nodes⟩,
   ⟨.records,"globals",lim.nodes⟩,
   ⟨.records,"keys that are down",lim.eventQueue⟩,
   ⟨.records,"buttons that are down",256⟩,
   ⟨.records,"keys of the keymap",4096⟩,
   ⟨.records,"levels of the keymap",32768⟩,
   ⟨.records,"writes to other programs",8⟩,
   ⟨.records,"reads that wait",16⟩,
   ⟨.bytes,"output",lim.displayReply⟩,
   ⟨.bytes,"input that was read",lim.displayReply⟩,
   ⟨.bytes,"input before the clock",lim.displayReply⟩,
   ⟨.bytes,"input in the decoder",lim.displayReply⟩,
   ⟨.bytes,"names of the globals",lim.displayReply⟩,
   ⟨.bytes,"text of the read",lim.clipboard⟩,
   ⟨.bytes,"texts of the writes",8 * lim.clipboard⟩,
   ⟨.bytes,"text that was copied",lim.clipboard⟩,
   ⟨.pixels,"writes to shared memory",fullSurface lim⟩,
   ⟨.pixels,"picture that waits",fullSurface lim⟩,
   ⟨.pixels,"shared memory",poolBudget⟩]

end Total
open Total

/-- PRIMARY SPEC
S-4, S-6, S-7. A program on Wayland, with its window and its connection, at every moment of every run of the loop, also
in the middle of a turn, whatever the compositor, the system and other programs do, until the last output.
In every unit the sum is at most that of the bounds. The memory of the pools is at most the `poolBudget` of the host. -/
def wayland_total_bounded : Prop :=
  ∀ (σ μ ε ρ τ δ : Type) (lim : Limits) (p : Program σ μ ε ρ) (cfg : Wayland.Loop.Config μ lim)
    (mode : Runtime.Mode μ) (s : Wayland.Loop.State σ μ ε ρ τ δ lim) (d : Wayland.Loop.Desk),
    Wayland.Loop.History p cfg mode s d → s.program.running = true → ∀ rt, s.program.runtime = some rt →
    AtMost (nativeParts rt s.program.deferred s.program.leftover ++ waylandParts s d)
      (nativeMost lim ++ waylandMost lim cfg.poolBudget)

namespace Total

/-- What the loop of Win32 keeps beside the window: texts of reads and ends of dialogs, with the dialog that is
shown. -/
def winParts {σ μ ε ρ τ : Type} {lim : Limits} (s : Win.Loop.State σ μ ε ρ τ lim) : List Part :=
  [⟨.records,"messages of reads and dialogs",s.answers.length + (if s.asked.isSome then 1 else 0)⟩]

/-- The bound of `winParts`. -/
def winMost (lim : Limits) : List Part := [⟨.records,"messages of reads and dialogs",lim.eventQueue⟩]

end Total
open Total

/-- PRIMARY SPEC
S-4, S-6, S-7. A program on Win32, in every state that its loop reaches from its start until the last output. What the
system keeps for the window is not in it. -/
def win_total_bounded : Prop :=
  ∀ (σ μ ε ρ τ ω : Type) (lim : Limits) (p : Program σ μ ε ρ) cfg mode
    (driver : Win.Loop.Ops (EStateM Error ω) μ ε ρ τ) initial past (s : Win.Loop.State σ μ ε ρ τ lim) w b,
    Win.Loop.Transfer.Steps p cfg mode driver initial past s w → s.backend? = some b → b.running = true →
    AtMost (nativeParts b.runtime b.deferred b.leftover ++ winParts s) (nativeMost lim ++ winMost lim)

namespace Total

/-- What the menu bar of macOS keeps, the earlier menus included. -/
def menuParts {μ : Type} {lim : Limits} (s : Mac.Menu.Snapshot μ lim) : List Part :=
  [⟨.records,"menus",s.menus.length⟩,
   ⟨.records,"headings of the menus",(s.menus.map (·.size)).sum⟩,
   ⟨.records,"rows of the menus",(s.menus.map fun groups => (groups.toList.map fun g => g.items.size).sum).sum⟩,
   ⟨.records,"messages of the menu",s.messages⟩,
   ⟨.bytes,"texts of the menus",(s.menus.map fun groups => (groups.toList.map Mac.Menu.Group.bytes).sum).sum⟩]

/-- The bounds of `menuParts`, in the same order. -/
def menuMost (lim : Limits) : List Part :=
  [⟨.records,"menus",5⟩,
   ⟨.records,"headings of the menus",5 * lim.children⟩,
   ⟨.records,"rows of the menus",5 * lim.nodes⟩,
   ⟨.records,"messages of the menu",lim.nodes⟩,
   ⟨.bytes,"texts of the menus",5 * lim.displayReply⟩]

end Total
open Total

/-- PRIMARY SPEC
S-4, S-6, S-7. A program on macOS, in every state that its loop reaches from its start until the last output, together
with any menu that a host can have. What AppKit keeps for the window is not in it. -/
def mac_total_bounded : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (p : Program σ μ ε ρ) cfg mode services
    (s : Mac.Loop.State σ μ ε ρ τ lim) b (menu : Mac.Menu.Snapshot μ lim),
    Mac.Loop.Dispatch.Reachable p cfg mode services s → s.program = some b → b.running = true →
    AtMost (nativeParts b.runtime b.deferred b.leftover ++ menuParts menu) (nativeMost lim ++ menuMost lim)

namespace Total

/-! ## Work outside the loop -/

/-- The registry of the tasks and effects that run outside the loop, and the queue of the answers from other
threads. -/
def workParts {κ μ ρ τ : Type} {lim : Limits} (jobs : Backend.Jobs.State κ μ ρ τ lim)
    (late : Backend.LateQueue ρ lim) : List Part :=
  [⟨.records,"tasks and their results",
     jobs.handles.length + (jobs.queued.filterMap Backend.Jobs.Reply.task?).length⟩,
   ⟨.records,"effects and their answers",jobs.waiting.length + (LateEffects.answers jobs).length⟩,
   ⟨.records,"late answers",late.contents.length⟩]

/-- The bounds of `workParts`, in the same order. -/
def workMost (lim : Limits) : List Part :=
  [⟨.records,"tasks and their results",lim.eventQueue⟩,
   ⟨.records,"effects and their answers",2 * lim.eventQueue⟩,
   ⟨.records,"late answers",lim.eventQueue⟩]

/-- The queue of late answers after these puts and takes. A put that is refused leaves it as it was. -/
def lateQueue {ρ : Type} (lim : Limits) (steps : List (Option (EffectId × Option ρ))) : Backend.LateQueue ρ lim :=
  steps.foldl (fun q x => match x with
    | some (id,reply) => (q.put id reply).toOption.getD q
    | none => q.take.2) {phase := .running}

end Total
open Total

/-- PRIMARY SPEC
S-7, C-2. The registry and the queue of late answers in every run. One program has one of each, for all its windows. A
task that was cancelled is not in it, although its thread may run on. -/
def work_total_bounded : Prop :=
  ∀ (κ μ ε ρ τ : Type) [BEq κ] [LawfulBEq κ] (lim : Limits) (handle : τ)
    (steps : List (LateEffects.Step κ μ ε ρ)) (late : List (Option (EffectId × Option ρ))),
    AtMost (workParts (LateEffects.run lim handle steps).jobs (lateQueue lim late)) (workMost lim)

namespace Total

/-! ## Connections to other programs -/

/-- What one connection to a message bus keeps: its session, the batch that is being written and the bytes that were
read meanwhile. -/
def busParts {lim : Limits} (wire : DBus.Session.State lim) (batch staged : ByteArray)
    (methods : List DBus.Export.Method) : List Part :=
  [⟨.records,"calls without an answer",wire.outstanding⟩,
   ⟨.records,"own requests to the bus",wire.counts.1⟩,
   ⟨.records,"rules for signals",wire.counts.2.1⟩,
   ⟨.records,"exported methods",methods.length⟩,
   ⟨.bytes,"received bytes",wire.inputBytes⟩,
   ⟨.bytes,"batch that is written",batch.size⟩,
   ⟨.bytes,"bytes read during a write",staged.size⟩,
   ⟨.bytes,"paths of the rules",wire.counts.2.2⟩,
   ⟨.bytes,"declarations of the methods",(methods.map DBus.Export.Method.bytes).sum⟩]

/-- The bounds of `busParts`, in the same order. -/
def busMost (lim : Limits) : List Part :=
  [⟨.records,"calls without an answer",lim.eventQueue⟩,
   ⟨.records,"own requests to the bus",lim.eventQueue⟩,
   ⟨.records,"rules for signals",lim.eventQueue⟩,
   ⟨.records,"exported methods",lim.nodes⟩,
   ⟨.bytes,"received bytes",lim.displayReply⟩,
   ⟨.bytes,"batch that is written",lim.displayReply⟩,
   ⟨.bytes,"bytes read during a write",lim.displayReply⟩,
   ⟨.bytes,"paths of the rules",lim.displayReply⟩,
   ⟨.bytes,"declarations of the methods",lim.displayReply⟩]

/-- The methods from which a table was made. The table without any is made of none. -/
def Exports (lim : Limits) (table : DBus.Export.Table) (methods : List DBus.Export.Method) : Prop :=
  table = DBus.Export.empty ∧ methods = [] ∨ DBus.Export.build lim methods = .ok table

/-- The parts of a connection of this kind, in a state that it can reach. -/
inductive BusKept {σ α μ : Type} {lim : Limits} (cfg : DBus.Pump.Config σ α μ) (uid : UInt32)
    (s : DBus.Pump.State σ α μ lim) : List Part → Prop where
  | parts {wire batch offset staged ending methods} (reached : DBus.Pump.History.Reachable cfg uid s)
      (session : s.SessionIs wire) (storage : s.Storage batch offset staged ending)
      (exports : Exports lim wire.exports methods) : BusKept cfg uid s (busParts wire batch staged methods)

/-- What the accessibility service keeps: the table of the last presentation that it published. -/
def accessibleParts (s : AtSpi.Bridge.State) : List Part :=
  [⟨.records,"accessible objects",(s.snapshot.map (·.objects.size)).getD 0⟩,
   ⟨.records,"identities of accessible objects",(s.snapshot.map (·.identities)).getD 0⟩,
   ⟨.records,"links of accessible objects",
     (s.snapshot.map fun t => (t.objects.toList.map fun o => o.children.size).sum).getD 0⟩,
   ⟨.bytes,"texts of accessible objects",
     (s.snapshot.map fun t => (t.objects.toList.map AtSpi.Object.bytes).sum).getD 0⟩]

/-- The bounds of `accessibleParts`, in the same order. -/
def accessibleMost (lim : Limits) : List Part :=
  [⟨.records,"accessible objects",lim.nodes⟩,
   ⟨.records,"identities of accessible objects",lim.nodes⟩,
   ⟨.records,"links of accessible objects",2 * lim.nodes⟩,
   ⟨.bytes,"texts of accessible objects",lim.displayReply + lim.paragraphBytes⟩]

/-- What the service for the settings of the portal keeps: changes that came before the first answer. -/
def settingsParts (s : Portal.Appearance.State) : List Part :=
  [⟨.records,"early changes of the settings",s.waiting.1⟩,
   ⟨.bytes,"early changes of the settings",s.waiting.2⟩]

/-- The bounds of `settingsParts`, in the same order. -/
def settingsMost (lim : Limits) : List Part :=
  [⟨.records,"early changes of the settings",lim.eventQueue⟩,
   ⟨.bytes,"early changes of the settings",lim.displayReply⟩]

/-- A program with or without the connection for accessibility. -/
inductive AccessKept (uid : UInt32) : List Part → Prop where
  | none : AccessKept uid []
  | opened {σ μ : Type} {cfg : AtSpi.Bridge.Config} {parts}
      {s : DBus.Pump.State AtSpi.Bridge.State (Windows.State σ μ .default) (Driver.Notice μ) .default}
      (kept : BusKept (AtSpi.Bridge.pump cfg) uid s parts) : AccessKept uid (parts ++ accessibleParts s.model)

/-- A program with or without the connection for the settings of the portal. -/
inductive SettingsKept (uid : UInt32) : List Part → Prop where
  | none : SettingsKept uid []
  | opened {address : DBus.Address} {known : X11.XSettings.Preferences} {defaults : LeanGtk.Appearance} {parts}
      {s : DBus.Pump.State Portal.Appearance.State X11.XSettings.Preferences LeanGtk.Appearance .default}
      (kept : BusKept (Portal.Appearance.config .default address known defaults) uid s parts) :
      SettingsKept uid (parts ++ settingsParts s.model)

/-- A program with or without one more connection, whatever its service is. The dialogs and notifications have one,
and so has the input method. The tables of these two services have a fixed number of places. -/
inductive ServiceKept (uid : UInt32) : List Part → Prop where
  | none : ServiceKept uid []
  | opened {σ α μ : Type} {cfg : DBus.Pump.Config σ α μ} {parts} {s : DBus.Pump.State σ α μ .default}
      (kept : BusKept cfg uid s parts) : ServiceKept uid parts

/-- All connections of a program: for accessibility, for the settings, for dialogs and notifications, and for an input
method. -/
inductive BusesKept (uid : UInt32) : List Part → Prop where
  | parts {a b c d} (accessible : AccessKept uid a) (settings : SettingsKept uid b) (dialogs : ServiceKept uid c)
      (input : ServiceKept uid d) : BusesKept uid (a ++ b ++ c ++ d)

/-- The bounds of `BusesKept`. -/
def busesMost (lim : Limits) : List Part :=
  (busMost lim ++ accessibleMost lim) ++ (busMost lim ++ settingsMost lim) ++ busMost lim ++ busMost lim

end Total
open Total

/-- PRIMARY SPEC
S-6, S-7. The connections to other programs. A program has at most four: for accessibility, for dialogs and
notifications, for the settings of the portal and for an input method. The first clause is about each of them, for
every service, from the first byte to the end. The second says that every state has such parts. The third adds
up a program with any of the four, in any states that they can reach, with the table of the accessibility service
and the early changes of the settings. -/
def bus_total_bounded : Prop :=
  (∀ (σ α μ : Type) (lim : Limits) (cfg : DBus.Pump.Config σ α μ) (uid : UInt32)
    (s : DBus.Pump.State σ α μ lim) parts, BusKept cfg uid s parts → AtMost parts (busMost lim)) ∧
  (∀ (σ α μ : Type) (lim : Limits) (cfg : DBus.Pump.Config σ α μ) (uid : UInt32)
    (s : DBus.Pump.State σ α μ lim),
    DBus.Pump.History.Reachable cfg uid s → ∀ wire, s.SessionIs wire → ∀ bytes offset staged ending,
      s.Storage bytes offset staged ending →
      ∃ methods, Exports lim wire.exports methods ∧ BusKept cfg uid s (busParts wire bytes staged methods)) ∧
  ∀ (uid : UInt32) parts, BusesKept uid parts → AtMost parts (busesMost .default)

namespace Total

/-! ## Sound -/

/-- What the streams of a program keep: the sound that waits in them. -/
def streamParts {lim : Limits} (s : Audio.Session lim) : List Part :=
  [⟨.records,"streams",s.entries.length⟩,
   ⟨.records,"ended streams that a device still plays",s.leaving.length⟩,
   ⟨.bytes,"sound that waits",(s.entries.map fun e => e.stream.queue.heldBytes).sum⟩]

/-- What the sound of a program keeps on the way to the sound server: the streams, the bytes for the server, and the
packet that is not complete. -/
def soundParts {lim : Limits} (s : Pulse.Loop.State lim) : List Part :=
  streamParts s.play.session ++
  [⟨.records,"requests to the sound server",s.play.client.phase.tags.length⟩,
   ⟨.bytes,"bytes for the sound server",s.offer.1.size⟩,
   ⟨.bytes,"packet that is not complete",s.play.client.buffer.size⟩]

/-- The bounds of `soundParts`, in the same order. -/
def soundMost (lim : Limits) : List Part :=
  [⟨.records,"streams",lim.audioStreams⟩,
   ⟨.records,"ended streams that a device still plays",lim.audioStreams⟩,
   ⟨.bytes,"sound that waits",lim.audioStreams * (8 * lim.audioQueue)⟩,
   ⟨.records,"requests to the sound server",max 1 (min (8 * lim.audioStreams) 65535)⟩,
   ⟨.bytes,"bytes for the sound server",2 * Pulse.Loop.maxUnsent lim⟩,
   ⟨.bytes,"packet that is not complete",lim.audioReply + 19⟩]

/-- The sound of a program: none, the loop of the sound server in a state that it reaches, or the streams alone, as the
hosts have them that play on a device themselves. -/
inductive SoundKept (lim : Limits) : List Part → Prop where
  | none : SoundKept lim []
  | server {h : Pulse.Loop.History lim} (reached : Parts.LoopReached lim h) : SoundKept lim (soundParts h.state)
  | device (s : Audio.Session lim) : SoundKept lim (streamParts s)

end Total
open Total

/-- PRIMARY SPEC
S-7, M-5, M-10. The sound of a program after any events, whatever the server, the device and the clock do. The clips and
voices of a pool belong to the model of the program and are not in it. -/
def sound_total_bounded : Prop :=
  ∀ (lim : Limits) parts, SoundKept lim parts → AtMost parts (soundMost lim)

namespace Total

/-! ## A whole program -/

/-- What a program and its window system keep, and the bounds, for each host in a state that it reaches before
the last output of the program. -/
inductive DisplayKept : List Part → List Part → Prop where
  | x11 {β σ μ ε ρ : Type} {stop : Option Duration} {initial current : Driver.XHost.Batch β σ μ ε ρ}
      (started : DriverStarted initial) (reached : Driver.XHost.Batch.Reached stop initial current)
      (live : current.display.running = true) (within : ∀ b, current.loop.service = some b → b.excess = none) :
      DisplayKept (x11Parts current.display ++ driverParts current) (x11Most .default ++ driverMost .default)
  | wayland {σ μ ε ρ τ δ : Type} {p : Program σ μ ε ρ} {cfg : Wayland.Loop.Config μ .default}
      {mode : Runtime.Mode μ} {s : Wayland.Loop.State σ μ ε ρ τ δ .default} {d : Wayland.Loop.Desk} {rt}
      (run : Wayland.Loop.History p cfg mode s d) (live : s.program.running = true)
      (window : s.program.runtime = some rt) :
      DisplayKept (nativeParts rt s.program.deferred s.program.leftover ++ waylandParts s d)
        (nativeMost .default ++ waylandMost .default cfg.poolBudget)
  | win {σ μ ε ρ τ ω : Type} {p : Program σ μ ε ρ} {cfg mode}
      {driver : Win.Loop.Ops (EStateM Error ω) μ ε ρ τ} {initial past}
      {s : Win.Loop.State σ μ ε ρ τ .default} {w b}
      (run : Win.Loop.Transfer.Steps p cfg mode driver initial past s w) (window : s.backend? = some b)
      (live : b.running = true) :
      DisplayKept (nativeParts b.runtime b.deferred b.leftover ++ winParts s) (nativeMost .default ++ winMost .default)
  | mac {σ μ ε ρ τ : Type} {p : Program σ μ ε ρ} {cfg mode services}
      {s : Mac.Loop.State σ μ ε ρ τ .default} {b} (menu : Mac.Menu.Snapshot μ .default)
      (run : Mac.Loop.Dispatch.Reachable p cfg mode services s)
      (window : s.program = some b) (live : b.running = true) :
      DisplayKept (nativeParts b.runtime b.deferred b.leftover ++ menuParts menu)
        (nativeMost .default ++ menuMost .default)

/-- The bounds for a program whose host has these bounds: the host, the work outside the loop, the connections to other
programs, and the sound. -/
def programMost (display : List Part) (lim : Limits) : List Part :=
  display ++ workMost lim ++ busesMost lim ++ soundMost lim

/-- The bounds for a program with any number of windows on X11. -/
def x11Program (lim : Limits) : List Part := programMost (x11Most lim ++ driverMost lim) lim

/-- The five sums, in the order of `Quantity`. -/
def sums (parts : List Part) : List Nat :=
  [total .records parts,total .nodes parts,total .glyphs parts,total .bytes parts,total .pixels parts]

end Total
open Total

/-- PRIMARY SPEC
S-4, S-6, S-7. A whole program, with the default limits: its windows and their host, the registry of its work outside
the loop with the queue of late answers, its connections to other programs, and its sound, each in any
state that it can reach. In every unit the sum of the parts that `driverParts`, `x11Parts`, `waylandParts` and the
other lists name is at most the sum of `programMost`, a number that depends on nothing that the program, the user or
another program does.

**The lists do not have everything that a process keeps.** What is missing is said at the top of this file and in
`docs/resource-bounds.md`. For Wayland the number depends on the budget for shared pools that the host gives.
With the default limits the sums are far larger than the memory of any machine. They show that an end exists and
protect no machine. -/
def program_total_bounded : Prop :=
  ∀ (display most buses sound : List Part) (uid : UInt32), DisplayKept display most → BusesKept uid buses →
    SoundKept .default sound →
    ∀ (κ μ ε ρ τ : Type) [BEq κ] [LawfulBEq κ] (handle : τ) (steps : List (LateEffects.Step κ μ ε ρ))
      (late : List (Option (EffectId × Option ρ))),
      AtMost (display ++ workParts (LateEffects.run .default handle steps).jobs (lateQueue .default late) ++
        buses ++ sound) (programMost most .default)

/-- SECONDARY SPEC
S-7. The sums for the default limits, as `docs/resource-bounds.md` has them, in records, nodes, glyph records, bytes and
bytes of pictures: a program with windows on X11, one window, and a program with one window on Wayland (without the
memory of its pools), Win32 and macOS. -/
def default_totals : Prop :=
  sums (x11Program .default) =
    [19963035545706,13194139533312,36893488147419103232,73897727233647282749459,9011599448735744] ∧
  sums (windowMost .default) =
    [9519104,6291456,17592186044416,35237182251728896,2147483648] ∧
  sums (programMost (nativeMost .default ++ waylandMost .default 0) .default) =
    [22552982,6291456,17592186044416,35237183006900243,4294967296] ∧
  sums (programMost (nativeMost .default ++ winMost .default) .default) =
    [19095632,6291456,17592186044416,35237182755242003,2147483648] ∧
  sums (programMost (nativeMost .default ++ menuMost .default) .default) =
    [30625877,6291456,17592186044416,35237182839128083,2147483648]

end LeanGtk.Spec
