import LeanGtk.Backend.X11.PresentExt
import LeanGtk.Backend.X11.RandR
import LeanGtk.Backend.X11.Wire.Shm
import LeanGtk.Backend.X11.XSettings
import LeanGtk.Core.FileDrop
import Tests.Fuzz.Common

/-!
# X11 extensions, settings and dropped files (Plan.md §3.4, §4.10 B-1 to B-3, §4.11 C-3, §9)

`lake exe fuzz x11ext [cases [seed [start]]]`. The target `x11` replays a recorded start of a
window. This one covers decoders that such a recording does not reach. A case is one of:

* the reply to a version query of MIT-SHM, Present or RandR, to `GetMonitors`, or to
  `QueryExtension` with the codes that the three extensions accept;
* the reply to `UseExtension` of XKB, or to `XkbGetMap`, which the session must accept as refused
  when its decoder does not take it;
* an event: `PresentCompleteNotify`, `ShmCompletion`, the changes of RandR, and their
  neighbours with other senders, opcodes, sizes, windows and the mark of `SendEvent`;
* an `_XSETTINGS_SETTINGS` property in either byte order, and the preferences in it;
* a `text/uri-list` of dropped files.

For each of them this file has a second reader on plain offsets, written from the headers of
[xorgproto](https://gitlab.freedesktop.org/xorg/proto/xorgproto), the
[XSETTINGS](https://specifications.freedesktop.org/xsettings/latest/) specification, RFC 2483 and
RFC 8089, and from the limits and the strictness that the library documents. The library must
give the same values and stop at the same byte, or refuse for the same kind of reason. Replies go
through both decoders, the one of the extension and `Reply.read` of the session. An accepted
packet must not be accepted when it is cut short.
-/

namespace Tests.Fuzz.X11Ext
open LeanGtk LeanGtk.X11 Tests.Kit Tests.Fuzz.Common
open LeanGtk.Bytes (Reader)

/-- Low bounds, so that generated input reaches them. -/
def limits : Limits :=
  { Limits.default with displayReply := 600, children := 9, eventQueue := 9, paragraphBytes := 40
                        clipboard := 300 }

private abbrev Read := Except Refusal

private def u16 (b : ByteArray) (i : Nat) : UInt16 := UInt16.ofNat (number false b i 2)
private def u32 (b : ByteArray) (i : Nat) : UInt32 := UInt32.ofNat (number false b i 4)
private def u64 (b : ByteArray) (i : Nat) : UInt64 := UInt64.ofNat (number false b i 8)

/-! ## A second reading: replies -/

/-- Which reply the client waits for. -/
inductive Query where
  /-- `ShmQueryVersion` -/
  | shm
  /-- `PresentQueryVersion` -/
  | present
  /-- `RRQueryVersion` -/
  | randr
  /-- `RRGetMonitors` -/
  | monitors
  /-- `QueryExtension` -/
  | extension
  /-- `UseExtension` of XKB -/
  | keyboard
  /-- `XkbGetMap` for the keycodes of `keycodes` -/
  | symbols
  deriving BEq, Repr

/-- The keycodes of the setup, for `Query.symbols`. -/
def keycodes : UInt8 × UInt8 := (8, 20)

/-- What a reply contains. -/
private inductive Reply where
  | shm (v : Shm.Version)
  | present (v : PresentExt.Version)
  | randr (v : RandR.Version)
  | monitors (s : RandR.Snapshot)
  | extension (there : Bool) (opcode event error : UInt8)
  | keyboard (v : Xkb.Version)
  /-- `none` if the map is refused. The number is the size that the session gives then. -/
  | symbols (map : Option XkbMap.SymMap) (refused : Nat)
  deriving DecidableEq, Repr

/-- The size of the packet at the start of `b`. Only replies and generic events are longer than
32 bytes. -/
private def packetSize (b : ByteArray) : Read Nat := do
  if b.size < 8 then throw .bad
  let tag := byte b 0
  -- An event of the types 0 and 1 cannot be.
  if tag == 128 || tag == 129 then throw .bad
  let size := if tag == 1 || tag % 128 == 35 then 32 + 4 * number false b 4 4 else 32
  if size > limits.displayReply then throw (.limit .displayReply)
  if b.size < size then throw .bad
  return size

private def monitorsOf (b : ByteArray) (size : Nat) : Read RandR.Snapshot := do
  let count := number false b 12 4
  let outputs := number false b 16 4
  if 32 + 24 * count + 4 * outputs != size || count + outputs > limits.children then throw .bad
  let mut out : Array RandR.Monitor := #[]
  let mut p := 32
  for _ in [:count] do
    let own := number false b (p + 6) 2
    if p + 24 + 4 * own > size then throw .bad
    let ids := (List.range own).map fun i => u32 b (p + 24 + 4 * i)
    let m : RandR.Monitor := {
      name := u32 b p, primary := byte b (p + 4) == 1, automatic := byte b (p + 5) == 1
      x := (u16 b (p + 8)).toInt16, y := (u16 b (p + 10)).toInt16
      width := u16 b (p + 12), height := u16 b (p + 14)
      widthMM := u32 b (p + 16), heightMM := u32 b (p + 20), outputs := ids.toArray }
    if m.name == 0 || byte b (p + 4) > 1 || byte b (p + 5) > 1 || m.width == 0 || m.height == 0 ||
        ids.contains 0 || out.any (fun o => o.name == m.name || (o.primary && m.primary)) then
      throw .bad
    out := out.push m
    p := p + 24 + 4 * own
  if p != size then throw .bad
  return ⟨u32 b 8, out⟩

/-- The key symbols in a reply of `size` bytes (`xkbGetMapReply` and `xkbSymMapWireDesc`). -/
private def symbolsOf (b : ByteArray) (size : Nat) : Read XkbMap.SymMap := do
  let (low, high) := keycodes
  if size < 40 then throw .bad
  let first := byte b 17
  let total := number false b 18 2
  let count := byte b 20
  if number false b 12 2 != 2 || count == 0 || first < low.toNat || first + count - 1 > high.toNat ||
      40 + 8 * count + 4 * total != size then throw .bad
  let mut keys : Array XkbMap.Key := #[]
  let mut p := 40
  for _ in [:count] do
    if p + 8 > size then throw .bad
    let (info, width, n) := (byte b (p + 4), byte b (p + 5), number false b (p + 6) 2)
    if info % 16 > 4 || n != info % 16 * width || p + 8 + 4 * n > size then throw .bad
    let syms := (List.range n).map fun i => u32 b (p + 8 + 4 * i)
    keys := keys.push ⟨UInt8.ofNat info, UInt8.ofNat width, syms.toArray⟩
    p := p + 8 + 4 * n
  if p != size then throw .bad
  return ⟨UInt8.ofNat first, keys⟩

/-- The reply at the start of `b`, and its size. -/
private def judgeReply (q : Query) (b : ByteArray) : Read (Reply × Nat) := do
  let size ← packetSize b
  if byte b 0 != 1 || (size != 32 && q != .monitors && q != .symbols) then throw .bad
  let detail := UInt8.ofNat (byte b 1)
  let u8 (i : Nat) := UInt8.ofNat (byte b i)
  match q with
  | .shm => return (.shm ⟨detail, u16 b 8, u16 b 10, u16 b 12, u16 b 14, u8 16⟩, size)
  | .present => return (.present ⟨u32 b 8, u32 b 12⟩, size)
  | .randr => return (.randr ⟨u32 b 8, u32 b 12⟩, size)
  | .monitors => return (.monitors (← monitorsOf b size), size)
  | .extension =>
    if byte b 8 > 1 then throw .bad
    return (.extension (byte b 8 == 1) (u8 9) (u8 10) (u8 11), size)
  | .keyboard =>
    if detail > 1 then throw .bad
    return (.keyboard ⟨detail == 1, u16 b 8, u16 b 10⟩, size)
  | .symbols => return match symbolsOf b size with
    | .ok map => (.symbols (some map) 0, size)
    | .error _ => (.symbols none size, size)

/-! ## A second reading: events -/

/-- The connection as the event decoders see it. -/
structure Codes where
  /-- The major opcodes of Present, MIT-SHM and RandR. -/
  opcodes : UInt8 × UInt8 × UInt8 := (140, 130, 141)
  /-- The first events of MIT-SHM and RandR. -/
  events : UInt8 × UInt8 := (65, 89)
  /-- The root window. -/
  root : UInt32 := 0x123
  /-- The window and the event context of the client. -/
  own : UInt32 × UInt32 := (0x400001, 0x400002)
  deriving Repr

/-- What an event says to the four decoders. -/
private structure News where
  complete : Option PresentExt.Complete := none
  notice : Option Vsync.Notice := none
  copied : Option Shm.Completion := none
  change : Option RandR.Change := none
  deriving DecidableEq

private def judgeEvent (c : Codes) (b : ByteArray) (size : Nat) : News := Id.run do
  let tag := byte b 0
  let (present, shm, randr) := c.opcodes
  let (shmEvent, randrEvent) := c.events
  let mut news : News := {}
  if tag == 35 && byte b 1 == present.toNat && present ≥ 128 && number false b 8 2 == 1 &&
      size == 40 then
    let e : PresentExt.Complete := {
      kind := UInt8.ofNat (byte b 10), mode := UInt8.ofNat (byte b 11), context := u32 b 12
      window := u32 b 16, serial := u32 b 20, ust := u64 b 24, msc := u64 b 32 }
    news := { news with complete := some e }
    if e.kind == 1 && (e.window, e.context) == c.own then
      news := { news with notice := some ⟨e.serial, e.msc, e.ust⟩ }
  -- The other events have a type of their own, without the bit of `SendEvent`.
  if tag == shmEvent.toNat && 64 ≤ tag && tag < 128 && shm ≥ 128 &&
      number false b 8 2 == 3 && byte b 10 == shm.toNat then
    news := { news with copied := some ⟨u32 b 4, u32 b 12, u32 b 16⟩ }
  let first := randrEvent.toNat
  if 64 ≤ first && first ≤ 126 && randr ≥ 128 && c.root != 0 then
    let at_ (i : Nat) := u32 b i == c.root
    if tag == first then
      if at_ 12 && at_ 16 then news := { news with change := some .screen }
    else if tag == first + 1 then
      match byte b 1 with
      | 0 => if at_ 8 then news := { news with change := some .crtc }
      | 1 => if at_ 12 then news := { news with change := some .output }
      | 5 => if at_ 8 then news := { news with change := some .resource }
      | _ => pure ()
  return news

/-! ## A second reading: settings -/

private def settingName (s : String) : Bool :=
  (s.splitOn "/").all fun w => match w.toList with
    | [] => false
    | c :: cs => !c.isDigit && (c :: cs).all fun c =>
      ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '_'

/-- The serial and the settings of a property. -/
private def judgeSettings (b : ByteArray) : Read (UInt32 × List (String × XSettings.Entry)) := do
  if b.size > limits.displayReply then throw (.limit .displayReply)
  if b.size < 12 || byte b 0 > 1 then throw .bad
  let big := byte b 0 == 1
  let nat (i n : Nat) : Read Nat := if i + n > b.size then throw .bad else pure (number big b i n)
  let count := number big b 8 4
  if count > limits.eventQueue then throw (.limit .eventQueue)
  -- Every setting needs at least 16 bytes.
  if 16 * count > b.size - 12 then throw .bad
  let mut out : Array (String × XSettings.Entry) := #[]
  let mut p := 12
  for _ in [:count] do
    let kind ← nat p 1
    let n ← nat (p + 2) 2
    if n > limits.paragraphBytes then throw (.limit .paragraphBytes)
    if p + 4 + n > b.size then throw .bad
    let some name := String.fromUTF8? (b.extract (p + 4) (p + 4 + n)) | throw .bad
    if !settingName name || out.any (·.1 == name) then throw .bad
    let q := p + 4 + n + gap n 4
    let changed := UInt32.ofNat (← nat q 4)
    let q := q + 4
    let (value, next) ← match kind with
      | 0 => pure (XSettings.Value.integer (UInt32.ofNat (← nat q 4)).toInt32, q + 4)
      | 1 =>
        let n ← nat q 4
        if n > limits.paragraphBytes then throw (.limit .paragraphBytes)
        let stop := q + 4 + n + gap n 4
        if stop > b.size then throw .bad
        pure (.string (b.extract (q + 4) (q + 4 + n)), stop)
      | 2 =>
        let part (i : Nat) : Read UInt16 := return UInt16.ofNat (← nat (q + 2 * i) 2)
        pure (.color (← part 0) (← part 1) (← part 2) (← part 3), q + 8)
      | _ => throw .bad
    out := out.push (name, ⟨changed, value⟩)
    p := next
  if p != b.size then throw .bad
  return (UInt32.ofNat (number big b 4 4), out.toList)

/-- The preferences in the settings. `none` if one of those in use makes no sense. -/
private def preferences (all : List (String × XSettings.Entry)) : Option XSettings.Preferences := do
  let whole (name : String) : Option (Option Int) := match all.lookup name with
    | none => some none
    | some ⟨_, .integer n⟩ => some (some n.toInt)
    | some _ => none
  let motion ← whole "Gtk/EnableAnimations"
  guard (motion.all fun n => n == 0 || n == 1)
  let plain ← whole "Gdk/UnscaledDPI"
  -- Without the plain value, the scale of the windows is part of the resolution.
  let dots ← if plain.isSome then pure plain else whole "Xft/DPI"
  let textScale ← match dots with
    | none | some (-1) => pure none
    | some n => do
      let factor ← if plain.isSome then pure none else whole "Gdk/WindowScalingFactor"
      let factor := factor.getD 1
      guard (n > 0 && factor > 0)
      pure (some ((n : Rat) / 98304 / (factor : Rat)))
  let theme ← match all.lookup "Net/ThemeName" with
    | none => pure none
    | some ⟨_, .string s⟩ =>
      let name ← String.fromUTF8? s
      guard !(name.toList.contains '\x00')
      pure (some (name.map Char.toLower))
    | some _ => none
  let ends (s : String) := theme.any fun t => s.toList.isSuffixOf t.toList
  let is (s : String) := theme == some s
  let high := is "highcontrast" || is "highcontrastinverse" || is "highcontrast-dark"
  return {
    dark := if ends "-dark" || is "highcontrastinverse" then some true
      else if ends "-light" || is "highcontrast" || is "adwaita" then some false else none
    highContrast := if high then some true else none
    reduceMotion := motion.map (· == 0), textScale }

/-! ## A second reading: file lists -/

private def hexDigit (c : Char) : Option Nat :=
  "0123456789abcdef".toList.idxOf? c.toLower

/-- The bytes of a path in a URI. A slash must not be written as an escape. -/
private def unescaped : List Char → Option (List Nat)
  | [] => some []
  | '%' :: a :: b :: more => do
    let n := 16 * (← hexDigit a) + (← hexDigit b)
    guard (n != 47)
    return n :: (← unescaped more)
  | c :: more => do
    guard (c.toNat < 128 && (c.isAlphanum || "-._~!$&'()*+,;=:@/".toList.contains c))
    return c.toNat :: (← unescaped more)

private def shownSafely (c : Char) : Bool :=
  let n := c.toNat
  let hidden := [(0, 31), (92, 92), (127, 159), (0x61c, 0x61c), (0x200e, 0x200f), (0x2028, 0x202e),
    (0x2066, 0x2069)]
  !hidden.any fun (a, b) => a ≤ n && n ≤ b

/-- The path of a local file. -/
private def localPath (uri : String) : Option String := do
  let cs := uri.toList
  let after (start : String) : Option (List Char) :=
    if (cs.take start.length).map Char.toLower == start.toList then some (cs.drop start.length)
    else none
  let rest ← match after "file://localhost/", after "file:///", after "file://", after "file:/" with
    | some r, _, _, _ | _, some r, _, _ => some r
    | _, _, some _, _ => none
    | _, _, _, r => r
  let bytes ← unescaped rest
  let path ← String.fromUTF8? (bytesOf (47 :: bytes))
  let parts := path.splitOn "/"
  -- Only the last part may be empty, and none may lead elsewhere.
  guard (((parts.drop 1).dropLast.all (· != "")) && !parts.contains "." && !parts.contains ".." &&
    path.toList.all shownSafely)
  return path

private def judgeFiles (b : ByteArray) : Read (List String) := do
  if b.size > limits.clipboard then throw (.limit .clipboard)
  let some text := String.fromUTF8? b | throw .bad
  let lines := text.splitOn "\n"
  let mut out := #[]
  for (line, i) in lines.zipIdx do
    let cs := line.toList
    let returned := cs.getLast? == some '\r'
    let cs := if returned then cs.dropLast else cs
    if cs.contains '\r' || cs.contains '\x00' || (returned && i + 1 == lines.length) then throw .bad
    if cs.isEmpty || cs.head? == some '#' then continue
    if out.size == limits.children then throw (.limit .children)
    let some path := localPath (String.ofList cs) | throw .bad
    out := out.push path
  if out.isEmpty then throw .bad
  return out.toList

/-! ## Cases -/

/-- What is decoded. -/
inductive Kind where
  /-- A reply to this query with the sequence number that the client expects. -/
  | reply (query : Query) (sequence : UInt16)
  /-- An event. -/
  | event (codes : Codes)
  /-- A settings property. -/
  | settings
  /-- A list of dropped files. -/
  | files
  deriving Repr

/-- One input. -/
structure Case where
  /-- The decoder. -/
  kind : Kind
  /-- The bytes before the damage. -/
  input : ByteArray
  /-- What follows a packet in the stream. -/
  after : ByteArray := ByteArray.empty
  /-- Changed bytes. -/
  edits : List (Nat × Nat) := []
  /-- Only so many bytes arrive. -/
  cut : Option Nat := none

/-- The bytes that are decoded. -/
def Case.bytes (c : Case) : ByteArray :=
  let b := edit c.input c.edits
  b.extract 0 (c.cut.getD b.size) ++ c.after

/-! ## Checking -/

/-- How many inputs of a kind were accepted, or how they were refused. -/
structure Count where
  /-- Accepted. -/
  good : Nat := 0
  /-- Malformed. -/
  bad : Nat := 0
  /-- Over a limit. -/
  limits : Nat := 0
  deriving Repr

private def Count.add (c : Count) {α : Type} : Read α → Count
  | .ok _ => { c with good := c.good + 1 }
  | .error (.limit _) => { c with limits := c.limits + 1 }
  | .error _ => { c with bad := c.bad + 1 }

private def Count.full (c : Count) (all : Nat) : Bool :=
  4 * c.good ≥ all / 16 && 0 < c.bad && 0 < c.limits

/-- How the cases ended. -/
structure Stats where
  /-- Checked inputs. -/
  cases : Nat := 0
  /-- Version replies of MIT-SHM. -/
  shm : Count := {}
  /-- Version replies of Present. -/
  present : Count := {}
  /-- Version replies of RandR. -/
  randr : Count := {}
  /-- Lists of monitors. -/
  monitors : Count := {}
  /-- Replies about extensions. -/
  extensions : Count := {}
  /-- Replies to `UseExtension` of XKB. -/
  keyboards : Count := {}
  /-- Key maps of XKB. -/
  symbols : Count := {}
  /-- Extensions that are there with codes in their ranges. -/
  usable : Nat := 0
  /-- Packets of events. -/
  events : Count := {}
  /-- Finished presentations. -/
  completes : Nat := 0
  /-- Those that answer the window's own request. -/
  notices : Nat := 0
  /-- Finished copies from shared memory. -/
  copies : Nat := 0
  /-- Changes of the monitors, by kind. -/
  changes : Nat × Nat × Nat × Nat := (0, 0, 0, 0)
  /-- Settings properties. -/
  settings : Count := {}
  /-- Settings that give preferences. -/
  preferences : Nat := 0
  /-- Settings with a value that makes no sense. -/
  senseless : Nat := 0
  /-- Lists of files. -/
  files : Count := {}
  deriving Repr

/-- Every outcome was reached. -/
def Stats.covered (s : Stats) (count : Nat) : Bool :=
  let (a, b, c, d) := s.changes
  s.cases == count && (count < 20000 ||
    ([s.shm, s.present, s.randr, s.monitors, s.extensions, s.keyboards, s.symbols, s.events, s.settings, s.files].all
        (·.full count) &&
      [s.usable, s.completes, s.notices, s.copies, a, b, c, d, s.preferences, s.senseless].all
        (0 < ·)))

private def reader (b : ByteArray) : Reader := Reader.ofBytes b "fuzz"

/-- Compares a result with the second reader. -/
private def compare {α β : Type} [DecidableEq β] [Repr β] (name : String) (b : ByteArray)
    (expected : Read β) (got : Result α) (value : α → β) : Except String Unit :=
  match expected, got with
  | .ok x, .ok y =>
    if x = value y then .ok () else .error s!"{name}: expected {repr x}, but got {repr (value y)}"
  | .error why, .error e =>
    if refusal e == why && sound b.size e then .ok ()
    else .error s!"{name}: expected a refusal ({repr why}), but got '{e}'"
  | .ok x, .error e => .error s!"{name}: expected {repr x}, but got '{e}'"
  | .error why, .ok y => .error s!"{name}: accepted as {repr (value y)}, expected {repr why}"

private def ofData : Wire.ReplyData → Option Reply
  | .shm v => some (.shm v)
  | .present v => some (.present v)
  | .randr (.version v) => some (.randr v)
  | .randr (.monitors s) => some (.monitors s)
  | .extension there a b c => some (.extension there a b c)
  | .xkb v => some (.keyboard v)
  | .keySymbols (.ok map) => some (.symbols (some map) 0)
  | .keySymbols (.error n) => some (.symbols none n)
  | _ => none

private def ofRandR : RandR.Response → Reply
  | .version v => .randr v
  | .monitors s => .monitors s

/-- The decoder of the extension: the value, and the position after it. -/
private def own (q : Query) (sequence : UInt16) (b : ByteArray) : Option (Result (Reply × Nat)) :=
  match q with
  | .shm => some ((Shm.readVersion limits sequence (reader b)).map fun (v, r) => (.shm v, r.pos))
  | .present =>
    some ((PresentExt.readVersion limits sequence (reader b)).map fun (v, r) => (.present v, r.pos))
  | .randr =>
    some ((RandR.read limits sequence .version (reader b)).map fun (v, r) => (ofRandR v, r.pos))
  | .monitors =>
    some ((RandR.read limits sequence .monitors (reader b)).map fun (v, r) => (ofRandR v, r.pos))
  | .keyboard =>
    some ((Xkb.readVersion sequence (reader b)).map fun (v, r) => (.keyboard v, r.pos))
  | .extension | .symbols => none

private def kindOf : Query → Wire.ReplyKind
  | .shm => .shmVersion
  | .present => .presentVersion
  | .randr => .randr .version
  | .monitors => .randr .monitors
  | .extension => .queryExtension
  | .keyboard => .xkbVersion
  | .symbols => .keySymbols keycodes.1 keycodes.2

private def checkReply (q : Query) (sequence : UInt16) (b : ByteArray) (stats : Stats) :
    Except String Stats := do
  let expected := judgeReply q b
  -- The session's own reader leaves the sequence number to its table.
  let session (b : ByteArray) := (Wire.Reply.read limits (kindOf q) (reader b)).map fun (x, r) =>
    (ofData x.data, x.sequence, r.pos)
  compare "in the session" b (expected.map fun (x, n) => (some x, u16 b 2, n)) (session b) id
  let mine := expected.bind fun x => if u16 b 2 == sequence then .ok x else .error .bad
  -- The decoder for `UseExtension` alone knows no limit. A length other than 0 is wrong there.
  let mine := match q, mine with
    | .keyboard, .error _ => .error .bad
    | _, x => x
  if let some got := own q sequence b then compare "in the extension" b mine got id
  if q == .randr || q == .monitors then
    let kind := if q == .randr then RandR.Expected.version else .monitors
    let whole := mine.bind fun (x, n) => if n == b.size then .ok x else .error .bad
    compare "alone" b whole (RandR.decode limits sequence kind b) ofRandR
  let map : Read XkbMap.SymMap := expected.bind fun (_, n) => symbolsOf b n
  if q == .symbols then
    -- The decoder alone wants one whole reply. Its limit is for the bytes that are there. An announced
    -- length that does not fit them is only wrong.
    let whole := if b.size > limits.displayReply then .error (.limit .displayReply)
      else match map with
        | .ok x => if (packetSize b).toOption == some b.size then .ok x else .error .bad
        | .error _ => .error .bad
    compare "the key map alone" b whole (XkbMap.decode limits keycodes.1 keycodes.2 b) id
  if let .ok (_, size) := expected then
    for n in [0, 7, 8, 31, size - 1] do
      if (session (b.extract 0 n)).isOk || (own q sequence (b.extract 0 n)).any (·.isOk) then
        throw s!"accepted from {n} of {size} bytes"
  let mut stats := stats
  if let .ok (.extension there op event error, _) := expected then
    let data := Wire.ReplyData.extension there op event error
    let check (name : String) (fits : Bool) (got : Result Bool) : Except String Unit :=
      compare name b (if !there then .ok false else if fits then .ok true else .error .bad) got id
    let (op, event, error) := (op.toNat, event.toNat, error.toNat)
    check "Present" (op ≥ 128) ((PresentExt.discover data).map (·.isSome))
    check "MIT-SHM" (op ≥ 128 && 64 ≤ event && event < 128 && error ≥ 128)
      ((Shm.discover data).map (·.isSome))
    -- RandR has two events.
    check "RandR" (op ≥ 128 && 64 ≤ event && event < 127) ((RandR.discover data).map (·.isSome))
    if there && op ≥ 128 && 64 ≤ event && event < 127 && error ≥ 128 then
      stats := { stats with usable := stats.usable + 1 }
  return match q with
    | .shm => { stats with shm := stats.shm.add expected }
    | .present => { stats with present := stats.present.add expected }
    | .randr => { stats with randr := stats.randr.add expected }
    | .monitors => { stats with monitors := stats.monitors.add expected }
    | .extension => { stats with extensions := stats.extensions.add expected }
    | .keyboard => { stats with keyboards := stats.keyboards.add expected }
    | .symbols => { stats with symbols := stats.symbols.add map }

private def checkEvent (c : Codes) (b : ByteArray) (stats : Stats) : Except String Stats := do
  let expected := packetSize b
  let stats := { stats with events := stats.events.add expected }
  let (present, shm, randr) := c.opcodes
  let (shmEvent, randrEvent) := c.events
  let present : PresentExt.Extension := ⟨present⟩
  let ticker : PresentExt.Ticker := ⟨present, c.own.2, c.own.1⟩
  match expected, Wire.ServerEvent.read limits (reader b) with
  | .error why, .error e =>
    unless refusal e == why && sound b.size e do throw s!"expected {repr why}, but got '{e}'"
    return stats
  | .error why, .ok _ => throw s!"an event is accepted, expected {repr why}"
  | .ok size, .error e =>
    -- The core events have rules of their own, which are the business of the target `x11`.
    let code := byte b 0 % 128
    if code < 35 then return stats
    throw s!"an event of {size} bytes is refused: '{e}'"
  | .ok size, .ok (event, r) =>
    unless r.pos == size do throw s!"an event of {size} bytes ends at {r.pos}"
    let news := judgeEvent c b size
    let got : News := {
      complete := PresentExt.complete? present event, notice := ticker.notice? event
      copied := Shm.completion? ⟨shm, shmEvent, 128⟩ event
      change := RandR.change? ⟨randr, randrEvent⟩ c.root event }
    unless got.complete == news.complete do
      throw s!"PresentCompleteNotify: expected {repr news.complete}, but got {repr got.complete}"
    unless got.notice == news.notice do
      throw s!"for the frame clock: {if news.notice.isSome then "nothing" else "a wrong answer"}"
    unless got.copied == news.copied do
      throw s!"ShmCompletion: expected {repr news.copied}, but got {repr got.copied}"
    unless got.change == news.change do
      throw s!"RandR: expected {repr news.change}, but got {repr got.change}"
    let one (b : Bool) := if b then 1 else 0
    let (s, k, o, x) := stats.changes
    return { stats with
      completes := stats.completes + one news.complete.isSome
      notices := stats.notices + one news.notice.isSome
      copies := stats.copies + one news.copied.isSome
      changes := (s + one (news.change == some .screen), k + one (news.change == some .crtc),
        o + one (news.change == some .output), x + one (news.change == some .resource)) }

private def checkSettings (b : ByteArray) (stats : Stats) : Except String Stats := do
  let expected := judgeSettings b
  let stats := { stats with settings := stats.settings.add expected }
  match expected, XSettings.decode limits b with
  | .error why, .error e =>
    unless refusal e == why && sound b.size e do
      throw s!"expected a refusal ({repr why}), but got '{e}'"
    return stats
  | .error why, .ok _ => throw s!"settings are accepted, expected {repr why}"
  | .ok (_, all), .error e => throw s!"{all.length} settings are refused: '{e}'"
  | .ok (serial, all), .ok got =>
    unless got.serial == serial && got.entries.size == all.length do throw "other settings"
    for (name, entry) in all do
      unless got.entries[name]? == some entry do throw s!"another value of {name}"
    match preferences all, got.preferences with
    | some x, .ok y =>
      unless x == y do throw s!"expected {repr x}, but got {repr y}"
      return { stats with preferences := stats.preferences + 1 }
    | none, .error e =>
      unless refusal e == .bad do throw s!"the preferences fail with '{e}'"
      return { stats with senseless := stats.senseless + 1 }
    | some x, .error e => throw s!"expected {repr x}, but got '{e}'"
    | none, .ok y => throw s!"senseless settings give {repr y}"

/-- Checks one input against its second reader. -/
def Case.check (c : Case) (stats : Stats) : Except String Stats := do
  let b := c.bytes
  let stats := { stats with cases := stats.cases + 1 }
  match c.kind with
  | .reply q sequence => checkReply q sequence b stats
  | .event codes => checkEvent codes b stats
  | .settings => checkSettings b stats
  | .files =>
    let expected := judgeFiles b
    compare "files" b expected (FileDrop.decode limits b) fun p => p.files.toList.map (·.path)
    return { stats with files := stats.files.add expected }

/-! ## Generating -/

private def someNumber (bytes : Nat) : Gen Nat := do
  let top := 256 ^ bytes
  Gen.oneOf (Gen.nat 9) [pick 1 [0, top / 2, top / 2 - 1, top - 1], return (← Gen.uint64).toNat % top]

private def number_ (bytes : Nat) : Gen ByteArray := return put false bytes (← someNumber bytes)

/-- A reply with this body behind the eight bytes of its head. -/
private def replyOf (detail : Nat) (sequence : UInt16) (body : ByteArray) : ByteArray :=
  bytesOf [1, detail] ++ put false 2 sequence.toNat ++ put false 4 ((body.size - 24) / 4) ++ body

private def filled (b : ByteArray) (size : Nat) : Gen ByteArray := return b ++ (← noise (size - b.size))

private def someMonitors : Gen ByteArray := do
  let count ← Gen.nat 4
  let primary ← Gen.nat 5
  let mut total := 0
  let mut body := ByteArray.empty
  for i in [:count] do
    let own ← Gen.nat 2
    let (broken, second) := (← oneIn 40, ← oneIn 25)
    let flag := if broken then 2 else if i == primary || second then 1 else 0
    let name ← if ← oneIn 12 then pick 0 [70, 71] else pure (70 + i)
    let size := return max (if ← oneIn 40 then 0 else 1) (← someNumber 2)
    -- A monitor may claim one output more or less than it has. The size of the packet still fits.
    let claimed ← if ← oneIn 25 then pick (own + 1) [own - 1] else pure own
    body := body ++ put false 4 name ++ bytesOf [flag, ← Gen.nat 1] ++ put false 2 claimed ++
      (← number_ 2) ++ (← number_ 2) ++ put false 2 (← size) ++ put false 2 (← size) ++
      (← number_ 4) ++ (← number_ 4)
    for _ in [:own] do
      body := body ++ put false 4 (← if ← oneIn 40 then pure 0 else Gen.natRange 1 99)
    total := total + own
  -- Counts that do not match the packet, or that are too large for it.
  if ← oneIn 9 then total := total + (← pick 1 [2 ^ 30, 2 ^ 32 - 1])
  let count ← if ← oneIn 9 then pick (count + 1) [count - 1, 2 ^ 32 - 1, 178956971] else pure count
  let head ← filled ((← number_ 4) ++ put false 4 count ++ put false 4 total) 24
  return head ++ body

private def someSymbols : Gen ByteArray := do
  let first ← if ← oneIn 9 then pick 7 [20, 255] else Gen.natRange 8 12
  let count ← if ← oneIn 12 then pick 0 [13, 14] else Gen.natRange 1 6
  let mut total := 0
  let mut body := ByteArray.empty
  for _ in [:count] do
    let layouts ← if ← oneIn 25 then pick 5 [15] else Gen.nat 4
    let width ← Gen.nat 4
    let n := layouts * width
    -- A key may say that it has one symbol more or less. The size of the packet still fits.
    let claimed ← if ← oneIn 40 then pick (n + 1) [n - 1, n + 256] else pure n
    body := body ++ (← noise 4) ++ bytesOf [layouts + 16 * (← Gen.nat 15), width] ++ put false 2 claimed
    for _ in [:n] do
      body := body ++ put false 4 (← pick 0x71 [0, 0x40, 0x6ca, 0xffffff, 0xfe03, 2 ^ 32 - 1])
    total := total + n
  if ← oneIn 12 then total := total + (← pick 1 [2, 65535])
  let present ← if ← oneIn 12 then pick 3 [0, 1, 258] else pure 2
  let head ← filled ((← noise 2) ++ bytesOf [8, 255] ++ put false 2 present ++ (← noise 3) ++
    bytesOf [first] ++ put false 2 total ++ bytesOf [← if ← oneIn 12 then pick 0 [count + 1] else pure count]) 32
  return head ++ body

private def someReply : Gen Case := do
  let q ← pick Query.shm [.present, .randr, .monitors, .monitors, .extension, .extension, .keyboard,
    .symbols, .symbols]
  let sequence := UInt16.ofNat (← someNumber 2)
  let body ← match q with
    | .monitors => someMonitors
    | .symbols => someSymbols
    | .extension =>
      let code := pick 128 [127, 64, 63, 126, 129, 255, 0]
      filled (bytesOf [← pick 1 [1, 1, 0, 2], ← pick 140 [128, 127], ← pick 89 [64, 126, 127, ← code],
        ← pick 150 [← code]]) 24
    | _ => filled ((← number_ 2) ++ (← number_ 2)) 24
  let mut b := replyOf (← Gen.nat 2) sequence body
  match ← Gen.nat 24 with
  | 0 => b := edit b [(0, ← pick 0 [2, 35, 128, 129, 163])]
  | 1 => b := b.extract 0 4 ++ put false 4 (← pick 1 [142, 143, 2 ^ 32 - 1, 2 ^ 30]) ++ b.extract 8 b.size
  | 2 => b := b ++ (← noise 4)
  -- One word more than announced for the kind, but in the count.
  | 3 => b := replyOf 1 sequence (body ++ (← noise 4))
  | _ => pure ()
  let expected ← if ← oneIn 12 then pure (sequence + 1) else pure sequence
  return { kind := .reply q expected, input := b }

private def someEvent : Gen Case := do
  let codes : Codes ← if ← oneIn 9 then
      pure { opcodes := (← pick 140 [127], ← pick 130 [127], ← pick 141 [127])
             events := (← pick 65 [63, 127], ← pick 89 [126, 127, 63]), root := ← pick 0x123 [0] }
    else pure {}
  let (present, shm, randr) := codes.opcodes
  let (shmEvent, randrEvent) := codes.events
  let mostly (x : Nat) (more : List Nat) : Gen Nat := do
    if ← oneIn 12 then pick x more else return x
  let root := put false 4 (← mostly codes.root.toNat [0, 0x124])
  let sequence ← number_ 2
  let mut b ← match ← Gen.nat 2 with
    | 0 =>
      let kind ← pick 1 [1, 0]
      let words ← mostly 2 [0, 1, 3]
      filled (bytesOf [35, ← mostly present.toNat [shm.toNat, randr.toNat]] ++ sequence ++
        put false 4 words ++ put false 2 (← mostly 1 [0, 2, 257]) ++ bytesOf [kind, ← Gen.nat 3] ++
        put false 4 (← mostly codes.own.2.toNat [9]) ++ put false 4 (← mostly codes.own.1.toNat [9]) ++
        (← number_ 4) ++ (← number_ 8) ++ (← number_ 8)) (32 + 4 * words)
    | 1 =>
      filled (bytesOf [← mostly shmEvent.toNat [shmEvent.toNat + 1, 64], ← Gen.nat 255] ++ sequence ++
        (← number_ 4) ++ put false 2 (← mostly 3 [4, 2, 259]) ++
        bytesOf [← mostly shm.toNat [randr.toNat, 0], ← Gen.nat 255] ++ (← number_ 4) ++ (← number_ 4)) 32
    | _ =>
      let first := randrEvent.toNat
      match ← Gen.nat 4 with
      | 0 =>
        filled (bytesOf [first, ← Gen.nat 255] ++ sequence ++ (← number_ 4) ++ (← number_ 4) ++ root ++
          put false 4 (← mostly codes.root.toNat [9])) 32
      | 1 =>
        filled (bytesOf [first + 1, 1] ++ sequence ++ (← number_ 4) ++ (← number_ 4) ++ root) 32
      | n =>
        let middle ← if n == 4 then number_ 4 else pure root
        filled (bytesOf [first + 1, ← pick 0 [5, 2, 3]] ++ sequence ++ (← number_ 4) ++
          middle ++ root) 32
  match ← Gen.nat 24 with
  -- `SendEvent` sets the highest bit.
  | 0 | 1 => b := edit b [(0, byte b 0 % 128 + 128)]
  | 2 => b := b.extract 0 4 ++ put false 4 (← pick 1 [142, 143, 2 ^ 32 - 1]) ++ b.extract 8 b.size
  | 3 => b := edit b [(0, ← Gen.nat 255)]
  | _ => pure ()
  return { kind := .event codes, input := b }

private def someSettings : Gen Case := do
  let big ← Gen.bool
  let names := ["Net/ThemeName", "Gtk/EnableAnimations", "Xft/DPI", "Gdk/WindowScalingFactor",
    "Gdk/UnscaledDPI", "_x/Y1", "Net/IconThemeName", "a"]
  let count ← Gen.nat 6
  let mut out := ByteArray.empty
  let mut names := names.drop (← Gen.nat 5) ++ names
  if ← Gen.bool then names := names.reverse
  for name in names.eraseDups.take count do
    let name ← if ← oneIn 25 then
        pick "" ["/a", "a/", "a//b", "1a", "a/1", "a-b", "ä", "a", String.ofList (List.replicate 40 'b'),
          String.ofList (List.replicate 41 'b')]
      else pure name
    let color ← oneIn 6
    let usual := if name == "Net/ThemeName" then 1 else if color then 2 else 0
    let kind ← if ← oneIn 25 then Gen.nat 4 else pure usual
    let value ← match kind with
      | 1 =>
        let s ← pick "Adwaita" ["Adwaita-dark", "HighContrast", "HighContrastInverse", "X-Light", "",
          "HighContrast-Dark", "a\x00", "-dark", String.ofList (List.replicate 40 'x'),
          String.ofList (List.replicate 41 'x')]
        let s := if ← oneIn 25 then bytesOf [255] else s.toUTF8
        pure (put big 4 s.size ++ s ++ (← noise (gap s.size 4)))
      | 2 => noise 8
      | _ =>
        let n ← if ← oneIn 9 then someNumber 4 else
          pick 1 (if name.endsWith "DPI" then [98304, 122880, 147456, 2 ^ 32 - 1, 0]
            else [1, 0, 2, 3])
        pure (put big 4 n)
    let bytes := name.toUTF8
    out := out ++ bytesOf [kind, ← Gen.nat 255] ++ put big 2 bytes.size ++ bytes ++
      (← noise (gap bytes.size 4)) ++ put big 4 (← someNumber 4) ++ value
  let said ← if ← oneIn 20 then pick (count + 1) [9, 10, 2 ^ 32 - 1, count - 1] else pure count
  let more ← if ← oneIn 25 then noise (← Gen.natRange 1 600) else pure ByteArray.empty
  let order ← if ← oneIn 40 then pure 2 else pure (if big then 1 else 0)
  return { kind := .settings
           input := bytesOf [order] ++ (← noise 3) ++ put big 4 (← someNumber 4) ++
             put big 4 said ++ out ++ more }

private def someFiles : Gen Case := do
  let mut out := ""
  let lines ← if ← oneIn 9 then Gen.natRange 7 11 else Gen.nat 4
  for i in [:lines] do
    let start ← if ← oneIn 25 then
        pick "http:///" ["file://host/", "file:", "file://", "/", "", "file:////", "file:/%", "file"]
      else pick "file:///" ["file:/", "file://localhost/", "FILE:///", "File://LocalHost/"]
    let path ← if ← oneIn 9 then
        pick "a%2Fb" ["a/../b", "..", "a/..", "./a", ".", "a//b", "a%2", "a%", "a%zz", "%ff", "a b", "a?b",
          "a#b", "ä", "%00", "%0a", "%5C", "%7f", "%c2%80", "%e2%80%8e", "%e2%80%ae", "%D8%9C",
          "%e2%81%a6", "%2e%2E/x", "a%2f", "%ed%a0%80"]
      else pick "a" ["home/me/x.txt", "a%20b", "%C3%A4/%e2%82%ac", "a/", "...", "a;b=c,(d)", "%25",
        ".hidden", "a..b", "%F0%9f%98%80"]
    let line ← match ← Gen.nat 12 with
      | 0 => pick "" ["# a comment", "#"]
      | _ => pure (start ++ path)
    let stop ← if i + 1 == lines then pick "" ["\r\n", "\n"] else
      if ← oneIn 40 then pick "\r" ["\n\r", "\x00\n", "\r\r\n"] else pick "\r\n" ["\r\n", "\n"]
    out := out ++ line ++ stop
  if ← oneIn 25 then
    -- Just within and just over the bound of the size.
    let size := 298 + (← Gen.nat 4) - out.utf8ByteSize
    out := "#" ++ String.ofList (List.replicate (size - 2) 'c') ++ "\n" ++ out
  return { kind := .files, input := out.toUTF8 }

/-- An input for one of the decoders, whole or damaged. -/
def gen : Gen Case := do
  let c ← Gen.oneOf someReply [someReply, someEvent, someSettings, someFiles]
  let size := c.input.size
  let after ← match c.kind with
    | .reply .. | .event _ => if ← oneIn 4 then noise (← Gen.natRange 1 40) else pure ByteArray.empty
    | _ => pure ByteArray.empty
  let c := { c with after }
  match ← Gen.nat 14 with
  | 0 => return { c with cut := some (← Gen.nat size), after := ByteArray.empty }
  | 1 | 2 => return { c with edits := ← someEdits size }
  | 3 =>
    if ← oneIn 9 then return { c with input := ← noise (← Gen.nat 80) }
    return c
  | _ => return c

/-! ## Reducing and running -/

/-- Simpler inputs: shorter ones with less damage. -/
def Case.shrink (c : Case) : List Case :=
  (if c.cut.isSome then [{ c with cut := none }] else []) ++
    (shrinkBytes c.after).map ({ c with after := · }) ++
    (shrinkList Shrink.shrink c.edits).map ({ c with edits := · }) ++
    (shrinkBytes c.input).map ({ c with input := · })

/-- One case, a function of the seed and its number only. A failure comes reduced. -/
def trial (seed index : Nat) (stats : Stats) : Except String Stats :=
  Common.trial gen Case.bytes Case.shrink Case.check {} seed index stats

end Tests.Fuzz.X11Ext
