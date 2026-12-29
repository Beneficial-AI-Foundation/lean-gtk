import LeanGtk.App.Hello
import LeanGtk.Backend.X11.Multi
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # RandR replies written by hand (review/PLAN.md §8, Plan.md §4.10 B-1, B-3, B-6)

The bytes follow `RRQueryVersion` and `RRGetMonitors` in the X.Org document randrproto.txt, and the
limits and the strictness follow `docs/readers-x11.md`. No byte and no expected value was taken from
the reader. X11 has one byte order for each connection, and lean-gtk always asks for the low byte
first, so there is no second order here: a frame with the high byte first must be refused.

A refused case always stands beside an accepted one that differs in one field.
-/

namespace Tests.X11.RandRReader
open LeanGtk LeanGtk.Bytes LeanGtk.X11 LeanGtk.X11.Wire LeanGtk.X11.RandR

/-- `b` with the bytes `xs` from `start` on. -/
private def patch (b : ByteArray) (start : Nat) (xs : List UInt8) : ByteArray :=
  (xs.zipIdx start).foldl (fun b (x,i) => b.set! i x) b

/-- The labels of the checks that do not hold. -/
private def failed (xs : List (String × Bool)) : List String :=
  xs.filterMap fun (name,ok) => if ok then none else some name

private def report (group : String) (xs : List (String × Bool)) : IO Nat := do
  let mut n := 0
  for name in failed xs do n := n + (← Tests.expect s!"{group}: {name}" false)
  return n

/-! ## Fixtures -/

/-- Version 1.5, as the answer to request 0x0207. -/
private def version : ByteArray :=
  ⟨#[1,0, 0x07,0x02, 0,0,0,0,  1,0,0,0, 5,0,0,0,  0,0,0,0, 0,0,0,0, 0,0,0,0, 0,0,0,0]⟩

/-- Two monitors as the answer to request 0x012A. 15 words follow the first 32 bytes:
two records of 24 bytes and three outputs of 4. -/
private def monitors : ByteArray :=
  ⟨#[1,0, 0x2A,0x01, 15,0,0,0,  0x78,0x56,0x34,0x12, 2,0,0,0, 3,0,0,0,
     0,0,0,0, 0,0,0,0, 0,0,0,0,
     -- 32: name 300, primary, not automatic, two outputs
     0x2C,0x01,0,0, 1,0, 2,0,
     -- 40: x −1280, y 100, 1280 × 1024 pixels, 376 × 301 mm
     0x00,0xFB, 0x64,0x00, 0x00,0x05, 0x00,0x04, 0x78,0x01,0,0, 0x2D,0x01,0,0,
     -- 56: outputs 0x41 and 0x10000042
     0x41,0,0,0, 0x42,0,0,0x10,
     -- 64: name 301, not primary, automatic, one output
     0x2D,0x01,0,0, 0,1, 1,0,
     -- 72: x 0, y −8, 1920 × 1080 pixels, unknown size
     0,0, 0xF8,0xFF, 0x80,0x07, 0x38,0x04, 0,0,0,0, 0,0,0,0,
     -- 88: output 0x43
     0x43,0,0,0]⟩

private def left : Monitor := ⟨300,true,false,-1280,100,1280,1024,376,301,#[0x41,0x10000042]⟩
private def right : Monitor := ⟨301,false,true,0,-8,1920,1080,0,0,#[0x43]⟩
private def expected : Snapshot := ⟨0x12345678,#[left,right]⟩

/-! ## Both decoders -/

/-- The answer of the decoder of a whole buffer and of the one that the session uses. They must
say the same: `none` stands for two that differ. -/
private def answer (lim : Limits) (sequence : UInt16) (kind : Expected) (b : ByteArray) :
    Option (Result Response) :=
  let alone := decode lim sequence kind b
  let session : Result Response := do
    let (r,rest) ← Reply.read lim (.randr kind) (Reader.ofBytes b "X11")
    let .randr v := r.data | throw (.notFound "a RandR reply")
    if r.sequence != sequence || !rest.atEnd then throw (.notFound "this reply alone")
    return v
  match alone,session with
  | .ok a,.ok b => if a == b then some (.ok a) else none
  | .error a,.error _ => some (.error a)
  | _,_ => none

private def gives (kind : Expected) (sequence : UInt16) (b : ByteArray) (v : Response)
    (lim := Limits.default) : Bool :=
  match answer lim sequence kind b with | some (.ok x) => x == v | _ => false

private def refused (kind : Expected) (sequence : UInt16) (b : ByteArray)
    (lim := Limits.default) : Bool :=
  match answer lim sequence kind b with | some (.error _) => true | _ => false

/-- Refused because of this limit, with the value and the bound that go with it. -/
private def limited (kind : Expected) (sequence : UInt16) (b : ByteArray) (lim : Limits)
    (which : LimitKind) (value bound : Nat) : Bool :=
  match answer lim sequence kind b with
  | some (.error e) => e == .limitExceeded which value bound
  | _ => false

private def shows (b : ByteArray) (ms : Array Monitor) : Bool :=
  gives .monitors 0x012A b (.monitors ⟨0x12345678,ms⟩)

private def denies (b : ByteArray) : Bool := refused .monitors 0x012A b

/-! ## Version -/

private def versions (_ : Unit) : List (String × Bool) :=
  let ok := fun (b : ByteArray) (a c : UInt32) => gives .version 0x0207 b (.version ⟨a,c⟩)
  let no := fun (b : ByteArray) => refused .version 0x0207 b
  [ ("version 1.5",ok version 1 5),
    ("all four bytes of both numbers",
      ok (patch version 8 [4,3,2,1,8,7,6,5]) 0x01020304 0x05060708),
    ("unused bytes may hold anything",
      ok (patch (patch version 1 [255]) 16 (List.replicate 16 255)) 1 5),
    ("a tag of an error",no (patch version 0 [0])),
    ("a tag of an event",no (patch version 0 [2])),
    ("low byte of the sequence number",no (patch version 2 [8])),
    ("high byte of the sequence number",no (patch version 3 [3])),
    ("sequence number with the high byte first",no (patch version 2 [2,7])),
    ("one word that a version has not",no (patch version 4 [1] ++ ⟨#[0,0,0,0]⟩)),
    ("one byte too many",no (version.push 0)),
    ("a second reply behind it",no (version ++ version)),
    ("every proper prefix",(List.range 32).all fun i => no (version.extract 0 i)),
    ("the limit is exactly the reply",
      gives .version 0x0207 version (.version ⟨1,5⟩) {Limits.default with displayReply := 32}),
    ("one byte above the limit",
      limited .version 0x0207 version {Limits.default with displayReply := 31} .displayReply 32 31),
    ("which versions have GetMonitors",
      [(1,5,true),(1,6,true),(1,0xffffffff,true),(1,4,false),(1,0,false),(2,5,false),(0,5,false),
        (0x10001,5,false)].all fun (a,b,yes) => (Version.mk a b).supported == yes) ]

/-! ## Monitors -/

/-- The first monitor without its two outputs: 13 words and one output in all. -/
private def noOutput : ByteArray :=
  patch (patch (patch (monitors.extract 0 56 ++ monitors.extract 64 92) 4 [13]) 16 [1]) 38 [0]

/-- Only the first 32 bytes, with both counts zero. -/
private def noMonitor : ByteArray := patch (patch (patch (monitors.extract 0 32) 4 [0]) 12 [0]) 16 [0]

/-- A third monitor behind the two: 21 words, three monitors, three outputs. Its first eight bytes are given. -/
private def three (head : List UInt8) : ByteArray :=
  patch (patch monitors 4 [21]) 12 [3] ++
    ⟨head.toArray ++ #[0x80,0x07,0,0, 0x20,0x03,0x58,0x02, 1,0,0,0, 2,0,0,0]⟩

private def shapes (_ : Unit) : List (String × Bool) :=
  [ ("two monitors",shows monitors #[left,right]),
    ("a monitor without outputs",shows noOutput #[{left with outputs := #[]},right]),
    ("no monitor",shows noMonitor #[]),
    ("three monitors",
      shows (three [0x2E,1,0,0, 0,0,0,0]) #[left,right,⟨302,false,false,1920,0,800,600,1,2,#[]⟩]),
    ("unused bytes may hold anything",
      shows (patch (patch monitors 1 [255]) 20 (List.replicate 12 255)) #[left,right]),
    ("one output twice",shows (patch monitors 60 [0x41,0,0,0]) #[{left with outputs := #[0x41,0x41]},right]),
    ("no primary monitor",shows (patch monitors 36 [0]) #[{left with primary := false},right]),
    ("the second is primary",
      shows (patch (patch monitors 36 [0]) 68 [1])
        #[{left with primary := false},{right with primary := true}]),
    ("both are automatic",shows (patch monitors 37 [1]) #[{left with automatic := true},right]),
    ("the ends of a signed position",
      shows (patch monitors 40 [0x00,0x80,0xFF,0x7F]) #[{left with x := -32768,y := 32767},right]),
    ("the ends of a size, which has no sign",
      shows (patch monitors 44 [1,0,0xFF,0xFF]) #[{left with width := 1,height := 65535},right]),
    ("the ends of a physical size",
      shows (patch monitors 48 [0,0,0,0,0xFF,0xFF,0xFF,0xFF])
        #[{left with widthMM := 0,heightMM := 0xffffffff},right]),
    ("a name with all its bytes",
      shows (patch monitors 32 [0x2D,0x01,0,0x80]) #[{left with name := 0x8000012D},right]) ]

private def malformed (_ : Unit) : List (String × Bool) :=
  let bad := fun (start : Nat) (xs : List UInt8) => denies (patch monitors start xs)
  [ ("a tag of an error",bad 0 [0]),
    ("a tag of an event",bad 0 [2]),
    ("low byte of the sequence number",bad 2 [0x2B]),
    ("high byte of the sequence number",bad 3 [2]),
    ("one word too few",bad 4 [14]),
    ("one word too few, and the bytes too",denies (patch (monitors.extract 0 88) 4 [14])),
    ("one word too many",bad 4 [16]),
    ("one word too many, and the bytes too",denies (patch monitors 4 [16] ++ ⟨#[0x44,0,0,0]⟩)),
    ("the length with the high byte first",bad 4 [0,0,0,15]),
    ("one monitor too few",bad 12 [1]),
    ("one monitor too many",bad 12 [3]),
    ("no monitor in a body that has two",bad 12 [0]),
    -- 24 · 2²⁹ = 3 · 2³², so a product of 32 bits would be right.
    ("a count of monitors whose size wraps",bad 12 [2,0,0,0x20]),
    ("one output too few",bad 16 [2]),
    ("one output too many",bad 16 [4]),
    -- 4 · 2³⁰ = 2³².
    ("a count of outputs whose size wraps",bad 16 [3,0,0,0x40]),
    -- The size is right again: one monitor less is worth six outputs.
    ("six outputs instead of a monitor",denies (patch (patch monitors 12 [1]) 16 [9])),
    ("a monitor without a name",bad 32 [0,0]),
    ("two monitors with one name",bad 32 [0x2D]),
    ("a primary flag of 2",bad 36 [2]),
    ("a primary flag of 255",bad 36 [255]),
    ("an automatic flag of 2",bad 37 [2]),
    ("two primary monitors",bad 68 [1]),
    ("the first and the third are primary",denies (three [0x2E,1,0,0, 1,0,0,0])),
    ("the first and the third have one name",denies (three [0x2C,1,0,0, 0,0,0,0])),
    ("an output count that is one too low",bad 38 [1]),
    ("an output count that is one too high",bad 38 [3]),
    ("an output count with the high byte first",bad 38 [0,2]),
    ("more outputs than the reply has",bad 38 [0xFF,0xFF]),
    ("the last monitor has an output too many",bad 70 [2]),
    ("the last monitor has an output too few",bad 70 [0]),
    ("no width",bad 44 [0,0]),
    ("no height",bad 46 [0,0]),
    ("no width in the last monitor",bad 76 [0,0]),
    ("an output without a name",bad 56 [0]),
    ("the last output without a name",bad 88 [0]),
    ("one byte too many",denies (monitors.push 0)),
    ("a second reply behind it",denies (monitors ++ version)),
    ("every proper prefix",(List.range 92).all fun i => denies (monitors.extract 0 i)),
    ("a version reply read as monitors",refused .monitors 0x0207 version),
    ("monitors read as a version",refused .version 0x012A monitors) ]

/-- Refused with an error that points before this byte: the check comes before the loop that it guards. -/
private def early (start : Nat) (xs : List UInt8) (stop : Nat) : Bool :=
  -- With this limit only the size can refuse a count that wraps.
  match decode {Limits.default with children := 0xffffffff} 0x012A .monitors (patch monitors start xs) with
  | .error (.malformed _ at_ _) => at_ < stop
  | _ => false

private def order (_ : Unit) : List (String × Bool) :=
  [ ("the counts are compared with the size before the first record",
      early 12 [3] 33 && early 12 [2,0,0,0x20] 33 && early 16 [4] 33 && early 16 [3,0,0,0x40] 33),
    ("the outputs of a monitor are compared with the rest before they are read",
      early 38 [4] 56 && early 38 [0xFF,0xFF] 56 && early 70 [2] 88) ]

/-- Two monitors and three outputs are five entries of `children`. -/
private def limits (_ : Unit) : List (String × Bool) :=
  let d := Limits.default
  [ ("exactly the entries",gives .monitors 0x012A monitors (.monitors expected) {d with children := 5}),
    ("one entry above the limit",refused .monitors 0x012A monitors {d with children := 4}),
    ("exactly the bytes",gives .monitors 0x012A monitors (.monitors expected) {d with displayReply := 92}),
    ("one byte above the limit",
      limited .monitors 0x012A monitors {d with displayReply := 91} .displayReply 92 91) ]

/-! ## Framing: what a stream still needs, and where a reply ends -/

/-- 32 bytes and 2³² − 1 words. A function would parse so large a number again on every call. -/
@[noinline] private def longest : Nat := 17179869212

private def framing (_ : Unit) : List (String × Bool) := Id.run do
  let needs := fun (b : ByteArray) (n : Nat) =>
    match Packet.inspect Limits.default (Reader.ofBytes b) with | .ok (.need k) => k == n | _ => false
  let stop := fun (sequence : UInt16) (kind : Expected) (b : ByteArray) =>
    match RandR.read Limits.default sequence kind (Reader.ofBytes b) with
    | .ok (_,r) => some r.pos | .error _ => none
  -- Only the head is there. 0x3FFFF8 words are 16 MiB with the first 32 bytes.
  let head := fun (words : List UInt8) => (⟨#[1,0,0x2A,1] ++ words.toArray⟩ : ByteArray)
  return [
    ("the header first",(List.range 8).all fun i => needs (monitors.extract 0 i) (8-i)),
    ("then the rest of the reply",(List.range 84).all fun i => needs (monitors.extract 0 (i+8)) (84-i)),
    ("the largest length that the limit allows",needs (head [0xF8,0xFF,0x3F,0]) 0xFFFFF8),
    ("one word above the limit, with the head alone",
      Packet.inspect Limits.default (Reader.ofBytes (head [0xF9,0xFF,0x3F,0])) matches
        .error (.limitExceeded .displayReply 16777220 16777216)),
    ("the largest length there is, with the head alone",
      Packet.inspect Limits.default (Reader.ofBytes (head [0xFF,0xFF,0xFF,0xFF])) matches
        .error (.limitExceeded .displayReply longest 16777216)),
    ("a reply leaves the next one alone",
      stop 0x012A .monitors (monitors ++ version) == some 92 &&
        stop 0x0207 .version (version ++ monitors) == some 32),
    ("a short body takes nothing from the next reply",
      (stop 0x012A .monitors (patch (monitors.extract 0 88) 4 [14] ++ version)).isNone) ]

/-! ## The extension and its events -/

private def ext : Extension := ⟨140,90⟩

private def codes (_ : Unit) : List (String × Bool) :=
  let found := fun (present major first : UInt8) =>
    let b : ByteArray := ⟨#[1,0,3,0,0,0,0,0,present,major,first,147] ++ Array.replicate 20 0⟩
    match Reply.read Limits.default .queryExtension (Reader.ofBytes b) with
    | .ok (r,_) => some (discover r.data)
    | .error _ => none
  let is := fun (r : Option (Result (Option Extension))) (e : Option Extension) =>
    match r with | some (.ok x) => x == e | _ => false
  let no := fun (r : Option (Result (Option Extension))) => r matches some (.error _)
  [ ("an extension",is (found 1 140 90) (some ext)),
    ("no extension",is (found 0 0 0) none),
    ("the lowest codes",is (found 1 128 64) (some ⟨128,64⟩)),
    ("the highest codes",is (found 1 255 126) (some ⟨255,126⟩)),
    ("an opcode of the core",no (found 1 127 90)),
    ("an event of the core",no (found 1 140 63)),
    ("no room for the second event",no (found 1 140 127)),
    ("another reply",(discover (.selectionOwner 1)) matches .error _) ]

/-- The four changes with the root 0x0403022A, each with its root words. -/
private def events (_ : Unit) : List (String × Bool) := Id.run do
  let root : List UInt8 := [0x2A,2,3,4]
  let id : UInt32 := 0x0403022A
  let make := fun (code detail : UInt8) (at_ : List Nat) =>
    at_.foldl (fun b i => patch b i root)
      (patch ⟨Array.replicate 32 0⟩ 0 [code,detail,9,0,0x11,0x22,0x33,0x44])
  let change := fun (b : ByteArray) =>
    match ServerEvent.decode Limits.default b with | .ok e => change? ext id e | .error _ => none
  let mut out := []
  for (name,code,detail,at_,kind) in [("screen",90,1,[12,16],Change.screen),("CRTC",91,0,[8],.crtc),
      ("output",91,1,[12],.output),("resources",91,5,[8],.resource)] do
    let b := make code detail at_
    out := out ++ [
      (s!"{name}: accepted",change b == some kind),
      (s!"{name}: each byte of the root",at_.all fun i => (List.range 4).all fun k =>
        (change (b.set! (i+k) (b[i+k]! + 1))).isNone),
      (s!"{name}: sent by a client",(change (b.set! 0 (code+128))).isNone),
      (s!"{name}: another code",(change (b.set! 0 (code+2))).isNone && (change (b.set! 0 (code-2))).isNone),
      (s!"{name}: every prefix",(List.range 32).all fun i => (change (b.extract 0 i)).isNone)]
  -- Properties, providers, leases, and numbers that the document does not name.
  let other := [2,3,4,6,7,255].all fun d => (change (make 91 d [8,12])).isNone
  return out ++ [("another kind of the second event",other)]

/-! ## Through the byte stream of the connection -/

private def lim := {Limits.default with eventQueue := 18, msgsPerFrame := 1, displayReply := 2048}
private abbrev S := X11.Multi.State Nat Nat Nat Nat lim

private def frame (bytes : Array UInt8) : ByteArray := ⟨bytes ++ Array.replicate (32-bytes.size) 0⟩

-- A screen with one TrueColor visual, two key codes and the root window 42.
private def setup : ByteArray :=
  ⟨#[1,0,11,0,0,0,29,0,
     7,0,0,0, 0,0,32,0, 255,255,31,0, 0,0,0,0,
     3,0,255,255, 1,1,0,1, 32,32,8,9, 0,0,0,0,
     88,89,90,0,
     24,32,32,0,0,0,0,0,
     42,0,0,0, 44,0,0,0, 255,255,255,0, 0,0,0,0, 0,0,0,0,
     0,4,0,3, 16,1,204,0, 1,0,1,0, 53,0,0,0, 0,1,24,1,
     24,0,1,0,0,0,0,0,
     53,0,0,0, 4,8,0,1, 0,0,255,0, 0,255,0,0, 255,0,0,0, 0,0,0,0]⟩

private def app : Program Nat Nat Nat Nat where
  init := (0,[])
  update i n := (n+i,[])
  scene n := Window "Test" (Button (toString n) 1)

private structure Round where
  state : S
  wire : ByteArray := {}
  reports : Nat := 0

private def send (s : S) (input : X11.Multi.Input Nat Nat) : Option Round := do
  let mut r : Round := {state := s}
  let mut event := input
  for _ in [:200] do
    let (next,o) ← (LeanGtk.X11.Multi.step r.state event).toOption
    guard o.exit.isNone
    r := ⟨next,r.wire ++ o.display,r.reports + o.outputs.size⟩
    if !o.more then return r
    event := .pump
  none

private def seen (s : S) : Option Snapshot := s.session.bind (·.monitors)

/-- The state in which the server owes the reply to `QueryVersion`, which is request 13. -/
private def beforeVersion (fonts : LayoutFonts lim) : Option S := do
  let cfg : X11.Backend.Config Nat lim :=
    {startup := {title := "Test",size := ⟨32,32⟩},fonts,quantum := 3,host.interval := 20}
  let (s,_) ← (X11.Multi.start app cfg (now := 1000)).toOption
  let mut bytes := setup
  for n in [1:10] do bytes := bytes ++ frame #[1,0,n.toUInt8,0,0,0,0,0,100+n.toUInt8]
  bytes := bytes ++ frame #[1,0,10] ++ frame #[1,0,11] ++ frame #[1,0,12,0,0,0,0,0,1,140,90]
  let r ← send s (.display bytes)
  guard (r.wire.extract (r.wire.size-12) r.wire.size == ⟨#[140,0,3,0,1,0,0,0,5,0,0,0]⟩)
  return r.state

private def versionReply : ByteArray := patch version 2 [13,0]
private def monitorReply : ByteArray := patch monitors 2 [15,0]
/-- The keyboard, which the client asks for when it has the monitors. -/
private def keyboardReply : ByteArray :=
  frame #[1,2,16,0,4] ++ ⟨#[97,0,0,0, 65,0,0,0, 98,0,0,0, 66,0,0,0]⟩ ++ frame #[1,0,17]
/-- `SelectInput` for the four changes of root 42, and `GetMonitors` for its active monitors. -/
private def questions : ByteArray := ⟨#[140,4,3,0,42,0,0,0,71,0,0,0, 140,42,3,0,42,0,0,0,1,0,0,0]⟩

private def streams (fonts : LayoutFonts lim) : List (String × Bool) := Id.run do
  let some s := beforeVersion fonts | return [("the start of a connection",false)]
  let some asked := send s (.display versionReply) | return [("a whole version reply",false)]
  let some shown := send asked.state (.display monitorReply) | return [("a whole monitor reply",false)]
  let some ready := send shown.state (.display keyboardReply) | return [("the keyboard",false)]
  let rejected := fun (t : S) (b : ByteArray) => (send t (.display b)).isNone
  let cut := fun (t : S) (b : ByteArray) (i : Nat) (good : Round → Bool) => Id.run do
    let some x := send t (.display (b.extract 0 i)) | return false
    let some y := send x.state (.display (b.extract i b.size)) | return false
    return x.state.buffered == i && x.wire.isEmpty && x.reports == 0 && seen x.state == seen t && good y
  let single := Id.run do
    let mut t := asked.state
    for i in [:92] do
      if (seen t).isSome || t.buffered != i then return false
      let some r := send t (.display (monitorReply.extract i (i+1))) | return false
      t := r.state
    return seen t == some expected && t.buffered == 0
  return [
    ("the version leads to the two questions",asked.wire == questions && (seen asked.state).isNone),
    ("the monitors are stored",seen shown.state == some expected),
    ("the window opens afterwards",ready.reports > 0 && ready.state.runtime.isSome),
    ("the version in two reads",
      (List.range 31).all fun i => cut s versionReply (i+1) fun y => y.wire == questions),
    ("the monitors in two reads",
      (List.range 91).all fun i => cut asked.state monitorReply (i+1) fun y =>
        seen y.state == some expected && y.wire == shown.wire),
    ("the monitors one byte at a time",single),
    ("both replies in one read",
      match send s (.display (versionReply ++ monitorReply)) with
      | some r => seen r.state == some expected && r.wire == questions ++ shown.wire
      | none => false),
    ("a sequence number that was not asked",
      rejected asked.state (patch monitorReply 2 [14]) && rejected asked.state (patch monitorReply 2 [16]) &&
      rejected asked.state (patch monitorReply 3 [1]) && rejected s (patch versionReply 2 [12])),
    ("the same reply a second time",
      rejected shown.state monitorReply && rejected asked.state (monitorReply ++ monitorReply)),
    ("a malformed reply ends the connection",
      rejected asked.state (patch monitorReply 36 [2]) && rejected asked.state (patch monitorReply 12 [1])),
    ("also in two reads",
      match send asked.state (.display (monitorReply.extract 0 60)) with
      | some r => rejected r.state (patch monitorReply 88 [0] |>.extract 60 92) &&
          !rejected r.state (monitorReply.extract 60 92)
      | none => false),
    ("a length above the limit is refused with the head alone",
      -- 504 words and 32 bytes are the 2048 bytes of the limit.
      !rejected asked.state ((patch monitorReply 4 [0xF8,1]).extract 0 8) &&
      rejected asked.state ((patch monitorReply 4 [0xF9,1]).extract 0 8)),
    ("an older version leaves the monitors out",
      match send s (.display (patch versionReply 12 [4])) with
      | some r => (seen r.state).isNone && r.wire[0]? == some 101
      | none => false) ]

/-- All of it. `Tests.X11.RandR` runs this suite with its own checks. -/
def suite : Suite where
  name := "x11.randr-reader"
  run := do
    let a ← report "RandR version" (versions ())
    let b ← report "RandR monitors" (shapes ())
    let c ← report "RandR malformed" (malformed ())
    let d ← report "RandR limits" (limits ())
    let o ← report "RandR order of checks" (order ())
    let e ← report "RandR framing" (framing ())
    let f ← report "RandR extension" (codes ())
    let g ← report "RandR events" (events ())
    let bytes ← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "RandR font" false
    let h ← report "RandR stream" (streams (LayoutFonts.single face))
    return a+b+c+d+e+f+g+h+o

end Tests.X11.RandRReader
