import LeanGtk.Backend.Mac.Loop
import LeanGtk.View.DragDrop
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives
import Tests.Fuzz.Common
import Tests.Kit.Suite

/-! # Files from outside on macOS (Plan.md §4.10 B-1, B-6, §4.11 C-4; docs/requests-plan.md §5.9)

Fixed cases, and a seeded campaign over damaged records and replies. In the campaign a second reader
takes the fields at their offsets and the paths apart by their components. It shares no code with
the library. Case `i` of seed `s` is `Fuzz.trial s i`. The same records and replies then go through the
whole loop, with a stand-in for the shim, and the second reader says what must come out.
-/

namespace Tests.Mac.Files
open LeanGtk Tests.Kit Tests.Fuzz.Common

/-- Low limits, so that all are reached. A reply may have 200 bytes after its header. -/
def limits : Limits :=
  { Limits.default with side := 100, children := 3, clipboard := 200, eventQueue := 5 }

/-! ## Building, without the encoders of the library -/

/-- A record with these numbers at the start and zeros after them. -/
def record (tag code flags kind : Nat) (x y : Int) : ByteArray :=
  let word (n : Int) := put false 4 (n % 2 ^ 32).toNat
  ([(tag : Int), code, flags, kind, x, y].foldl (fun b n => b ++ word n) .empty) ++ fill 104 0

/-- A reply with this text. -/
def reply (serial : Nat) (text : ByteArray) (status : Nat := 2) : ByteArray :=
  "LPF1".toUTF8 ++ put false 4 1 ++ put false 4 status ++ put false 4 text.size ++
    put false 8 serial ++ put false 8 0 ++ text

/-! ## Fixed cases -/

private def paths (lim : Limits) (b : ByteArray) (serial : UInt32 := 7) : Option (List String) :=
  (LeanGtk.Mac.Files.receive lim serial b).toOption.map fun p => p.files.toList.map (·.path)

private def urls (us : List String) : ByteArray := reply 7 ("\n".intercalate us).toUTF8

private def changed (b : ByteArray) (i : Nat) : ByteArray :=
  if h : i < b.size then b.set i (b[i] + 1) else b

private def records : Bool :=
  let read (b : ByteArray) := (LeanGtk.Mac.Files.notice? limits b).toOption
  let place : Point := ⟨⟨-3⟩, ⟨6400⟩⟩
  let good := [(record 20 9 0 1 (-3) 6400, LeanGtk.Mac.Files.Notice.dropped 9 place),
    (record 20 0xFFFFFFFF 0 2 0 0, .opened 0xFFFFFFFF), (record 21 1 0 0 (-3) 6400, .over place),
    (record 21 0 0 0 0 0, .left)]
  good.all (fun (b, n) => read b == some (some n) && n.record == b &&
    -- No other decoder takes them, and none of the unused bytes may change.
    !(LeanGtk.Mac.Event.decode limits b).isOk &&
    ((List.range 104).map (24 + ·) ++ [8, 9, 10, 11]).all (fun i => (read (changed b i)).isNone) &&
    (read (b.push 0)).isNone && (List.range 128).all fun n => (read (b.extract 0 n)).isNone) &&
  -- No serial, unknown kinds, a place where there is none, a place too far away.
  [record 20 0 0 1 0 0, record 20 0 0 2 0 0, record 20 1 0 0 0 0, record 20 1 0 3 0 0,
    record 20 1 0 2 1 0, record 20 1 0 2 0 1, record 21 2 0 0 0 0, record 21 0 0 0 1 0,
    record 21 1 0 1 0 0, record 21 1 0 0 6401 0, record 21 1 0 0 0 (-6401),
    record 20 1 0 1 (-2 ^ 31) 0].all (fun b => (read b).isNone) &&
  ((List.range 32).filter fun t => t != 20 && t != 21).all fun t => read (record t 1 0 1 0 0) == some none

private def names : Bool :=
  paths limits (urls ["file:///a%20b.pdf"]) == some ["/a b.pdf"] &&
  paths limits (urls ["file:///z", "file:///%E6%9D%B1/%F0%9F%8C%8D.pdf", "file:///a/"]) ==
    some ["/z", "/東/🌍.pdf", "/a/"] &&
  paths limits (urls ["file:///a", "file:///b", ""]) == some ["/a", "/b"] &&
  -- One bad line refuses all: another computer, another scheme, a line break in a name, a hidden
  -- separator, dots, a raw character, half an escape, bytes that are no text.
  ["file://host/a", "http://a/b", "/a", "file:///a%0Ab", "file:///a%2Fb", "file:///a/../b",
    "file:///é", "file:///a%2", "file:///%FF", "file:///a?b", "file:///a\r", "# a", ""].all
      (fun u => paths limits (urls ["file:///x", u, "file:///y"]) == none) &&
  [urls [], urls [""], reply 7 (bytesOf [0xFF]), urls (List.replicate 4 "file:///a")].all
    (paths limits · == none)

/-- A name that is longer than an event record, up to the last byte that fits. -/
private def long : Bool :=
  let url (n : Nat) := "file:///" ++ String.ofList (List.replicate (n - 8) 'a')
  paths limits (urls [url 200]) == some ["/" ++ String.ofList (List.replicate 192 'a')] &&
  paths limits (urls [url 201]) == none &&
  paths { limits with displayReply := 100 } (urls [url 68]) != none &&
  paths { limits with displayReply := 100 } (urls [url 69]) == none &&
  (LeanGtk.Mac.Files.budget limits).toNat == 232 &&
  (LeanGtk.Mac.Files.budget .default).toNat == 2 ^ 24 &&
  (LeanGtk.Mac.Files.budget { limits with clipboard := 2 ^ 40, displayReply := 2 ^ 40 }).toNat == 2 ^ 24

private def serials : Bool :=
  let b := urls ["file:///a"]
  let gone (b : ByteArray) := match LeanGtk.Mac.Files.receive limits 7 b with
    | .error (.unsupported _) => true
    | _ => false
  paths limits b == some ["/a"] && paths limits b 8 == none && paths limits b 0 == none &&
  (List.range 32).all (fun i => paths limits (changed b i) == none) &&
  (List.range b.size).all (fun n => paths limits (b.extract 0 n) == none) &&
  paths limits (b.push 97) == none && gone (reply 7 .empty 4) && !gone (reply 8 .empty 4) &&
  !gone b && [0, 1, 3, 5].all fun s => paths limits (reply 7 "file:///a".toUTF8 s) == none

private inductive Msg where
  | got (d : DroppedFiles)
  | opened (path : String)

private abbrev Host := LeanGtk.Mac.Backend.State Unit Msg Nat Nat limits

/-- A window of 64 by 32 points. -/
private def host (face : Face limits) (view : View Msg) : Option Host := do
  let app : Program Unit Msg Nat Nat :=
    { init := ((), []), scene := fun _ => Window "Files" view, update := fun _ m => (m, []) }
  let geometry := record 1 0 0 0 (64 * 64) (32 * 64)
  let geometry := edit geometry [(32, 64)]
  return (← (LeanGtk.Mac.Backend.start app { fonts := .single face, controlMotion := false }
    geometry).toOption).1

private def at_ (x y : Int) : Point := ⟨.ofPx x, .ofPx y⟩

private def drops (face : Face limits) : Option Unit := do
  let one ← (LeanGtk.Mac.Files.receive limits 7 (urls ["file:///a"])).toOption
  let many ← (LeanGtk.Mac.Files.receive limits 7
    (urls ["file:///b", "file:///%C3%A9.pdf", "file:///a"])).toOption
  let leaf : View Msg := View.Spacer ⟨32, 32⟩ 0
  let target := leaf.onFileDrop .got
  let half ← host face (HStack (spacing := 0) do
    target
    leaf)
  let check (s : Host) (p : Point) (yes : Bool) : Option Unit := do
    guard (LeanGtk.Mac.Files.answer s (.over p) == some yes)
    for files in [one, many] do
      match LeanGtk.Mac.Files.message s p files with
      | none => guard !yes
      | some (.got d) => guard (yes && d.position == p && d.files == files.files)
      | some (.opened _) => none
  check half (at_ 5 5) true
  check half (at_ 50 5) false
  for p in [at_ (-1) 5, at_ 5 40, at_ 90 5] do check half p false
  guard (many.files.toList.map (·.path) == ["/b", "/é.pdf", "/a"])
  -- A view in front that takes no files hides the one behind it.
  check (← host face (target.overlay (leaf.background (.ofRgb 0 0 0)))) (at_ 32 16) false
  let alone ← host face target
  let middle := at_ 32 16
  check alone middle true
  check (← host face (target.disabled true)) middle false
  check (← host face leaf) middle false
  guard (LeanGtk.Mac.Files.answer half .left == some false)
  guard (LeanGtk.Mac.Files.answer half (.opened 1) == none)
  guard (LeanGtk.Mac.Files.answer half (.dropped 1 (at_ 5 5)) == none)

private def opening : Option Unit := do
  let files ← (LeanGtk.Mac.Files.receive limits 7
    (urls ["file:///b", "file:///a", "file:///b"])).toOption
  let handler := some fun (g : FileDrop.Grant) => Msg.opened g.path
  let msgs ← (LeanGtk.Mac.Files.opened limits handler 2 files).toOption
  guard (msgs.map (fun | .opened p => p | .got _ => "") == ["/b", "/a", "/b"])
  guard !(LeanGtk.Mac.Files.opened limits handler 3 files).isOk
  guard !(LeanGtk.Mac.Files.opened (μ := Msg) limits none 0 files).isOk

/-! ## The campaign -/

namespace Fuzz

/-- What a campaign reached. -/
structure Stats where
  /-- All cases. -/
  cases : Nat := 0
  /-- Files dropped. -/
  dropped : Nat := 0
  /-- Files opened with the app. -/
  opened : Nat := 0
  /-- Files over the window, or gone from it. -/
  drags : Nat := 0
  /-- Places that are too far away. -/
  far : Nat := 0
  /-- Damaged records. -/
  bad : Nat := 0
  /-- Accepted replies with one file. -/
  single : Nat := 0
  /-- Accepted replies with several files. -/
  several : Nat := 0
  /-- Replies that say that the files are gone. -/
  gone : Nat := 0
  /-- Replies with too many good files. -/
  many : Nat := 0
  /-- Replies with a right header and a list that is refused. -/
  lists : Nat := 0
  /-- Replies with a wrong header, or too long. -/
  frames : Nat := 0
  deriving Repr

/-- Every outcome was reached, in a campaign that is long enough. -/
def Stats.covered (s : Stats) (count : Nat) : Bool :=
  s.cases == count && (count < 2000 || [s.dropped, s.opened, s.drags, s.far, s.bad, s.single,
    s.several, s.gone, s.many, s.lists, s.frames].all (· > 0))

private def signed (b : ByteArray) (i : Nat) : Int :=
  let n := number false b i 4
  if n < 2 ^ 31 then n else (n : Int) - 2 ^ 32

/-- The second reading of a record. -/
def notice (b : ByteArray) : Except Refusal (Option LeanGtk.Mac.Files.Notice) := do
  unless b.size == 128 do throw .bad
  let word (i : Nat) := number false b i 4
  let tag := word 0; let code := word 4; let kind := word 12
  let x := signed b 16; let y := signed b 20
  unless tag == 20 || tag == 21 do return none
  let clean := word 8 == 0 && (List.range 104).all fun i => byte b (24 + i) == 0
  let place : Point := ⟨⟨x⟩, ⟨y⟩⟩
  let near := max x.natAbs y.natAbs ≤ 64 * limits.side
  let placed (n : LeanGtk.Mac.Files.Notice) : Except Refusal (Option LeanGtk.Mac.Files.Notice) := do
    unless near do throw (.limit .side)
    unless clean do throw .bad
    return some n
  match tag, code, kind with
  | 20, 0, _ => throw .bad
  | 20, _, 1 => placed (.dropped (UInt32.ofNat code) place)
  | 20, _, 2 => if clean && x == 0 && y == 0 then return some (.opened (UInt32.ofNat code)) else throw .bad
  | 21, 1, _ => if kind != 0 && near then throw .bad else placed (.over place)
  | 21, 0, 0 => if clean && x == 0 && y == 0 then return some .left else throw .bad
  | _, _, _ => throw .bad

private def split (sep : Nat) (xs : List Nat) : List (List Nat) :=
  xs.foldr (fun x acc => if x == sep then [] :: acc else match acc with
    | [] => [[x]]
    | y :: ys => (x :: y) :: ys) [[]]

private def digit (n : Nat) : Option Nat :=
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 65 ≤ n && n ≤ 70 then some (n - 55)
  else if 97 ≤ n && n ≤ 102 then some (n - 87) else none

/-- Undo the escapes of one component. -/
private def plain : List Nat → Option (List Nat)
  | [] => some []
  | 37 :: a :: b :: rest => do return ((← digit a) * 16 + (← digit b)) :: (← plain rest)
  | c :: rest => do
    guard ((48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) ||
      ("-._~!$&'()*+,;=:@".toList.any (·.toNat == c)))
    return c :: (← plain rest)

/-- The path of one line, taken apart by its separators before the escapes are undone. -/
private def path (line : List Nat) : Option String := do
  let lower := line.map fun c => if 65 ≤ c && c ≤ 90 then c + 32 else c
  let begins (s : String) := (s.toList.map Char.toNat).isPrefixOf lower
  let rest ← if begins "file://localhost/" then some (line.drop 16)
    else if begins "file:///" then some (line.drop 7)
    else if begins "file:/" && !begins "file://" then some (line.drop 5) else none
  let parts ← ((split 47 rest).drop 1).mapM plain
  guard (parts.dropLast.all (!·.isEmpty))
  let texts ← parts.mapM fun p => do
    guard (!p.contains 47)
    String.fromUTF8? (bytesOf p)
  guard (texts.all fun t => t != "." && t != ".." && t.toList.all fun c =>
    let n := c.toNat
    c != '\\' && n ≥ 32 && !(127 ≤ n && n < 160) && ![0x61C, 0x200E, 0x200F].contains n &&
      !(0x2028 ≤ n && n < 0x202F) && !(0x2066 ≤ n && n < 0x206A))
  return "/" ++ "/".intercalate texts

/-- The second reading of a reply for the serial 7: its paths, or the counter it belongs to. -/
def answer (b : ByteArray) : Except String (List String) := do
  let word (i : Nat) := number false b i 4
  let framed := 32 ≤ b.size && b.size ≤ 232 && word 0 == 0x3146504C && word 4 == 1 &&
    word 12 == b.size - 32 && word 16 == 7 && word 20 == 0 && word 24 == 0 && word 28 == 0
  if framed && word 8 == 4 && b.size == 32 then throw "gone"
  unless framed && word 8 == 2 do throw "frames"
  let rows := split 10 ((b.extract 32 b.size).toList.map UInt8.toNat)
  let rows := if rows.getLast? == some [] then rows.dropLast else rows
  match rows.mapM path with
  | none => throw "lists"
  | some [] => throw "lists"
  | some found => if found.length > limits.children then throw "many" else return found

/-- Give the same bytes to both decoders of the library and compare each with the second reader. -/
def check (b : ByteArray) (stats : Stats) : Except String Stats := do
  let mut stats := { stats with cases := stats.cases + 1 }
  match LeanGtk.Mac.Files.notice? limits b, notice b with
  | .ok none, .ok none => pure ()
  | .ok (some n), .ok (some m) =>
    unless n == m do throw s!"notice {repr n}, expected {repr m}"
    stats := match n with
      | .dropped .. => { stats with dropped := stats.dropped + 1 }
      | .opened _ => { stats with opened := stats.opened + 1 }
      | _ => { stats with drags := stats.drags + 1 }
  | .error e, .error why =>
    unless refusal e == why do throw s!"notice refused with {e}, expected {repr why}"
    unless sound b.size e do throw s!"the error {e} makes no sense"
    if b.size == 128 then
      stats := if why == .bad then { stats with bad := stats.bad + 1 } else { stats with far := stats.far + 1 }
  | .ok n, .ok m => throw s!"notice {repr n}, expected {repr m}"
  | .ok n, .error why => throw s!"notice {repr n}, expected {repr why}"
  | .error e, .ok m => throw s!"notice refused with {e}, expected {repr m}"
  match LeanGtk.Mac.Files.receive limits 7 b, answer b with
  | .ok p, .ok expected =>
    let found := p.files.toList.map (·.path)
    unless found == expected do throw s!"files {found}, expected {expected}"
    stats := if found.length == 1 then { stats with single := stats.single + 1 }
      else { stats with several := stats.several + 1 }
  | .ok p, .error why => throw s!"files {p.files.toList.map (·.path)}, expected {why}"
  | .error e, .ok expected => throw s!"files refused with {e}, expected {expected}"
  | .error e, .error why =>
    unless sound b.size e do throw s!"the error {e} makes no sense"
    let kind := refusal e
    unless (why == "gone") == (kind == .unsupported) do throw s!"refused with {e}, expected {why}"
    if why == "many" then unless kind == .limit .children do throw s!"refused with {e}, expected {why}"
    stats := match why with
      | "gone" => { stats with gone := stats.gone + 1 }
      | "many" => { stats with many := stats.many + 1 }
      | "lists" => { stats with lists := stats.lists + 1 }
      | _ => if b.size == 128 then stats else { stats with frames := stats.frames + 1 }
  return stats

private def someRecord : Gen ByteArray := do
  let coordinate : Gen Int := do
    let n ← Gen.oneOf (Gen.nat 6400) [Gen.nat 7000, pick 0 [1, 6400, 6401, 2 ^ 31 - 1]]
    return if ← oneIn 4 then -(n : Int) else n
  let serial ← Gen.oneOf (Gen.natRange 1 9) [Gen.nat (2 ^ 32 - 1), pure 0]
  match ← Gen.nat 5 with
  | 0 | 1 => return record 20 serial 0 1 (← coordinate) (← coordinate)
  | 2 => return record 20 serial 0 2 0 0
  | 3 => return record 21 1 0 0 (← coordinate) (← coordinate)
  | 4 => return record 21 0 0 0 0 0
  | _ => return record (← Gen.natRange 15 24) (← Gen.nat 3) 0 (← Gen.nat 4) (← coordinate) 0

private def someUrl : Gen String := do
  let start ← Gen.oneOf (pure "file:///") [pick "file:/" ["FILE:///", "file://LocalHost/", "file://host/", "http:///", ""]]
  let piece := Gen.oneOf (pick "a" ["b.pdf", "x-y_z~", "%20", "%C3%A9", "%F0%9F%8C%8D", "(1)", "%25", "%23"])
    [pick "/" [".", "..", "/a", "/b/"], pick "/" ["%2F", "%0A", "%5C", "%C3", "%E2%80%AE", "é", "?", "%0", "\r", "#"]]
  let pieces ← Gen.vector (← Gen.natRange 1 3) piece
  -- Most lines must be good, or a list of several hardly ever is.
  if ← oneIn 4 then return start ++ "".intercalate pieces
  return "file:///" ++ "".intercalate (← Gen.vector (← Gen.natRange 1 3)
    (pick "a" ["b.pdf", "%20", "%C3%A9", "%F0%9F%8C%8D", "/c", "%25"]))

private def someReply : Gen ByteArray := do
  if ← oneIn 12 then return reply 7 .empty 4
  let lines ← Gen.vector (← Gen.oneOf (Gen.natRange 1 3) [Gen.nat 5]) someUrl
  let tail ← pick "" ["\n", "\r\n", "\n\n"]
  let serial ← if ← oneIn 15 then Gen.nat 9 else pure 7
  return reply serial (("\n".intercalate lines) ++ tail).toUTF8

/-- A record or a reply. One in four has changed bytes, and a few end early. -/
def gen : Gen ByteArray := do
  let mut b ← if ← Gen.bool then someRecord else someReply
  if ← oneIn 4 then b := edit b (← someEdits b.size)
  if ← oneIn 20 then b := b.extract 0 (b.size - (← Gen.natRange 1 40))
  return b

/-- One case, a function of the seed and its number only. A failure comes reduced. -/
def trial (seed index : Nat) (stats : Stats) : Except String Stats :=
  Tests.Fuzz.Common.trial gen id shrinkBytes check {} seed index stats

/-- A short campaign. A failure names the seed and the case. -/
def campaign (count seed : Nat) : Except String Stats := do
  let mut stats : Stats := {}
  for i in [0:count] do
    stats ← (trial seed i stats).mapError fun e => s!"{e}(LGTK_SEED={seed}, case {i})"
  unless stats.covered count do throw s!"not every outcome was reached with LGTK_SEED={seed}: {repr stats}"
  return stats

end Fuzz

/-! ## The loop -/

namespace Run

/-- The shim: records that come next, the reply for each number, and what the loop did. -/
structure Shim where
  /-- The clock. -/
  now : Nat := 0
  /-- Records that the shim still has. -/
  input : List ByteArray := []
  /-- What it says about the names of a batch of files. -/
  names : UInt32 → ByteArray := fun _ => .empty
  /-- The numbers that the loop asked for. -/
  asked : List UInt32 := []
  /-- The answers for the pointer. -/
  told : List Bool := []

private abbrev M := StateM Shim

private def ops (answers : Bool) : LeanGtk.Mac.Loop.Ops M Msg Nat Nat Nat where
  now := return (← get).now
  openWindow _ _ _ := pure ()
  closeWindow := pure ()
  configure _ := pure ()
  next ms := do
    match (← get).input with
    | b :: rest =>
      -- The last record closes the window. It waits until the loop has nothing else to do.
      if rest.isEmpty && ms == 0 then return none
      modify fun s => { s with input := rest }
      return some b
    | [] => modify fun s => { s with now := s.now + ms.toNat * 1000000 }; return none
  present _ _ _ := pure ()
  readback _ _ _ := pure .empty
  jobs := { effect := fun _ => pure none, launch := fun _ => pure 0, check := fun _ => pure none,
            cancel := fun _ => pure () }
  dragAnswer := if answers then some fun yes => modify fun s => { s with told := s.told ++ [yes] } else none

private def transfer (call : LeanGtk.Mac.Service.TransferCall) (budget : UInt32) : M ByteArray := do
  let .files serial := call | return .empty
  modify fun s => { s with asked := s.asked ++ [serial] }
  if budget != LeanGtk.Mac.Files.budget limits || call.budget limits != budget then return .empty
  return (← get).names serial

private def geometry : ByteArray := edit (record 1 0 0 0 (64 * 64) (32 * 64)) [(32, 64)]
private def closing : ByteArray := record 4 0 0 0 0 0

/-- Give these records to a program and close the window, when no message waits. The paths of every message
in order, one for each opened file, and what the shim saw. An error of the loop is none of the outcomes. -/
private def run (face : Face limits) (view : List (Array String) → View Msg) (records : List ByteArray)
    (names : UInt32 → ByteArray) (able : Bool := true) (opens : Bool := false) :
    Except String (List (Array String) × Shim × LeanGtk.Mac.Loop.Stats) := do
  let app : Program (List (Array String)) Msg Nat Nat := {
    init := ([], [])
    scene := fun s => Window "Files" (view s)
    update := fun m s => match m with
      | .got d => (s ++ [d.files.map (·.path)], [])
      | .opened path => (s ++ [#[path]], []) }
  let cfg : LeanGtk.Mac.Loop.Config Msg limits :=
    { backend := { fonts := .single face, controlMotion := false }, size := ⟨64, 32⟩ }
  let first : LeanGtk.Mac.Loop.State (List (Array String)) Msg Nat Nat Nat limits ←
    (LeanGtk.Mac.Loop.start app cfg (services :=
      { opened := if opens then some fun g => .opened g.path else none })).mapError toString
  let mut s := first
  let mut shim : Shim := { input := geometry :: records ++ [closing], names }
  for _ in [0:20 * records.length + 50] do
    let (turn, next) := (LeanGtk.Mac.Loop.perform (ops able) s
      (transfer := if able then some transfer else none)).run shim
    shim := next
    match turn with
    | .error e => throw s!"the loop ended with {e}"
    | .ok (.inl stats) => match s.program with
      | some b => return (b.runtime.model, shim, stats)
      | none => throw "no program"
    | .ok (.inr t) => s := t
  throw "the loop does not end"

private def half : View Msg :=
  let leaf : View Msg := View.Spacer ⟨32, 32⟩ 0
  HStack (spacing := 0) do
    leaf.onFileDrop .got
    leaf

private def over (x : Int) := record 21 1 0 0 (64 * x) 320
private def drop (serial : Nat) (x : Int) := record 20 serial 0 1 (64 * x) 320

private def open_ (serial : Nat) := record 20 serial 0 2 0 0

private def one (serial : UInt32) : ByteArray := reply serial.toNat s!"file:///{serial}".toUTF8

private def fixed (face : Face limits) : Except String Unit := do
  let expect (what : String) (ok : Bool) : Except String Unit := unless ok do throw what
  let (got, shim, stats) ← run face (fun _ => half)
    [over 5, over 50, over 5, record 21 0 0 0 0 0, drop 1 5, drop 2 50, drop 3 6] one
  expect "answers and drops" (got == [#["/1"], #["/3"]] && shim.asked == [1, 2, 3] &&
    shim.told == [true, false, true, false] && stats.refused == 0 && stats.code == 0)
  -- The view that is shown when the drop is handled counts, not the one at the time of the answer.
  let once := fun (got : List (Array String)) =>
    if got.isEmpty then half else View.Spacer ⟨64, 32⟩ 0
  let (got, shim, stats) ← run face once [over 5, drop 1 5, over 5, drop 2 5] one
  expect "a view that is gone" (got == [#["/1"]] && shim.told == [true, false] && shim.asked == [1, 2] &&
    stats.refused == 0)
  -- Every refusal is counted, the first reason is kept, and a good drop still comes through.
  let names := fun serial : UInt32 => match serial.toNat with
    | 1 => reply 1 .empty 4
    | 2 => one 1
    | 3 => .empty
    | 4 => reply 4 "file:///a%0Ab".toUTF8
    | 5 => reply 5 ("\n".intercalate (List.replicate 4 "file:///a")).toUTF8
    | _ => one serial
  let bad := [record 21 2 0 0 0 0, record 20 0 0 1 0 0, record 20 1 0 3 0 0, record 21 1 0 0 6401 0,
    changed (over 5) 100, record 20 9 0 2 0 0]
  let (got, shim, stats) ← run face (fun _ => half) (bad ++ ((List.range 5).map fun i => drop (i + 1) 5) ++ [drop 6 5])
    names
  expect "refusals" (got == [#["/6"]] && shim.asked == [9, 1, 2, 3, 4, 5, 6] && shim.told.isEmpty &&
    stats.refused == 11 && stats.refusal.isSome)
  -- A host without these operations.
  let (got, _, stats) ← run face (fun _ => half) [over 5, drop 1 5] one (able := false)
  expect "a host that cannot" (got.isEmpty && stats.refused == 2)
  -- A window that is closing takes nothing.
  let (got, shim, _) ← run face (fun _ => half) [closing, drop 1 5] one
  expect "a closed window" (got.isEmpty && shim.asked.isEmpty)
  -- Files opened with the app: one message each, in order, each once. A bad batch is counted.
  let batches := fun serial : UInt32 => match serial.toNat with
    | 1 => reply 1 "file:///z\nfile:///%C3%B8.x\nfile:///a\n".toUTF8
    | 2 => reply 2 "file:///b\nfile:///a%0Ab\n".toUTF8
    | 3 => reply 3 .empty 4
    | _ => one serial
  let (got, shim, stats) ← run face (fun _ => half) [open_ 1, open_ 2, open_ 3, drop 4 5, open_ 5] batches
    (opens := true)
  expect "opened files" (got.filter (· != #["/4"]) == [#["/z"], #["/ø.x"], #["/a"], #["/5"]] &&
    got.contains #["/4"] && shim.asked == [1, 2, 3, 4, 5] && shim.told.isEmpty && stats.refused == 2)
  -- Five messages may wait. One is delivered before the next record, so the third batch has no room.
  let (got, shim, stats) ← run face (fun _ => half) [open_ 1, open_ 1, open_ 1, open_ 5] batches (opens := true)
  expect "a full queue" (got == [#["/z"], #["/ø.x"], #["/a"], #["/z"], #["/ø.x"], #["/a"], #["/5"]] &&
    shim.asked == [1, 1, 1, 5] && stats.refused == 1)
  -- Without a handler the names are fetched, so that the shim forgets them, and refused.
  let (got, shim, stats) ← run face (fun _ => half) [open_ 1, open_ 5] batches
  expect "no handler" (got.isEmpty && shim.asked == [1, 5] && stats.refused == 2)
  let (got, _, stats) ← run face (fun _ => half) [open_ 1] batches (able := false) (opens := true)
  expect "opened files on a host that cannot" (got.isEmpty && stats.refused == 1)

/-- Random records about files, each in a window of its own with a random reply. The second reader says
what must come out. -/
private def random (face : Face limits) (seed : Nat) : Except String Unit := do
  let all := (List.range 1500).map fun i => Fuzz.gen.sample (caseSeed seed i)
  let records := all.filter fun b => b.size == 128 && [20, 21].contains (number false b 0 4)
  let replies := (all.filter fun b => b.extract 0 4 == "LPF1".toUTF8).toArray
  let mut drops := 0
  let mut opens := 0
  let mut messages := 0
  let mut yes := 0
  let mut refused := 0
  for (b, i) in records.zipIdx do
    -- Most replies are for the number 7, so most drops get it.
    let b := if i % 9 != 0 && number false b 0 4 == 20 && number false b 4 4 != 0 then
      edit b [(4, 7), (5, 0), (6, 0), (7, 0)] else b
    -- Half of the places are near the window: up to 92 points to the right and 28 down.
    let b := if i % 2 == 0 && Fuzz.notice b matches .ok (some (.dropped ..)) | .ok (some (.over _)) then
      edit b [(16, 0), (17, i % 24), (18, 0), (19, 0), (20, 0), (21, i % 8), (22, 0), (23, 0)] else b
    let r := if i % 4 == 0 then one 7 else (replies[i % replies.size]?).getD .empty
    let inside (p : Point) := 0 ≤ p.x.units && p.x.units < 32 * 64 && 0 ≤ p.y.units && p.y.units < 32 * 64
    let (got, told, asked, bad) : List (Array String) × List Bool × List UInt32 × Nat := match Fuzz.notice b with
      | .ok (some (.dropped serial p)) =>
        -- That reader knows the number 7 only.
        let same := number false r 16 4 == serial.toNat
        match if same then Fuzz.answer (edit r [(16, 7), (17, 0), (18, 0), (19, 0)]) else .error "another number" with
        | .ok paths => (if inside p then [paths.toArray] else [], [], [serial], 0)
        | .error _ => ([], [], [serial], 1)
      | .ok (some (.opened serial)) =>
        let same := number false r 16 4 == serial.toNat
        match if same then Fuzz.answer (edit r [(16, 7), (17, 0), (18, 0), (19, 0)]) else .error "another number" with
        | .ok paths => (paths.map (#[·]), [], [serial], 0)
        | .error _ => ([], [], [serial], 1)
      | .ok (some (.over p)) => ([], [inside p], [], 0)
      | .ok (some .left) => ([], [false], [], 0)
      | _ => ([], [], [], 1)
    let (found, shim, stats) ← run face (fun _ => half) [b] (fun _ => r) (opens := true)
    unless found == got && shim.told == told && shim.asked == asked && stats.refused == bad do
      throw s!"LGTK_SEED={seed}, record {i}: {found} {shim.told} {shim.asked} {stats.refused}, \
        expected {got} {told} {asked} {bad}"
    drops := drops + asked.length
    if Fuzz.notice b matches .ok (some (.opened _)) then opens := opens + got.length
    messages := messages + got.length
    yes := yes + told.count true
    refused := refused + bad
  unless drops ≥ 30 && opens ≥ 1 && messages > opens && yes ≥ 1 && refused ≥ 30 do
    throw s!"too little was reached with LGTK_SEED={seed}: {drops} {opens} {messages} {yes} {refused}"

end Run

/-- The suite. -/
def suite : Suite where
  name := "mac.files"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let a ← expect "records" records
    let b ← expect "names" names
    let c ← expect "long names" long
    let d ← expect "serials" serials
    let e ← match Face.parse limits bytes with
      | .ok face => expect "a drop and the answer for the pointer" (drops face).isSome
      | .error _ => expect "font" false
    let f ← expect "files opened with the app" opening.isSome
    let g ← match Fuzz.campaign 5000 (← envSeed) with
      | .ok _ => pure 0
      | .error reason => expect s!"campaign: {reason}" false
    let seed ← envSeed
    let h ← match Face.parse limits bytes with
      | .ok face => match do Run.fixed face; Run.random face seed with
        | .ok _ => pure 0
        | .error reason => expect s!"the loop: {reason}" false
      | .error _ => expect "font" false
    return a + b + c + d + e + f + g + h

end Tests.Mac.Files
