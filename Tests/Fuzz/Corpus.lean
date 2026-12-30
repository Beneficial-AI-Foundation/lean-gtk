import LeanGtk.Driver.Assets
import Tests.Diff.Frames
import Tests.Fuzz.DBus
import Tests.Fuzz.Desktop
import Tests.Fuzz.Win
import Tests.Fuzz.Events
import Tests.Fuzz.Font
import Tests.Fuzz.MacMagnify
import Tests.Fuzz.MacWire
import Tests.Fuzz.Png
import Tests.Fuzz.Pulse
import Tests.Fuzz.Wav
import Tests.Fuzz.Wayland
import Tests.Fuzz.X11
import Tests.Fuzz.X11Ext
import Tests.Kit.Suite

/-!
# Kept fuzz inputs (Plan.md §9)

`Tests/fuzz-corpus/` holds small inputs that matter: those that found bugs, those that caught
planted bugs, and inputs at the edges. This file replays all of them with the checkers of the fuzz
targets, in every run of `lake exe tests`. See `docs/fuzzing.md`.

A case of a campaign is a seed and a number, and it is another input as soon as its generator
changes. So a kept input does not name them: the file has the bytes that the decoder reads, and
`MANIFEST.tsv` says which decoder (`kind`) and what else it is given (`args`). For the kinds that are
conversations the file has the bytes of every step. Only `diff` keeps its two numbers, because its
scenes exist nowhere else.

The manifest also has the checksum of the file and the outcome. The outcome is the coverage counters
that are not zero after this one case, so an input that no longer reaches what it was kept for fails
here, and not only one that the checker rejects.
-/

namespace Tests.Fuzz.Corpus
open LeanGtk Tests.Kit Tests.Fuzz.Common
open LeanGtk.Wayland.Wire (ArgType Schema)

/-- Where the files are, seen from the root of the repository. -/
def directory : System.FilePath := "Tests/fuzz-corpus"

/-- The list of the files. -/
def manifest : System.FilePath := directory / "MANIFEST.tsv"

/-- The most bytes that all files may have together. -/
def sizeLimit : Nat := 1000000

/-! ## Kept inputs -/

/-- An input without its history. -/
structure Kept where
  /-- The decoder and its checker. -/
  kind : String
  /-- What the decoder is given besides the bytes. -/
  args : List (String × String) := []
  /-- The content of the file. -/
  bytes : ByteArray

/-- Every kind, with the fuzz target that it belongs to. -/
def kinds : List (String × String) :=
  [("font", "font"), ("events", "events"), ("x11", "x11"), ("x11ext", "x11ext"),
    ("wayland-wire", "wayland"), ("wayland-keymap", "wayland"), ("wayland-session", "wayland"),
    ("pulse-bytes", "pulse"), ("pulse-session", "pulse"), ("wav", "wav"), ("png", "png"),
    ("dbus", "dbus"), ("desktop", "desktop"), ("win", "win"),
    ("macpinch", "macpinch"), ("macwire", "macwire"), ("diff", "diff")]

/-- What the checkers share: parsed fonts, the recorded connection and the first windows. -/
structure Bench where
  private fonts : List Font.Source
  private samples : Array X11.Sample
  private compositor : Wayland.Session.Prepared
  private window : Events.Initial
  private face : Face .default

/-- Prepares the checkers. -/
def bench : IO (Except String Bench) := do
  let recorded ← IO.FS.withFile "Tests/X11/Fixtures/window.bin" .read fun f =>
    f.read (X11.fixtureLimit + 1).toUSize
  let mono := Driver.FontAsset.jetBrainsMono.bytes
  let text (e : Error) := toString e
  return do
    return {
      fonts := ← Driver.FontAsset.all.mapM fun a => (Font.source a.fileName a.bytes).mapError text
      samples := ← X11.corpus recorded
      compositor := ← Wayland.Session.prepare (← (Face.parse _ mono).mapError text)
      window := ← Events.initial (← (Face.parse _ mono).mapError text)
      face := ← (Face.parse _ mono).mapError text }

/-! ## Outcomes -/

/-- The numbers in a printed structure that are not zero, with their names, on one line. -/
def brief (text : String) : String := Id.run do
  let spaced := "{}(),\n".foldl (fun (s : String) c => s.replace c.toString s!" {c} ") text
  let mut path : List String := []
  let mut name := ""
  let mut numbers : Array String := #[]
  let mut out : Array String := #[]
  for word in spaced.splitOn " " do
    if ["", "\n", ",", "(", ")", ":="].contains word then continue
    if word.all Char.isDigit then
      numbers := numbers.push word
      continue
    if numbers.any (· != "0") then
      let names := (name :: path).reverse.filter (· != "")
      out := out.push s!"{".".intercalate names}={"/".intercalate numbers.toList}"
    numbers := #[]
    if word == "{" then path := name :: path
    if word == "}" then path := path.drop 1
    name := if word == "{" || word == "}" then "" else word
  return " ".intercalate out.toList

/-! ## Parts of files and arguments -/

/-- Blocks one after the other, each behind its size in four bytes, lowest first. -/
def join (blocks : List ByteArray) : ByteArray :=
  blocks.foldl (fun b x => b ++ put false 4 x.size ++ x) ByteArray.empty

/-- The blocks of a file. -/
def split (b : ByteArray) : Except String (List ByteArray) := do
  let mut p := 0
  let mut out := #[]
  for _ in [:b.size] do
    if p == b.size then break
    let stop := p + 4 + number false b p 4
    if b.size < p + 4 || b.size < stop then throw "a block is cut short"
    out := out.push (b.extract (p + 4) stop)
    p := stop
  return out.toList

/-- Numbers of eight bytes, lowest first. -/
def ofWords (xs : List Nat) : ByteArray := xs.foldl (fun b x => b ++ put false 8 x) ByteArray.empty

/-- The numbers of a file. -/
def words (b : ByteArray) : Except String (List Nat) := do
  if b.size % 8 != 0 then throw "a number is cut short"
  return (List.range (b.size / 8)).map fun i => number false b (8 * i) 8

private def Kept.text (k : Kept) (name : String) : Except String String :=
  match k.args.lookup name with
  | some s => .ok s
  | none => .error s!"the argument {name} is missing"

private def numeral (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error s!"'{s}' is no number"

private def Kept.number (k : Kept) (name : String) : Except String Nat := do numeral (← k.text name)

private def list (sep s : String) : List String := if s.isEmpty then [] else s.splitOn sep

private def numbers (sep s : String) : Except String (List Nat) := (list sep s).mapM numeral

private def Kept.numbers (k : Kept) (name : String) : Except String (List Nat) := do
  Corpus.numbers "," (← k.text name)

private def shown (sep : String) (xs : List Nat) : String := sep.intercalate (xs.map toString)

private def bit (b : Bool) : Nat := if b then 1 else 0

private def typeNames : List (String × ArgType) :=
  [("i", .int), ("u", .uint), ("f", .fixed), ("a", .array), ("h", .fd), ("n", .newId),
    ("d", .dynamicId), ("o", .object false), ("O", .object true), ("s", .string false),
    ("S", .string true)]

private def ofReader (r : Schema × Nat) : String :=
  let types := r.1.types.map fun t => ((typeNames.find? (·.2 == t)).map (·.1)).getD "?"
  s!"{r.1.objectId}/{r.1.opcode}/{r.2}/{"".intercalate types}"

private def readerOf (s : String) : Except String (Schema × Nat) := do
  let [id, opcode, fds, types] := s.splitOn "/" | throw s!"'{s}' is no schema"
  let types ← types.toList.mapM fun c => match typeNames.lookup c.toString with
    | some t => pure t
    | none => throw s!"'{c}' is no type"
  return (⟨UInt32.ofNat (← numeral id), UInt16.ofNat (← numeral opcode), types⟩, ← numeral fds)

private def queries : List (String × X11Ext.Query) :=
  [("shm", .shm), ("present", .present), ("randr", .randr), ("monitors", .monitors),
    ("extension", .extension), ("keyboard", .keyboard), ("symbols", .symbols)]

private def decoderArgs : X11Ext.Kind → List (String × String)
  | .reply q sequence =>
    [("decoder", ((queries.find? (·.2 == q)).map (·.1)).getD "?"), ("sequence", toString sequence)]
  | .event c =>
    let (a, b, d) := c.opcodes
    [("decoder", "event"), ("codes", shown "," [a.toNat, b.toNat, d.toNat, c.events.1.toNat,
      c.events.2.toNat, c.root.toNat, c.own.1.toNat, c.own.2.toNat])]
  | .settings => [("decoder", "settings")]
  | .files => [("decoder", "files")]

private def decoderOf (k : Kept) : Except String X11Ext.Kind := do
  match ← k.text "decoder" with
  | "settings" => return .settings
  | "files" => return .files
  | "event" =>
    let [a, b, d, e, f, root, window, context] ← k.numbers "codes" | throw "eight codes expected"
    let small := UInt8.ofNat
    return .event { opcodes := (small a, small b, small d), events := (small e, small f)
                    root := UInt32.ofNat root, own := (UInt32.ofNat window, UInt32.ofNat context) }
  | name =>
    let some q := queries.lookup name | throw s!"no decoder {name}"
    return .reply q (UInt16.ofNat (← k.number "sequence"))

-- The library reads them, since the second reader has low limits; the second writer checks that.
private def messages (b : ByteArray) : Except String (List LeanGtk.DBus.Wire.Message) := do
  let mut p := 0
  let mut out := #[]
  for _ in [:b.size] do
    if p == b.size then break
    let .ok (.done m next) := LeanGtk.DBus.Wire.Message.scan .default b p 0
      | throw s!"no message at byte {p}"
    unless DBus.rewrite m == some (b.extract p next) do throw s!"another message at byte {p}"
    out := out.push m
    p := next
  if out.isEmpty then throw "no message"
  return out.toList

/-! ## Replaying -/

/-- Gives an input to its checker again. The result is the outcome, or what the checker says. -/
def replay (on : Bench) (k : Kept) : Except String String := do
  let b := k.bytes
  match k.kind with
  | "font" =>
    let name ← k.text "face"
    let some font := on.fonts.find? (·.name == name) | throw s!"no font {name}"
    let bytes ← match k.args.lookup "cut" with
      | some n => pure (font.bytes.extract 0 (← numeral n))
      | none => do
        let at_ ← k.number "at"
        if font.bytes.size < at_ + b.size then throw "the change is not in the font"
        pure (font.bytes.extract 0 at_ ++ b ++ font.bytes.extract (at_ + b.size) font.bytes.size)
    match Font.check bytes (← k.number "glyph") with
    | .rejected => return "rejected"
    | .outlineError => return "outlineError"
    | .accepted => return "accepted"
    | .failed why => throw why
  | "events" =>
    return brief (toString (repr (← Events.run on.window ((← words b).map UInt64.ofNat) {})))
  | "x11" =>
    return brief (toString (repr
      (← X11.run on.samples (← k.number "packet") b (← k.number "cut") {})))
  | "x11ext" =>
    return brief (toString (repr (← X11Ext.Case.check { kind := ← decoderOf k, input := b } {})))
  | "wayland-wire" =>
    let readers ← (list "," (← k.text "readers")).mapM readerOf
    let big := (← k.number "big") != 0
    return brief (toString (repr (← Wayland.Wire.checkStream big readers b {})))
  | "wayland-keymap" =>
    let presses ← (list "," (← k.text "presses")).mapM fun s => do
      let [a, l, c, group, down, repeated] ← numbers "/" s | throw s!"'{s}' is no press"
      return { masks := (a, l, c), group, down := down != 0, repeated := repeated != 0 }
    return brief (toString (repr (← Wayland.Keymap.checkFile presses b {})))
  | "wayland-session" =>
    let some c := Wayland.Session.Case.ofBlocks ((← k.number "big") != 0) ((← k.number "early") != 0)
      (← k.numbers "reads") (← split b) | throw "no conversation"
    return brief (toString (repr (← c.check on.compositor {})))
  | "pulse-bytes" =>
    let blocks ← split b
    let hello ← k.number "hello"
    let asks ← (list "," (← k.text "asks")).mapM fun s => do
      let [command, channel] ← numbers "/" s | throw s!"'{s}' is no request"
      return (command, channel)
    let c : Pulse.Bytes.Case :=
      { hello := blocks.take hello, asks, talk := blocks.drop hello, cuts := ← k.numbers "cuts" }
    return brief (toString (repr (← Pulse.Bytes.run c {})))
  | "pulse-session" =>
    let seed :: odd :: eager :: credit :: plays :: piece :: denies :: takes :: absent :: cookie ::
      prebuffer :: moves ← words b | throw "no session"
    if moves.length % 3 != 0 then throw "a move is cut short"
    let at_ (i : Nat) := moves[i]?.getD 0
    let c : Pulse.Session.Case := {
      seed
      manner := { odd, eager, credit, plays := plays != 0, piece, denies, absent, prebuffer
                  takes := if takes == 0 then none else some (takes - 1), cookie := cookie != 0 }
      moves := (List.range (moves.length / 3)).map fun i =>
        (at_ (3 * i), at_ (3 * i + 1), at_ (3 * i + 2)) }
    return brief (toString (repr (← Pulse.Session.run c {})))
  | "wav" => return brief (toString (repr (← Wav.check b {})))
  | "png" => return brief (toString (repr (← Png.check b {})))
  | "dbus" =>
    let hello ← k.text "hello"
    let start ← if hello == "no" then pure 0 else numeral hello
    let c : DBus.Case := {
      hello := if hello == "no" then none else some (b.extract 0 start)
      tail := b.extract start b.size
      reads := ← k.numbers "reads", fds := ← k.number "fds" }
    return brief (toString (repr (← c.check {})))
  | "desktop" =>
    let c ← match ← k.text "decoder", ← messages b with
      | "signal", [m] => pure (Desktop.Case.signal m)
      | "created", [m] => pure (.created m)
      | "field", [m] => pure (.field (← k.number "held") m)
      | "settings", m :: changes => pure (.settings (← k.number "serial") m changes)
      | _, _ => throw "no case of this decoder"
    return brief (toString (repr (← c.check {})))
  | "win" => return brief (toString (repr (← Win.check b {})))
  | "macpinch" => return brief (toString (repr (← MacMagnify.check b {})))
  | "macwire" => return brief (toString (repr (← MacWire.check b {})))
  | "diff" =>
    let [seed, index] ← words b | throw "two numbers expected"
    return s!"frames={← Diff.Frames.trial on.face seed index}"
  | kind => throw s!"no kind {kind}"

/-! ## Keeping -/

/-- The input of one case of a campaign, in a form that does not need the generator. -/
def keep (on : Bench) (target : String) (seed index : Nat) : Except String Kept := do
  let sampled {α : Type} (g : Gen α) : α := g.sample (caseSeed seed index)
  match target with
  | "font" =>
    let some font := on.fonts[index % on.fonts.length]? | throw "no font"
    let some (glyph, bytes) := Font.input font seed index (index / on.fonts.length)
      | throw "no glyph"
    let args := [("face", font.name), ("glyph", toString glyph)]
    if bytes.size < font.bytes.size then
      return { kind := "font", args := args ++ [("cut", toString bytes.size)], bytes := .empty }
    let same (i : Nat) := byte bytes i == byte font.bytes i
    let first := bytes.size.fold (fun i _ (acc : Option Nat) => acc <|> if same i then none else some i)
      none
    let some first := first | throw "nothing is changed"
    let last := bytes.size.fold (fun i _ acc => if same i then acc else i) first
    return { kind := "font", args := args ++ [("at", toString first)]
             bytes := bytes.extract first (last + 1) }
  | "events" =>
    return { kind := "events", bytes := ofWords ((Events.input seed index).map (·.toNat)) }
  | "x11" =>
    let (bytes, cut) ← X11.input on.samples seed index
    return { kind := "x11", bytes
             args := [("packet", toString (index % on.samples.size)), ("cut", toString cut)] }
  | "x11ext" =>
    let c := sampled X11Ext.gen
    return { kind := "x11ext", args := decoderArgs c.kind, bytes := c.bytes }
  | "wayland" =>
    match index % 3 with
    | 0 =>
      let c := sampled Wayland.Wire.gen
      return { kind := "wayland-wire", bytes := c.bytes
               args := [("big", toString (bit c.big)),
                 ("readers", ",".intercalate (c.readers.map ofReader))] }
    | 1 =>
      let c := sampled Wayland.Keymap.gen
      let presses := c.presses.map fun p => shown "/"
        [p.masks.1, p.masks.2.1, p.masks.2.2, p.group, bit p.down, bit p.repeated]
      return { kind := "wayland-keymap", bytes := c.bytes
               args := [("presses", ",".intercalate presses)] }
    | _ =>
      let c := (sampled Wayland.Session.gen).plain on.compositor
      let some blocks := c.blocks | throw "the conversation is not plain"
      return { kind := "wayland-session", bytes := join blocks
               args := [("big", toString (bit c.big)), ("early", toString (bit c.early)),
                 ("reads", shown "," c.reads)] }
  | "pulse" =>
    if index % 4 == 3 then
      let c := sampled Pulse.Session.gen
      let m := c.manner
      return { kind := "pulse-session", bytes := ofWords ([c.seed, m.odd, m.eager, m.credit,
        bit m.plays, m.piece, m.denies, (m.takes.map (· + 1)).getD 0, m.absent, bit m.cookie,
        m.prebuffer] ++ c.moves.flatMap fun (a, b, d) => [a, b, d]) }
    let c := sampled Pulse.Bytes.gen
    return { kind := "pulse-bytes", bytes := join (c.hello ++ c.talk)
             args := [("hello", toString c.hello.length),
               ("asks", ",".intercalate (c.asks.map fun (a, b) => s!"{a}/{b}")),
               ("cuts", shown "," c.cuts)] }
  | "wav" => return { kind := "wav", bytes := (sampled Wav.gen).bytes }
  | "png" => return { kind := "png", bytes := (sampled Png.gen).bytes }
  | "dbus" =>
    let c := sampled DBus.gen
    let b := c.bytes
    let hello := match c.hello with
      | none => "no"
      | some h => toString (min h.size b.size)
    return { kind := "dbus", bytes := b
             args := [("hello", hello), ("fds", toString c.fds), ("reads", shown "," c.reads)] }
  | "desktop" =>
    let c := sampled Desktop.gen
    let args := match c with
      | .signal _ => [("decoder", "signal")]
      | .created _ => [("decoder", "created")]
      | .field held _ => [("decoder", "field"), ("held", toString held)]
      | .settings serial .. => [("decoder", "settings"), ("serial", toString serial)]
    -- The generator also makes tables with a key that is there twice. No message can have them.
    let _ ← (messages c.bytes).mapError ("no message can carry this case: " ++ ·)
    return { kind := "desktop", args, bytes := c.bytes }
  | "win" => return { kind := "win", bytes := sampled Win.gen }
  | "macpinch" => return { kind := "macpinch", bytes := sampled MacMagnify.gen }
  | "macwire" => return { kind := "macwire", bytes := sampled MacWire.gen }
  | "diff" => return { kind := "diff", bytes := ofWords [seed, index] }
  | _ => throw s!"no target {target}"

/-! ## The manifest -/

/-- One line of the manifest. -/
structure Entry where
  /-- The name of the file. -/
  file : String
  /-- See `Kept`. -/
  kind : String
  /-- See `Kept`. -/
  args : List (String × String)
  /-- CRC-32 of the file, as `Png.crc` computes it. -/
  crc : Nat
  /-- The counters that are not zero after this case. -/
  outcome : String
  /-- Where the input comes from and why it is here. -/
  origin : String

/-- The line of an entry. -/
def Entry.line (e : Entry) : String :=
  let args := if e.args.isEmpty then "-" else " ".intercalate (e.args.map fun (k, v) => s!"{k}={v}")
  "\t".intercalate [e.file, e.kind, args, toString e.crc, e.outcome, e.origin]

/-- Reads one line. -/
def Entry.parse (line : String) : Except String Entry := do
  let [file, kind, args, crc, outcome, origin] := line.splitOn "\t"
    | throw s!"six columns expected: {line}"
  let args ← (if args == "-" then [] else args.splitOn " ").mapM fun a => match a.splitOn "=" with
    | [k, v] => pure (k, v)
    | _ => throw s!"{file}: '{a}' is no argument"
  if origin.trimAscii.isEmpty then throw s!"{file}: the origin is missing"
  return { file, kind, args, crc := ← numeral crc, outcome, origin }

/-- The entries of a manifest. Empty lines and lines with `#` do not count. -/
def entries (text : String) : Except String (List Entry) :=
  ((text.splitOn "\n").filter fun l => !l.isEmpty && !l.startsWith "#").mapM Entry.parse

/-- What is wrong with one entry, given the content of its file. -/
def Entry.fault (on : Bench) (e : Entry) (bytes : ByteArray) : Option String :=
  let got := replay on { kind := e.kind, args := e.args, bytes }
  let crc := Png.crc bytes
  if crc != e.crc then some s!"{e.file}: the file has the checksum {crc}, not {e.crc}"
  else match got with
    | .error why => some s!"{e.file}: {why}"
    | .ok outcome =>
      if outcome == e.outcome then none
      else some s!"{e.file}: another outcome\n    expected {e.outcome}\n    got      {outcome}"

/-- Replays every kept input. Returns their number and everything that is wrong. -/
def faults : IO (Nat × List String) := do
  let on ← match ← bench with
    | .ok on => pure on
    | .error why => return (0, [why])
  let all ← match entries (← IO.FS.readFile manifest) with
    | .ok all => pure all
    | .error why => return (0, [why])
  -- Hidden files are not inputs: `.gitattributes`, and what file managers leave behind.
  let files := ((← directory.readDir).toList.map (·.fileName)).filter (!·.startsWith ".")
  let listed := "MANIFEST.tsv" :: all.map (·.file)
  let mut out := #[]
  for f in files do
    unless listed.contains f do out := out.push s!"{f}: not in the manifest"
  for f in listed.eraseDups do
    if listed.count f != 1 then out := out.push s!"{f}: listed twice"
  for (kind, _) in kinds do
    unless all.any (·.kind == kind) do out := out.push s!"no input of the kind {kind}"
  let mut size := 0
  for e in all do
    unless files.contains e.file do
      out := out.push s!"{e.file}: the file is missing"
      continue
    let bytes ← IO.FS.readBinFile (directory / e.file)
    size := size + bytes.size
    if let some why := e.fault on bytes then out := out.push why
  if size > sizeLimit then out := out.push s!"{size} bytes in all, more than {sizeLimit}"
  return (all.length, out.toList)

/-- Adds one case of a campaign to the corpus. The outcome of a case that fails is `?`: the suite
fails until the bug is fixed and the outcome is filled in. -/
def add (name target : String) (seed index : Nat) (origin : String) : IO UInt32 := do
  let file := name ++ ".bin"
  let fail (why : String) : IO UInt32 := do IO.eprintln why; return 1
  if name.isEmpty || !name.all (fun c => c.isAlphanum || c == '-') || origin.any (· == '\t') then
    return ← fail "a name has letters, digits and '-' only, and an origin no tabs"
  if ← (directory / file).pathExists then return ← fail s!"{file} exists already"
  let on ← match ← bench with
    | .ok on => pure on
    | .error why => return ← fail why
  let kept ← match keep on target seed index with
    | .ok k => pure k
    | .error why => return ← fail why
  let outcome ← match replay on kept with
    | .ok outcome => pure outcome
    | .error why =>
      IO.println s!"this input fails now: {why}"
      pure "?"
  let e : Entry := {
    file, kind := kept.kind, args := kept.args, crc := Png.crc kept.bytes, outcome, origin }
  IO.FS.writeBinFile (directory / file) kept.bytes
  let h ← IO.FS.Handle.mk manifest .append
  h.putStrLn e.line
  IO.println e.line
  return 0

/-- The command `fuzz corpus`. -/
def report : IO UInt32 := do
  let (count, wrong) ← faults
  for why in wrong do IO.eprintln s!"FAIL {why}"
  IO.println s!"corpus inputs={count} failures={wrong.length}"
  return if wrong.isEmpty && count > 0 then 0 else 1

/-! ## The suite -/

/-- Replays the kept inputs of all fuzz targets. -/
def suite : Suite where
  name := "Fuzz.Corpus"
  run := do
    let mut bad := 0
    bad := bad + (← expect "outcomes on one line"
      (brief "{ a := 0,\n  b := { good := 12, bad := 0 }, c := { bad := 1 },\n d := (0, 2) }"
        == "b.good=12 c.bad=1 d=0/2"))
    let blocks := [ByteArray.empty, fill 300 7, bytesOf [1]]
    bad := bad + (← expect "blocks" ((split (join blocks)).toOption == some blocks))
    bad := bad + (← expect "a cut block" !(split ((join blocks).extract 0 310)).isOk)
    let (count, wrong) ← faults
    for why in wrong do bad := bad + (← expect why false)
    bad := bad + (← expect "the corpus is not empty" (count > 0))
    return bad

end Tests.Fuzz.Corpus
