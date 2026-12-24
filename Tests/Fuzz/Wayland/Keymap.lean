import LeanGtk.Backend.Wayland.XkbKeymap
import Tests.Fuzz.Common

/-!
# Keymaps from a hostile compositor (Plan.md §4.10 B-6, §9)

One part of `lake exe fuzz wayland`. A case is the text of a compiled keymap as `wl_keyboard`
passes it in a file, and some key presses. The generator writes keymaps in the two notations of
libxkbcommon, with aliases, indicators, ranges, opaque sections and rows of one to eight levels.
Then it damages words, brackets, numbers, sections, the terminator, the size and single bytes.

`judge` is a second reader for the subset that `XkbKeymap.decode` documents. It splits the text
into words, builds the tree of its brackets and reads the declarations from that tree, where the
library works on flat lists. Both must accept the same texts and refuse the others for the same
kind of reason. A decoded keymap is opaque, so every key of it is pressed: `XkbKeymap.events`
must give the key, the modifiers and the text that `events` of this file computes from its own
table of key names. The session part of the target uses the same functions.

**Fixed finding (21.8).** `XkbKeymap.decode` read numbers with `String.toNat?`, which also takes
underscores between digits, so `<AC01>=3_8;` declared the code 38. The
[format](https://xkbcommon.org/doc/current/keymap-text-format-v1-v2.html) has no such numbers.
`digitSeparatorsAccepted` would switch the check for it off again.
-/

namespace Tests.Fuzz.Wayland.Keymap
open LeanGtk Tests.Kit Tests.Fuzz.Common
open LeanGtk.Wayland (XkbKeymap)

/-- Above the bound of 256 KiB that the decoder has of its own. -/
def limits : Limits := { Limits.default with displayReply := 300000 }

/-- The decoder took `3_8` for 38. This is fixed, see the module doc. -/
def digitSeparatorsAccepted : Bool := false

/-! ## A second reading: words and brackets -/

private inductive Tok where
  | word (s : String)
  | quoted (s : String)
  | mark (c : Char)
  deriving BEq

private inductive Node where
  | leaf (t : Tok)
  | group (opening : Char) (items : List Node)

private def marks : List Char := "{}[](),;=".toList
private def blank (c : Char) : Bool := " \t\r\n".toList.contains c
private def strange (c : Char) : Bool := c == '\\' || c == '/' || c == '#' || (c.toNat < 32 && !blank c)

/-- The words of a text. A word ends at a blank, a mark or a quote, and never with the text. -/
private def split (text : String) : Except Refusal (List Tok) := do
  let cs := text.toList.toArray
  let mut out : Array Tok := #[]
  let mut i := 0
  for _ in [:cs.size] do
    let some c := cs[i]? | break
    if blank c then
      i := i + 1
      continue
    if strange c then throw .bad
    let rest (from_ : Nat) (stop : Char → Bool) : Nat :=
      ((List.range (cs.size - from_)).find? fun k => stop (cs[from_ + k]?.getD ' ')).getD
        (cs.size - from_)
    if c == '"' then
      let n := rest (i + 1) fun c => c == '"' || c == '\\' || c == '\x00'
      let s := String.ofList (cs.extract (i + 1) (i + 1 + n)).toList
      unless cs[i + 1 + n]? == some '"' && s.utf8ByteSize ≤ 255 do throw .bad
      out := out.push (.quoted s)
      i := i + n + 2
    else if marks.contains c then
      out := out.push (.mark c)
      i := i + 1
    else
      let n := rest i fun c => blank c || strange c || marks.contains c || c == '"'
      let s := String.ofList (cs.extract i (i + n)).toList
      let some after := cs[i + n]? | throw .bad
      if strange after || s.utf8ByteSize > 256 then throw .bad
      if s.toLower == "include" then throw .unsupported
      out := out.push (.word s)
      i := i + n
    if out.size > 65536 then throw .bad
  return out.toList

/-- The tree of the brackets, at most 16 deep. -/
private def tree (ts : List Tok) : Except Refusal (List Node) := do
  let mut outer : List (Char × Array Node) := []
  let mut items : Array Node := #[]
  for t in ts do
    match t with
    | .mark '{' | .mark '[' | .mark '(' =>
      let .mark c := t | throw .bad
      if outer.length == 16 then throw .bad
      outer := (c, items) :: outer
      items := #[]
    | .mark '}' | .mark ']' | .mark ')' =>
      let .mark c := t | throw .bad
      let (o, before) :: more := outer | throw .bad
      unless [('{', '}'), ('[', ']'), ('(', ')')].contains (o, c) do throw .bad
      items := before.push (.group o items.toList)
      outer := more
    | t => items := items.push (.leaf t)
  unless outer.isEmpty do throw .bad
  return items.toList

private def isEnd : Node → Bool
  | .leaf (.mark ';') => true
  | _ => false

/-- Declarations that each end with a semicolon and are not empty. -/
private def declarations (items : List Node) : Except Refusal (List (List Node)) := do
  let mut out : Array (List Node) := #[]
  let mut row : Array Node := #[]
  for x in items do
    if isEnd x then
      if row.isEmpty then throw .bad
      out := out.push row.toList
      row := #[]
    else row := row.push x
  unless row.isEmpty do throw .bad
  return out.toList

/-! ## A second reading: declarations -/

/-- The keys of a keymap: the code of X and the names of the levels. -/
abbrev Table := List (Nat × List String)

private def digits (s : String) : Option Nat := do
  let parts := if digitSeparatorsAccepted then s.splitOn "_" else [s]
  guard (parts.all fun p => p != "" && p.toList.all fun c => '0' ≤ c && c ≤ '9')
  return (parts.flatMap String.toList).foldl (fun n c => 10 * n + (c.toNat - 48)) 0

private def code (s : String) : Except Refusal Nat := do
  let some n := digits s | throw .bad
  if s.length > 4 || n < 8 || n > 4095 then throw .bad
  return n

private def simple (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9')

private def keyName (s : String) : Bool :=
  match s.toList with
  | '<' :: cs => match cs.reverse with
    | '>' :: cs => 1 ≤ cs.length && cs.length ≤ 4 && cs.all fun c =>
        simple c || c == '+' || c == '-' || c == '_'
    | _ => false
  | _ => false

/-- Without an optional name in quotes. -/
private def unnamed : List Node → List Node
  | .leaf (.quoted _) :: more => more
  | xs => xs

/-- The contents of a block with an optional name. -/
private def block (xs : List Node) : Except Refusal (List Node) :=
  match unnamed xs with
  | [.group '{' items] => .ok items
  | _ => .error .bad

/-- Of an opaque block only the first and the last bracket count: `{ a } { b }` is one, too. -/
private def opaque_ (xs : List Node) : Bool :=
  match unnamed xs with
  | .group '{' _ :: more => match more.getLast? with
    | none | some (.group '{' _) => true
    | _ => false
  | _ => false

private def codesOf (items : List Node) : Except Refusal (List (String × Nat)) := do
  let mut low := none
  let mut high := none
  let mut out : Array (String × Nat) := #[]
  for row in ← declarations items do
    match row with
    | [.leaf (.word "minimum"), .leaf (.mark '='), .leaf (.word s)] =>
      if low.isSome then throw .bad
      low := some (← code s)
    | [.leaf (.word "maximum"), .leaf (.mark '='), .leaf (.word s)] =>
      if high.isSome then throw .bad
      high := some (← code s)
    | [.leaf (.word "indicator"), .leaf (.word n), .leaf (.mark '='), .leaf (.quoted _)] =>
      if (digits n).isNone then throw .bad
    | [.leaf (.word "alias"), .leaf (.word a), .leaf (.mark '='), .leaf (.word b)] =>
      unless keyName a && keyName b do throw .bad
    | [.leaf (.word name), .leaf (.mark '='), .leaf (.word s)] =>
      let n ← code s
      if !keyName name || out.any fun (m, k) => m == name || k == n then throw .bad
      out := out.push (name, n)
    | _ => throw .bad
  if out.any fun (_, n) => n < low.getD 8 || n > high.getD 4095 then throw .bad
  return out.toList

/-- `[a, A]`, perhaps after a type and after the group. -/
private def levelsOf (items : List Node) : Except Refusal (List String) := do
  let items := match items with
    | .leaf (.word "type") :: .leaf (.mark '=') :: .leaf (.quoted _) :: .leaf (.mark ',') :: more =>
      more
    | xs => xs
  let items := match items with
    | .leaf (.word "symbols") :: .group '[' [.leaf (.word "Group1")] :: .leaf (.mark '=') :: more =>
      more
    | xs => xs
  let [.group '[' row] := items | throw .bad
  if row.length % 2 == 0 || row.length > 15 then throw .bad
  let mut out := #[]
  let mut left := row
  for _ in [:8] do
    match left with
    | .leaf (.word s) :: more =>
      unless s.toList.all fun c => simple c || c == '_' do throw .bad
      out := out.push s
      match more with
      | [] => return out.toList
      | .leaf (.mark ',') :: more => left := more
      | _ => throw .bad
    | _ => throw .bad
  throw .bad

/-- The first two words of a modifier map are not looked at, even if the second is a bracket. -/
private def modifierMap : List Node → Bool
  | .leaf _ :: more => opaque_ more
  | [.group '{' items] => match unnamed items with
    | .group '{' _ :: _ => true
    | _ => false
  | _ => false

private def keysOf (codes : List (String × Nat)) (items : List Node) : Except Refusal Table := do
  let mut out : Array (Nat × List String) := #[]
  for row in ← declarations items do
    match row with
    | [.leaf (.word "name"), .group '[' [.leaf (.word "Group1")], .leaf (.mark '='),
        .leaf (.quoted _)] => pure ()
    | .leaf (.word "modifier_map") :: more => unless modifierMap more do throw .bad
    | .leaf (.word "key") :: .leaf (.word name) :: more =>
      let some n := codes.lookup name | throw .bad
      if out.any (·.1 == n) then throw .bad
      out := out.push (n, ← levelsOf (← block more))
    | _ => throw .bad
  if out.isEmpty then throw .bad
  return out.toList

/-- The keys in the contents of a keymap file, or the kind of its refusal. -/
def judge (b : ByteArray) : Except Refusal Table := do
  if b.size > limits.displayReply || b.size > 262144 then throw (.limit .displayReply)
  if b.isEmpty || byte b (b.size - 1) != 0 then throw .bad
  let some text := String.fromUTF8? (b.extract 0 (b.size - 1)) | throw .bad
  let [.leaf (.word "xkb_keymap") :: top] ← declarations (← tree (← split text)) | throw .bad
  let mut seen : List String := []
  let mut codes := none
  let mut symbols := none
  for part in ← declarations (← block top) do
    let .leaf (.word kind) :: more := part | throw .bad
    let kind := if kind == "xkb_compat" then "xkb_compatibility" else kind
    if seen.contains kind then throw .bad
    seen := kind :: seen
    match kind with
    | "xkb_keycodes" => codes := some (← codesOf (← block more))
    | "xkb_symbols" => symbols := some (← block more)
    | "xkb_types" | "xkb_compatibility" => unless opaque_ more do throw .bad
    | _ => throw .bad
  let some names := codes | throw .bad
  let some rows := symbols | throw .bad
  keysOf names rows

/-! ## A second reading: keys -/

private def named : List (LogicalKey × String) :=
  [(.space, "space KP_Space"), (.enter, "Return KP_Enter"), (.tab, "Tab ISO_Left_Tab KP_Tab"),
   (.escape, "Escape"), (.backspace, "BackSpace"), (.delete, "Delete KP_Delete"),
   (.insert, "Insert KP_Insert"), (.home, "Home KP_Home"), (.«end», "End KP_End"),
   (.left, "Left KP_Left"), (.up, "Up KP_Up"), (.right, "Right KP_Right"), (.down, "Down KP_Down"),
   (.pageUp, "Prior Page_Up KP_Prior"), (.pageDown, "Next Page_Down KP_Next"),
   (.shift, "Shift_L Shift_R"), (.control, "Control_L Control_R"), (.capsLock, "Caps_Lock"),
   (.numLock, "Num_Lock"), (.«meta», "Meta_L Meta_R Super_L Super_R"),
   (.alt, "Alt_L Alt_R ISO_Level3_Shift")]

/-- The names of `keysymdef.h` for these characters, in the same order. -/
private def signs : List (String × String) :=
  [("!@#$%^&*()", "exclam at numbersign dollar percent asciicircum ampersand asterisk parenleft \
      parenright"),
   ("-_=+[]{};:", "minus underscore equal plus bracketleft bracketright braceleft braceright \
      semicolon colon"),
   ("'\"`~\\|,<.>/?", "apostrophe quotedbl grave asciitilde backslash bar comma less period \
      greater slash question"),
   ("€ß§°äÄöÖüÜ", "EuroSign ssharp section degree adiaeresis Adiaeresis odiaeresis Odiaeresis \
      udiaeresis Udiaeresis"),
   ("+-*/.,=", "KP_Add KP_Subtract KP_Multiply KP_Divide KP_Decimal KP_Separator KP_Equal")]

/-- All names with their meaning, computed once. -/
private def table_ : List (String × LogicalKey) :=
  named.flatMap (fun (key, names) => (names.splitOn " ").map (·, key)) ++
    signs.flatMap fun (chars, names) =>
      (names.splitOn " ").zip (chars.toList.map LogicalKey.character)

private def hexValue (c : Char) : Option Nat :=
  "0123456789abcdef".toList.idxOf? c <|> "0123456789ABCDEF".toList.idxOf? c

/-- What the key of this name means, if the toolkit knows it. -/
def meaning (s : String) : Option LogicalKey := do
  let cs := s.toList
  if let [c] := cs then if simple c then return .character c
  if let ['K', 'P', '_', c] := cs then if '0' ≤ c && c ≤ '9' then return .character c
  if let some key := table_.lookup s then return key
  match cs with
  | 'F' :: ds =>
    let n ← digits (String.ofList ds)
    guard (ds.length ≤ 2 && 1 ≤ n && n ≤ 35)
    return .function n
  | 'U' :: ds =>
    guard (4 ≤ ds.length && ds.length ≤ 6)
    let n := (← ds.mapM hexValue).foldl (16 * · + ·) 0
    guard (n ≥ 32 && !(127 ≤ n && n < 160) && !(0xd800 ≤ n && n < 0xe000) && n < 0x110000)
    return .character (Char.ofNat n)
  | _ => none

/-- The capital of a Latin letter. The table of the library, which this target does not judge,
gives the others. -/
private def capital (c : Char) : Char :=
  let n := c.toNat
  if n < 128 then c.toUpper
  else if 0xe0 ≤ n && n < 0xff && n != 0xf7 then Char.ofNat (n - 32)
  else LeanGtk.X11.Keysym.toUpper c

/-- The modifiers of a mask, in the usual order of the eight real modifiers. -/
def modifiers (mask : Nat) : Modifiers :=
  { shift := mask.testBit 0, capsLock := mask.testBit 1, control := mask.testBit 2
    alt := mask.testBit 3, numLock := mask.testBit 4, «meta» := mask.testBit 6 }

/-- The events for a key of evdev, with the pressed, latched and locked modifiers in `mask`. -/
def events (table : Table) (mask group code : Nat) (down repeated : Bool) : List RawEvent :=
  Option.getD (α := List RawEvent) (dflt := []) do
    guard (group == 0)
    let row ← table.lookup (code + 8)
    let mods := modifiers mask
    let row := if mask.testBit 7 && row.length > 2 then row.drop 2 else row
    let low ← row.head?
    let high := (row.drop 1).headD low
    -- Lock keys turn Shift around: Num Lock on the keypad, Caps Lock for a letter and its capital.
    let locked := if low.startsWith "KP_" then mods.numLock else mods.capsLock &&
      match meaning low, meaning high with
      | some (.character a), some (.character b) => a != b && capital a == b
      | _, _ => false
    let key ← meaning (if locked == mods.shift then low else high)
    let event := RawEvent.key { physical := UInt32.ofNat code, logical := key, down,
                                modifiers := mods, «repeat» := down && repeated }
    let typed := match key with
      | .space => " "
      | .character c => String.singleton c
      | _ => ""
    let quiet := !down || mods.control || mods.alt || mods.«meta» || typed == ""
    return if quiet then [event] else [event, .text (.commit typed)]

/-! ## Cases -/

/-- A key press for the decoded keymap. -/
structure Press where
  /-- Pressed, latched and locked modifiers. -/
  masks : Nat × Nat × Nat
  /-- The layout. -/
  group : Nat
  /-- Pressed or released. -/
  down : Bool
  /-- The host repeats the key. -/
  repeated : Bool
  deriving Repr

/-- One keymap. -/
structure Case where
  /-- The words, marks and strings. -/
  words : List String := []
  /-- 0: one blank between words, 1: line breaks, 2: only the blanks that must be. -/
  style : Nat := 0
  /-- Blanks in front. -/
  blanks : Nat := 0
  /-- What follows the text. -/
  tail : List Nat := [0]
  /-- Changed bytes. -/
  edits : List (Nat × Nat) := []
  /-- How each key is pressed. -/
  presses : List Press := []

private def tight (a b : String) : Bool :=
  let mark (s : String) := s.toList.all marks.contains || s.startsWith "\""
  mark a || mark b

/-- The bytes of the file. -/
def Case.bytes (c : Case) : ByteArray :=
  let (text, _) := c.words.foldl (fun (out, last) w =>
    let gap := if c.style == 0 then " " else if c.style == 1 then "\n\t"
      else if tight last w then "" else " "
    (out ++ gap ++ w, w)) ("", ";")
  edit (fill c.blanks 32 ++ text.toUTF8 ++ bytesOf c.tail) c.edits

/-! ## Checking -/

/-- How many keymaps ended how. -/
structure Stats where
  /-- Checked files. -/
  cases : Nat := 0
  /-- Accepted keymaps. -/
  accepted : Nat := 0
  /-- Malformed texts. -/
  bad : Nat := 0
  /-- Texts with an `include`. -/
  includes : Nat := 0
  /-- Files that are too long. -/
  long : Nat := 0
  /-- Key presses that gave a key. -/
  keys : Nat := 0
  /-- Key presses that gave text. -/
  texts : Nat := 0
  /-- Key presses that gave nothing. -/
  silent : Nat := 0
  deriving Repr

/-- Every outcome was reached. -/
def Stats.covered (s : Stats) (count : Nat) : Bool :=
  s.cases == count && (count < 5000 ||
    (4 * s.accepted ≥ count && s.keys ≥ count &&
      [s.bad, s.includes, s.long, s.texts, s.silent].all (0 < ·)))

/-- Compares the decoder with the second reader, and then every key. -/
def checkFile (presses : List Press) (b : ByteArray) (stats : Stats) : Except String Stats := do
  let stats := { stats with cases := stats.cases + 1 }
  match judge b, XkbKeymap.decode limits b with
  | .error why, .error e =>
    unless refusal e == why && sound b.size e do
      throw s!"expected a refusal ({repr why}), but got '{e}'"
    match why with
    | .bad => return { stats with bad := stats.bad + 1 }
    | .unsupported => return { stats with includes := stats.includes + 1 }
    | .limit _ => return { stats with long := stats.long + 1 }
  | .ok table, .error e => throw s!"a keymap with {table.length} keys was refused: '{e}'"
  | .error why, .ok _ => throw s!"accepted, but expected a refusal ({repr why})"
  | .ok table, .ok map =>
    let mut stats := { stats with accepted := stats.accepted + 1 }
    -- Every key, and codes beside them.
    let codes := table.flatMap fun (n, _) => [n, n + 1]
    for n in [8, 4095, 2 ^ 32 + 7] ++ codes do
      for p in presses do
        let (d, l, k) := p.masks
        let state : XkbKeymap.State :=
          ⟨UInt32.ofNat d, UInt32.ofNat l, UInt32.ofNat k, UInt32.ofNat p.group⟩
        let expected := events table (d ||| l ||| k) p.group (n - 8) p.down p.repeated
        let got := map.events state (UInt32.ofNat (n - 8)) p.down p.repeated
        unless got == expected do
          throw s!"code {n}, {repr p}: expected {repr expected}, but got {repr got}"
        stats := match got with
          | [] => { stats with silent := stats.silent + 1 }
          | [_] => { stats with keys := stats.keys + 1 }
          | _ => { stats with keys := stats.keys + 1, texts := stats.texts + 1 }
    return stats

/-- Checks one keymap. -/
def Case.check (c : Case) (stats : Stats) : Except String Stats := checkFile c.presses c.bytes stats

/-! ## Generating -/

private def quotedText : Gen String :=
  pick "\"x\"" ["\"\"", "\"a } ; {\"", "\"evdev+aliases(qwerty)\"", "\"/ # include\"", "\"ä\""]

private def rows : List (List String) :=
  [["a", "A"], ["z", "Z"], ["1", "exclam"], ["KP_Home", "KP_7"], ["e", "E", "EuroSign", "EuroSign"],
   ["Left"], ["Shift_L"], ["F1", "F1", "F1", "F1", "XF86Switch_VT_1"], ["Tab", "ISO_Left_Tab"],
   ["adiaeresis", "Adiaeresis"], ["U1F600"], ["U00E9", "U00C9"], ["U0444", "U0424"],
   ["U00FF", "U0178"], ["space"], ["KP_Add"], ["q", "Q", "at"], ["dead_acute", "dead_grave"],
   ["NoSymbol", "A"], ["F35"], ["F36"], ["U007F"], ["UD800"], ["ssharp", "question", "backslash"],
   ["a", "b", "c", "d", "e", "f", "g", "h"], ["KP_Enter"], ["Num_Lock"], ["ISO_Level3_Shift"],
   ["a", "a"], ["A", "a"], ["udiaeresis", "Udiaeresis", "U110000", "U0020"]]

private def names : List String :=
  ["<AC01>", "<AD06>", "<KP7>", "<VOL+>", "<I708>", "<A>", "<a-_9>", "<TLDE>", "<FK01>"]

private def someRow : Gen (List String) := do
  if ← oneIn 3 then
    Gen.vector (← Gen.natRange 1 8) (return (← pick ["a"] rows).headD "b")
  else pick ["a", "A"] rows

private def commas (xs : List String) : List String := (xs.flatMap (["," , ·])).drop 1

/-- Something in brackets that nobody reads. The depth is the number of brackets. -/
private def nonsense : Nat → Gen (List String)
  | 0 => pick [] [["a", "=", "b", ";"], ["\"} ;\"", ";"], [";", ";"], ["!", "x", "+", "y"]]
  | depth + 1 => do
    let inner ← nonsense depth
    let (o, c) ← pick ("{", "}") [("[", "]"), ("(", ")")]
    return [o] ++ inner ++ [c]

private def section_ (name : String) (contents : List String) : Gen (List String) := do
  let title ← if ← Gen.bool then pure [← quotedText] else pure []
  return name :: title ++ ["{"] ++ contents ++ ["}", ";"]

/-- The words of a good keymap. -/
def someWords : Gen (List String) := do
  let count ← Gen.natRange 1 6
  let first ← Gen.nat 60
  let mut codes := #[]
  let mut keys := #[]
  for name in names.take count do
    -- Distinct codes: evdev letters, then a few far away.
    let n := if name == "<I708>" then 708 + first else 9 + first + 11 * codes.size
    codes := codes.push (name, n)
    let row := ["["] ++ commas (← someRow) ++ ["]"]
    let typed ← if ← oneIn 3 then pure ["type", "=", ← quotedText, ","] else pure []
    let grouped ← if ← oneIn 3 then pure ["symbols", "[", "Group1", "]", "="] else pure []
    unless ← oneIn 12 do
      keys := keys ++ ["key", name, "{"] ++ typed ++ grouped ++ row ++ ["}", ";"]
  if keys.isEmpty then keys := #["key", "<AC01>", "{", "[", "a", "]", "}", ";"]
  let mut inCodes := #[]
  if ← Gen.bool then inCodes := inCodes ++ ["minimum", "=", toString (← pick 8 [9, 9]), ";"]
  if ← Gen.bool then inCodes := inCodes ++ ["maximum", "=", toString (← pick 4095 [708 + first]), ";"]
  for (name, n) in codes do inCodes := inCodes ++ [name, "=", toString n, ";"]
  if ← oneIn 3 then inCodes := inCodes ++ ["alias", "<LatA>", "=", "<AC01>", ";"]
  if ← oneIn 3 then inCodes := inCodes ++ ["indicator", "1", "=", "\"Caps Lock\"", ";"]
  let mut inKeys := #[]
  if ← Gen.bool then inKeys := inKeys ++ ["name", "[", "Group1", "]", "=", ← quotedText, ";"]
  inKeys := inKeys ++ keys
  if ← oneIn 3 then
    inKeys := inKeys ++ ["modifier_map", "Shift", "{", "<AC01>", ",", "Shift_L", "}", ";"]
  let mut parts := #[← section_ "xkb_keycodes" inCodes.toList]
  if ← Gen.bool then parts := parts.push (← section_ "xkb_types" (← nonsense (← Gen.nat 3)))
  if ← Gen.bool then
    let name ← pick "xkb_compatibility" ["xkb_compat"]
    parts := parts.push (← section_ name (← nonsense (← Gen.nat 3)))
  parts := parts.push (← section_ "xkb_symbols" inKeys.toList)
  if ← oneIn 4 then parts := parts.reverse
  section_ "xkb_keymap" parts.toList.flatten

private def someMask : Gen Nat := do
  if ← oneIn 9 then return (← Gen.uint64).toUInt32.toNat
  pick 0 [0, 0, 1, 1, 2, 3, 4, 8, 16, 17, 64, 128, 129]

private def somePress : Gen Press := do
  let masks ← Gen.oneOf (return (← someMask, 0, 0))
    [return (0, 0, ← someMask), return (← someMask, ← someMask, ← someMask)]
  return { masks, group := if ← oneIn 12 then 1 else 0, down := !(← oneIn 4)
           repeated := ← oneIn 4 }

private def replacements : List String :=
  ["{", "}", "[", "]", "(", ")", ",", ";", "=", "include", "INCLUDE", "\\", "/", "#", "\"", "\"y\"",
   "3_8", "7", "8", "4095", "4096", "0038", "00038", "0x26", "+38", "<>", "<ABCDE>", "<ABCD>",
   "<ä>", "<AC01>", "<AD06>", "Group1", "Group2", "xkb_keycodes", "xkb_symbols", "xkb_compat",
   "xkb_geometry", "alias", "minimum", "maximum", "indicator", "key", "name", "a", "ä", "a-b"]

private def damageWords (ws : List String) : Gen (List String) := do
  let i ← Gen.nat (ws.length - 1)
  let w ← pick "x" replacements
  let before (section_ : String) (more ws : List String) : List String :=
    -- Behind the brace that opens the section.
    match ws.idxOf? section_ with
    | some k =>
      let k := k + ((ws.drop k).idxOf? "{").getD 0 + 1
      ws.take k ++ more ++ ws.drop k
    | none => ws
  match ← Gen.nat 11 with
  | 0 | 1 => return ws.eraseIdx i
  | 2 => return ws.take i ++ (ws.drop i).take 1 ++ ws.drop i
  | 3 | 4 => return ws.set i w
  | 5 => return ws.take i ++ [w] ++ ws.drop i
  | 6 =>
    -- The same declaration or section twice, or not at all.
    let n ← Gen.natRange 2 12
    if ← Gen.bool then return ws.take i ++ ws.drop (i + n)
    return ws.take (i + n) ++ ws.drop i
  | 7 =>
    -- A code or a level replaced.
    let at_ := (List.range ws.length).filter fun k =>
      ((ws[k]?.getD "").toList.all Char.isDigit) || ws[k + 1]? == some "]"
    let some k := at_[← Gen.nat (at_.length - 1)]? | return ws
    return ws.set k (← pick "3_8" ["7", "4095", "4096", "a,b", "a_b", "a-b", "<A>", "ä", "", "a,"])
  | 8 =>
    -- Just within and just over the bound of a word.
    let n ← Gen.natRange 252 258
    let long := String.ofList (List.replicate n 'q')
    return ws.set i (if ← Gen.bool then "\"" ++ long ++ "\"" else long)
  | 9 =>
    -- One more key with a strange name or code.
    let name ← pick "<ABCD>" ["<ABCDE>", "<>", "<+-_>", "<a.b>", "<<A>>", "AB01", "<A", "A>"]
    let code ← pick "701" ["701", "701", "4095", "4096", "8", "7", "0", "0701", "00701", "7_01", "_701",
      "-1", "0x20"]
    return before "xkb_keycodes" [name, "=", code, ";"] ws
  | 10 =>
    -- One more key with many levels.
    let row ← Gen.vector (← Gen.natRange 7 10) (pick "a" ["b", "F1", "NoSymbol"])
    let key := ["key", "<ABCD>", "{", "["] ++ commas row ++ ["]", "}", ";"]
    return before "xkb_symbols" key (before "xkb_keycodes" ["<ABCD>", "=", "701", ";"] ws)
  | _ =>
    -- Many brackets, two of them for the keymap and the section.
    let some k := ws.idxOf? "xkb_keycodes" | return ws
    let deep ← nonsense (← Gen.natRange 13 15)
    return ws.take k ++ ["xkb_types", "{"] ++ deep ++ ["}", ";"] ++ ws.drop k

/-- A random keymap. -/
def gen : Gen Case := do
  let presses := { masks := (0, 0, 0), group := 0, down := true, repeated := false } ::
    (← Gen.vector 5 somePress)
  let mut words ← someWords
  let style ← Gen.nat 2
  match ← Gen.nat 9 with
  | 0 | 1 | 2 | 3 | 4 => return { words, style, presses }
  | 5 =>
    let size := Case.bytes { words, style } |>.size
    if ← oneIn 40 then
      -- Just within and just over the bounds of the size and of the number of words.
      if ← Gen.bool then
        return { words, style, presses, blanks := 262144 - size + (← Gen.nat 2) }
      let more := 65536 - (words.length + 4) + (← Gen.nat 2)
      let some k := words.idxOf? "xkb_keycodes" | return { words, style }
      return { words := words.take k ++ ["xkb_types", "{" ++ String.ofList (List.replicate more '='),
                 "}", ";"] ++ words.drop k
               style, presses }
    return { words, style, presses, edits := ← someEdits size }
  | 6 => return { words, style, presses, tail := ← pick [] [[1], [0, 0], [32], [10, 0], [255, 0]] }
  | _ =>
    for _ in [:← pick 1 [1, 1, 2]] do words ← damageWords words
    return { words, style, presses }

/-- Simpler cases: with fewer words, presses and less damage. -/
def Case.shrink (c : Case) : List Case :=
  (if c.style != 0 then [{ c with style := 0 }] else []) ++
    (if c.blanks != 0 then [{ c with blanks := 0 }] else []) ++
    (shrinkList Shrink.shrink c.edits).map ({ c with edits := · }) ++
    (shrinkList (fun _ => []) c.words).map ({ c with words := · }) ++
    (shrinkList (fun _ => []) c.presses).map ({ c with presses := · })

end Tests.Fuzz.Wayland.Keymap
