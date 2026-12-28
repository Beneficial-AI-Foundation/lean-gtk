import LeanGtk.Backend.Wayland.XkbKeymap
import Tests.Fuzz.Common

/-!
# Keymaps from a hostile compositor (Plan.md §4.10 B-6, §9)

One part of `lake exe fuzz wayland`. A case is the text of a compiled keymap as `wl_keyboard`
passes it in a file, and some key presses. The generator writes keymaps in the two notations of
libxkbcommon: `Group1` and names before 1.12, `1` and numbers since. They have aliases, indicators,
ranges, opaque sections, rows of one to eight levels, several groups and every property of a key.
Then it damages words, brackets, numbers, sections, the terminator, the size and single bytes.

`judge` is a second reader for the subset that `XkbKeymap.decode` documents. It splits the text
into words, builds the tree of its brackets and reads the declarations from that tree, where the
library works on flat lists. Both must accept the same texts and refuse the others for the same
kind of reason. A decoded keymap is opaque, so every key of it is pressed: `XkbKeymap.events`
must give the key, the modifiers and the text that `events` of this file computes from its own
table of key names, and `XkbKeymap.repeats` what `repeats` of this file says. The session part of
the target uses the same functions.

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

/-- How many characters are before the quote that ends a string. A backslash takes `n`, another
backslash, or a zero and three octal digits with it. -/
private def closing (n : Nat) : List Char → Option Nat
  | '"' :: _ => some n
  | '\\' :: 'n' :: cs | '\\' :: '\\' :: cs => closing (n + 2) cs
  | '\\' :: '0' :: a :: b :: c :: cs =>
    if [a, b, c].all "01234567".toList.contains then closing (n + 5) cs else none
  | '\\' :: _ | '\x00' :: _ | [] => none
  | _ :: cs => closing (n + 1) cs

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
      -- At most 255 bytes, so the quote is one of the next 256 characters.
      let some n := closing 0 (cs.extract (i + 1) (i + 257)).toList | throw .bad
      let s := String.ofList (cs.extract (i + 1) (i + 1 + n)).toList
      unless s.utf8ByteSize ≤ 255 do throw .bad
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

/-- One key of a keymap. -/
structure Key where
  /-- The levels of the first group, each a name or a number. A level with several symbols is empty. -/
  levels : List String
  /-- It repeats while it is held. -/
  repeats : Bool

/-- The keys of a keymap by their code of X. -/
abbrev Table := List (Nat × Key)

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

/-- What is between the commas. Nothing may be empty. -/
private def listed (items : List Node) : Except Refusal (List (List Node)) := do
  let comma : Node → Bool | .leaf (.mark ',') => true | _ => false
  let mut out : Array (List Node) := #[]
  let mut left := items
  for _ in [:items.length + 1] do
    let (item, more) := left.span (!comma ·)
    if item.isEmpty then throw .bad
    out := out.push item
    match more with
    | [] => return out.toList
    | _ :: more => left := more
  throw .bad

/-- The numbers of keysyms that do not repeat unless the keymap says so: the shift, latch and lock of
a level and the ways between groups (`ISO_…`), the two of Eisu, `Mode_switch`, `Num_Lock` and the
fourteen modifiers. -/
private def quietNumbers : List Nat :=
  0 :: (List.range 19).map (0xfe01 + ·) ++ [0xff2f, 0xff30, 0xff7e, 0xff7f] ++ (List.range 14).map (0xffe1 + ·)

private def quietNames : List String :=
  let sides := ["Shift", "Control", "Meta", "Alt", "Super", "Hyper"].flatMap fun s => [s ++ "_L", s ++ "_R"]
  let levels := ["ISO_Level2_Latch"] ++ ["3", "5"].flatMap fun n =>
    ["Shift", "Latch", "Lock"].map fun s => s!"ISO_Level{n}_{s}"
  let groups := ["Next", "Prev", "First", "Last"].flatMap fun s => [s!"ISO_{s}_Group", s!"ISO_{s}_Group_Lock"]
  let switches := ["Mode", "script", "kana", "Arabic", "Greek", "Hebrew", "Hangul"].map (· ++ "_switch")
  sides ++ levels ++ groups ++ switches ++ ["ISO_Group_Shift", "ISO_Group_Latch", "ISO_Group_Lock", "ISO_Lock",
    "NoSymbol", "Caps_Lock", "Shift_Lock", "Num_Lock", "Eisu_Shift", "Eisu_toggle"]

private def quiet (s : String) : Bool :=
  match s.toList with
  | '0' :: 'x' :: ds => quietNumbers.contains
      (ds.foldl (fun n c => 16 * n + ("0123456789abcdef".toList.idxOf? c).getD 0) 0)
  | _ => quietNames.contains s

/-- `a`, or a number of one to eight digits. -/
private def symbolOf : List Node → Except Refusal String
  | [.leaf (.word s)] => do
    unless s.toList.all fun c => simple c || c == '_' do throw .bad
    if let '0' :: 'x' :: ds := s.toList then
      unless 1 ≤ ds.length && ds.length ≤ 8 && ds.all "0123456789abcdef".toList.contains do throw .bad
    return s
  | _ => .error .bad

/-- `[a, {b, c}]`, for every level its symbols. -/
private def levelsOf : List Node → Except Refusal (List (List String))
  | [.group '[' row] => do
    let levels ← listed row
    if levels.length > 8 then throw .bad
    levels.mapM fun level => match level with
      | [.group '{' several] => do
        let symbols ← (← listed several).mapM symbolOf
        if symbols.length == 1 then throw .bad
        return symbols
      | one => return [← symbolOf one]
  | _ => .error .bad

/-- `SetMods(modifiers=Shift,clearLocks)`. Inside there are words, commas, `=` and indices. -/
private def actionOf : List Node → Bool
  | [.leaf (.word _), .group '(' inner] => inner.all fun
    | .leaf (.word _) | .leaf (.mark '=') | .leaf (.mark ',') | .group '[' [.leaf (.word _)] => true
    | _ => false
  | _ => false

private def actionsOf : List Node → Except Refusal Unit
  | [.group '[' row] => do
    let levels ← listed row
    if levels.length > 8 then throw .bad
    for level in levels do
      let each ← match level with
        | [.group '{' several] => listed several
        | one => pure [one]
      unless each.all actionOf do throw .bad
  | _ => .error .bad

/-- The number in `[1]`, `[Group1]` or `[group1]`. The format has four groups. -/
private def groupOf (s : String) : Option Nat :=
  ["1", "2", "3", "4"].findSome? fun d =>
    if [d, "Group" ++ d, "group" ++ d].contains s then digits d else none

/-- The types of the groups in front, for groups after `last`. -/
private def withoutTypes (last : Nat) : List (List Node) → List (List Node)
  | [.leaf (.word "type"), .group '[' [.leaf (.word g)], .leaf (.mark '='), .leaf (.quoted q)] :: more =>
    if (groupOf g).any (last < ·) then withoutTypes ((groupOf g).getD 0) more
    -- Nothing after the types starts like this, so it is refused.
    else [.leaf (.word "type"), .group '[' [.leaf (.word g)], .leaf (.mark '='), .leaf (.quoted q)] :: more
  | fields => fields

/-- `symbols[n]= […]` for each group from this one, each perhaps with its actions. -/
private def groupsFrom (n : Nat) (fields : List (List Node)) : Except Refusal Unit := do
  let mut left := fields
  for g in [n:6] do
    let (.leaf (.word "symbols") :: .group '[' [.leaf (.word k)] :: .leaf (.mark '=') :: row) :: more := left
      | break
    unless groupOf k == some g do throw .bad
    let _ ← levelsOf row
    left := more
    if let (.leaf (.word "actions") :: .group '[' [.leaf (.word k)] :: .leaf (.mark '=') :: row) :: more := left then
      unless groupOf k == some g do throw .bad
      actionsOf row
      left := more
  unless left.isEmpty do throw .bad

/-- The body of a key: its properties in their order, each at most once, then the symbols. -/
private def bodyOf (items : List Node) : Except Refusal Key := do
  let optional (is : List Node → Bool) : List (List Node) → List (List Node)
    | field :: more => if is field then more else field :: more
    | [] => []
  let fields ← listed items
  let fields := match fields with
    | [.leaf (.word "type"), .leaf (.mark '='), .leaf (.quoted _)] :: more => more
    | fields => withoutTypes 0 fields
  let (fixed, fields) := match fields with
    | [.leaf (.word "repeat"), .leaf (.mark '='), .leaf (.word "Yes")] :: more => (some true, more)
    | [.leaf (.word "repeat"), .leaf (.mark '='), .leaf (.word "No")] :: more => (some false, more)
    | fields => (none, fields)
  -- A level with several symbols gives no key, but each of them can make the key repeat.
  let made (levels : List (List String)) : Key :=
    { levels := levels.map fun | [one] => one | _ => ""
      repeats := fixed.getD ((levels.headD []).any (!quiet ·)) }
  let fields := optional (fun
    | [.leaf (.word "virtualMods"), .leaf (.mark '='), .leaf (.word _)] => true
    | _ => false) fields
  let fields := optional (fun
    | [.leaf (.word "groupsClamp")] => true
    | [.leaf (.word "groupsRedirect"), .leaf (.mark '='), .leaf (.word g)] => (groupOf g).isSome
    | _ => false) fields
  match fields with
  | [] => return made []
  | [[.group '[' row]] => return made (← levelsOf [.group '[' row])
  | (.leaf (.word "symbols") :: _ :: _ :: row) :: _ =>
    groupsFrom 1 fields
    return made (← levelsOf row)
  | _ => throw .bad

/-- The first two words of a modifier map are not looked at, even if the second is a bracket. -/
private def modifierMap : List Node → Bool
  | .leaf _ :: more => opaque_ more
  | [.group '{' items] => match unnamed items with
    | .group '{' _ :: _ => true
    | _ => false
  | _ => false

private def keysOf (codes : List (String × Nat)) (items : List Node) : Except Refusal Table := do
  let mut out : Array (Nat × Key) := #[]
  let mut titles : List Nat := []
  for row in ← declarations items do
    match row with
    | [.leaf (.word "name"), .group '[' [.leaf (.word g)], .leaf (.mark '='), .leaf (.quoted _)] =>
      let some g := groupOf g | throw .bad
      if titles.contains g then throw .bad
      titles := g :: titles
    | .leaf (.word "modifier_map") :: more => unless modifierMap more do throw .bad
    | .leaf (.word "key") :: .leaf (.word name) :: more =>
      let some n := codes.lookup name | throw .bad
      if out.any (·.1 == n) then throw .bad
      out := out.push (n, ← bodyOf (← block more))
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

private def named : List (LogicalKey × String × List Nat) :=
  [(.space, "space KP_Space", [0x20, 0xff80]),
   (.enter, "Return KP_Enter ISO_Enter", [0xff0d, 0xff8d, 0xfe34]),
   (.tab, "Tab KP_Tab ISO_Left_Tab", [0xff09, 0xff89, 0xfe20]),
   (.escape, "Escape", [0xff1b]), (.backspace, "BackSpace", [0xff08]),
   (.delete, "Delete KP_Delete", [0xffff, 0xff9f]), (.insert, "Insert KP_Insert", [0xff63, 0xff9e]),
   (.home, "Home KP_Home", [0xff50, 0xff95]), (.«end», "End KP_End", [0xff57, 0xff9c]),
   (.left, "Left KP_Left", [0xff51, 0xff96]), (.up, "Up KP_Up", [0xff52, 0xff97]),
   (.right, "Right KP_Right", [0xff53, 0xff98]), (.down, "Down KP_Down", [0xff54, 0xff99]),
   (.pageUp, "Prior KP_Prior Page_Up KP_Page_Up", [0xff55, 0xff9a, 0xff55, 0xff9a]),
   (.pageDown, "Next KP_Next Page_Down KP_Page_Down", [0xff56, 0xff9b, 0xff56, 0xff9b]),
   (.shift, "Shift_L Shift_R", [0xffe1, 0xffe2]), (.control, "Control_L Control_R", [0xffe3, 0xffe4]),
   (.capsLock, "Caps_Lock Shift_Lock", [0xffe5, 0xffe6]), (.numLock, "Num_Lock", [0xff7f]),
   (.«meta», "Meta_L Meta_R Super_L Super_R", [0xffe7, 0xffe8, 0xffeb, 0xffec]),
   (.alt, "Alt_L Alt_R ISO_Level3_Shift", [0xffe9, 0xffea, 0xfe03]),
   (.function 1, "KP_F1", [0xff91]), (.function 2, "KP_F2", [0xff92]),
   (.function 3, "KP_F3", [0xff93]), (.function 4, "KP_F4", [0xff94])]

/-- The names of `keysymdef.h` for these characters, in the same order. -/
private def signs : List (String × String) :=
  [("!@#$%^&*()", "exclam at numbersign dollar percent asciicircum ampersand asterisk parenleft \
      parenright"),
   ("-_=+[]{};:", "minus underscore equal plus bracketleft bracketright braceleft braceright \
      semicolon colon"),
   ("'\"`~\\|,<.>/?", "apostrophe quotedbl grave asciitilde backslash bar comma less period \
      greater slash question"),
   ("'`€", "quoteright quoteleft EuroSign"),
   ("áéíóúýÁÉÍÓÚÝ", "aacute eacute iacute oacute uacute yacute Aacute Eacute Iacute Oacute Uacute Yacute"),
   ("àèìòùÀÈÌÒÙ", "agrave egrave igrave ograve ugrave Agrave Egrave Igrave Ograve Ugrave"),
   ("âêîôûÂÊÎÔÛ", "acircumflex ecircumflex icircumflex ocircumflex ucircumflex Acircumflex Ecircumflex \
      Icircumflex Ocircumflex Ucircumflex"),
   ("äëïöüÿÄËÏÖÜ¨", "adiaeresis ediaeresis idiaeresis odiaeresis udiaeresis ydiaeresis Adiaeresis \
      Ediaeresis Idiaeresis Odiaeresis Udiaeresis diaeresis"),
   ("ãñõÃÑÕåÅçÇ", "atilde ntilde otilde Atilde Ntilde Otilde aring Aring ccedilla Ccedilla"),
   ("æÆøØøØðÐÐþÞÞß", "ae AE oslash Oslash ooblique Ooblique eth ETH Eth thorn THORN Thorn ssharp"),
   ("¡¿«»«»ªºº", "exclamdown questiondown guillemotleft guillemotright guillemetleft guillemetright \
      ordfeminine masculine ordmasculine"),
   ("¢£¤¥¦§©®¬¯°±´µ¶·¸×÷", "cent sterling currency yen brokenbar section copyright registered notsign macron \
      degree plusminus acute mu paragraph periodcentered cedilla multiply division"),
   ("¹²³¼½¾", "onesuperior twosuperior threesuperior onequarter onehalf threequarters"),
   ("\u00a0\u00ad", "nobreakspace hyphen")]

/-- The keypad without its digits, which start at 0xffb0. -/
private def pad : List (Char × String × Nat) :=
  [('+', "KP_Add", 0xffab), ('-', "KP_Subtract", 0xffad), ('*', "KP_Multiply", 0xffaa),
   ('/', "KP_Divide", 0xffaf), ('.', "KP_Decimal", 0xffae), (',', "KP_Separator", 0xffac),
   ('=', "KP_Equal", 0xffbd)]

/-- All names with their number and their meaning, computed once. The number of a character up to
U+00FF is its own, and so is that of the euro. -/
private def table_ : List (String × Nat × LogicalKey) :=
  named.flatMap (fun (key, names, numbers) => (names.splitOn " ").zip (numbers.map (·, key))) ++
    pad.map (fun (c, name, n) => (name, n, .character c)) ++
    signs.flatMap fun (chars, names) =>
      (names.splitOn " ").zip (chars.toList.map fun c => (c.toNat, .character c))

private def hexValue (c : Char) : Option Nat :=
  "0123456789abcdef".toList.idxOf? c <|> "0123456789ABCDEF".toList.idxOf? c

private def typed (n : Nat) : Option LogicalKey := do
  guard (n ≥ 32 && !(127 ≤ n && n < 160) && !(0xd800 ≤ n && n < 0xe000) && n < 0x110000)
  return .character (Char.ofNat n)

/-- What a keysym of this number means. The table of the library, which this target does not judge,
gives the characters of the old sets after Latin-1. -/
private def numbered (n : Nat) : Option LogicalKey :=
  if n ≥ 0x1000000 then typed (n - 0x1000000)
  else if let some (_, _, key) := table_.find? (·.2.1 == n) then some key
  else if 0xffb0 ≤ n && n ≤ 0xffb9 then typed (n - 0xffb0 + 48)
  else if 0xffbe ≤ n && n ≤ 0xffe0 then some (.function (n - 0xffbd))
  else if n < 0x100 then typed n
  else (LeanGtk.X11.Keysym.unicode? (UInt32.ofNat n)).bind fun c => typed c.toNat

/-- What the key of this name or number means, if the toolkit knows it. -/
def meaning (s : String) : Option LogicalKey := do
  let cs := s.toList
  if let [c] := cs then if simple c then return .character c
  if let ['K', 'P', '_', c] := cs then if '0' ≤ c && c ≤ '9' then return .character c
  if let '0' :: 'x' :: ds := cs then
    return ← numbered ((← ds.mapM hexValue).foldl (16 * · + ·) 0)
  if let some (_, key) := table_.lookup s then return key
  match cs with
  | 'F' :: ds =>
    let n ← digits (String.ofList ds)
    guard (ds.length ≤ 2 && 1 ≤ n && n ≤ 35)
    return .function n
  | 'U' :: ds =>
    guard (4 ≤ ds.length && ds.length ≤ 6)
    typed ((← ds.mapM hexValue).foldl (16 * · + ·) 0)
  | _ => none

/-- Num Lock chooses the level of these. -/
private def onPad (s : String) : Bool :=
  s.startsWith "KP_" || match s.toList with
    | '0' :: 'x' :: ds => (ds.mapM hexValue).any fun ds =>
      let n := ds.foldl (16 * · + ·) 0
      0xff80 ≤ n && n < 0xffbe
    | _ => false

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

/-- Whether the key of evdev repeats while it is held. -/
def repeats (table : Table) (code : Nat) : Bool := (table.lookup (code + 8)).any (·.repeats)

/-- The events for a key of evdev, with the pressed, latched and locked modifiers in `mask`. -/
def events (table : Table) (mask group code : Nat) (down repeated : Bool) : List RawEvent :=
  Option.getD (α := List RawEvent) (dflt := []) do
    guard (group == 0)
    let row := (← table.lookup (code + 8)).levels
    let mods := modifiers mask
    let row := if mask.testBit 7 && row.length > 2 then row.drop 2 else row
    let low ← row.head?
    let high := (row.drop 1).headD low
    -- Lock keys turn Shift around: Num Lock on the keypad, Caps Lock for a letter and its capital.
    let locked := if onPad low then mods.numLock else mods.capsLock &&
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
  /-- Accepted keymaps with numbers for keysyms. -/
  numbered : Nat := 0
  /-- Accepted keymaps with symbols for a second group. -/
  layouts : Nat := 0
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
      [s.numbered, s.layouts, s.bad, s.includes, s.long, s.texts, s.silent].all (0 < ·)))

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
      let expected := repeats table (n - 8)
      unless map.repeats (UInt32.ofNat (n - 8)) == expected do throw s!"code {n}: repeats should be {expected}"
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
def Case.check (c : Case) (stats : Stats) : Except String Stats := do
  let after ← checkFile c.presses c.bytes stats
  if after.accepted == stats.accepted then return after
  let one (b : Bool) := if b then 1 else 0
  let second := c.words.zip (c.words.drop 2) |>.any fun (a, b) => a == "symbols" && groupOf b == some 2
  return { after with
    numbered := after.numbered + one (c.words.any (·.startsWith "0x"))
    layouts := after.layouts + one second }

/-! ## Generating -/

private def quotedText : Gen String :=
  pick "\"x\"" ["\"\"", "\"a } ; {\"", "\"evdev+aliases(qwerty)\"", "\"/ # include\"", "\"ä\"",
    "\"\\n\\\\\"", "\"\\0042} ;\\0042\""]

private def rows : List (List String) :=
  [["a", "A"], ["z", "Z"], ["1", "exclam"], ["KP_Home", "KP_7"], ["e", "E", "EuroSign", "EuroSign"],
   ["Left"], ["Shift_L"], ["F1", "F1", "F1", "F1", "XF86Switch_VT_1"], ["Tab", "ISO_Left_Tab"],
   ["adiaeresis", "Adiaeresis"], ["U1F600"], ["U00E9", "U00C9"], ["U0444", "U0424"],
   ["U00FF", "U0178"], ["space"], ["KP_Add"], ["q", "Q", "at"], ["dead_acute", "dead_grave"],
   ["NoSymbol", "A"], ["F35"], ["F36"], ["U007F"], ["UD800"], ["ssharp", "question", "backslash"],
   ["a", "b", "c", "d", "e", "f", "g", "h"], ["KP_Enter"], ["Num_Lock"], ["ISO_Level3_Shift"],
   ["a", "a"], ["A", "a"], ["udiaeresis", "Udiaeresis", "U110000", "U0020"], ["KP_Begin", "KP_5"],
   ["KP_Add", "KP_F1"], ["eacute", "Eacute"], ["Shift_Lock"], ["KP_Page_Up", "KP_9"], ["ydiaeresis", "plusminus"]]

private def names : List String :=
  ["<AC01>", "<AD06>", "<KP7>", "<VOL+>", "<I708>", "<A>", "<a-_9>", "<TLDE>", "<FK01>"]

private def someRow : Gen (List String) := do
  if ← oneIn 3 then
    Gen.vector (← Gen.natRange 1 8) (return (← pick ["a"] rows).headD "b")
  else pick ["a", "A"] rows

/-- The number of a keysym as libxkbcommon 1.12 and later write it. A few have none in the tables. -/
private def numeral (s : String) : String :=
  let hex (n : Nat) := "0x" ++ String.ofList (Nat.toDigits 16 n)
  let more := [("dead_acute", 0xfe51), ("dead_grave", 0xfe50), ("XF86Switch_VT_1", 0x1008fe01), ("KP_Begin", 0xff9d)]
  match s.toList with
  | 'N' :: _ => s
  | [c] => hex c.toNat
  | ['K', 'P', '_', c] => hex (0xffb0 + c.toNat - 48)
  | 'U' :: ds => if ds.length < 4 then s else match ds.mapM hexValue with
    | some ds => hex (0x1000000 + ds.foldl (16 * · + ·) 0)
    | none => (table_.lookup s).elim s (hex ·.1)
  | _ => match table_.lookup s, digits (s.drop 1).toString with
    | some (n, _), _ => hex n
    | _, some n => hex (0xffbd + n)
    | _, _ => (more.lookup s).elim s hex

/-- Any number, most of them near a bound of a range. -/
private def someNumber : Gen String := do
  let n ← match ← Gen.nat 4 with
    | 0 => Gen.natRange 0xff00 0xffff
    | 1 => Gen.natRange 0 0x101
    | 2 => Gen.natRange 0x1000000 0x1000200
    | 3 => Gen.natRange 0x100 0x20ff
    | _ => pick 0xffffff [0xfe03, 0xfe34, 0x100d7ff, 0x100d800, 0x110ffff, 0x1110000, 0xffffffff]
  return "0x" ++ String.ofList (Nat.toDigits 16 n)

private def commas (xs : List String) : List String := (xs.flatMap (["," , ·])).drop 1

/-- Something in brackets that nobody reads. The depth is the number of brackets. -/
private def nonsense : Nat → Gen (List String)
  | 0 => pick [] [["a", "=", "b", ";"], ["\"} ;\"", ";"], [";", ";"], ["!", "x", "+", "y"]]
  | depth + 1 => do
    let inner ← nonsense depth
    let (o, c) ← pick ("{", "}") [("[", "]"), ("(", ")")]
    return [o] ++ inner ++ [c]

/-- The levels of one group. `new` is the notation with numbers. -/
private def someLevels (new : Bool) : Gen (List String) := do
  let row := (← someRow).map fun s => if new then numeral s else s
  let row ← row.mapM fun s => do
    if new && (← oneIn 12) then return [← someNumber]
    if ← oneIn 15 then return ["{"] ++ commas [s, if new then "0x62" else "b"] ++ ["}"]
    return [s]
  return ["["] ++ (row.flatMap ("," :: ·)).drop 1 ++ ["]"]

private def someActions : Gen (List String) := do
  let one := pick ["NoAction", "(", ")"]
    [["SetMods", "(", "modifiers", "=", "Shift+Lock", ",", "clearLocks", ")"],
     ["Private", "(", "type", "=", "0x80", ",", "data", "[", "0", "]", "=", "0x00", ")"],
     ["MovePtr", "(", "x", "=", "+1", ",", "y", "=", "-1", ",", "!accel", ")"]]
  let row ← Gen.vector (← Gen.natRange 1 8) do
    if ← oneIn 9 then return ["{"] ++ (← one) ++ [","] ++ (← one) ++ ["}"]
    one
  return ["["] ++ (row.flatMap ("," :: ·)).drop 1 ++ ["]"]

/-- The body of a key in the order of the library. -/
private def someBody (new : Bool) : Gen (List String) := do
  let index (g : Nat) : Gen String := do
    if new then return toString g
    return (← pick "Group" ["group"]) ++ toString g
  let count ← pick 1 [1, 1, 2, 3, 4]
  let mut fields : Array (List String) := #[]
  if ← oneIn 4 then fields := fields.push ["type", "=", ← quotedText]
  else if count > 1 then
    for g in [1:count + 1] do
      if ← Gen.bool then fields := fields.push ["type", "[", ← index g, "]", "=", ← quotedText]
  if ← oneIn 5 then fields := fields.push ["repeat", "=", ← pick "Yes" ["No"]]
  if ← oneIn 6 then fields := fields.push ["virtualMods", "=", ← pick "Alt" ["NumLock+Alt", "none"]]
  if ← oneIn 8 then
    fields := fields.push (← Gen.oneOf (pure ["groupsClamp"])
      [return ["groupsRedirect", "=", ← index (← Gen.natRange 1 4)]])
  if !fields.isEmpty && (← oneIn 12) then pure ()
  else if count == 1 && !(← oneIn 3) then fields := fields.push (← someLevels new)
  else
    let withActions ← oneIn 4
    for g in [1:count + 1] do
      fields := fields.push (["symbols", "[", ← index g, "]", "="] ++ (← someLevels new))
      if withActions then
        fields := fields.push (["actions", "[", ← index g, "]", "="] ++ (← someActions))
  return (fields.toList.flatMap ("," :: ·)).drop 1

private def section_ (name : String) (contents : List String) : Gen (List String) := do
  let title ← if ← Gen.bool then pure [← quotedText] else pure []
  return name :: title ++ ["{"] ++ contents ++ ["}", ";"]

/-- The words of a good keymap. -/
def someWords : Gen (List String) := do
  let count ← Gen.natRange 1 6
  let first ← Gen.nat 60
  let new ← Gen.bool
  let mut codes := #[]
  let mut keys := #[]
  for name in names.take count do
    -- Distinct codes: evdev letters, then a few far away.
    let n := if name == "<I708>" then 708 + first else 9 + first + 11 * codes.size
    codes := codes.push (name, n)
    unless ← oneIn 12 do
      keys := keys ++ ["key", name, "{"] ++ (← someBody new) ++ ["}", ";"]
  if keys.isEmpty then keys := #["key", "<AC01>", "{", "[", "a", "]", "}", ";"]
  let mut inCodes := #[]
  if ← Gen.bool then inCodes := inCodes ++ ["minimum", "=", toString (← pick 8 [9, 9]), ";"]
  if ← Gen.bool then inCodes := inCodes ++ ["maximum", "=", toString (← pick 4095 [708 + first]), ";"]
  for (name, n) in codes do inCodes := inCodes ++ [name, "=", toString n, ";"]
  if ← oneIn 3 then inCodes := inCodes ++ ["alias", "<LatA>", "=", "<AC01>", ";"]
  if ← oneIn 3 then inCodes := inCodes ++ ["indicator", "1", "=", "\"Caps Lock\"", ";"]
  let mut inKeys := #[]
  for g in [1:← pick 1 [2, 2, 3, 5]] do
    let g := if new then toString g else s!"Group{g}"
    inKeys := inKeys ++ ["name", "[", g, "]", "=", ← quotedText, ";"]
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
   "xkb_geometry", "alias", "minimum", "maximum", "indicator", "key", "name", "a", "ä", "a-b",
   "1", "2", "4", "5", "0", "group1", "Group5", "0x61", "0x", "0x6G", "0x123456789", "NoSymbol", "type", "repeat",
   "virtualMods", "groupsClamp", "groupsRedirect", "symbols", "actions", "Yes", "Maybe", "NoAction",
   "\"\\\\\"", "\"\\\"", "\"\\x\"", "\"\\042\"", "\"\\0048\"", "\"\\0101\""]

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
  match ← Gen.nat 14 with
  | 14 =>
    -- A string with another escape.
    let at_ := (List.range ws.length).filter fun k => (ws[k]?.getD "").startsWith "\""
    let some k := at_[← Gen.nat (at_.length - 1)]? | return ws
    return ws.set k (← pick "\"\\0048\"" ["\"\\042\"", "\"\\x\"", "\"\\\"", "\"\\\\\\\"", "\"\\00427\"", "\"\\1042\""])
  | 12 =>
    -- One more property somewhere in a body, or two properties that change places.
    let field ← pick ["groupsClamp"] [["repeat", "=", "No"], ["type", "=", "\"x\""], ["[", "a", "]"],
      ["type", "[", "2", "]", "=", "\"x\""], ["virtualMods", "=", "Alt"],
      ["symbols", "[", "1", "]", "=", "[", "a", "]"],
      ["actions", "[", "1", "]", "=", "[", "NoAction", "(", ")", "]"], ["groupsRedirect", "=", "1"]]
    let commas := (List.range ws.length).filter fun k => ws[k]? == some ","
    let some k := commas[← Gen.nat (commas.length - 1)]? | return ws
    return ws.take k ++ [","] ++ field ++ ws.drop k
  | 13 =>
    -- An index replaced.
    let at_ := (List.range ws.length).filter fun k => ws[k + 1]? == some "]" && k > 0 && ws[k - 1]? == some "["
    let some k := at_[← Gen.nat (at_.length - 1)]? | return ws
    return ws.set k (← pick "1" ["2", "3", "4", "Group1", "Group2", "0", "5", "a"])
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
