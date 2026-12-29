import LeanGtk.Backend.X11.Keymap
import LeanGtk.Core.Decimal
import LeanGtk.Event.Input
import Std.Data.TreeMap.Basic

/-! # Wayland seat keyboard subset (Plan.md §3.4, §4.10 B-6)

[wl_keyboard](https://wayland.freedesktop.org/docs/html/apa.html#protocol-spec-wl_keyboard)
and [compiled XKB v1](https://xkbcommon.org/doc/current/keymap-text-format-v1-v2.html).
The input is the complete NUL-terminated descriptor payload. Accept what
libxkbcommon writes for a compiled keymap: direct named keycodes and
comma-separated symbol levels, compact or by group. No file lookup, includes
or comments.

There are two notations. Before 1.12 the library writes `symbols[Group1]=`
and names of keysyms. Since 1.12 it writes `symbols[1]=` and `0x61`, and only
`NoSymbol` by name. A number means the same as the name of the same keysym.
Names outside ASCII and Latin-1 are not known here, but their numbers are.

A keymap may have up to four groups. Such a map was refused earlier and is now
read, but there is no layout switching: only the first group gives keys, and
switching away from group zero disables translation. The other properties of a
key (`type`, `virtualMods`, `groupsClamp`, `groupsRedirect`, `actions`) are
checked for their form, in the order of the library, and have no effect. A level
with several keysyms and a key without symbols give no key.
Strings are labels that nobody reads. Their escapes are only followed to find
the closing quote.

`repeat= Yes` or `No` says whether a key repeats while it is held (`repeats`).
A key without it is decided by the `interpret` entries of the compatibility
section in libxkbcommon. They are not read here. Instead the keysym of the first
level decides: modifiers, the shifts, latches and locks of levels and groups, and
locks such as Caps Lock do not repeat, everything else does. That is what the
keymaps of xkeyboard-config say, but for a key with an ordinary symbol that
somebody made a modifier or gave an entry of its own.

Interpret the usual evdev real modifier slots and common Shift, Caps,
NumLock and Level3 combinations. Types and compatibility sections are
balanced opaque metadata. Their programs, modifier assignments and
aliases are never executed or resolved. This is deliberately a projection
of compiled maps, not an XKB compiler. Unknown symbols, compose and dead
keys yield no input.
-/

namespace LeanGtk.Wayland

/-- One level of a key: its meaning, if there is one, and whether Num Lock applies to it. A key with
this keysym in its first level repeats if `repeats`, unless the keymap says otherwise. -/
private structure XkbLevel where
  key : Option LogicalKey := none
  keypad : Bool := false
  repeats : Bool := false

/-- The levels of the first group of a key, and whether it repeats while it is held. -/
private structure XkbKey where
  levels : Array XkbLevel
  repeats : Bool

/-- The keys by direct XKB keycode, resolved at decode time. -/
structure XkbKeymap where
  private mk ::
  private entries : Std.TreeMap Nat XkbKey

namespace XkbKeymap

private def bad (s : String) : Error := .protocol "Wayland XKB" s

private def punctuation : List (String × Char) :=
  [("exclam",'!'),("at",'@'),("numbersign",'#'),("dollar",'$'),("percent",'%'),
   ("asciicircum",'^'),("ampersand",'&'),("asterisk",'*'),("parenleft",'('),("parenright",')'),
   ("minus",'-'),("underscore",'_'),("equal",'='),("plus",'+'),("bracketleft",'['),
   ("bracketright",']'),("braceleft",'{'),("braceright",'}'),("semicolon",';'),("colon",':'),
   ("apostrophe",'\''),("quotedbl",'"'),("grave",'`'),("asciitilde",'~'),("backslash",'\\'),
   ("bar",'|'),("comma",','),("less",'<'),("period",'.'),("greater",'>'),("slash",'/'),
   ("question",'?'),("quoteright",'\''),("quoteleft",'`'),("EuroSign",'€'),
   ("guillemetleft",'«'),("guillemetright",'»'),("ordmasculine",'º'),("Eth",'Ð'),
   ("Ooblique",'Ø'),("Thorn",'Þ'),("ooblique",'ø'),("KP_Add",'+'),("KP_Subtract",'-'),
   ("KP_Multiply",'*'),("KP_Divide",'/'),("KP_Decimal",'.'),("KP_Separator",','),
   ("KP_Equal",'=')]

-- The first names in keysymdef.h for U+00A0 to U+00FF, in order.
private def latin1 : List String :=
  ("nobreakspace exclamdown cent sterling currency yen brokenbar section diaeresis copyright " ++
   "ordfeminine guillemotleft notsign hyphen registered macron degree plusminus twosuperior " ++
   "threesuperior acute mu paragraph periodcentered cedilla onesuperior masculine " ++
   "guillemotright onequarter onehalf threequarters questiondown Agrave Aacute Acircumflex " ++
   "Atilde Adiaeresis Aring AE Ccedilla Egrave Eacute Ecircumflex Ediaeresis Igrave Iacute " ++
   "Icircumflex Idiaeresis ETH Ntilde Ograve Oacute Ocircumflex Otilde Odiaeresis multiply " ++
   "Oslash Ugrave Uacute Ucircumflex Udiaeresis Yacute THORN ssharp agrave aacute acircumflex " ++
   "atilde adiaeresis aring ae ccedilla egrave eacute ecircumflex ediaeresis igrave iacute " ++
   "icircumflex idiaeresis eth ntilde ograve oacute ocircumflex otilde odiaeresis division " ++
   "oslash ugrave uacute ucircumflex udiaeresis yacute thorn ydiaeresis").splitOn " "

-- A character that a key can type: no control character and no surrogate.
private def scalar? (n : Nat) : Option Char := do
  guard (n ≥ 32 && !(127 ≤ n && n ≤ 159) && (Char.ofNat n).toNat == n)
  return Char.ofNat n

private def unicode? (s : String) : Option Char := do
  let 'U' :: digits := s.toList | none
  guard (4 ≤ digits.length && digits.length ≤ 6)
  let mut n := 0
  for c in digits do
    let x := c.toLower.toNat
    if c.isDigit then n := n*16 + (x - 48)
    else if 97 ≤ x && x ≤ 102 then n := n*16 + (x - 87)
    else none
  scalar? n

private def logical? (s : String) : Option LogicalKey :=
  match s with
  | "space" | "KP_Space" => some .space
  | "Return" | "KP_Enter" | "ISO_Enter" => some .enter
  | "Tab" | "ISO_Left_Tab" | "KP_Tab" => some .tab
  | "Escape" => some .escape
  | "BackSpace" => some .backspace
  | "Delete" | "KP_Delete" => some .delete
  | "Insert" | "KP_Insert" => some .insert
  | "Home" | "KP_Home" => some .home
  | "Left" | "KP_Left" => some .left
  | "Up" | "KP_Up" => some .up
  | "Right" | "KP_Right" => some .right
  | "Down" | "KP_Down" => some .down
  | "Prior" | "Page_Up" | "KP_Prior" | "KP_Page_Up" => some .pageUp
  | "Next" | "Page_Down" | "KP_Next" | "KP_Page_Down" => some .pageDown
  | "End" | "KP_End" => some .end
  | "Shift_L" | "Shift_R" => some .shift
  | "Control_L" | "Control_R" => some .control
  | "Caps_Lock" | "Shift_Lock" => some .capsLock
  | "Num_Lock" => some .numLock
  | "Meta_L" | "Meta_R" | "Super_L" | "Super_R" => some .meta
  | "Alt_L" | "Alt_R" | "ISO_Level3_Shift" => some .alt
  | "KP_F1" => some (.function 1)
  | "KP_F2" => some (.function 2)
  | "KP_F3" => some (.function 3)
  | "KP_F4" => some (.function 4)
  | _ => do
    if let [c] := s.toList then
      guard c.isAlphanum
      return .character c
    if let ['K','P','_',c] := s.toList then
      guard c.isDigit
      return .character c
    if s.startsWith "F" && s.length ≤ 3 then
      let n ← Decimal.nat? 35 (s.drop 1).toString
      guard (1 ≤ n)
      return .function n
    return .character (← punctuation.lookup s <|>
      (latin1.idxOf? s).map (Char.ofNat <| 0xa0 + ·) <|> unicode? s)

-- The keysyms that do not repeat by themselves, by name. The library writes the first of two names.
private def still : List String :=
  ["NoSymbol","Shift_L","Shift_R","Control_L","Control_R","Caps_Lock","Shift_Lock","Meta_L","Meta_R",
   "Alt_L","Alt_R","Super_L","Super_R","Hyper_L","Hyper_R","Num_Lock","Mode_switch","ISO_Group_Shift",
   "script_switch","kana_switch","Arabic_switch","Greek_switch","Hebrew_switch","Hangul_switch",
   "Eisu_Shift","Eisu_toggle","ISO_Lock","ISO_Level2_Latch","ISO_Level3_Shift","ISO_Level3_Latch",
   "ISO_Level3_Lock","ISO_Level5_Shift","ISO_Level5_Latch","ISO_Level5_Lock","ISO_Group_Latch",
   "ISO_Group_Lock","ISO_Next_Group","ISO_Next_Group_Lock","ISO_Prev_Group","ISO_Prev_Group_Lock",
   "ISO_First_Group","ISO_First_Group_Lock","ISO_Last_Group","ISO_Last_Group_Lock"]

private def ofName (s : String) : XkbLevel := ⟨logical? s,s.startsWith "KP_",!still.contains s⟩

-- The same for a number. Direct Unicode keysyms start at 0x01000000.
private def ofNumber (n : Nat) : XkbLevel where
  key := if n == 0xfe03 then some .alt
    else if n ≥ 0x01000000 then (scalar? (n - 0x01000000)).map .character
    else match X11.Keysym.logical n.toUInt32 with
      | .other _ => none
      | .character c => (scalar? c.toNat).map .character
      | key => some key
  keypad := 0xff80 ≤ n && n ≤ 0xffbd
  -- No symbol, the shifts and locks of levels and groups, Eisu, Mode_switch, Num Lock, the modifiers.
  repeats := !(n == 0 || (0xfe01 ≤ n && n ≤ 0xfe13) || n == 0xff2f || n == 0xff30 || n == 0xff7e ||
    n == 0xff7f || (0xffe1 ≤ n && n ≤ 0xffee))

-- Keep attacker-controlled tokens short before any numeric conversion.
private def tokenize (text : String) : Result (List String) := do
  let mut tokens := #[]
  let mut word := ""
  let mut quoted := false
  -- 1 after a backslash in a string, then 2 to 4 before the digits of an octal escape.
  let mut escape := 0
  for c in text do
    if c == '\x00' then throw (bad "NUL")
    if quoted then
      word := word.push c
      if escape == 1 then
        if c == '0' then escape := 2
        else if c == 'n' || c == '\\' then escape := 0
        else throw (bad "unknown escape")
      else if escape > 1 then
        if c < '0' || '7' < c then throw (bad "octal escape")
        escape := if escape == 4 then 0 else escape + 1
      else if c == '\\' then escape := 1
      else if c == '"' then
        quoted := false
        tokens := tokens.push word
        word := ""
    else if c.isWhitespace || "{}[](),;=\"".contains c then
      if !word.isEmpty then
        if word.toLower == "include" then throw (.unsupported "XKB include")
        tokens := tokens.push word
        word := ""
      if c == '"' then
        quoted := true
        word := "\""
      else if !c.isWhitespace then tokens := tokens.push (String.singleton c)
    else if c == '/' || c == '#' || c == '\\' || c.toNat < 32 then throw (bad "unexpected character")
    else word := word.push c
    if word.utf8ByteSize > 256 || tokens.size > 65536 then throw (bad "token budget")
  if quoted || !word.isEmpty then throw (bad "incomplete keymap")
  return tokens.toList

-- Split only at a balanced outer separator, and return what follows the last
-- one. No recursive descent through user-controlled nesting, even in the
-- opaque type and compatibility data.
private def split (separator : String) (ts : List String) :
    Result (Array (List String) × List String) := do
  let mut out := #[]
  let mut row := []
  let mut stack : List String := []
  for t in ts do
    if t == separator && stack.isEmpty then
      if row.isEmpty then throw (bad "empty declaration or item")
      out := out.push row.reverse
      row := []
      continue
    if t == "{" then stack := "}" :: stack
    if t == "[" then stack := "]" :: stack
    if t == "(" then stack := ")" :: stack
    if t == "}" || t == "]" || t == ")" then
      if stack.head? != some t then throw (bad "unbalanced delimiter")
      stack := stack.drop 1
    if stack.length > 16 then throw (bad "nesting limit")
    row := t :: row
  if !stack.isEmpty then throw (bad "unterminated declaration")
  return (out,row.reverse)

private def statements (ts : List String) : Result (Array (List String)) := do
  let (rows,rest) ← split ";" ts
  if !rest.isEmpty then throw (bad "unterminated declaration")
  return rows

-- At least one item, and a comma only between two items.
private def items (ts : List String) : Result (Array (List String)) := do
  let (rows,last) ← split "," ts
  if last.isEmpty then throw (bad "empty item")
  return rows.push last

private def inside (opening closing : String) (ts : List String) : Result (List String) := do
  let first :: inner := ts | throw (bad s!"expected {opening}")
  let last :: rev := inner.reverse | throw (bad s!"expected {closing}")
  if first != opening || last != closing then throw (bad s!"expected {opening} and {closing}")
  return rev.reverse

-- Say which declaration was refused, in at most 100 printable characters.
private def naming {α : Type} (row : List String) : Result α → Result α
  | .error (.protocol source message) =>
    let text := ((" ".intercalate (row.take 24)).take 100).toString
    let text := text.map fun c => if ' ' ≤ c && c ≤ '~' then c else '?'
    .error (.protocol source s!"{message} in: {text}")
  | r => r

private def body (ts : List String) : Result (List String) := do
  let rest := match ts with
    | s :: more => if s.startsWith "\"" then more else ts
    | [] => []
  inside "{" "}" rest

private def nameOK (s : String) : Bool :=
  s.startsWith "<" && s.endsWith ">" && 3 ≤ s.length && s.length ≤ 6 &&
    ((s.toList.drop 1).dropLast.all fun c => c.isAlphanum || "+-_".contains c)

private def number (s : String) : Result Nat := do
  if s.length > 4 then throw (bad "keycode length")
  let some n := Decimal.nat? 9999 s | throw (bad "expected decimal keycode")
  if n < 8 || n > 4095 then throw (bad "keycode range")
  return n

private structure Codes where
  codes : Std.TreeMap String Nat := ∅
  seen : Std.TreeMap Nat Unit := ∅
  low : Option Nat := none
  high : Option Nat := none

private def keycode (c : Codes) (row : List String) : Result Codes := do
  match row with
  | ["minimum","=",s] =>
    if c.low.isSome then throw (bad "repeated minimum")
    return {c with low := some (← number s)}
  | ["maximum","=",s] =>
    if c.high.isSome then throw (bad "repeated maximum")
    return {c with high := some (← number s)}
  | ["indicator",n,"=",label] =>
    if !Decimal.digits n || !label.startsWith "\"" then throw (bad "indicator")
    return c
  | ["alias",a,"=",b] =>
    if !nameOK a || !nameOK b then throw (bad "alias")
    return c
  | [name,"=",s] =>
    let n ← number s
    if !nameOK name || c.codes.contains name || c.seen.contains n then
      throw (bad "invalid or duplicate keycode")
    return {c with codes := c.codes.insert name n,seen := c.seen.insert n ()}
  | _ => throw (bad "keycode declaration")

private def keycodes (ts : List String) : Result (Std.TreeMap String Nat) := do
  let mut c : Codes := {}
  for row in ← statements ts do c ← naming row (keycode c row)
  for (n,_) in c.seen do
    if n < c.low.getD 8 || n > c.high.getD 4095 then throw (bad "keycode outside range")
  return c.codes

private def isWord (t : String) : Bool :=
  !t.startsWith "\"" && !["{","}","[","]","(",")",",",";","="].contains t

private def hex? (s : String) : Option Nat := do
  let ds := s.toList
  guard (1 ≤ ds.length && ds.length ≤ 8)
  let mut n := 0
  for c in ds do
    if '0' ≤ c && c ≤ '9' then n := n*16 + (c.toNat - 48)
    else if 'a' ≤ c && c ≤ 'f' then n := n*16 + (c.toNat - 87)
    else none
  return n

private def keysym (row : List String) : Result XkbLevel := do
  let [t] := row | throw (bad "missing comma")
  if !t.toList.all (fun c => c.isAlphanum || c == '_') then throw (bad "invalid symbol")
  if t.startsWith "0x" then
    let some n := hex? (t.drop 2).toString | throw (bad "keysym number")
    return ofNumber n
  return ofName t

private def levels (ts : List String) : Result (Array XkbLevel) := do
  let rows ← items (← inside "[" "]" ts)
  if rows.size > 8 then throw (bad "too many levels")
  rows.mapM fun row => do
    if row.head? != some "{" then return ← keysym row
    -- Several keysyms at once are no key. The library writes one without braces.
    let several ← items (← inside "{" "}" row)
    if several.size < 2 then throw (bad "single keysym in braces")
    return {repeats := (← several.mapM keysym).any (·.repeats)}

-- `modifiers=Shift+Lock,clearLocks` or `data[0]=0x00`, or nothing.
private def arguments : List String → Bool
  | "[" :: t :: "]" :: more => isWord t && arguments more
  | t :: more => (t == "=" || t == "," || isWord t) && arguments more
  | [] => true

private def action (row : List String) : Result Unit := do
  let name :: more := row | throw (bad "action")
  if !isWord name || !arguments (← inside "(" ")" more) then throw (bad "action")

-- Libraries before the second format can write several actions of a level in braces.
private def actions (ts : List String) : Result Unit := do
  let rows ← items (← inside "[" "]" ts)
  if rows.size > 8 then throw (bad "too many levels")
  for row in rows do
    if row.head? == some "{" then
      for one in ← items (← inside "{" "}" row) do action one
    else action row

-- The format has four groups. The oldest libraries write a small letter.
private def group (s : String) : Result Nat :=
  match s with
  | "1" | "Group1" | "group1" => .ok 1
  | "2" | "Group2" | "group2" => .ok 2
  | "3" | "Group3" | "group3" => .ok 3
  | "4" | "Group4" | "group4" => .ok 4
  | _ => .error (bad "group index")

private structure Key where
  /-- The place of the last property in the order in which the library writes them. -/
  place : Nat := 0
  /-- How many groups have symbols. -/
  groups : Nat := 0
  /-- The first group. -/
  first : Array XkbLevel := #[]
  /-- What the keymap says about repeating, if it does. -/
  repeats : Option Bool := none

private def property (key : Key) (row : List String) : Result Key := do
  let (place,next) ← match row with
    | ["type","=",s] =>
      if !s.startsWith "\"" || key.place != 0 then throw (bad "key type")
      pure (5,key)
    | ["type","[",g,"]","=",s] =>
      if !s.startsWith "\"" then throw (bad "key type")
      pure (← group g,key)
    | ["repeat","=",s] =>
      if s != "Yes" && s != "No" then throw (bad "key repeat")
      pure (6,{key with repeats := some (s == "Yes")})
    | ["virtualMods","=",s] =>
      if !isWord s then throw (bad "virtual modifiers")
      pure (7,key)
    | ["groupsClamp"] => pure (8,key)
    | ["groupsRedirect","=",g] =>
      let _ ← group g
      pure (8,key)
    | "[" :: _ =>
      if key.groups != 0 then throw (bad "symbols without a group")
      pure (20,{key with first := ← levels row})
    | "symbols" :: "[" :: g :: "]" :: "=" :: more =>
      let g ← group g
      if g != key.groups + 1 then throw (bad "groups out of order")
      let row ← levels more
      pure (8 + 2*g,{key with groups := g,first := if g == 1 then row else key.first})
    | "actions" :: "[" :: g :: "]" :: "=" :: more =>
      let g ← group g
      if key.place != 8 + 2*g then throw (bad "actions without symbols")
      actions more
      pure (9 + 2*g,key)
    | _ => throw (bad "unsupported key property")
  if place ≤ key.place then throw (bad "repeated or misplaced key property")
  return {next with place}

private structure Rows where
  entries : Std.TreeMap Nat XkbKey := ∅
  /-- The groups that have a name. -/
  named : List Nat := []

private def symbol (codes : Std.TreeMap String Nat) (r : Rows) (row : List String) :
    Result Rows := do
  match row with
  | ["name","[",g,"]","=",label] =>
    let g ← group g
    if !label.startsWith "\"" || r.named.contains g then throw (bad "group name")
    return {r with named := g :: r.named}
  | "modifier_map" :: _ :: fields =>
    let _ ← body fields
    return r
  | "key" :: name :: fields =>
    let some code := codes[name]? | throw (bad "undeclared key")
    if r.entries.contains code then throw (bad "duplicate key")
    let key ← (← items (← body fields)).foldlM property {}
    let repeats := key.repeats.getD (key.first[0]?.any (·.repeats))
    return {r with entries := r.entries.insert code ⟨key.first,repeats⟩}
  | _ => throw (bad "unsupported symbols declaration")

private def symbols (codes : Std.TreeMap String Nat) (ts : List String) : Result XkbKeymap := do
  let mut r : Rows := {}
  for row in ← statements ts do r ← naming row (symbol codes r row)
  if r.entries.isEmpty then throw (bad "no keys")
  return ⟨r.entries⟩

/-- Parse the exact descriptor contents for format XKB_V1. In addition to the
caller display budget the subset caps input at 256 KiB and 65536 tokens. -/
def decode (lim : Limits) (b : ByteArray) : Result XkbKeymap := do
  lim.check .displayReply b.size
  if b.size > 262144 then throw (.limitExceeded .displayReply b.size 262144)
  let (data,r) ← (Bytes.Reader.ofBytes b "XKB").bytesN (b.size - 1)
  let (nul,_) ← r.u8
  if nul != 0 then throw (bad "missing terminator")
  let some text := String.fromUTF8? data | throw (bad "invalid UTF-8")
  let #[top] ← statements (← tokenize text) | throw (bad "expected one keymap")
  let "xkb_keymap" :: rest := top | throw (bad "keymap header")
  let mut codes := none
  let mut syms := none
  let mut types := false
  let mut compat := false
  for part in ← statements (← body rest) do
    let kind :: fields := part | throw (bad "empty section")
    let contents ← body fields
    match kind with
    | "xkb_keycodes" =>
      if codes.isSome then throw (bad "duplicate keycodes")
      codes := some (← keycodes contents)
    | "xkb_symbols" =>
      if syms.isSome then throw (bad "duplicate symbols")
      syms := some contents
    | "xkb_types" =>
      if types then throw (bad "duplicate types")
      types := true
    | "xkb_compatibility" | "xkb_compat" =>
      if compat then throw (bad "duplicate compatibility")
      compat := true
    | _ => throw (bad "unknown section")
  let some table := codes | throw (bad "missing keycodes")
  let some keys := syms | throw (bad "missing symbols")
  symbols table keys

/-- Effective compositor modifier state. Group numbers are zero based.
The real slots follow evdev Mod1 Alt, Mod2 NumLock, Mod4 Super, Mod5 AltGr. -/
structure State where
  depressed : UInt32 := 0
  latched : UInt32 := 0
  locked : UInt32 := 0
  group : UInt32 := 0
  deriving Repr

private def alphabetic (low high : XkbLevel) : Bool :=
  match low.key,high.key with
  | some (.character a),some (.character b) => a != b && X11.Keysym.toUpper a == b
  | _,_ => false

/-- Translate the original Wayland evdev code. Widen before adding eight
for XKB lookup. Preserve the original code on the physical transition. -/
def translate (map : XkbKeymap) (state : State) (code : UInt32) (down : Bool)
    (repeated : Bool := false) : Option KeyEvent := do
  guard (state.group == 0)
  let row := (← map.entries[code.toNat + 8]?).levels
  let mask := state.depressed ||| state.latched ||| state.locked
  let active := fun bit => mask &&& bit != 0
  let mods : Modifiers := {
    shift := active 1, capsLock := active 2, control := active 4,
    alt := active 8, numLock := active 16, «meta» := active 64 }
  let start := if active 128 && row.size > 2 then 2 else 0
  let low ← row[start]?
  let high := row[start+1]?.getD low
  let invert := if low.keypad then mods.numLock
    else mods.capsLock && alphabetic low high
  let key ← (if mods.shift != invert then high else low).key
  return {physical := code,logical := key,down,modifiers := mods,«repeat» := down && repeated}

/-- Whether the key with this evdev code repeats while it is held. A code that the keymap does not have
does not. -/
def repeats (map : XkbKeymap) (code : UInt32) : Bool :=
  map.entries[code.toNat + 8]?.any (·.repeats)

/-- A physical event and its optional printable companion in dispatch order.
Use the same control, meta and Alt suppression as the X11 keyboard. -/
def events (map : XkbKeymap) (state : State) (code : UInt32) (down : Bool)
    (repeated : Bool := false) : List RawEvent :=
  match map.translate state code down repeated with
  | none => []
  | some key => .key key :: (X11.Keymap.text? key).toList.map (fun s => .text (.commit s))

/-! ## What an accepted keymap is (Plan.md §4.10 B-1) -/

/-- The bytes are one string in UTF-8 and then the one zero that ends it. -/
def Terminated (b : ByteArray) : Prop :=
  ∃ text : String, b = text.toUTF8.push 0 ∧ '\x00' ∉ text.toList

private theorem bind_ok {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (ok : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => cases ok
  | ok a => exact ⟨a,rfl,ok⟩

-- What each round of a loop keeps is true at its end.
private theorem loop_keeps {α β : Type} {P : β → Prop} {f : α → β → Result (ForInStep β)}
    {l : List α} {a b : β} (step : ∀ x a r, P a → f x a = .ok r → P r.value)
    (start : P a) (ok : forIn l a f = .ok b) : P b := by
  induction l generalizing a with
  | nil => cases ok; exact start
  | cons x l ih =>
    simp only [List.forIn_cons,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i r got
    have k := step x a r start got
    cases r with
    | done => cases ok; exact k
    | yield => exact ih k ok

-- What each round that goes on needs is true of every element, if no round ends the loop.
private theorem loop_all {α β : Type} {P : α → Prop} {f : α → β → Result (ForInStep β)}
    {l : List α} {a b : β} (step : ∀ x a r, f x a = .ok r → P x ∧ ∃ c, r = .yield c)
    (ok : forIn l a f = .ok b) : ∀ x ∈ l, P x := by
  induction l generalizing a with
  | nil => nofun
  | cons x l ih =>
    simp only [List.forIn_cons,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i r got
    obtain ⟨k,c,rfl⟩ := step x a r got
    exact List.forall_mem_cons.mpr ⟨k,ih ok⟩

-- A round that does not end the loop.
private def Goes {β : Type} (x : Result (ForInStep β)) : Prop := ∀ r, x = .ok r → ∃ c, r = .yield c

private theorem goes_pure {β : Type} {b : β} : Goes (pure (.yield b)) := fun _ e => by
  cases e; exact ⟨b,rfl⟩

private theorem goes_throw {α β : Type} {e : Error} {f : α → Result (ForInStep β)} :
    Goes ((throw e : Result α) >>= f) := nofun

private theorem goes_ite {β : Type} {c : Prop} [Decidable c] {x y : Result (ForInStep β)}
    (a : Goes x) (b : Goes y) : Goes (if c then x else y) := by split <;> assumption

private theorem tokenize_clean {text : String} {ts : List String} (ok : tokenize text = .ok ts) :
    '\x00' ∉ text.toList := by
  unfold tokenize at ok
  obtain ⟨_,done,_⟩ := bind_ok ok
  rw [String.forIn_eq_forIn_toList] at done
  intro has
  refine loop_all (P := (· ≠ '\x00')) ?_ done _ has rfl
  intro x a r got
  refine ⟨fun zero => ?_,?_⟩
  · subst zero; cases got
  · revert r
    show Goes _
    repeat' first
      | exact goes_throw
      | exact goes_pure
      | refine goes_ite ?_ ?_

private theorem naming_ok {α : Type} {row : List String} {r : Result α} {x : α}
    (ok : naming row r = .ok x) : r = .ok x := by
  unfold naming at ok
  split at ok
  · contradiction
  · exact ok

private theorem number_range {s : String} {n : Nat} (ok : number s = .ok n) : 8 ≤ n ∧ n ≤ 4095 := by
  simp only [number,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; simp_all)

-- Every code of the table can be one of X11.
private def Ranged (codes : Std.TreeMap String Nat) : Prop :=
  ∀ (name : String) (n : Nat), codes[name]? = some n → 8 ≤ n ∧ n ≤ 4095

private theorem keycode_ranged {c d : Codes} {row : List String} (h : Ranged c.codes)
    (ok : keycode c row = .ok d) : Ranged d.codes := by
  simp only [keycode,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact h)
    | (cases ok
       intro name n has
       have r := number_range ‹_›
       simp only [Std.TreeMap.getElem?_insert] at has
       split at has
       · cases has; exact r
       · exact h name n has)

private theorem keycodes_ranged {ts : List String} {codes : Std.TreeMap String Nat}
    (ok : keycodes ts = .ok codes) : Ranged codes := by
  simp only [keycodes,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i done
  split at ok <;> try contradiction
  cases ok
  rw [← Array.forIn_toList] at done
  refine loop_keeps (P := fun c : Codes => Ranged c.codes) ?_ ?_ done
  · intro row c r h got
    split at got <;> try contradiction
    cases got
    exact keycode_ranged h (naming_ok ‹_›)
  · intro name n has
    simp at has

-- Every key has a code that X11 can have.
private def Coded (entries : Std.TreeMap Nat XkbKey) : Prop :=
  ∀ n, entries.contains n = true → 8 ≤ n ∧ n ≤ 4095

private theorem symbol_coded {codes : Std.TreeMap String Nat} {r t : Rows} {row : List String}
    (ranged : Ranged codes) (h : Coded r.entries) (ok : symbol codes r row = .ok t) :
    Coded t.entries := by
  simp only [symbol,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact h)
    | (cases ok
       intro n has
       simp only [Std.TreeMap.contains_insert,Bool.or_eq_true,beq_iff_eq,
         Std.LawfulEqCmp.compare_eq_iff_eq] at has
       rcases has with rfl | has
       · exact ranged _ _ ‹_›
       · exact h n has)

private theorem symbols_coded {codes : Std.TreeMap String Nat} {ts : List String} {map : XkbKeymap}
    (ranged : Ranged codes) (ok : symbols codes ts = .ok map) : Coded map.entries := by
  simp only [symbols,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i done
  split at ok <;> try contradiction
  cases ok
  rw [← Array.forIn_toList] at done
  refine loop_keeps (P := fun r : Rows => Coded r.entries) ?_ ?_ done
  · intro row c r h got
    split at got <;> try contradiction
    cases got
    exact symbol_coded ranged h (naming_ok ‹_›)
  · intro n has
    simp at has

-- The reads of `decode`, in their order.
private theorem decode_parts {lim : Limits} {b : ByteArray} {map : XkbKeymap}
    (ok : decode lim b = .ok map) : lim.check .displayReply b.size = .ok () ∧ b.size ≤ 262144 ∧
      ∃ data r rest text ts keys table,
        (Bytes.Reader.ofBytes b "XKB").bytesN (b.size - 1) = .ok (data,r) ∧ r.u8 = .ok (0,rest) ∧
        String.fromUTF8? data = some text ∧ tokenize text = .ok ts ∧ Ranged table ∧
        symbols table keys = .ok map := by
  unfold decode at ok
  obtain ⟨_,fits,ok⟩ := bind_ok ok
  extract_lets jp at ok
  by_cases large : b.size > 262144
  · rw [ite_eq_left large] at ok; cases ok
  rw [ite_eq_right large] at ok
  obtain ⟨⟨data,r⟩,read,ok⟩ := bind_ok ok
  obtain ⟨⟨nul,rest⟩,ended,ok⟩ := bind_ok ok
  replace ok : (if (nul != 0) = true then _ else _) = Except.ok map := ok
  by_cases zero : (nul != 0) = true
  · rw [ite_eq_left zero] at ok; cases ok
  rw [ite_eq_right zero] at ok
  have zero : nul = 0 := by simpa using zero
  subst zero
  cases valid : String.fromUTF8? data with
  | none => rw [valid] at ok; cases ok
  | some text =>
  rw [valid] at ok
  obtain ⟨ts,tokens,ok⟩ := bind_ok ok
  obtain ⟨⟨rows⟩,_,ok⟩ := bind_ok ok
  rcases rows with _ | ⟨top,_ | ⟨_,_⟩⟩
  · cases ok
  · replace ok : (match top with
      | "xkb_keymap" :: rest => (_ : Result XkbKeymap)
      | _ => _) = .ok map := ok
    split at ok
    · obtain ⟨_,_,ok⟩ := bind_ok ok
      obtain ⟨parts,_,ok⟩ := bind_ok ok
      obtain ⟨⟨codes,syms,_⟩,done,ok⟩ := bind_ok ok
      cases codes with
      | none => cases ok
      | some table =>
      cases syms with
      | none => cases ok
      | some keys =>
      refine ⟨fits,Nat.le_of_not_lt large,data,r,rest,text,ts,keys,table,read,ended,valid,tokens,?_,ok⟩
      rw [← Array.forIn_toList] at done
      refine loop_keeps (P := fun x : Option (Std.TreeMap String Nat) × Option (List String) × Bool × Bool =>
        ∀ table, x.1 = some table → Ranged table) ?_ ?_ done table rfl
      · intro part a r h got
        simp only [bind,Except.bind,pure,Except.pure] at got
        repeat' split at got
        all_goals first
          | contradiction
          | (cases got; exact h)
          | (cases got; intro _ e; cases e; exact keycodes_ranged ‹_›)
      · intro _ e
        cases e
    · cases ok
  · cases ok

/-- What was accepted is within both limits and is one string with its zero at the end. -/
theorem decode_framed {lim : Limits} {b : ByteArray} {map : XkbKeymap} (ok : decode lim b = .ok map) :
    b.size ≤ lim.displayReply ∧ b.size ≤ 262144 ∧ Terminated b := by
  obtain ⟨fits,small,data,r,_,text,_,_,_,read,ended,valid,tokens,_,_⟩ := decode_parts ok
  refine ⟨(Limits.check_eq_ok_iff ..).mp fits,small,text,?_,tokenize_clean tokens⟩
  unfold String.fromUTF8? at valid
  split at valid <;> cases valid
  unfold Bytes.Reader.bytesN Bytes.Reader.take at read
  split at read <;> cases read
  rename_i valid
  unfold Bytes.Reader.u8 Bytes.Reader.take at ended
  split at ended <;> try contradiction
  rename_i more
  have last := congrArg Prod.fst (Except.ok.inj ended)
  simp only [Bytes.Reader.byte,Bytes.Reader.advance,Bytes.Reader.ofBytes] at last more
  have whole : (String.fromUTF8 _ valid).toUTF8 = b.extract 0 (0 + (b.size - 1)) := rfl
  refine Eq.trans ?_ (congrArg (ByteArray.push · 0) whole).symm
  refine ByteArray.ext_getElem ?_ fun i h k => ?_
  · simp only [ByteArray.size_push,ByteArray.size_extract]; omega
  · simp only [ByteArray.getElem_eq_getElem_data,ByteArray.data_push,Array.getElem_push]
    split
    · simp
    · rename_i away
      simp only [ByteArray.size_data,ByteArray.size_extract] at away
      have : i = 0 + (b.size - 1) + 0 := by omega
      subst this
      exact last

private theorem decode_coded {lim : Limits} {b : ByteArray} {map : XkbKeymap}
    (ok : decode lim b = .ok map) : Coded map.entries := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ranged,made⟩ := decode_parts ok
  exact symbols_coded ranged made

/-- A key that repeats has a code of the keymap. -/
theorem decode_repeats {lim : Limits} {b : ByteArray} {map : XkbKeymap} (ok : decode lim b = .ok map)
    {code : UInt32} (yes : map.repeats code = true) : code.toNat ≤ 4087 := by
  unfold repeats at yes
  cases has : map.entries[code.toNat + 8]? with
  | none => simp [has] at yes
  | some =>
    have := decode_coded ok (code.toNat + 8) (by
      rw [Std.TreeMap.contains_eq_isSome_getElem?,has]; rfl)
    omega

/-- A key event names the key that the compositor named, one that the keymap has, and says whether it
went down. Only the first group gives any. -/
theorem decode_translate {lim : Limits} {b : ByteArray} {map : XkbKeymap} (ok : decode lim b = .ok map)
    {state : State} {code : UInt32} {down again : Bool} {key : KeyEvent}
    (gives : map.translate state code down again = some key) :
    state.group = 0 ∧ code.toNat ≤ 4087 ∧ key.physical = code ∧ key.down = down := by
  unfold translate at gives
  obtain ⟨_,zero,gives⟩ := Option.bind_eq_some_iff.mp gives
  obtain ⟨row,has,gives⟩ := Option.bind_eq_some_iff.mp gives
  obtain ⟨_,_,gives⟩ := Option.bind_eq_some_iff.mp gives
  obtain ⟨_,_,gives⟩ := Option.bind_eq_some_iff.mp gives
  cases gives
  have := decode_coded ok (code.toNat + 8) (by
    rw [Std.TreeMap.contains_eq_isSome_getElem?,has]; rfl)
  refine ⟨?_,by omega,rfl,rfl⟩
  unfold guard at zero
  split at zero
  · exact eq_of_beq ‹_›
  · cases zero

end XkbKeymap
end LeanGtk.Wayland
