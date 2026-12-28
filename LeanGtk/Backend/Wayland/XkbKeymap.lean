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

end XkbKeymap
end LeanGtk.Wayland
