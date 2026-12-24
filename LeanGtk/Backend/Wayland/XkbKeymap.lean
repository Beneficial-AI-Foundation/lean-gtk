import LeanGtk.Backend.X11.Keymap
import LeanGtk.Core.Decimal
import LeanGtk.Event.Input
import Std.Data.TreeMap.Basic

/-! # Wayland seat keyboard subset (Plan.md §3.4, §4.10 B-6)

[wl_keyboard](https://wayland.freedesktop.org/docs/html/apa.html#protocol-spec-wl_keyboard)
and [compiled XKB v1](https://xkbcommon.org/doc/current/keymap-text-format-v1-v2.html).
The input is the complete NUL-terminated descriptor payload. Accept one
resolved group, direct named keycodes and comma-separated symbol levels
in the compact or explicit Group1 syntax. No file lookup, includes,
comments, escaped strings, actions or multiple symbols per level.

Interpret the usual evdev real modifier slots and common Shift, Caps,
NumLock and Level3 combinations. Types and compatibility sections are
balanced opaque metadata. Their programs, modifier assignments and
aliases are never executed or resolved. This is deliberately a projection
of compiled maps, not an XKB compiler. Unknown symbols, compose and dead
keys yield no input. Switching away from group zero disables translation.
-/

namespace LeanGtk.Wayland

/-- Direct XKB keycodes indexed by the resolved key name at decode time. -/
structure XkbKeymap where
  private mk ::
  private entries : Std.TreeMap Nat (Array String)

namespace XkbKeymap

private def bad (s : String) : Error := .protocol "Wayland XKB" s

-- Keep attacker-controlled tokens short before any numeric conversion.
private def tokenize (text : String) : Result (List String) := do
  let mut tokens := #[]
  let mut word := ""
  let mut quoted := false
  for c in text do
    if c == '\x00' || c == '\\' then throw (bad "NUL or escape")
    if quoted then
      word := word.push c
      if c == '"' then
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
    else if c == '/' || c == '#' || c.toNat < 32 then throw (bad "unexpected character")
    else word := word.push c
    if word.utf8ByteSize > 256 || tokens.size > 65536 then throw (bad "token budget")
  if quoted || !word.isEmpty then throw (bad "incomplete keymap")
  return tokens.toList

-- Split only at balanced outer semicolons. No recursive descent through
-- user-controlled nesting, even in the opaque type and compatibility data.
private def statements (ts : List String) : Result (Array (List String)) := do
  let mut out := #[]
  let mut row := []
  let mut stack : List String := []
  for t in ts do
    if t == ";" && stack.isEmpty then
      if row.isEmpty then throw (bad "empty declaration")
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
  if !row.isEmpty || !stack.isEmpty then throw (bad "unterminated declaration")
  return out

private def body (ts : List String) : Result (List String) := do
  let rest := match ts with
    | s :: more => if s.startsWith "\"" then more else ts
    | [] => []
  let "{" :: inner := rest | throw (bad "expected block")
  let "}" :: rev := inner.reverse | throw (bad "expected end of block")
  return rev.reverse

private def nameOK (s : String) : Bool :=
  s.startsWith "<" && s.endsWith ">" && 3 ≤ s.length && s.length ≤ 6 &&
    ((s.toList.drop 1).dropLast.all fun c => c.isAlphanum || "+-_".contains c)

private def number (s : String) : Result Nat := do
  if s.length > 4 then throw (bad "keycode length")
  let some n := Decimal.nat? 9999 s | throw (bad "expected decimal keycode")
  if n < 8 || n > 4095 then throw (bad "keycode range")
  return n

private def keycodes (ts : List String) : Result (Std.TreeMap String Nat) := do
  let mut codes : Std.TreeMap String Nat := ∅
  let mut seen : Std.TreeMap Nat Unit := ∅
  let mut low := none
  let mut high := none
  for row in ← statements ts do
    match row with
    | ["minimum","=",s] =>
      if low.isSome then throw (bad "repeated minimum")
      low := some (← number s)
    | ["maximum","=",s] =>
      if high.isSome then throw (bad "repeated maximum")
      high := some (← number s)
    | ["indicator",n,"=",label] =>
      if !Decimal.digits n || !label.startsWith "\"" then throw (bad "indicator")
    | ["alias",a,"=",b] =>
      if !nameOK a || !nameOK b then throw (bad "alias")
    | [name,"=",s] =>
      let n ← number s
      if !nameOK name || codes.contains name || seen.contains n then throw (bad "invalid or duplicate keycode")
      codes := codes.insert name n
      seen := seen.insert n ()
    | _ => throw (bad "keycode declaration")
  for (n,_) in seen do
    if n < low.getD 8 || n > high.getD 4095 then throw (bad "keycode outside range")
  return codes

private def levels (ts : List String) : Result (Array String) := do
  let fields := match ts with
    | "type" :: "=" :: t :: "," :: more => if t.startsWith "\"" then more else ts
    | _ => ts
  let value := match fields with
    | "symbols" :: "[" :: "Group1" :: "]" :: "=" :: more => more
    | _ => fields
  let "[" :: items := value | throw (bad "expected Group1 symbols")
  let "]" :: rev := items.reverse | throw (bad "symbol array")
  let mut syms := #[]
  let mut comma := false
  for t in rev.reverse do
    if comma then
      if t != "," then throw (bad "missing comma")
    else
      if syms.size ≥ 8 || !t.toList.all (fun c => c.isAlphanum || c == '_') then
        throw (bad "invalid symbol or too many levels")
      syms := syms.push t
    comma := !comma
  if !comma then throw (bad "empty level")
  return syms

private def symbols (codes : Std.TreeMap String Nat) (ts : List String) : Result XkbKeymap := do
  let mut entries : Std.TreeMap Nat (Array String) := ∅
  for row in ← statements ts do
    match row with
    | ["name","[","Group1","]","=",label] =>
      if !label.startsWith "\"" then throw (bad "group name")
    | "modifier_map" :: _ :: fields =>
      let _ ← body fields
    | "key" :: name :: fields =>
      let some code := codes[name]? | throw (bad "undeclared key")
      if entries.contains code then throw (bad "duplicate key")
      entries := entries.insert code (← levels (← body fields))
    | _ => throw (bad "unsupported symbols declaration")
  if entries.isEmpty then throw (bad "no keys")
  return ⟨entries⟩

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

private def punctuation : List (String × Char) :=
  [("exclam",'!'),("at",'@'),("numbersign",'#'),("dollar",'$'),("percent",'%'),
   ("asciicircum",'^'),("ampersand",'&'),("asterisk",'*'),("parenleft",'('),("parenright",')'),
   ("minus",'-'),("underscore",'_'),("equal",'='),("plus",'+'),("bracketleft",'['),
   ("bracketright",']'),("braceleft",'{'),("braceright",'}'),("semicolon",';'),("colon",':'),
   ("apostrophe",'\''),("quotedbl",'"'),("grave",'`'),("asciitilde",'~'),("backslash",'\\'),
   ("bar",'|'),("comma",','),("less",'<'),("period",'.'),("greater",'>'),("slash",'/'),
   ("question",'?'),("EuroSign",'€'),("ssharp",'ß'),("section",'§'),("degree",'°'),
   ("adiaeresis",'ä'),("Adiaeresis",'Ä'),("odiaeresis",'ö'),("Odiaeresis",'Ö'),
   ("udiaeresis",'ü'),("Udiaeresis",'Ü'),("KP_Add",'+'),("KP_Subtract",'-'),
   ("KP_Multiply",'*'),("KP_Divide",'/'),("KP_Decimal",'.'),("KP_Separator",','),
   ("KP_Equal",'=')]

private def unicode? (s : String) : Option Char := do
  let 'U' :: digits := s.toList | none
  guard (4 ≤ digits.length && digits.length ≤ 6)
  let mut n := 0
  for c in digits do
    let x := c.toLower.toNat
    if c.isDigit then n := n*16 + (x - 48)
    else if 97 ≤ x && x ≤ 102 then n := n*16 + (x - 87)
    else none
  guard (n ≥ 32 && !(127 ≤ n && n ≤ 159) && (Char.ofNat n).toNat == n)
  return Char.ofNat n

private def logical? (s : String) : Option LogicalKey :=
  match s with
  | "space" | "KP_Space" => some .space
  | "Return" | "KP_Enter" => some .enter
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
  | "Prior" | "Page_Up" | "KP_Prior" => some .pageUp
  | "Next" | "Page_Down" | "KP_Next" => some .pageDown
  | "End" | "KP_End" => some .end
  | "Shift_L" | "Shift_R" => some .shift
  | "Control_L" | "Control_R" => some .control
  | "Caps_Lock" => some .capsLock
  | "Num_Lock" => some .numLock
  | "Meta_L" | "Meta_R" | "Super_L" | "Super_R" => some .meta
  | "Alt_L" | "Alt_R" | "ISO_Level3_Shift" => some .alt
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
    return .character (← punctuation.lookup s <|> unicode? s)

/-- Effective compositor modifier state. Group numbers are zero based.
The real slots follow evdev Mod1 Alt, Mod2 NumLock, Mod4 Super, Mod5 AltGr. -/
structure State where
  depressed : UInt32 := 0
  latched : UInt32 := 0
  locked : UInt32 := 0
  group : UInt32 := 0
  deriving Repr

private def alphabetic (low high : String) : Bool :=
  match logical? low,logical? high with
  | some (.character a),some (.character b) => a != b && X11.Keysym.toUpper a == b
  | _,_ => false

/-- Translate the original Wayland evdev code. Widen before adding eight
for XKB lookup. Preserve the original code on the physical transition. -/
def translate (map : XkbKeymap) (state : State) (code : UInt32) (down : Bool)
    (repeated : Bool := false) : Option KeyEvent := do
  guard (state.group == 0)
  let row ← map.entries[code.toNat + 8]?
  let mask := state.depressed ||| state.latched ||| state.locked
  let active := fun bit => mask &&& bit != 0
  let mods : Modifiers := {
    shift := active 1, capsLock := active 2, control := active 4,
    alt := active 8, numLock := active 16, «meta» := active 64 }
  let start := if active 128 && row.size > 2 then 2 else 0
  let low ← row[start]?
  let high := row[start+1]?.getD low
  let invert := if low.startsWith "KP_" then mods.numLock
    else mods.capsLock && alphabetic low high
  let key ← logical? (if mods.shift != invert then high else low)
  return {physical := code,logical := key,down,modifiers := mods,«repeat» := down && repeated}

/-- A physical event and its optional printable companion in dispatch order.
Use the same control, meta and Alt suppression as the X11 keyboard. -/
def events (map : XkbKeymap) (state : State) (code : UInt32) (down : Bool)
    (repeated : Bool := false) : List RawEvent :=
  match map.translate state code down repeated with
  | none => []
  | some key => .key key :: (X11.Keymap.text? key).toList.map (fun s => .text (.commit s))

end XkbKeymap
end LeanGtk.Wayland
