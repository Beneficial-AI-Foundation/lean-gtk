import LeanGtk.Backend.IBus.Adapter
import LeanGtk.Backend.Portal.Settings
import Tests.Fuzz.DBus

/-!
# Input method and settings messages (Plan.md §4.6 H-10, §4.9, §4.10, §9)

`lake exe fuzz desktop [cases [seed [start]]]`. The target `dbus` damages bytes on the bus. This
one starts behind the wire format, with messages of the right form and wrong contents:

* signals of an IBus input context: committed and composed text with its decorations, forwarded
  keys, and the return value that names the context;
* a committed or composed text on its way into a field that already holds some bytes;
* the answer of the settings portal to `ReadAll`, and then changes of single settings.

A second reader walks the values, as [IBus](https://github.com/ibus/ibus/tree/main/src) writes
them and as the [portal](https://flatpak.github.io/xdg-desktop-portal/docs/doc-org.freedesktop.portal.Settings.html)
documents them. The library must find the same text, keys and preferences, ignore the same
messages and refuse the same ones. A change that is refused must leave no trace, because the
caller keeps the settings from before.
-/

namespace Tests.Fuzz.Desktop
open LeanGtk hiding Value
open Tests.Kit Tests.Fuzz.Common
open LeanGtk.DBus.Wire (Atom Value Message)
open Tests.Fuzz.DBus (fieldOf textOf)

/-- Low bounds for texts and decorations. The others are out of reach. -/
def limits : Limits := { Limits.default with paragraphBytes := 30, children := 5, nodes := 1000 }

private abbrev Read := Except Refusal

private def str (s : String) : Value := .atom (.string s)
private def u32 (n : Nat) : Value := .atom (.uint32 (UInt32.ofNat n))

private def peer : String := ":1.42"
private def place : String := "/org/freedesktop/IBus/InputContext_7"
private def context_ : String := "org.freedesktop.IBus.InputContext"

/-! ## A second reading: text -/

/-- The contents of a serialized object of IBus: its class, its attachments, then its fields. -/
private def object (tag name : String) : Value → Option (List Value)
  | .variant t (.record (.atom (.string n) :: .dict _ :: fields)) =>
    if t == tag && n == name then some fields else none
  | _ => none

private def decoration (length : Nat) (v : Value) : Read IBus.Wire.Attribute := do
  let some [.atom (.uint32 kind), .atom (.uint32 value), .atom (.uint32 start), .atom (.uint32 stop)] :=
    object "(sa{sv}uuuu)" "IBusAttribute" v | throw .bad
  let k := kind.toNat
  let x := value.toNat
  -- Underline, foreground, background, and the hints of newer versions.
  let known := (k == 1 && x < 5) || ((k == 2 || k == 3) && x < 2 ^ 24) ||
    (k == 4 && (x < 8 || x == 256))
  unless known && start ≤ stop && stop.toNat ≤ length do throw .bad
  return ⟨kind, value, start, stop⟩

private def judgeText (v : Value) : Read IBus.Wire.Text := do
  let some [.atom (.string s), list] := object "(sa{sv}sv)" "IBusText" v | throw .bad
  let some [.array items] := object "(sa{sv}av)" "IBusAttrList" list | throw .bad
  if s.utf8ByteSize > limits.paragraphBytes then throw (.limit .paragraphBytes)
  if s.toList.contains '\x00' then throw .bad
  if items.length > limits.children then throw (.limit .children)
  return ⟨s, ← items.mapM (decoration s.toList.length)⟩

/-- What a signal says to the input method, `none` if it is for somebody else. -/
private def judgeSignal (m : Message) : Read (Option IBus.Wire.Signal) := do
  unless m.kind == 4 && textOf m.fields 7 == some peer && textOf m.fields 1 == some place &&
      textOf m.fields 2 == some context_ do return none
  let some member := textOf m.fields 3 | throw .bad
  let says := (textOf m.fields 8).getD ""
  let composed (v cursor shown : Value) (mode : Option IBus.Wire.Mode) := do
    let text ← judgeText v
    let .atom (.uint32 i) := cursor | throw .bad
    let .atom (.boolean b) := shown | throw .bad
    if i.toNat > text.text.toList.length then throw .bad
    return some (IBus.Wire.Signal.update ⟨text, i, b, mode⟩)
  let known := [("CommitText", "v"), ("UpdatePreeditText", "vub"), ("ShowPreeditText", ""),
    ("UpdatePreeditTextWithMode", "vubu"), ("HidePreeditText", ""), ("ForwardKeyEvent", "uuu")]
  let some signature := known.lookup member | return none
  if says != signature then throw .bad
  match member, m.body with
  | "CommitText", [v] => return some (.commit (← judgeText v))
  | "ShowPreeditText", [] => return some .showPreedit
  | "HidePreeditText", [] => return some .hidePreedit
  | "ForwardKeyEvent", [.atom (.uint32 symbol), .atom (.uint32 code), .atom (.uint32 state)] =>
    -- Bits 0 to 12, 24 to 28 and 30 are modifiers.
    let bits := (List.range 32).filter state.toNat.testBit
    unless bits.all fun i => i ≤ 12 || (24 ≤ i && i ≤ 28) || i == 30 do throw .bad
    return some (.forward ⟨symbol, code, state⟩)
  | "UpdatePreeditText", [v, i, b] => composed v i b none
  | "UpdatePreeditTextWithMode", [v, i, b, .atom (.uint32 mode)] =>
    -- The text counts before the mode, which matters for the kind of refusal only.
    let update ← composed v i b none
    let mode ← match mode with
      | 0 => pure IBus.Wire.Mode.clear
      | 1 => pure IBus.Wire.Mode.commit
      | _ => throw .bad
    match update with
    | some (.update c) => return some (.update { c with mode := some mode })
    | _ => throw .bad
  | _, _ => throw .bad

/-- A text as a field of one line shows it: each line end is a space, and CR LF is one line end. -/
private def flat : List Char → List Char
  | '\r' :: '\n' :: rest => ' ' :: flat rest
  | c :: rest =>
    (if ['\n', '\r', '\x0b', '\x0c', '\u0085', '\u2028', '\u2029'].contains c then ' ' else c) :: flat rest
  | [] => []

/-- What a field that holds this many bytes, with the caret at the end, gets from an accepted signal.
A commit must fit beside them. A composition is not part of the field yet. -/
private def judgeField (held : Nat) : IBus.Wire.Signal → Read (Option TextEvent)
  | .commit t => do
    let line := String.ofList (flat t.text.toList)
    if held + line.utf8ByteSize > limits.paragraphBytes then throw (.limit .paragraphBytes)
    return some (.commit line)
  | .update p => return some (.preedit p.value.text p.cursor.toNat)
  | _ => return none

/-- The path of a new input context, in the answer to the call 2. -/
private def judgeCreated (m : Message) : Option String := do
  guard (m.kind == 2 && textOf m.fields 7 == some peer && textOf m.fields 8 == some "o")
  let some (.atom (.uint32 2)) := fieldOf m.fields 5 | none
  let [.atom (.objectPath path)] := m.body | none
  let digits ← path.dropPrefix? "/org/freedesktop/IBus/InputContext_"
  let digits := digits.toString.toList
  guard (!digits.isEmpty && digits.length ≤ 10 && digits.head? != some '0' &&
    digits.all fun c => '0' ≤ c && c ≤ '9')
  guard (digits.foldl (fun n c => 10 * n + (c.toNat - 48)) 0 < 2 ^ 31)
  return path

/-! ## A second reading: settings -/

private def desk : String := "org.freedesktop.portal.Desktop"
private def settingsPath : String := "/org/freedesktop/portal/desktop"

/-- The settings by group and key, as far as they are known, the newest first. -/
private abbrev Table := List ((String × String) × Value)

-- Large literals inside a function are parsed again on every call.
@[noinline] private def two52 : Nat := 2 ^ 52

/-- The value of a binary64 number, if it is finite. -/
private def real (bits : UInt64) : Option Rat :=
  let n := bits.toNat
  let exponent : Nat := n / two52 % 2048
  let part : Nat := n % two52
  if exponent == 2047 then none else
  let size : Rat := if exponent == 0 then mkRat part (2 ^ 1074)
    else mkRat ((two52 + part) * 2 ^ exponent : Nat) (2 ^ 1075)
  some (if n ≥ 2 ^ 63 then -size else size)

private def standardKeys : List String := ["color-scheme", "contrast", "reduced-motion"]

/-- A setting that the toolkit knows must have its type, and a scale must be from 0.5 to 3. -/
private def sensible (group key : String) (v : Value) : Bool :=
  match group, key with
  | "org.freedesktop.appearance", _ => !standardKeys.contains key || match v with
    | .variant "u" (.atom (.uint32 _)) => true
    | _ => false
  | "org.gnome.desktop.a11y.interface", "high-contrast"
  | "org.gnome.desktop.interface", "enable-animations" => match v with
    | .variant "b" (.atom (.boolean _)) => true
    | _ => false
  | "org.gnome.desktop.interface", "color-scheme" => match v with
    | .variant "s" (.atom (.string _)) => true
    | _ => false
  | "org.gnome.desktop.interface", "text-scaling-factor" => match v with
    | .variant "d" (.atom (.double bits)) => (real bits).any fun x => (1 : Rat) / 2 ≤ x && x ≤ 3
    | _ => false
  | _, _ => true

private def preferences (t : Table) : Portal.Settings.Preferences :=
  let standard (key : String) : Option Nat :=
    match t.lookup ("org.freedesktop.appearance", key) with
    | some (.variant _ (.atom (.uint32 n))) => some n.toNat
    | _ => none
  let flag (group key : String) : Option Bool := match t.lookup (group, key) with
    | some (.variant _ (.atom (.boolean b))) => some b
    | _ => none
  let gnome := "org.gnome.desktop.interface"
  let one (n : Option Nat) : Option Bool := if n == some 1 then some true else none
  { dark := (match standard "color-scheme" with
      | some 2 => some false
      | n => one n) <|> match t.lookup (gnome, "color-scheme") with
        | some (.variant _ (.atom (.string "prefer-dark"))) => some true
        | some (.variant _ (.atom (.string "prefer-light"))) => some false
        | _ => none
    highContrast := one (standard "contrast") <|> flag "org.gnome.desktop.a11y.interface" "high-contrast"
    reduceMotion := one (standard "reduced-motion") <|> (flag gnome "enable-animations").map (!·)
    textScale := match t.lookup (gnome, "text-scaling-factor") with
      | some (.variant _ (.atom (.double bits))) => real bits
      | _ => none }

/-- The settings in the answer to the call 5. -/
private def judgeReply (serial : Nat) (m : Message) : Option Table := do
  guard (serial == 5 && m.kind == 2 && textOf m.fields 7 == some peer &&
    textOf m.fields 8 == some "a{sa{sv}}")
  let some (.atom (.uint32 5)) := fieldOf m.fields 5 | none
  let [.dict groups] := m.body | none
  let mut out : Table := []
  for (g, entries) in groups do
    let (.string group, .dict entries) := (g, entries) | none
    for (k, v) in entries do
      let .string key := k | none
      guard (sensible group key v)
      out := ((group, key), v) :: out
  return out

/-- The setting that a signal changes. -/
private def judgeChange (m : Message) : Option ((String × String) × Value) := do
  guard (m.kind == 4 && textOf m.fields 7 == some peer && textOf m.fields 1 == some settingsPath &&
    textOf m.fields 2 == some "org.freedesktop.portal.Settings" &&
    textOf m.fields 3 == some "SettingChanged" && textOf m.fields 8 == some "ssv")
  let [.atom (.string group), .atom (.string key), v] := m.body | none
  guard (sensible group key v)
  return ((group, key), v)

/-! ## Cases -/

/-- One input. -/
inductive Case where
  /-- A signal for the input context. -/
  | signal (m : Message)
  /-- The answer that names the context. -/
  | created (m : Message)
  /-- A signal, and the bytes that the field already holds. -/
  | field (held : Nat) (m : Message)
  /-- The settings as the answer to this call, then changes. -/
  | settings (serial : Nat) (reply : Message) (changes : List Message)

/-- The messages as bytes, for the report. -/
def Case.bytes : Case → ByteArray
  | .signal m | .created m | .field _ m => (DBus.rewrite m).getD ByteArray.empty
  | .settings _ m ms => (m :: ms).foldl (fun b m => b ++ (DBus.rewrite m).getD ByteArray.empty)
      ByteArray.empty

/-- How the cases ended. -/
structure Stats where
  /-- Checked inputs. -/
  cases : Nat := 0
  /-- Committed texts. -/
  commits : Nat := 0
  /-- Compositions. -/
  updates : Nat := 0
  /-- Decorations in accepted texts. -/
  decorations : Nat := 0
  /-- Forwarded keys, and texts shown or hidden. -/
  others : Nat := 0
  /-- Signals for somebody else. -/
  ignored : Nat := 0
  /-- Signals that are refused. -/
  bad : Nat := 0
  /-- Signals over a limit. -/
  limits : Nat := 0
  /-- Names of contexts. -/
  contexts : Nat := 0
  /-- Answers that name no context. -/
  nameless : Nat := 0
  /-- Accepted answers of the portal. -/
  snapshots : Nat := 0
  /-- Refused answers of the portal. -/
  refused : Nat := 0
  /-- Accepted changes. -/
  changes : Nat := 0
  /-- Refused changes. -/
  unchanged : Nat := 0
  /-- Settings with a text scale. -/
  scales : Nat := 0
  /-- Texts that a field takes. -/
  fits : Nat := 0
  /-- Texts that would exceed the field. -/
  overfull : Nat := 0
  deriving Repr

/-- Every outcome was reached. -/
def Stats.covered (s : Stats) (count : Nat) : Bool :=
  s.cases == count && (count < 20000 ||
    (8 * (s.commits + s.updates + s.others) ≥ count && 8 * s.snapshots ≥ count &&
      [s.commits, s.updates, s.decorations, s.others, s.ignored, s.bad, s.limits, s.contexts,
        s.nameless, s.refused, s.changes, s.unchanged, s.scales, s.fits, s.overfull].all (0 < ·)))

/-! ## Checking -/

private def createdBy (path : String) : Message :=
  { endian := .little, kind := 2, serial := 8
    fields := [Message.field 7 "s" (str peer), Message.field 5 "u" (u32 2),
      Message.field 8 "g" (.atom (.signature "o"))]
    body := [.atom (.objectPath path)] }

/-- Checks one input against its second reader. -/
def Case.check (c : Case) (stats : Stats) : Except String Stats := do
  let stats := { stats with cases := stats.cases + 1 }
  match c with
  | .created m =>
    match judgeCreated m, IBus.Wire.created limits peer 2 m with
    | some path, .ok got =>
      unless got.path == path && got.owner == peer do throw s!"another context, {repr got}"
      return { stats with contexts := stats.contexts + 1 }
    | none, .error e =>
      unless refusal e == .bad do throw s!"a nameless context fails with '{e}'"
      return { stats with nameless := stats.nameless + 1 }
    | some path, .error e => throw s!"the context {path} is refused: '{e}'"
    | none, .ok got => throw s!"accepted as {repr got}"
  | .signal m =>
    let .ok context := IBus.Wire.created limits peer 2 (createdBy place) | throw "no context"
    match judgeSignal m, context.signal limits m with
    | .ok x, .ok y =>
      unless x == y do throw s!"expected {repr x}, but got {repr y}"
      let marks (t : IBus.Wire.Text) := t.attributes.length
      return match x with
        | none => { stats with ignored := stats.ignored + 1 }
        | some (.commit t) =>
          { stats with commits := stats.commits + 1, decorations := stats.decorations + marks t }
        | some (.update p) =>
          { stats with updates := stats.updates + 1, decorations := stats.decorations + marks p.value }
        | some _ => { stats with others := stats.others + 1 }
    | .error why, .error e =>
      unless refusal e == why do throw s!"expected a refusal ({repr why}), but got '{e}'"
      return match why with
        | .limit _ => { stats with limits := stats.limits + 1 }
        | _ => { stats with bad := stats.bad + 1 }
    | .ok x, .error e => throw s!"expected {repr x}, but got '{e}'"
    | .error why, .ok y => throw s!"accepted as {repr y}, expected {repr why}"
  | .field held m =>
    let .ok context := IBus.Wire.created limits peer 2 (createdBy place) | throw "no context"
    let .ok (some said) := judgeSignal m | throw "the signal itself is not good"
    let .ok (some heard) := context.signal limits m | throw "the signal is refused"
    unless said == heard do throw s!"expected {repr said}, but got {repr heard}"
    let event : TextEvent := match heard with
      | .commit t => .commit t.text
      | .update p => .preedit p.value.text p.cursor.toNat
      | _ => .cancel
    let .ok buffer := TextBuffer.ofString limits (String.ofList (List.replicate held 'b')) |
      throw "no such field"
    match judgeField held said, IBus.Adapter.checkText (TextInput.start buffer) event with
    | .ok (some x), .ok y =>
      unless x == y do throw s!"expected {repr x}, but the field gets {repr y}"
      return { stats with fits := stats.fits + 1 }
    | .error why, .error e =>
      unless refusal e == why do throw s!"expected a refusal ({repr why}), but got '{e}'"
      return { stats with overfull := stats.overfull + 1 }
    | .ok _, .error e => throw s!"a text that fits is refused: '{e}'"
    | .error _, .ok y => throw s!"a text above the limit gives {repr y}"
    | .ok none, .ok _ => throw "no text"
  | .settings serial reply changes =>
    let expected := judgeReply serial reply
    match expected, Portal.Settings.ofReply peer 5 (.returned (UInt32.ofNat serial) reply) with
    | none, .error e =>
      unless refusal e == .bad do throw s!"the answer fails with '{e}'"
      return { stats with refused := stats.refused + 1 }
    | some _, .error e => throw s!"good settings are refused: '{e}'"
    | none, .ok s => throw s!"bad settings give {repr s.preferences}"
    | some table, .ok first =>
      let mut table := table
      let mut state := first
      let mut stats := { stats with snapshots := stats.snapshots + 1 }
      unless state.preferences == preferences table do
        throw s!"expected {repr (preferences table)}, but got {repr state.preferences}"
      for m in changes do
        match judgeChange m, state.update (.signal ((textOf m.fields 7).getD "") m) with
        | some entry, .ok next =>
          table := entry :: table
          state := next
          stats := { stats with changes := stats.changes + 1 }
        | none, .error e =>
          unless refusal e == .bad do throw s!"the change fails with '{e}'"
          stats := { stats with unchanged := stats.unchanged + 1 }
        | some (names, _), .error e => throw s!"a good change of {names} is refused: '{e}'"
        | none, .ok _ => throw "a bad change is accepted"
        unless state.preferences == preferences table do
          throw s!"expected {repr (preferences table)}, but got {repr state.preferences}"
      if state.preferences.textScale.isSome then stats := { stats with scales := stats.scales + 1 }
      return stats

/-! ## Generating -/

private def mostly {α : Type} (x : α) (more : List α) : Gen α := do
  if ← oneIn 15 then pick x more else return x

private def message (kind : Nat) (fields : List (UInt8 × Option Value)) (body : List Value) :
    Message where
  endian := .little
  kind := UInt8.ofNat kind
  serial := 9
  fields := fields.filterMap fun (code, v) => v.map fun v =>
    let tag := if code == 1 then "o" else if code == 5 then "u" else if code == 8 then "g" else "s"
    Message.field code tag v
  body := body

private def attachments : Gen Value := do
  if ← oneIn 5 then return .dict [(.string "x", .variant "s" (str "y")), (.string "", .variant "u" (u32 1))]
  return .dict []

private def someDecoration (length : Nat) : Gen Value := do
  let kind ← mostly (← Gen.natRange 1 4) [0, 5, 257]
  let value ← pick 0 [1, 4, 5, 7, 8, 256, 257, 0xffffff, 0x1000000, 0xffffffff]
  let value ← if ← oneIn 3 then pure value else pure (value % 5)
  let start ← Gen.nat length
  let stop ← mostly (start + (← Gen.nat (length - start))) [length + 1, start - 1, 2 ^ 32 - 1]
  let name ← mostly "IBusAttribute" ["IBusText", ""]
  let tag ← mostly "(sa{sv}uuuu)" ["(sa{sv}uuu)", "(sa{sv}iiii)"]
  let numbers := [u32 kind, u32 value, u32 start, u32 stop]
  let numbers := if ← oneIn 40 then numbers.drop 1 else numbers
  return .variant tag (.record ([str name, ← attachments] ++ numbers))

/-- A text with the number of its characters. -/
private def someText : Gen (Value × Nat) := do
  let s ← pick "a" ["", "aé", "日本語", "👍🏽x", "a\u0301b", String.ofList (List.replicate 30 'a')]
  let s ← mostly s ["a\x00", String.ofList (List.replicate 31 'a'), String.ofList (List.replicate 11 '日')]
  let count ← if ← oneIn 12 then Gen.natRange 4 6 else Gen.nat 3
  let list ← Gen.vector count (someDecoration s.length)
  let name ← mostly "IBusAttrList" ["IBusAttribute"]
  let tag ← mostly "(sa{sv}av)" ["(sa{sv}as)"]
  let list := Value.variant tag (.record [str name, ← attachments, .array list])
  let name ← mostly "IBusText" ["IBusTex", "IBusLookupTable"]
  let tag ← mostly "(sa{sv}sv)" ["(sa{sv}ss)"]
  let fields := [str name, ← attachments, str s, list]
  let extra ← oneIn 40
  return (.variant tag (.record (if extra then fields ++ [u32 1] else fields)), s.length)

private def someSignal : Gen Case := do
  let (text, length) ← someText
  let cursor ← mostly (← Gen.nat length) [length + 1, 2 ^ 32 - 1]
  let shown := Value.atom (.boolean (← Gen.bool))
  let state ← pick 0 [1, 0x40000000, 0x5f001fff, 0x1000, 0x10000000]
  let state ← mostly state [0x2000, 0x20000000, 0x80000000, 0x800000]
  let (member, says, body) ← pick ("CommitText", "v", [text])
    [("UpdatePreeditText", "vub", [text, u32 cursor, shown]),
     ("UpdatePreeditTextWithMode", "vubu", [text, u32 cursor, shown, u32 (← mostly (← Gen.nat 1) [2])]),
     ("ShowPreeditText", "", []), ("HidePreeditText", "", []),
     ("ForwardKeyEvent", "uuu", [u32 (← Gen.nat 0xffff), u32 (← Gen.nat 255), u32 state])]
  let member ← mostly member ["RegisterProperties", "ShowPreeditText", "CommitText", "ForwardKeyEvent"]
  let says ← mostly says ["", "s", "v"]
  let body ← mostly body [[], [u32 1], body.drop 1, body ++ [shown], body.reverse]
  let field (s : String) (more : List String) : Gen (Option Value) := do
    if ← oneIn 60 then return none
    return some (str (← if ← oneIn 40 then pick s more else pure s))
  return .signal (message (← mostly 4 [4, 4, 1, 2]) [
    (1, (← if ← oneIn 40 then pure "/org/freedesktop/IBus/InputContext_8" else pure place) |>
      fun p => some (.atom (.objectPath p))),
    (2, ← field context_ ["org.freedesktop.IBus"]), (3, ← field member []),
    (7, ← field peer [":1.43"]), (8, if says == "" then none else some (.atom (.signature says)))] body)

/-- A good text for a field that is empty, almost full or full. -/
private def someField : Gen Case := do
  let pieces ← Gen.listOf 4 (pick "a" ["\n", "\r\n", "\r", "\u2028", "\u0085",
    "é", "日", "👍🏽", "a\u0301", "abcdef"])
  let s := pieces.foldl (fun s p => if (s ++ p).utf8ByteSize ≤ limits.paragraphBytes then s ++ p else s) ""
  let list := Value.variant "(sa{sv}av)" (.record [str "IBusAttrList", ← attachments, .array []])
  let text := Value.variant "(sa{sv}sv)" (.record [str "IBusText", ← attachments, str s, list])
  let held ← if ← Gen.bool then Gen.nat 30 else pure (30 - s.utf8ByteSize + (← Gen.nat 2) - 1)
  let (member, says, body) ← if ← oneIn 4 then
      pure ("UpdatePreeditText", "vub", [text, u32 (← Gen.nat s.length), .atom (.boolean true)])
    else pure ("CommitText", "v", [text])
  return .field (min held 30) (message 4 [(1, some (.atom (.objectPath place))), (2, some (str context_)),
    (3, some (str member)), (7, some (str peer)), (8, some (.atom (.signature says)))] body)

private def someCreated : Gen Case := do
  let number ← pick "7" ["1", "2147483647", "2147483648", "0", "", "07", "1_0", "-1", "a", "99999999999", "+1"]
  let number ← if ← Gen.bool then pure number else pure (toString (← Gen.natRange 1 99999))
  let stem ← mostly "/org/freedesktop/IBus/InputContext_" ["/org/freedesktop/IBus/", "/InputContext_"]
  let path := stem ++ number
  let body ← mostly [.atom (.objectPath path)] [[], [str path], [.atom (.objectPath path), u32 1]]
  return .created (message (← mostly 2 [3, 4]) [(7, some (str (← mostly peer [":1.43"]))),
    (5, some (u32 (← mostly 2 [3, 0]))), (8, some (.atom (.signature (← mostly "o" ["s", ""]))))] body)

private def someSetting : Gen (String × String × Value) := do
  let gnome := "org.gnome.desktop.interface"
  let scale ← pick 0x3ff0000000000000 [0x3fe0000000000000, 0x4008000000000000, 0x3ff4000000000000,
    0x3ff3333333333333, 0x3fdfffffffffffff, 0x4008000000000001, 0, 0x7ff0000000000000,
    0x7ff8000000000000, 0xbff0000000000000]
  let value (tag : String) (v : Atom) : Gen Value := do
    if ← oneIn 25 then return .variant "u" (.atom v)
    if ← oneIn 25 then return .atom v
    return .variant tag (.atom v)
  let number := Atom.uint32 (UInt32.ofNat (← pick 1 [0, 1, 2, 3, 2 ^ 32 - 1]))
  let flag := Atom.boolean (← Gen.bool)
  let (group, key, tag, v) ← pick ("org.freedesktop.appearance", "color-scheme", "u", number)
    [("org.freedesktop.appearance", "contrast", "u", number),
     ("org.freedesktop.appearance", "reduced-motion", "u", number),
     ("org.freedesktop.appearance", "accent-color", "s", Atom.string "x"),
     ("org.gnome.desktop.a11y.interface", "high-contrast", "b", flag),
     (gnome, "enable-animations", "b", flag), (gnome, "font-name", "s", Atom.string "Sans"),
     (gnome, "color-scheme", "s", Atom.string (← pick "prefer-dark" ["prefer-light", "default", ""])),
     (gnome, "text-scaling-factor", "d", Atom.double (UInt64.ofNat scale)),
     (gnome, "text-scaling-factor", "d", Atom.double ((0x3fe0000000000000 : UInt64) +
       (← Gen.uint64) % 0x28000000000000))]
  let v ← if ← oneIn 25 then pure (.variant "v" (.variant tag (.atom v))) else value tag v
  -- A known key in another group is an unknown setting.
  return (← mostly group ["org.example", "org.gnome.desktop.a11y.interface"], key, v)

private def someSettings : Gen Case := do
  let all ← Gen.listOf 6 someSetting
  let groups := (all.map (·.1)).eraseDups.map fun g =>
    (Atom.string g, Value.dict ((all.filter (·.1 == g)).map fun (_, k, v) => (.string k, v)))
  let odd ← oneIn 40
  let groups := if odd then groups ++ [(.uint32 1, .dict [])] else groups
  let body ← mostly [.dict groups] [[], [.dict groups, u32 1], [str "x"]]
  let reply := message (← mostly 2 [3, 4]) [(7, some (str (← mostly peer [":1.43"]))),
    (5, some (u32 (← mostly 5 [6]))),
    (8, some (.atom (.signature (← mostly "a{sa{sv}}" ["a{sv}", ""]))))] body
  let changes ← Gen.listOf 4 do
    let (group, key, v) ← someSetting
    let body ← mostly [str group, str key, v] [[str group, str key], [str group, v, str key], []]
    return message (← mostly 4 [1]) [
      (1, some (.atom (.objectPath (← mostly settingsPath ["/org"])))),
      (2, some (str (← mostly "org.freedesktop.portal.Settings" [desk]))),
      (3, some (str (← mostly "SettingChanged" ["Changed"]))),
      (7, some (str (← mostly peer [":1.43"]))),
      (8, some (.atom (.signature (← mostly "ssv" ["sss"]))))] body
  return .settings (← mostly 5 [6]) reply changes

/-- An input of one of the four kinds. -/
def gen : Gen Case := do
  match ← Gen.nat 9 with
  | 0 => someCreated
  | 9 => someField
  | 1 | 2 | 3 | 4 => someSignal
  | _ => someSettings

/-- Simpler inputs: with fewer changes. -/
def Case.shrink : Case → List Case
  | .settings serial m changes =>
    (shrinkList (fun _ => []) changes).map (.settings serial m ·) ++
      match m.body with
      | [.dict groups] => (shrinkList (fun
          | (g, .dict entries) => (shrinkList (fun _ => []) entries).map fun e => (g, .dict e)
          | _ => []) groups).map fun g => .settings serial { m with body := [.dict g] } changes
      | _ => []
  | _ => []

/-- One case, a function of the seed and its number only. A failure comes reduced. -/
def trial (seed index : Nat) (stats : Stats) : Except String Stats :=
  Common.trial gen Case.bytes Case.shrink Case.check {} seed index stats

end Tests.Fuzz.Desktop
