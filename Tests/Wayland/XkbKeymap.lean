import LeanGtk.Backend.Wayland.XkbKeymap
import Tests.Kit.Suite

/-! # Wayland seat keyboard fixtures (Plan.md §4.10 B-6)

The inline subset exercises both notations of libxkbcommon for pc105: `Group1`
and names of keysyms before 1.12, `1` and numbers since. The same checks can be
run on a complete resolved US or German keymap by passing the text file bytes to
`compiled`. The suite needs no host keymap. Every name in the pinned
`keysymdef.h` is compared with its number.
-/

namespace Tests.Wayland.XkbKeymap
open LeanGtk LeanGtk.Wayland

private def wrap (keys symbols : String) : String :=
  "xkb_keymap { xkb_keycodes \"test\" { " ++ keys ++ " }; " ++
  "xkb_types \"opaque\" { type \"quoted } ;\" { modifiers = Shift; }; }; " ++
  "xkb_compatibility { }; xkb_symbols { name[Group1]=\"test\"; " ++ symbols ++ " }; };"

private def sample (german : Bool) : String :=
  wrap "minimum=8; maximum=708; <AD06>=29; <AD03>=26; <AC01>=38; <FK01>=67;
    <KP7>=79; <LEFT>=113; <VOL+>=123; <I708>=708; alias <LatA>=<AC01>;"
    ("key <AC01> { [a,A] }; key <LEFT> { [Left] }; key <KP7> { [KP_Home,KP_7] };
      key <FK01> { type=\"CTRL+ALT\", symbols[Group1]=[F1,F1,F1,F1,XF86Switch_VT_1] };
      key <VOL+> { [XF86AudioRaiseVolume] }; key <I708> { [U1F600] }; " ++
      if german then "key <AD06> {[z,Z]}; key <AD03> {[e,E,EuroSign,EuroSign]};"
      else "key <AD06> {[y,Y]}; key <AD03> {[e,E]};")

/-- The same keys as libxkbcommon 1.13 writes them, German in a second and a third group, too. -/
private def numbered (german : Bool) : String :=
  let row := fun (us de : String) =>
    if german then "{\t[ " ++ de ++ " ] };\n"
    else "{\n\t\ttype[2]= \"FOUR_LEVEL\",\n\t\tsymbols[1]= [ " ++ us ++ " ],\n\t\tsymbols[2]= [ " ++ de ++
      " ],\n\t\tsymbols[3]= [ NoSymbol ]\n\t};\n"
  "xkb_keymap {\nxkb_keycodes \"evdev+aliases(qwerty)\" {\n\tminimum = 8;\n\tmaximum = 708;\n" ++
  "\t<AD06> = 29;\n\t<AD03> = 26;\n\t<AC01> = 38;\n\t<FK01> = 67;\n\t<KP7> = 79;\n\t<LEFT> = 113;\n" ++
  "\t<VOL+> = 123;\n\t<I708> = 708;\n\tindicator 1 = \"Caps \\\\ \\n \\0042} ;\\0042\";\n" ++
  "\talias <LatA> = <AC01>;\n};\n\nxkb_types \"complete\" {\n\tvirtual_modifiers NumLock=Mod2,Alt;\n\n" ++
  "\ttype \"FOUR_LEVEL\" {\n\t\tmodifiers= Shift+LevelThree;\n\t\tmap[Shift]= 2;\n\t};\n};\n\n" ++
  "xkb_compatibility \"complete\" {\n\tinterpret.repeat= False;\n\tinterpret 0xfe03+AnyOf(all) {\n" ++
  "\t\taction= SetMods(modifiers=LevelThree,clearLocks);\n\t};\n};\n\n" ++
  "xkb_symbols \"pc_us_de\" {\n\tname[1]=\"English (US)\";\n\tname[2]=\"German \\0042x\\0042\";\n\n" ++
  "\tkey <AD06> " ++ row "0x79, 0x59" "0x7a, 0x5a" ++
  "\tkey <AD03> " ++ row "0x65, 0x45" "0x65, 0x45, 0x20ac, 0x20ac" ++
  "\tkey <AC01> " ++ row "0x61, 0x41" "0x61, 0x41" ++
  "\tkey <KP7> {\t[ 0xff95, 0xffb7 ] };\n\tkey <LEFT> {\t[ 0xff51 ] };\n" ++
  "\tkey <FK01> {\n\t\ttype= \"CTRL+ALT\",\n\t\trepeat= Yes,\n" ++
  "\t\tsymbols[1]= [ 0xffbe, 0xffbe, 0xffbe, 0xffbe, 0x1008fe01 ],\n\t\tactions[1]= [ NoAction(), NoAction(), " ++
  "NoAction(), NoAction(), SwitchScreen(screen=1,!same) ]\n\t};\n" ++
  "\tkey <VOL+> {\t[ 0x1008ff13 ] };\n\tkey <I708> {\t[ 0x101f600 ] };\n" ++
  "\tmodifier_map Shift { <LFSH>, <RTSH> };\n};\n\n};\n"

/-- Check a resolved evdev US or German pc105 keymap without its trailing NUL. -/
def compiled (b : ByteArray) (german : Bool) : Bool := Id.run do
  let .ok m := XkbKeymap.decode .default (b.push 0) | return false
  let key := fun code state => (m.translate state code true).map (·.logical)
  return key 21 {} == some (.character (if german then 'z' else 'y')) &&
    key 30 {depressed := 1} == some (.character 'A') &&
    key 30 {locked := 2} == some (.character 'A') &&
    key 30 {locked := 2,latched := 1} == some (.character 'a') &&
    key 59 {} == some (.function 1) && key 105 {} == some .left &&
    key 71 {} == some .home && key 71 {locked := 16} == some (.character '7') &&
    (!german || key 18 {depressed := 128} == some (.character '€'))

private def dispatch (text : String) : Bool := Id.run do
  let .ok m := XkbKeymap.decode .default (text.toUTF8.push 0) | return false
  let [.key k,.text (.commit "a")] := m.events {} 30 true true | return false
  let [.key release] := m.events {} 30 false true | return false
  let [.key chord] := m.events {depressed := 4} 30 true | return false
  let [.key _,.text (.commit "😀")] := m.events {} 700 true | return false
  return k.physical == 30 && k.repeat && !release.down && !release.repeat &&
    chord.modifiers.control && (m.events {} 115 true).isEmpty &&
    (m.events {} 0xffffffff true).isEmpty && (m.events {group := 1} 30 true).isEmpty

private def malformed : Bool := Id.run do
  let keys := "<AC01>=38;"
  let row := "key <AC01> { [a,A] };"
  let valid := wrap keys row
  let bytes := valid.toUTF8
  for s in [valid ++ "junk",valid ++ valid,valid ++ "\x00",wrap "" row,
      wrap (keys ++ "<B>=38;") row,wrap "<AC01>=7;" row,wrap "<AC01>=4096;" row,
      wrap "<AC01>=3_8;" row,wrap "<AC01>=+38;" row,wrap "minimum=1_0; <AC01>=38;" row,
      wrap "maximum=70_8; <AC01>=38;" row,wrap "<AC01>=38; indicator 1_1=\"Caps\";" row,
      wrap keys (row ++ row),wrap keys "key <AC01> { [a,] };",
      wrap keys "key <AC01> { symbols[Group2]=[a] };",wrap keys (row ++ "include \"us\";"),
      wrap keys "key <AC01> { [a,A } ;",wrap keys "key <AC01> { [a,b,c,d,e,f,g,h,i] };"] do
    if (XkbKeymap.decode .default (s.toUTF8.push 0)).isOk then return false
  -- Leading zeros and indicators of any number are fine. A key named F1_2 is unknown.
  let .ok m := XkbKeymap.decode .default ((wrap "<AC01>=0038; <AC02>=39; indicator 12=\"Caps\";"
    "key <AC01> { [F12] }; key <AC02> { [F1_] };").toUTF8.push 0) | return false
  if (m.translate {} 30 true).map (·.logical) != some (.function 12) ||
    (m.translate {} 31 true).isSome then return false
  return !(XkbKeymap.decode .default bytes).isOk &&
    !(XkbKeymap.decode .default ⟨#[255,0]⟩).isOk &&
    !(XkbKeymap.decode {Limits.default with displayReply := bytes.size} (bytes.push 0)).isOk

/-- The key that code 38 gives in a keymap whose only key has this body, if the map is read. -/
private def keyOf (fields : String) (mask : UInt32 := 0) : Option (Option LogicalKey) :=
  match XkbKeymap.decode .default ((wrap "<AC01>=38;" s!"key <AC01> \{ {fields} };").toUTF8.push 0) with
  | .ok m => some ((m.translate {depressed := mask} 30 true).map (·.logical))
  | .error _ => none

/-- Every property that the library writes for a key, alone and together. None changes the first group. -/
private def properties : Bool :=
  let a := some (some (LogicalKey.character 'a'))
  ["[ 0x61, 0x41 ]", "type= \"ALPHABETIC\", [ 0x61, 0x41 ]", "repeat= No, [ a ]", "repeat= Yes, [ a ]",
    "virtualMods= NumLock+Alt, [ a ]", "virtualMods= 0x1f00, [ a ]", "groupsClamp, [ a ]",
    "groupsRedirect= 2, [ a ]", "groupsRedirect= Group2, [ a ]", "symbols[group1]= [ a ]",
    "type[1]= \"\\0042\\\\\", type[2]= \"\\n\", repeat= No, virtualMods= none, groupsRedirect= 1, \
      symbols[1]= [ 0x61, 0x41 ], \
      actions[1]= [ LatchMods(modifiers=Shift+Lock,clearLocks,latchToLock), NoAction() ], \
      symbols[2]= [ 0x62 ], actions[2]= [ Private(type=0x80,data[0]=0x00,data[1]=0x7f) ]",
    "type[group1]= \"x\", type[Group2]= \"y\", symbols[Group1]= [ a ], symbols[Group2]= [ b ]",
    "symbols[1]= [ a ], symbols[2]= [ b ], symbols[3]= [ c ], symbols[4]= [ d ]",
    "symbols[1]= [ a ], actions[1]= [ { SetMods(modifiers=Shift), MovePtr(x=+1,y=-1,!accel) } ]",
    "[ a, { 0x61, 0x62 } ]", "[ a, { NoSymbol, b, c } ]"].all (fun s => keyOf s == a) &&
  -- A key without symbols, and a level with several of them.
  ["type= \"x\"", "repeat= No", "virtualMods= Alt", "groupsClamp", "[ NoSymbol, a ]", "[ {0x61,0x62}, 0x41 ]",
    "[ { a, b } ]", "[ 0x0 ]", "[ 0xffffff ]", "[ 0xffffffff ]", "[ 0x100d800 ]", "[ 0x1110000 ]",
    "[ 0x100007f ]", "[ 0xff0a ]"].all (fun s => keyOf s == some none) &&
  keyOf "[ {0x61,0x62}, 0x41 ]" 1 == some (some (.character 'A'))

/-- Which keys repeat: the property decides, and without it the symbols of the first level. -/
private def repeats : Bool :=
  let says := fun (fields : String) (yes : Bool) =>
    match XkbKeymap.decode .default ((wrap "<AC01>=38;" s!"key <AC01> \{ {fields} };").toUTF8.push 0) with
    | .ok m => m.repeats 30 == yes && !m.repeats 31 && !m.repeats 0xffffffff
    | .error _ => false
  ["[ a, A ]", "[ 0x61, 0x41 ]", "[ Left ]", "[ BackSpace ]", "[ Escape ]", "[ XF86AudioRaiseVolume ]",
    "[ dead_acute ]", "[ 0xfe51 ]", "[ Scroll_Lock ]", "[ a, Shift_L ]", "[ { Shift_L, a } ]",
    "repeat= Yes, [ Shift_L ]", "repeat= Yes, [ 0xffe1 ]", "repeat= Yes, [ NoSymbol ]",
    "symbols[1]= [ a ], symbols[2]= [ Shift_L ]", "[ 0x12345 ]"].all (says · true) &&
  ["[ Shift_L ]", "[ Shift_R, a ]", "[ 0xffe1 ]", "[ Control_L ]", "[ 0xffe4 ]", "[ Alt_L, Meta_L ]", "[ Meta_R ]",
    "[ Super_L ]", "[ Hyper_R ]", "[ Caps_Lock ]", "[ 0xffe5 ]", "[ Shift_Lock ]", "[ Num_Lock ]", "[ 0xff7f ]",
    "[ ISO_Level3_Shift ]", "[ 0xfe03 ]", "[ ISO_Next_Group ]", "[ Mode_switch ]", "[ 0xff7e ]",
    "[ ISO_Level5_Shift ]", "[ Eisu_toggle ]", "[ NoSymbol ]", "[ NoSymbol, a ]", "[ 0x0 ]",
    "[ { Shift_L, Control_L } ]", "repeat= No, [ a ]", "repeat= No, [ Left ]", "type= \"x\"",
    "symbols[1]= [ Shift_L ], symbols[2]= [ a ]"].all (says · false)

/-- Key bodies that no version writes, and that are not read. -/
private def malformedKeys : Bool :=
  ["", "[ ]", "[ a A ]", "[ a, ]", "[ , a ]", "[ a ],", ", [ a ]", "[ a ] [ b ]", "[ a ], [ b ]", "[ { a } ]",
    "[ { } ]", "[ { a, } ]", "[ { a b } ]", "[ { a, { b, c } } ]", "[ [ a ] ]", "[ a; b ]", "[ \"a\" ]",
    "[ 0x ]", "[ 0x6g ]", "[ 0x123456789 ]", "[ 0x000000061 ]", "[ -1 ]", "{ a }",
    "type \"x\", [ a ]", "type= x, [ a ]", "type= \"x\" [ a ]", "type= \"x\", type= \"x\", [ a ]",
    "type= \"x\", type[2]= \"x\", [ a ]", "type[1]= \"x\", type= \"x\", [ a ]",
    "type[1]= \"x\", type[Group1]= \"x\", [ a ]", "type[0]= \"x\", [ a ]", "type[5]= \"x\", [ a ]",
    "repeat= Maybe, [ a ]", "repeat, [ a ]", "repeat= No, repeat= No, [ a ]", "repeat= No, type= \"x\", [ a ]",
    "virtualMods= , [ a ]", "virtualMods= \"x\", [ a ]", "groupsClamp= 1, [ a ]", "groupsWrap, [ a ]",
    "groupsClamp, groupsRedirect= 1, [ a ]", "groupsRedirect= 0, [ a ]", "groupsRedirect= 5, [ a ]",
    "[ a ], repeat= No", "symbols= [ a ]", "symbols[01]= [ a ]", "symbols[GROUP1]= [ a ]",
    "symbols[1]= [ a ], symbols[1]= [ a ]", "symbols[1]= [ a ], symbols[Group1]= [ a ]",
    "symbols[1]= [ a ], symbols[3]= [ a ]", "symbols[2]= [ a ], symbols[1]= [ a ]",
    "symbols[1]= [ a ], [ a ]", "symbols[1]= [ a ], symbols[2]= [ a, ]",
    "symbols[1]= [ a,b,c,d,e,f,g,h ], symbols[2]= [ a,b,c,d,e,f,g,h,i ]",
    "actions[1]= [ NoAction() ]", "actions[1]= [ NoAction() ], symbols[1]= [ a ]",
    "symbols[1]= [ a ], actions[2]= [ NoAction() ]", "symbols[1]= [ a ], actions[1]= [ NoAction ]",
    "symbols[1]= [ a ], actions[1]= [ ]", "symbols[1]= [ a ], actions[1]= [ NoAction(), ]",
    "symbols[1]= [ a ], actions[1]= [ NoAction() NoAction() ]", "symbols[1]= [ a ], actions[1]= [ A(B()) ]",
    "symbols[1]= [ a ], actions[1]= [ A({}) ]", "symbols[1]= [ a ], actions[1]= [ A(x[1,2]=3) ]",
    "symbols[1]= [ a ], actions[1]= [ A(;) ]", "symbols[1]= [ a ], actions[1]= [ { } ]"].all
    fun s => (keyOf s).isNone

/-- Only escapes that the library writes, so that all readers agree where a string ends. -/
private def escapes : Bool :=
  let read := fun label => (XkbKeymap.decode .default ((wrap "<AC01>=38;"
    s!"name[2]=\"{label}\"; key <AC01> \{ [a] };").toUTF8.push 0)).isOk
  ["\\\\", "\\n", "\\0042", "\\00427", "é ; } \\0033[0m", "// #"].all read &&
    ["\\", "\\\\\\", "\\\"", "\\x", "\\t", "\\042", "\\0", "\\004", "\\0048", "\\1042", "a\"b"].all (!read ·)

/-- Names and sections beside the keys. -/
private def sections : Bool := Id.run do
  let read := fun s => (XkbKeymap.decode .default ((wrap "<AC01>=38;" (s ++ "key <AC01> { [a] };")).toUTF8.push 0))
  -- `wrap` names the first group already.
  for s in ["name[2]=\"b\"; name[3]=\"c\"; name[4]=\"d\";","name[group2]=\"b\";"] do
    if !(read s).isOk then return false
  for s in ["name[1]=\"b\";","name[2]=\"b\"; name[Group2]=\"b\";","name[5]=\"b\";","name[0]=\"b\";",
      "name[]=\"b\";","name=\"b\";","name[2]=b;"] do
    if (read s).isOk then return false
  -- The error names the declaration within a bound.
  let .error (.protocol _ text) := read ("strange\u0085 thing" ++ "".pushn 'x' 200 ++ ";") | return false
  return text.length < 160 &&
    text.startsWith "unsupported symbols declaration in: strange? thingxxx" &&
    -- A keymap without names, types and compatibility.
    (XkbKeymap.decode .default ("xkb_keymap { xkb_keycodes { <A>=9; }; " ++
      "xkb_symbols { key <A> {\t[ 0x61 ] }; }; };\x00").toUTF8).isOk

/-- One keymap with a key for each symbol, in the order of the list. Num Lock shows a keypad key. -/
private def every (symbols : List String) : Result XkbKeymap :=
  let rows := symbols.zipIdx.map fun (s,i) => (s!"<{i}>= {i+8};",s!"key <{i}> \{ [{s}, Escape] };")
  XkbKeymap.decode .default ((wrap (String.join (rows.map (·.1))) (String.join (rows.map (·.2)))).toUTF8.push 0)

private def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

private def value (s : String) : Nat :=
  (s.drop 2).foldl (fun n c => 16*n + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0

/-- Names against numbers: the differences, and how many names and numbers give a key. -/
private def against (pairs : List (String × Nat)) : List String × Nat × Nat := Id.run do
  let .ok a := every (pairs.map (·.1)) | return (["the names are refused"],0,0)
  let .ok b := every (pairs.map (hex ·.2)) | return (["the numbers are refused"],0,0)
  let mut out := []
  let mut names := 0
  let mut numbers := 0
  for ((name,_),i) in pairs.zipIdx do
    let press := fun (m : XkbKeymap) mask => m.events {locked := mask} i.toUInt32 true
    if press a 0 != press b 0 || press a 16 != press b 16 || a.repeats i.toUInt32 != b.repeats i.toUInt32 then out := name :: out
    if !(press a 0).isEmpty then names := names + 1
    if !(press b 0).isEmpty then numbers := numbers + 1
  return (out.reverse,names,numbers)

/-- The names and numbers of the pinned header. -/
private def header : IO (List (String × Nat)) := do
  let text ← IO.FS.readFile "assets/x11/keysymdef.h"
  return (text.splitOn "\n").filterMap fun line =>
    match line.splitOn " " |>.filter (!·.isEmpty) with
    | "#define" :: name :: n :: _ =>
      if name.startsWith "XK_" && n.startsWith "0x" then some ((name.drop 3).toString,value n) else none
    | _ => none

/-- Every name of the header says the same as its number, but for two kinds that only the number
gives: characters after Latin-1, and the second names L1 to R15 of function keys, which the library
never writes. -/
private def names : IO Nat := do
  let pairs ← header
  let (far,near) := pairs.partition fun (s,n) =>
    (0x100 ≤ n && n < 0xfe00 && s != "EuroSign") || n ≥ 0x01000000 ||
    ((s.startsWith "L" || s.startsWith "R") && s.length ≤ 3 && 0xffbe ≤ n && n ≤ 0xffe0)
  let (differ,known,_) := against near
  let a ← expect s!"names and numbers up to Latin-1: {differ}" (differ.isEmpty && known > 300)
  let (_,known,numbers) := against far
  let b ← expect s!"other names of the header: {known} known, {numbers} numbers" (known == 0 && numbers > 700)
  let unicode := [("U00E9",0x010000e9),("U00E9",0xe9),("U20AC",0x010020ac),("U0444",0x01000444),("U1F600",0x0101f600),
    ("U0020",0x01000020),("U0041",0x01000041),("U00A0",0x010000a0),("U007F",0x0100007f),("U009F",0x0100009f),
    ("UD800",0x0100d800),("U10FFFF",0x0110ffff),("U110000",0x01110000)]
  let (differ,known,_) := against unicode
  return a + b + (← expect s!"names and numbers of Unicode: {differ}" (differ.isEmpty && known == 9))

/-! ## The format, variant by variant (docs/readers-wayland.md)

The bytes are written down here. Every refusal is the exact error, and stands beside an input that differs in one
place and is accepted. -/

private def verdict (b : ByteArray) (lim : Limits := .default) : Option Error :=
  match XkbKeymap.decode lim b with | .ok _ => none | .error e => some e

private def refused (why : String) : Option Error := some (.protocol "Wayland XKB" why)

/-- One key, 72 bytes with the zero at the end. -/
private def small : String := "xkb_keymap{xkb_keycodes{<A>=9;};xkb_symbols{key <A>{repeat=No,[a,A]};};};"

/-- One key with more in it: this section first, and this label for the group. -/
private def filled (section_ : String) (label : ByteArray := "x".toUTF8) (more : String := "") : ByteArray :=
  s!"xkb_keymap\{{section_}xkb_keycodes\{<A>=9;};xkb_symbols\{name[1]=\"".toUTF8 ++ label ++
    s!"\";key <A>\{[a]};};{more}};\x00".toUTF8

/-- The places at which one of these goes wrong: a cut of the text there, the same cut with a zero behind it, and a
zero in place of the byte there. -/
private def cuts (text : String) : List Nat :=
  let whole := text.toUTF8
  (List.range whole.size).filter fun n =>
    let bare := if n == 0 then some (.malformed "XKB" 0 "need 1 byte(s), 0 left") else refused "missing terminator"
    -- The last byte says what is open: a word, or a declaration without its semicolon.
    let ended := if n == 0 then "expected one keymap"
      else if "{}[](),;= ".toUTF8.data.contains (whole[n-1]?.getD 0) then "unterminated declaration"
      else "incomplete keymap"
    let cut := whole.extract 0 n
    !(verdict cut == bare && verdict (cut.push 0) == refused ended &&
      verdict (cut.push 0 ++ whole.extract (n+1) whole.size |>.push 0) == refused "NUL")

/-- What follows the one zero, or stands before it. -/
private def ends (text : String) : Bool :=
  let whole := text.toUTF8.push 0
  verdict whole == none && verdict (whole.push 0) == refused "NUL" && verdict (whole ++ whole) == refused "NUL" &&
    (List.range 255).all (fun x => verdict (whole.push (x+1).toUInt8) == refused "missing terminator") &&
    verdict ((text ++ " \n\t").toUTF8.push 0) == none &&
    verdict ((text ++ text).toUTF8.push 0) == refused "expected one keymap" &&
    verdict ((text ++ ";").toUTF8.push 0) == refused "empty declaration or item" &&
    verdict ((text ++ "x").toUTF8.push 0) == refused "incomplete keymap"

/-- The largest that is read of everything that has a bound, and one more. -/
private def largest (text : String) : List String :=
  let padded := fun n => text.toUTF8 ++ ⟨Array.replicate (n - 1 - text.utf8ByteSize) 32⟩ |>.push 0
  let named := fun s => filled s!"xkb_types \"{s}\"\{};"
  -- 35 tokens and those within the braces: 2 and 2 of the top, 4 of the types, 8 of the codes, 19 of the symbols.
  let many := fun n => filled s!"xkb_types\{{"".pushn '=' n}};"
  let nest := fun n => filled s!"xkb_types\{{"".pushn '{' n}{"".pushn '}' n}};"
  let mixed := fun n => filled s!"xkb_types\{{"".pushn '[' n}(){"".pushn ']' n}};"
  let size := text.utf8ByteSize + 1
  [("256 KiB",verdict (padded 262144) == none),
    ("256 KiB and a byte",verdict (padded 262145) == some (.limitExceeded .displayReply 262145 262144)),
    ("the limit of the program",verdict (padded size) {Limits.default with displayReply := size} == none),
    ("one less",verdict (padded size) {Limits.default with displayReply := size-1} ==
      some (.limitExceeded .displayReply size (size-1))),
    -- The quote that opens a word belongs to it.
    ("a word of 256 bytes",verdict (named ("".pushn 'a' 255)) == none),
    ("of 257",verdict (named ("".pushn 'a' 256)) == refused "token budget"),
    ("bytes and not letters",verdict (named ("".pushn 'é' 127)) == none),
    ("again of 257",verdict (named ("".pushn 'é' 128)) == refused "token budget"),
    ("65536 tokens",verdict (many (65536-35)) == none),
    ("65537 tokens",verdict (many (65537-35)) == refused "token budget"),
    ("16 brackets",verdict (nest 14) == none), ("17 brackets",verdict (nest 15) == refused "nesting limit"),
    ("16 of three kinds",verdict (mixed 13) == none), ("17 of three kinds",verdict (mixed 14) == refused "nesting limit"),
    ("the wrong bracket",verdict (filled "xkb_types{[(]};") == refused "unbalanced delimiter")].filterMap
    fun (what,ok) => if ok then none else some what

/-- The one top declaration and its sections: unknown, missing and repeated ones. -/
private def parts (keys symbols : String) : List String :=
  let codes := s!"xkb_keycodes\{{keys}};"
  let syms := s!"xkb_symbols\{{symbols}};"
  let on := fun (s : String) => verdict (s.toUTF8.push 0)
  let map := fun s => on s!"xkb_keymap\{{s}};"
  [("two sections",map (codes ++ syms) == none), ("in the other order",map (syms ++ codes) == none),
    ("all four",map ("xkb_types{};" ++ codes ++ "xkb_compat \"c\"{};" ++ syms) == none),
    ("no top",on "" == refused "expected one keymap"), ("only spaces",on "  \n" == refused "expected one keymap"),
    ("another top",on s!"xkb_keymaps\{{codes}{syms}};" == refused "keymap header"),
    ("capitals",on s!"XKB_KEYMAP\{{codes}{syms}};" == refused "keymap header"),
    ("geometry",map (codes ++ syms ++ "xkb_geometry{};") == refused "unknown section"),
    ("semantics",map (codes ++ "xkb_semantics{};" ++ syms) == refused "unknown section"),
    ("no codes",map syms == refused "missing keycodes"), ("no symbols",map codes == refused "missing symbols"),
    ("no keys",map (codes ++ "xkb_symbols{};") == refused "no keys"),
    ("codes twice",map (codes ++ codes ++ syms) == refused "duplicate keycodes"),
    ("symbols twice",map (codes ++ syms ++ syms) == refused "duplicate symbols"),
    ("types twice",map ("xkb_types{};xkb_types{};" ++ codes ++ syms) == refused "duplicate types"),
    ("compatibility under both names",
      map ("xkb_compat{};xkb_compatibility{};" ++ codes ++ syms) == refused "duplicate compatibility"),
    ("an included file",map (codes ++ "include \"us\";" ++ syms) == some (.unsupported "XKB include"))].filterMap
    fun (what,ok) => if ok then none else some what

/-- Labels in UTF-8, and bytes that are none. -/
private def encodings (label : List UInt8 → ByteArray) : Bool :=
  [[],[0xc2,0x80],[0xc3,0xa9],[0xe0,0xa0,0x80],[0xed,0x9f,0xbf],[0xee,0x80,0x80],[0xef,0xbf,0xbf],
    [0xf0,0x90,0x80,0x80],[0xf4,0x8f,0xbf,0xbf]].all (fun b => verdict (label b) == none) &&
  -- Overlong, a surrogate, too large, a lonely second byte, cut short, and bytes that never occur.
  [[0xc0,0x80],[0xc1,0xbf],[0xe0,0x9f,0xbf],[0xf0,0x8f,0xbf,0xbf],[0xed,0xa0,0x80],[0xf4,0x90,0x80,0x80],[0x80],
    [0xc3],[0xe2,0x82],[0xf0,0x90,0x80],[0xc3,0x28],[0xf5,0x80,0x80,0x80],[0xfe],[0xff]].all
    (fun b => verdict (label b) == refused "invalid UTF-8") &&
  -- Latin-1 and UTF-16 are other encodings. A mark of the byte order belongs to no word of the format.
  verdict (label [0xe9]) == refused "invalid UTF-8" && verdict (label [0x61,0]) == refused "NUL" &&
    verdict (⟨#[0xef,0xbb,0xbf]⟩ ++ label []) == refused "keymap header"

/-- The unit of a code is that of X, 8 more than the one of the kernel. -/
private def codes (key : Char) : Bool := Id.run do
  let one := fun (code : Nat) => XkbKeymap.decode .default
    s!"xkb_keymap\{xkb_keycodes\{<A>={code};};xkb_symbols\{key <A>\{[{key}]};};};\x00".toUTF8
  for (code,why) in [(7,"keycode range"),(0,"keycode range"),(4096,"keycode range"),(10000,"keycode length")] do
    match one code with
    | .ok _ => return false
    | .error e => if e != .protocol "Wayland XKB" s!"{why} in: <A> = {code}" then return false
  for code in [8,9,4095] do
    let .ok m := one code | return false
    -- Only this key, and only with 8 less.
    let some k := m.translate {} (code-8).toUInt32 true | return false
    if k.logical != .character key || (m.translate {} code.toUInt32 true).isSome ||
      !m.repeats (code-8).toUInt32 || m.repeats code.toUInt32 then return false
  return true

/-- A keymap with `keys` keys of `levels` levels each, and how many levels are kept. None if it is refused. -/
private def kept (keys levels : Nat) : Option Nat := do
  let codes := List.range keys
  let row := ",".intercalate (List.replicate levels "a")
  let text := s!"xkb_keymap\{xkb_keycodes\{{String.join (codes.map fun n => s!"<{n}>={n+8};")}};" ++
    s!"xkb_symbols\{{String.join (codes.map fun n => s!"key <{n}>\{[{row}]};")}};};\x00"
  let map ← (XkbKeymap.decode .default text.toUTF8).toOption
  return map.cells

/-- Decode both compiled layouts in both notations, check dispatch order and reject invalid input. -/
def suite : Suite where
  name := "wayland.xkb"
  run := do
    let a ← expect "evdev pc105 US" (compiled (sample false).toUTF8 false)
    let b ← expect "evdev pc105 DE" (compiled (sample true).toUTF8 true)
    let c ← expect "physical, Unicode, shortcut and repeat events" (dispatch (sample false))
    let d ← expect "invalid XKB envelope, fields, groups and budget" malformed
    let e ← expect "evdev pc105 US in numbers, with further groups" (compiled (numbered false).toUTF8 false)
    let f ← expect "evdev pc105 DE in numbers" (compiled (numbered true).toUTF8 true)
    let g ← expect "events of a keymap in numbers" (dispatch (numbered false) && dispatch (numbered true))
    let h ← expect "properties, groups, actions and several keysyms of a key" properties
    let i ← expect "malformed keys" malformedKeys
    let j ← expect "escapes in strings" escapes
    let k ← expect "names of groups and errors" sections
    let l ← expect "which keys repeat" repeats
    let m ← expect s!"a small keymap cut or with a zero at these places: {cuts small}" (cuts small).isEmpty
    let n ← expect "what may follow a keymap" (ends small)
    let o ← expect s!"the largest keymap, word, list and depth: {largest small}" (largest small).isEmpty
    let badParts := parts "<A>=9;" "key <A>{[a]};"
    let p ← expect s!"unknown, missing and repeated sections: {badParts}" badParts.isEmpty
    let q ← expect "only UTF-8" (encodings fun b => filled "" b.toByteArray)
    let r ← expect "codes from 8 to 4095, for keys from 0 to 4087" (codes 'a')
    let u ← expect "2000 keys with eight levels each, and none with nine" (kept 2000 8 == some 16000 &&
      kept 1 8 == some 8 && kept 1 9 == none)
    return a+b+c+d+e+f+g+h+i+j+k+l+m+n+o+p+q+r+u + (← names)

end Tests.Wayland.XkbKeymap
