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
    return a+b+c+d+e+f+g+h+i+j+k+l + (← names)

end Tests.Wayland.XkbKeymap
