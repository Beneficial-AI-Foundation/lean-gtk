import LeanGtk.Backend.Wayland.XkbKeymap
import Tests.Kit.Suite

/-! # Wayland seat keyboard fixtures (Plan.md §4.10 B-6)

The inline subset exercises both shapes emitted by libxkbcommon for pc105.
The same checks can be run on a complete resolved US or German keymap by
passing the text file bytes to `compiled`. The suite needs no host keymap.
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

private def dispatch : Bool := Id.run do
  let .ok m := XkbKeymap.decode .default ((sample false).toUTF8.push 0) | return false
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

/-- Decode both compiled layouts, check dispatch order and reject invalid input. -/
def suite : Suite where
  name := "wayland.xkb"
  run := do
    let a ← expect "evdev pc105 US" (compiled (sample false).toUTF8 false)
    let b ← expect "evdev pc105 DE" (compiled (sample true).toUTF8 true)
    let c ← expect "physical, Unicode, shortcut and repeat events" dispatch
    let d ← expect "invalid XKB envelope, fields, groups and budget" malformed
    return a+b+c+d

end Tests.Wayland.XkbKeymap
