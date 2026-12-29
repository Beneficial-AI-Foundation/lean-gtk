import LeanGtk.Backend.X11.XSettings
import Tests.Kit.Suite

/-! # XSETTINGS properties written by hand (review/PLAN.md §8, Plan.md §3.4, §4.9–10)

The bytes follow the property format of the XSETTINGS specification, and the limits, the names and the
preferences follow `docs/readers-x11.md`. The same property is written out in both byte orders. No
byte and no expected value was taken from the reader. A refused case stands beside an accepted one
that differs in one field.
-/

namespace Tests.X11.XSettingsReader
open LeanGtk LeanGtk.X11.XSettings

/-- `b` with the bytes `xs` from `start` on. -/
def patch (b : ByteArray) (start : Nat) (xs : List UInt8) : ByteArray :=
  (xs.zipIdx start).foldl (fun b (x,i) => b.set! i x) b

/-- Prints the labels of the checks that do not hold, and counts them. -/
def report (group : String) (xs : List (String × Bool)) : IO Nat := do
  let mut n := 0
  for (name,ok) in xs do n := n + (← Tests.expect s!"{group}: {name}" ok)
  return n

/-! ## One property, twice -/

/-- Serial 0x01020304 and four settings, lowest byte first. -/
private def little : ByteArray :=
  ⟨#[0,0,0,0, 4,3,2,1, 4,0,0,0,
     -- 12: Xft/DPI, changed at 7, integer 147456
     0,0,7,0, 0x58,0x66,0x74,0x2F, 0x44,0x50,0x49,0, 7,0,0,0, 0x00,0x40,0x02,0x00,
     -- 32: Net/ThemeName, changed at 0x0A0B0C0D, the 12 bytes "Adwaita-dark"
     1,0,13,0, 0x4E,0x65,0x74,0x2F, 0x54,0x68,0x65,0x6D, 0x65,0x4E,0x61,0x6D, 0x65,0,0,0,
     0x0D,0x0C,0x0B,0x0A, 12,0,0,0, 0x41,0x64,0x77,0x61, 0x69,0x74,0x61,0x2D, 0x64,0x61,0x72,0x6B,
     -- 72: c, a color with red 1, green 0x0203, blue 4, alpha 0xFFFF
     2,0,1,0, 0x63,0,0,0, 1,0,0,0, 1,0,3,2, 4,0,0xFF,0xFF,
     -- 92: s, the three bytes FF 00 01
     1,0,1,0, 0x73,0,0,0, 2,0,0,0, 3,0,0,0, 0xFF,0x00,0x01,0]⟩

/-- The same with the highest byte first. -/
private def big : ByteArray :=
  ⟨#[1,0,0,0, 1,2,3,4, 0,0,0,4,
     0,0,0,7, 0x58,0x66,0x74,0x2F, 0x44,0x50,0x49,0, 0,0,0,7, 0x00,0x02,0x40,0x00,
     1,0,0,13, 0x4E,0x65,0x74,0x2F, 0x54,0x68,0x65,0x6D, 0x65,0x4E,0x61,0x6D, 0x65,0,0,0,
     0x0A,0x0B,0x0C,0x0D, 0,0,0,12, 0x41,0x64,0x77,0x61, 0x69,0x74,0x61,0x2D, 0x64,0x61,0x72,0x6B,
     2,0,0,1, 0x63,0,0,0, 0,0,0,1, 0,1,2,3, 0,4,0xFF,0xFF,
     1,0,0,1, 0x73,0,0,0, 0,0,0,2, 0,0,0,3, 0xFF,0x00,0x01,0]⟩

private abbrev Rows := List (String × UInt32 × Value)

private def dpi : String × UInt32 × Value := ("Xft/DPI",7,.integer 147456)
private def theme : String × UInt32 × Value := ("Net/ThemeName",0x0A0B0C0D,.string "Adwaita-dark".toUTF8)
private def color : String × UInt32 × Value := ("c",1,.color 1 0x0203 4 0xFFFF)
private def opaque_ : String × UInt32 × Value := ("s",2,.string ⟨#[0xFF,0,1]⟩)

/-! ## Reading -/

private def shows (b : ByteArray) (rows : Rows) (serial : UInt32 := 0x01020304)
    (lim := Limits.default) : Bool :=
  match decode lim b with
  | .ok s => s.serial == serial && s.entries.size == rows.length &&
      rows.all fun (name,changed,value) => s.entries[name]? == some ⟨changed,value⟩
  | .error _ => false

private def denies (b : ByteArray) (lim := Limits.default) : Bool :=
  match decode lim b with | .error (.malformed ..) => true | _ => false

private def limited (b : ByteArray) (lim : Limits) (kind : LimitKind) (value bound : Nat) : Bool :=
  match decode lim b with | .error e => e == .limitExceeded kind value bound | _ => false

/-- The bytes of a number in the order of the property. -/
private def num (be : Bool) (size n : Nat) : List UInt8 :=
  let low := (List.range size).map fun i => (n / 256^i % 256).toUInt8
  if be then low.reverse else low

private def valid (be : Bool) : List (String × Bool) :=
  let b := if be then big else little
  let n := num be
  let empty : ByteArray := ⟨(b.extract 0 8).data ++ #[0,0,0,0]⟩
  [ ("four settings",shows b [dpi,theme,color,opaque_]),
    ("no setting",shows empty []),
    ("one setting of the smallest size",
      shows (patch empty 8 (n 4 1) ++ ⟨(#[0,0] ++ (n 2 1).toArray ++ #[0x61,0,0,0] ++ (n 4 9).toArray ++
        (n 4 5).toArray)⟩) [("a",9,.integer 5)]),
    ("unused bytes may hold anything",
      shows (patch (patch b 1 [255,254,253]) 13 [255]) [dpi,theme,color,opaque_]),
    ("padding may hold anything",
      shows (patch (patch (patch b 23 [255]) 49 [1,2,3]) 111 [255]) [dpi,theme,color,opaque_]),
    -- The byte behind a shorter name is padding, and so is the byte behind a shorter value.
    ("a name that is one byte shorter",
      shows (patch b 14 (n 2 6)) [("Xft/DP",7,.integer 147456),theme,color,opaque_]),
    ("a value that is one byte shorter",
      shows (patch b 104 (n 4 2)) [dpi,theme,color,("s",2,.string ⟨#[0xFF,0]⟩)]),
    ("a value that needs no padding",
      shows (patch b 104 (n 4 4)) [dpi,theme,color,("s",2,.string ⟨#[0xFF,0,1,0]⟩)]),
    ("an empty value",
      shows (patch (b.extract 0 108) 104 (n 4 0)) [dpi,theme,color,("s",2,.string .empty)]),
    ("the lowest integer",
      shows (patch b 28 (n 4 0x80000000)) [("Xft/DPI",7,.integer (-2147483648)),theme,color,opaque_]),
    ("minus one",shows (patch b 28 [255,255,255,255]) [("Xft/DPI",7,.integer (-1)),theme,color,opaque_]),
    ("the highest serial numbers",
      shows (patch (patch b 4 [255,255,255,255]) 24 [255,255,255,255])
        [("Xft/DPI",0xffffffff,.integer 147456),theme,color,opaque_] 0xffffffff),
    ("names that differ in the case of a letter",
      shows (patch b 96 [0x43]) [dpi,theme,color,("C",2,.string ⟨#[0xFF,0,1]⟩)]) ]

private def malformed (be : Bool) : List (String × Bool) :=
  let b := if be then big else little
  let n := num be
  let bad := fun (start : Nat) (xs : List UInt8) => denies (patch b start xs)
  -- Only the size of the property can refuse a count here.
  let many := {Limits.default with eventQueue := 0xffffffff}
  let early := fun (count : Nat) =>
    match decode many (patch b 8 (n 4 count)) with | .error (.malformed _ at_ _) => at_ ≤ 12 | _ => false
  [ ("byte order 2",bad 0 [2]),
    ("byte order 255",bad 0 [255]),
    ("the letters of the X11 setup as byte order",bad 0 [0x6C] && bad 0 [0x42]),
    ("the other byte order",!(decode Limits.default (patch b 0 [if be then 0 else 1])).isOk),
    ("one setting too few",bad 8 (n 4 3)),
    ("one setting too many",bad 8 (n 4 5)),
    ("no setting in a property that has four",bad 8 (n 4 0)),
    ("a setting in a property that has none",denies (patch (b.extract 0 12) 8 (n 4 1))),
    ("a count that no property of this size can have",early 7 && early 0xffffffff),
    -- 16 · 2²⁸ = 2³².
    ("a count whose size wraps",early (4 + 0x10000000)),
    ("tag 3",bad 12 [3]),
    ("tag 255",bad 12 [255]),
    ("tag 3 in the last setting",bad 92 [3]),
    ("an integer read as a string",bad 12 [1]),
    ("a color read as an integer",bad 72 [0]),
    ("an integer read as a color",bad 12 [2]),
    ("no name",bad 14 (n 2 0)),
    ("a name that takes a byte of the padding",bad 14 (n 2 8)),
    ("the longest name",bad 14 [255,255]),
    ("the length of a name in the other order",bad 14 ((n 2 7).reverse)),
    ("a name with a byte that is no UTF-8",bad 16 [0xFF]),
    ("a name that begins with a digit",bad 16 [0x31]),
    ("a name twice",bad 96 [0x63]),
    ("a value that takes five bytes",bad 104 (n 4 5)),
    ("a value that leaves four bytes",bad 104 (n 4 0)),
    ("a value whose padding wraps",!(decode Limits.default (patch b 104 (n 4 0xfffffffd))).isOk &&
      denies (patch b 104 (n 4 0xfffffffd)) {Limits.default with paragraphBytes := 0xffffffff}),
    ("the length of a value in the other order",
      denies (patch b 104 ((n 4 3).reverse)) {Limits.default with paragraphBytes := 0xffffffff}),
    ("one byte too many",denies (b.push 0)),
    ("four bytes too many",denies (b ++ ⟨#[0,0,0,0]⟩)),
    ("a second property behind it",denies (b ++ b)),
    ("every proper prefix",(List.range 112).all fun i => denies (b.extract 0 i)) ]

/-! ## Limits -/

private def limits (be : Bool) : List (String × Bool) :=
  let b := if be then big else little
  let d := Limits.default
  let all := [dpi,theme,color,opaque_]
  -- The longest name has 13 bytes and the longest value has 12. With 16 bytes the value is longer.
  let long := patch (b.extract 0 72 ++ ⟨#[0x21,0x21,0x21,0x21]⟩) 56 (num be 4 16) |> (patch · 8 (num be 4 2))
  let longer := ("Net/ThemeName",0x0A0B0C0D,Value.string "Adwaita-dark!!!!".toUTF8)
  [ ("exactly the bytes",shows b all (lim := {d with displayReply := 112})),
    ("one byte above the limit",limited b {d with displayReply := 111} .displayReply 112 111),
    ("exactly the settings",shows b all (lim := {d with eventQueue := 4})),
    ("one setting above the limit",limited b {d with eventQueue := 3} .eventQueue 4 3),
    ("exactly the longest name",shows b all (lim := {d with paragraphBytes := 13})),
    ("a name one byte above the limit",limited b {d with paragraphBytes := 12} .paragraphBytes 13 12),
    ("exactly the longest value",shows long [dpi,longer] (lim := {d with paragraphBytes := 16})),
    ("a value one byte above the limit",limited long {d with paragraphBytes := 15} .paragraphBytes 16 15) ]

/-! ## Names and preferences -/

/-- A property with these settings, each with its tag and the bytes behind the serial of the change. -/
private def property (be : Bool) (rows : List (ByteArray × UInt8 × List UInt8)) : ByteArray := Id.run do
  let n := fun (size v : Nat) => (⟨(num be size v).toArray⟩ : ByteArray)
  let fill := fun (b : ByteArray) => b ++ ⟨Array.replicate ((4 - b.size % 4) % 4) 0⟩
  let mut b : ByteArray := ⟨#[if be then 1 else 0,0,0,0]⟩ ++ n 4 1 ++ n 4 rows.length
  for (name,tag,value) in rows do
    b := b ++ ⟨#[tag,0]⟩ ++ n 2 name.size ++ fill name ++ n 4 1 ++ fill ⟨value.toArray⟩
  return b

private def names (_ : Unit) : List (String × Bool) :=
  let takes := fun (name : ByteArray) => (decode Limits.default (property false [(name,0,[0,0,0,0])])).isOk
  let good := ["a","Z","_","a9","_9","a/b","A/_/z_0","Net/ThemeName","aa/b1/c2"]
  let bad := ["","/","/a","a/","a//b","9","a/9","9a","a-b","a b"," a","a.b","a:b","a\x00","a\x00b","é","aé",
    "@","[","`","{","a\n","a\\b"]
  -- A lone byte, a cut sequence, an overlong slash, a surrogate, and a letter above the highest one.
  let bytes : List (Array UInt8) := [#[0x61,0xFF],#[0x61,0xE2,0x82],#[0x61,0xC0,0xAF,0x61],
    #[0x61,0xED,0xA0,0x80],#[0x61,0xF4,0x90,0x80,0x80]]
  good.map (fun s => (s!"the name {repr s} is accepted",takes s.toUTF8)) ++
  bad.map (fun s => (s!"the name {repr s} is refused",!takes s.toUTF8)) ++
  bytes.map (fun a => (s!"the name {repr a} is refused",!takes ⟨a⟩))

/-- What the settings mean. `none` stands for a refusal. -/
private def preferences (be : Bool) : List (String × Bool) := Id.run do
  let int := fun (name : String) (v : Nat) => (name.toUTF8,(0 : UInt8),num be 4 v)
  let str := fun (name : String) (v : ByteArray) => (name.toUTF8,(1 : UInt8),num be 4 v.size ++ v.toList)
  let rgb := fun (name : String) => (name.toUTF8,(2 : UInt8),[0,0,0,0,0,0,0,0])
  let motion := "Gtk/EnableAnimations"
  let xft := "Xft/DPI"
  let plain := "Gdk/UnscaledDPI"
  let factor := "Gdk/WindowScalingFactor"
  let name := "Net/ThemeName"
  let minus := fun n => 0xffffffff - (n - 1)
  let scale := fun (q : Rat) => some ({textScale := some q} : Preferences)
  let look := fun (s : String) (dark high : Option Bool) =>
    (s!"theme {s}",[str name s.toUTF8],some ({dark,highContrast := high} : Preferences))
  let cases : List (String × List (ByteArray × UInt8 × List UInt8) × Option Preferences) := [
    ("nothing",[],some {}),
    ("a setting that nobody knows",[int "Foo/Bar" 7],some {}),
    ("no animations",[int motion 0],some {reduceMotion := some true}),
    ("animations",[int motion 1],some {reduceMotion := some false}),
    ("a flag of 2",[int motion 2],none),
    ("a flag of −1",[int motion (minus 1)],none),
    ("a flag that is a string",[str motion "1".toUTF8],none),
    ("96 dots",[int xft 98304],scale 1),
    ("144 dots",[int xft 147456],scale (3/2)),
    ("the smallest resolution",[int xft 1],scale (1/98304)),
    ("resolution 0",[int xft 0],none),
    ("resolution −1 is the default",[int xft (minus 1)],some {}),
    ("resolution −2",[int xft (minus 2)],none),
    ("a resolution that is a color",[rgb xft],none),
    ("the windows are twice as large",[int xft 294912,int factor 2],scale (3/2)),
    ("factor 0",[int xft 294912,int factor 0],none),
    ("factor −1",[int xft 294912,int factor (minus 1)],none),
    ("factor 0 without a resolution",[int factor 0],some {}),
    ("the plain resolution comes first",[int xft 294912,int factor 2,int plain 122880],scale (5/4)),
    ("nobody asks for the other one then",[int xft 0,int factor 0,int plain 122880],scale (5/4)),
    ("plain resolution −1",[int xft 294912,int plain (minus 1)],some {}),
    ("plain resolution 0",[int xft 294912,int plain 0],none),
    look "Adwaita" (some false) none,look "Adwaita-dark" (some true) none,look "Foo" none none,
    look "Foo-light" (some false) none,look "Foo-DARK" (some true) none,look "" none none,
    look "dark" none none,
    look "HighContrast" (some false) (some true),look "HighContrastInverse" (some true) (some true),
    look "HighContrast-dark" (some true) (some true),
    ("a theme that is no UTF-8",[str name ⟨#[0x61,0xFF]⟩],none),
    ("a theme with a zero",[str name ⟨#[0x61,0]⟩],none),
    ("a theme that is a number",[int name 1],none),
    ("an unknown string that is no UTF-8",[str "Foo" ⟨#[0xFF]⟩,int motion 0],
      some {reduceMotion := some true}),
    ("all of them",[str name "X-dark".toUTF8,int motion 0,int xft 196608],
      some ⟨some true,none,some true,some 2⟩)]
  return cases.map fun (label,rows,expected) =>
    (label,match decode Limits.default (property be rows) with
      | .error _ => false
      | .ok s => match s.preferences,expected with
        | .ok p,some q => p == q
        | .error _,none => true
        | _,_ => false)

/-- All of it. `Tests.X11.XSettings` runs this suite with its own checks. -/
def suite : Suite where
  name := "x11.xsettings-reader"
  run := do
    let mut n := 0
    for be in [false,true] do
      let order := if be then "big" else "little"
      n := n + (← report s!"XSETTINGS {order}" (valid be))
      n := n + (← report s!"XSETTINGS {order}, malformed" (malformed be))
      n := n + (← report s!"XSETTINGS {order}, limits" (limits be))
      n := n + (← report s!"XSETTINGS {order}, preferences" (preferences be))
    return n + (← report "XSETTINGS names" (names ()))

end Tests.X11.XSettingsReader
