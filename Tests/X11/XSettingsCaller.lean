import LeanGtk.Backend.X11.Client
import Tests.X11.XSettingsReader

/-! # The client that reads XSETTINGS (review/PLAN.md §8, Plan.md §4.9–10)

A scripted X server and settings manager talk to `Client.State` in whole packets. The property is read
between two questions for the owner of the selection. These runs change the owner, the property or the
answer in between. The packets follow the X11 protocol (`GetProperty`, `GetSelectionOwner`,
`PropertyNotify`, `DestroyNotify`, `ClientMessage`), the rules follow `docs/readers-x11.md`: a value is
shown only after a clean second answer that names the same window, and a refused answer shows the defaults.
-/

namespace Tests.X11.XSettingsCaller
open LeanGtk LeanGtk.Bytes LeanGtk.X11 LeanGtk.X11.Wire
open Tests.X11.XSettingsReader (patch report)

private def lim := {Limits.default with eventQueue := 5,displayReply := 128}
private abbrev C := Client.State lim

private def screen : Setup.Screen :=
  ⟨42,44,0xffffff,0,0,320,240,100,80,1,1,53,0,false,24,
    #[⟨24,#[⟨53,4,8,256,0xff0000,0xff00,0xff⟩]⟩]⟩
private def info : Setup.Info :=
  ⟨1,256,15,0,{},65535,false,false,32,32,8,9,#[⟨24,32,32⟩],#[screen]⟩
private def atoms : Atoms.Cache lim where
  entries := [("MANAGER".toUTF8,80),("_XSETTINGS_S0".toUTF8,81),("_XSETTINGS_SETTINGS".toUTF8,82)]
  entryBound := by decide
  bytesBound := by decide

/-! ## The server -/

private def frame (a : Array UInt8) : ByteArray := ⟨a ++ Array.replicate (32-a.size) 0⟩

/-- The sequence number of the last request, which is the one that waits for an answer. -/
private def last (c : C) : UInt8 := (c.seq.next-1).toUInt8

private def owner (n id : UInt8) : ByteArray := frame #[1,0,n,0,0,0,0,0,id]
private def attributes (n : UInt8) : ByteArray :=
  frame #[1,0,n,0,3,0,0,0,53,0,0,0,1] ++ ⟨#[255,255,127,0,0,0,0,0,0,0,0,0]⟩
/-- `BadWindow` for a request with this opcode about this window. -/
private def badWindow (n op window : UInt8) : ByteArray := frame #[0,3,n,0,window,0,0,0,0,0,op]
/-- 44 bytes: serial 5, and Gtk/EnableAnimations with this value. -/
private def settings (serial motion : UInt8) : ByteArray :=
  ⟨#[0,0,0,0, serial,0,0,0, 1,0,0,0, 0,0,20,0]⟩ ++ "Gtk/EnableAnimations".toUTF8 ++ ⟨#[1,0,0,0, motion,0,0,0]⟩
/-- The property in format 8 with type 82, whole. -/
private def property (n : UInt8) (value : ByteArray) : ByteArray :=
  let fill := (4 - value.size % 4) % 4
  frame #[1,8,n,0, ((value.size+fill)/4).toUInt8,0,0,0, 82,0,0,0, 0,0,0,0, value.size.toUInt8,0,0,0] ++
    value ++ ⟨Array.replicate fill 0⟩
private def changed (n window : UInt8) (atom : UInt8 := 82) (deleted : UInt8 := 0) : ByteArray :=
  frame #[28,0,n,0, window,0,0,0, atom,0,0,0, 9,0,0,0, deleted]
private def destroyed (n window : UInt8) : ByteArray := frame #[17,0,n,0, window,0,0,0, window]
private def manager (n : UInt8) (selection : UInt8 := 81) : ByteArray :=
  frame #[161,32,n,0, 42,0,0,0, 80,0,0,0, 9,0,0,0, selection,0,0,0, 91]

/-! ## The client -/

/-- One packet that leads to nothing for the application. -/
private def feed (c : C) (b : ByteArray) : Option C := do
  let .ready t msg rest ← (c.receiveSettings (Reader.ofBytes b)).toOption | none
  guard (rest.atEnd && !t.closed && msg matches .ignored)
  return t

private def codes (b : ByteArray) : List UInt8 := Id.run do
  let mut p := 0
  let mut out := []
  for _ in [:b.size] do
    if p + 4 > b.size then break
    out := out ++ [b[p]!]
    p := p + 4 * (b[p+2]!.toNat + 256 * b[p+3]!.toNat)
  return out

/-- The next requests have these opcodes. -/
private def ask (c : C) (expected : List UInt8) : Option C := do
  let some (t,b) ← c.pollSettings.toOption | none
  guard (codes b == expected)
  return t

private def idle (c : C) : Bool := c.pollSettings matches .ok none

private def shown (c : C) : Option (Option UInt32 × XSettings.Preferences) :=
  c.settings.map fun s => (s.serial,s.preferences)
/-- The defaults: nothing was published, or it is gone. -/
private def plain (c : C) : Bool := shown c == some (none,({} : XSettings.Preferences))
private def motionless : XSettings.Preferences := {reduceMotion := some true}
private def moving : XSettings.Preferences := {reduceMotion := some false}

/-- Window 90 owns the selection. The property was not read yet. -/
private def watching : Option C := do
  let c ← (Client.start lim info).toOption
  let c := {c with settings := some (← (SettingsWatch.start info 0 atoms).toOption)}
  -- GetWindowAttributes. Then a new mask for the root, GrabServer, GetSelectionOwner.
  let c ← ask c [3]
  let c ← ask (← feed c (attributes (last c))) [2,36,23]
  let c ← ask (← feed c (owner (last c) 90)) [3]
  let c ← ask (← feed c (attributes (last c))) [2,37,23]
  let c ← feed c (owner (last c) 90)
  guard (plain c)
  return c

/-- `GetProperty` waits for its answer. -/
private def reading : Option C := do ask (← watching) [20]

/-- The answer to `GetProperty` is there. Nothing is shown, and the owner is asked again. -/
private def answered (c : C) (b : ByteArray) : Option C := do
  let before := shown c
  let c ← feed c b
  guard (shown c == before)
  let c ← ask c [23]
  guard (shown c == before)
  return c

/-- Serial 5 without animations is shown. -/
private def published : Option C := do
  let c ← reading
  let c ← answered c (property (last c) (settings 5 0))
  let c ← feed c (owner (last c) 90)
  guard (idle c && shown c == some (some 5,motionless))
  return c

/-- The property changed: it is read again. -/
private def rereading : Option C := do
  let c ← published
  ask (← feed c (changed (last c) 90)) [20]

/-- The next change is read and shown as the documents say. -/
private def recovers (c : C) : Bool := Option.isSome do
  let c ← ask (← feed c (changed (last c) 90)) [20]
  let c ← answered c (property (last c) (settings 9 1))
  let c ← feed c (owner (last c) 90)
  guard (idle c && shown c == some (some 9,moving))

/-! ## Runs -/

private def owners (_ : Unit) : List (String × Bool) :=
  let second := fun (f : C → Option Bool) => (do
    let c ← rereading
    f (← answered c (property (last c) (settings 6 1)))).getD false
  let next := fun (c : C) (id : UInt8) => feed c (owner (last c) id)
  [ ("the same owner: the value is shown",second fun c => do
      let c ← next c 90
      return idle c && shown c == some (some 6,moving) && recovers c),
    ("another owner: no value is shown, not even the older one",second fun c => do
      let c ← next c 91
      -- The old window gets its mask back, and the selection is asked for again.
      return plain c && (ask c [2,43]).isSome),
    ("no owner",second fun c => do return plain (← next c 0)),
    ("our own window as owner",second fun c => do return plain (← feed c (patch (owner (last c) 0) 8 [0,1]))),
    ("the owner is destroyed before the second answer",second fun c => do
      let c ← feed c (destroyed (last c) 90)
      guard (plain c)
      let c ← next c 90
      return plain c && (ask c [36,23]).isSome),
    ("another window is destroyed",second fun c => do
      let c ← next (← feed c (destroyed (last c) 91)) 90
      return shown c == some (some 6,moving)),
    ("the property changes again before the second answer",second fun c => do
      let c ← next (← feed c (changed (last c) 90)) 90
      guard (shown c == some (some 5,motionless))
      let c ← ask c [20]
      let c ← answered c (property (last c) (settings 7 1))
      return shown (← next c 90) == some (some 7,moving)),
    ("another property changes",second fun c => do
      let c ← next (← feed c (changed (last c) 90 83)) 90
      return idle c && shown c == some (some 6,moving)),
    ("the property of another window changes",second fun c => do
      let c ← next (← feed c (changed (last c) 91)) 90
      return idle c && shown c == some (some 6,moving)),
    ("the property is deleted before the second answer",second fun c => do
      let c ← feed c (changed (last c) 90 82 1)
      guard (plain c)
      let c ← next c 90
      return plain c && (ask c [20]).isSome),
    ("a new manager is announced before the second answer",second fun c => do
      let c ← next (← feed c (manager (last c))) 90
      return shown c == some (some 5,motionless) && (ask c [20]).isSome),
    ("a client sends the news with SendEvent, and the server sends the announcement itself",second fun c => do
      let n := last c
      let c ← feed c (patch (changed n 90) 0 [28+128])
      let c ← feed c (patch (destroyed n 90) 0 [17+128])
      let c ← next (← feed c (patch (manager n) 0 [33])) 90
      return idle c && shown c == some (some 6,moving)),
    ("the manager of another screen is announced",second fun c => do
      let c ← next (← feed c (manager (last c) 88)) 90
      return idle c && shown c == some (some 6,moving)) ]

private def reads (_ : Unit) : List (String × Bool) :=
  let whole := property 0 (settings 6 1)
  -- A complete answer to the read that must not be shown. The older value goes when the owner is confirmed.
  let refused := fun (edit : ByteArray → ByteArray) => (do
    let c ← rereading
    let c ← answered c (patch (edit whole) 2 [last c])
    let c ← feed c (owner (last c) 90)
    return idle c && plain c && recovers c).getD false
  let ends := fun (edit : ByteArray → ByteArray) => (do
    let c ← rereading
    return !(c.receiveSettings (Reader.ofBytes (patch (edit whole) 2 [last c]))).isOk).getD false
  let value := fun (f : ByteArray → ByteArray) (_ : ByteArray) => property 0 (f (settings 6 1))
  [ ("the accepted neighbour of all these",!refused id && !ends id),
    ("another type",refused (patch · 8 [83])),
    ("four bytes are left on the server",refused (patch · 12 [4])),
    ("format 32: eleven words",refused (fun b => patch (patch b 1 [32]) 16 [11])),
    ("format 16: 22 halves",refused (fun b => patch (patch b 1 [16]) 16 [22])),
    ("no such property",refused (fun _ => frame #[1,0,0,0])),
    ("an empty property",refused (value fun _ => .empty)),
    ("the other byte order",refused (value (patch · 0 [1]))),
    ("no byte order",refused (value (patch · 0 [2]))),
    ("one setting too many",refused (value (patch · 8 [2]))),
    ("an unknown tag",refused (value (patch · 12 [3]))),
    ("a name that begins with a digit",refused (value (patch · 16 [0x31]))),
    ("a byte too many",refused (value (·.push 0))),
    ("every proper prefix of the value",
      (List.range 44).all fun i => refused (value (·.extract 0 i))),
    ("an animation flag of 2",refused (value (patch · 40 [2]))),
    ("BadWindow for the read",(do
      let c ← rereading
      let c ← feed c (badWindow (last c) 20 90)
      return plain c && (ask c [36,23]).isSome).getD false),
    -- From here on the packet itself is wrong, and the connection ends.
    ("format 24",ends (patch · 1 [24])),
    ("one byte more than the packet has",ends (patch · 16 [45])),
    ("four bytes less than the packet has",ends (patch · 16 [40])),
    ("one word too few",ends (patch · 4 [10])),
    ("one word above the limit",ends (patch · 4 [25])),
    ("a sequence number that was not asked",(do
      let c ← rereading
      return [last c - 1,last c + 1].all fun n =>
        !(c.receiveSettings (Reader.ofBytes (patch whole 2 [n]))).isOk).getD false),
    ("the answer comes twice",(do
      let c ← rereading
      let b := patch whole 2 [last c]
      return !((← feed c b).receiveSettings (Reader.ofBytes b)).isOk).getD false) ]

private def pieces (_ : Unit) : List (String × Bool) :=
  let needs := fun (c : C) (b : ByteArray) => (List.range b.size).all fun i =>
    match c.receiveSettings (Reader.ofBytes (b.extract 0 i)) with
    | .ok (.need k) => k == if i < 8 then 8-i else b.size-i
    | _ => false
  [ ("each prefix of the property asks for the rest",(do
      let c ← rereading
      return needs c (property (last c) (settings 6 1))).getD false),
    ("each prefix of the second answer asks for the rest, and nothing is shown",(do
      let c ← rereading
      let c ← answered c (property (last c) (settings 6 1))
      let b := owner (last c) 90
      return (List.range 8).all (fun i => c.receiveSettings (Reader.ofBytes (b.extract 0 i)) matches .ok (.need _)) &&
        shown c == some (some 5,motionless) && shown (← feed c b) == some (some 6,moving)).getD false),
    ("a second packet in the same read is left alone",(do
      let c ← rereading
      let b := property (last c) (settings 6 1)
      let .ready t _ rest ← (c.receiveSettings (Reader.ofBytes (b ++ changed (last c) 90))).toOption | none
      let .ready u _ tail ← (t.receiveSettings rest).toOption | none
      -- The change is newer than the answer: it is read again after the second question.
      let u ← feed (← ask u [23]) (owner (last c + 1) 90)
      return rest.remaining == 32 && tail.atEnd && shown u == some (some 5,motionless) &&
        (ask u [20]).isSome).getD false),
    -- 24 words fit into the limit of 128 bytes: a header of 12 bytes and three settings of 28.
    ("a property as large as the request allows",(do
      let row := fun (name : String) (v : UInt8) =>
        (⟨#[0,0,16,0]⟩ : ByteArray) ++ name.toUTF8 ++ (⟨#[1,0,0,0, v,0,0,0]⟩ : ByteArray)
      let value := (⟨#[0,0,0,0, 8,0,0,0, 3,0,0,0]⟩ : ByteArray) ++ row "Abcdefghijklmnop" 1 ++
        row "Bbcdefghijklmnop" 2 ++ row "Cbcdefghijklmnop" 3
      let c ← rereading
      let b := property (last c) value
      let c ← answered c b
      return b.size == 128 && shown (← feed c (owner (last c) 90)) == some (some 8,({} : XSettings.Preferences))).getD false) ]

/-- All of it. `Tests.X11.XSettings` runs this suite with its own checks. -/
def suite : Suite where
  name := "x11.xsettings-caller"
  run := do
    let a ← report "XSETTINGS owner" (owners ())
    let b ← report "XSETTINGS answer" (reads ())
    let c ← report "XSETTINGS packets" (pieces ())
    return a+b+c

end Tests.X11.XSettingsCaller
