import LeanGtk.Backend.X11.InputMethod
import LeanGtk.View.Builder
import LeanGtk.View.Primitives
import Tests.IBus.WireBytes

/-! # IBus messages through the connection to a field (review/PLAN.md §8, Plan.md §4.6 H-10, §4.9 X-6, §4.10)

A scripted bus and daemon send the bytes of `Tests.IBus.WireBytes` to the input method of the X11 host. Each
run ends in a real window with two text fields. The rules follow `docs/readers-ibus.md`: a foreign message
changes nothing, a malformed one ends the service, and a held key then comes back exactly once.

The rest of the namespace is used by `Tests.IBus.AdapterReader` too.
-/

namespace Tests.IBus.WireStream
open LeanGtk LeanGtk.X11 LeanGtk.X11.InputMethod Tests.IBus.WireBytes
open WindowRoster (Owner)

/-- 16 bytes fit into a paragraph. -/
def lim : Limits := {Limits.default with paragraphBytes := 16}
/-- The input method. -/
abbrev S := InputMethod.State lim
private abbrev Msg := Sum String String
/-- The windows of the application. -/
abbrev Machine := Windows.Machine (String × String) Msg Empty Unit lim
private abbrev Event := Windows.Input Msg Unit

private def app : Program (String × String) Msg Empty Unit where
  init := (("",""),[])
  update msg m := match msg with
    | .inl value => ((value,m.2),[])
    | .inr value => ((m.1,value),[])
  scene m := Window "two fields" (VStack do
    TextField "First" ⟨m.1,.inl⟩
    TextField "Second" ⟨m.2,.inr⟩)

/-- One event for the application, which must take it. -/
def dispatch (m : Machine) (e : Windows.Input Msg Unit) : Option Machine := do
  let (m,out) ← (Windows.step app m e).toOption
  guard (!m.busy && out.errors.isEmpty)
  return m

/-- The user closes the window. -/
def close (m : Machine) (o : Owner) : Option Machine := do
  let (m,_) ← (Windows.step app m (.native o (.window .closeRequested))).toOption
  return m

/-! ## The bus -/

/-- Writes everything that waits. -/
def flush (s : S) : Option S := do
  let (bytes,offset) ← s.write?
  let done := s.step 1 (.written (bytes.size-offset))
  guard (!done.retired && done.write?.isNone)
  return done

/-- The serial of the waiting call, which must be this one. -/
def request (s : S) (member : String) : Option Nat := do
  let (b,0) ← s.write? | none
  let m ← (DBus.Wire.Message.decode lim b).toOption
  guard (DBus.Export.text m 3 == some member)
  return m.serial.toNat

/-- An answer that the bus sends to us, `:1.4`. -/
def toUs (m : WireBytes.Msg) : WireBytes.Msg := {m with fields := m.fields ++ [(6,"s",text ":1.4")]}

/-- Reads bytes at time 1. -/
def read (s : S) (b : ByteArray) : S := s.step 1 (.read b)

/-- Answers the waiting call. -/
def reply (s : S) (member sig : String) (body : List T) (sender := peer) (big := false) : Option S := do
  let n ← request s member
  let next := read (← flush s) ((toUs (answer n sig body sender)).bytes big)
  guard !next.retired
  return next

private def bus : String := "org.freedesktop.DBus"

/-- Registered on the bus, with the daemon found and its signals subscribed. No field has the focus. -/
def online (big := false) : Option S := do
  let s ← (start lim ⟨.path "/tmp/ibus".toUTF8,none⟩ "tests" 1000 0 10).toOption
  let s ← flush (read (← flush s) "OK 0123456789abcdef0123456789abcdef\r\n".toUTF8)
  let s := read s ((toUs (answer 1 "s" [text ":1.4"] bus)).bytes big)
  let s ← reply s "AddMatch" "" [] bus big
  let mut s ← reply s "GetNameOwner" "s" [text peer] bus big
  for _ in [:6] do s ← reply s "AddMatch" "" [] bus big
  return s

/-- A context for the field that has the focus now. -/
def settle (s : S) (path := place) (big := false) : Option S := do
  let s ← reply s "CreateInputContext" "o" [text path] peer big
  let s ← reply s "SetCapabilities" "" [] peer big
  reply s "FocusIn" "" [] peer big

/-- The window has the native focus, and the context 7 is there. -/
def ready (m : Machine) (o : Owner) (big := false) : Option S := do
  let s := ((← online big).observe o (.window (.focus true))).sync m.state
  settle (s.step 1 .pump) place big

/-- "A" with Shift, or its release. -/
def key (o : Owner) (down := true) : Option InputMethod.Key := do
  let bytes : ByteArray := ⟨#[if down then 2 else 3,38,3,0,10,0,0,0,1,0,0,0,22,0,0,0] ++
    Array.replicate 12 0 ++ #[1,0,1,0]⟩
  let e ← (X11.Wire.ServerEvent.decode lim bytes).toOption
  let k ← Keymap.create 38 40 2 #[97,65,0xff09,0,0xff20,0] 0 {}
  let h : Ids.Handle := ⟨22,.window,2⟩
  capture lim o {window := h,keymap := some k} (.window h 3 e)

/-- The key is with the engine, and its call was written. The number is the serial of the call. -/
def held (s : S) (m : Machine) (o : Owner) : Option (S × Nat) := do
  let (s,.held) := s.filter m.state 2 (← key o) | none
  let n ← request s "ProcessKeyEvent"
  return (← flush s,n)

/-! ## The window -/

/-- What reached the application: a native key, or an event of text. -/
inductive Got where
  | key (down : Bool)
  | text (e : TextEvent)
  deriving DecidableEq

/-- Everything that waits goes to the window, and then the rest of the input is read. -/
def deliver (s : S) (m : Machine) : Option (S × Machine × List Got) := do
  let mut s := s
  let mut m := m
  let mut got := []
  for _ in [:40] do
    if s.delivering then
      let (next,out) := s.drain (ρ := Unit) m.state
      s := next
      match out with
      | some (.native o (.key k)) => got := got ++ [.key k.down]; m ← dispatch m (.native o (.key k))
      | some (.native o (.text e)) => got := got ++ [.text e]; m ← dispatch m (.native o (.text e))
      | some _ => none
      | none => pure ()
    else if s.immediate 1 then s := s.step 1 .pump
    else return (s,m,got)
  none

/-- The bytes lead to these events, and the first field then has this text. The service lives or not. -/
def leads (s : S) (m : Machine) (b : ByteArray) (events : List Got) (first : String) (lives := true) : Bool :=
  match deliver (read s b) m with
  | some (s,m,got) => got == events && m.state.model.1 == first && s.retired != lives &&
      s.diagnostic.isSome != lives
  | none => false

/-- `CommitText`. -/
def commit (s : String) (path := place) : WireBytes.Msg := signal "CommitText" "v" [ibusText s] path
/-- `UpdatePreeditText`. -/
def update (s : String) (cursor : Nat) : WireBytes.Msg :=
  signal "UpdatePreeditText" "vub" [ibusText s,.u32 cursor,.u32 1]

/-! ## Runs -/

private def cuts (s : S) (m : Machine) : List (String × Bool) :=
  let é := (commit "é").bytes
  let done : List Got := [.text (.commit "é")]
  let quiet := fun (x : S) => !x.retired && !x.delivering && x.diagnostic.isNone && x.write?.isNone
  [ ("the message written out",leads s m commitLittle done "é"),
    ("each cut into two reads",[false,true].all fun big =>
      let b := (commit "é").bytes big
      (List.range (b.size-1)).all fun i =>
        let x := read s (b.extract 0 (i+1))
        quiet x && leads x m (b.extract (i+1) b.size) done "é"),
    ("one byte at a time",Id.run do
      let mut x := s
      for i in [:é.size-1] do
        x := read x (é.extract i (i+1))
        if !quiet x then return false
      return leads x m (é.extract (é.size-1) é.size) done "é"),
    ("two messages in one read",leads s m (é ++ (commit "x").bytes true) (done ++ [.text (.commit "x")]) "éx"),
    ("a message and a part of the next one",
      let b := é ++ (commit "x").bytes
      match deliver (read s (b.extract 0 (é.size+100))) m with
      | some (x,n,got) => got == done && quiet x && leads x n (b.extract (é.size+100) b.size) [.text (.commit "x")] "éx"
      | none => false),
    ("a composition, and its text",
      leads s m ((update "𝄞e\u0301" 3).bytes ++ (commit "é").bytes)
        [.text (.preedit "𝄞e\u0301" 3),.text (.commit "é")] "é"),
    ("hide without a composition",leads s m (signal "HidePreeditText" "" []).bytes [] ""),
    ("hide and show",leads s m ((update "ab" 1).bytes ++ (signal "HidePreeditText" "" []).bytes ++
      (signal "ShowPreeditText" "" []).bytes) [.text (.preedit "ab" 1),.text .cancel,.text (.preedit "ab" 1)] ""),
    ("the end of the stream in a message",
      let x := ((read s (é.extract 0 100)).step 1 .eof).step 1 .pump
      x.retired && leads x m é [] "" false) ]

/-- What nobody asked for changes nothing, and the next message is heard. -/
private def foreign (s : S) (m : Machine) : List (String × Bool) :=
  let wrong := ibusText "a" [mark 1 1 0 9]
  let next := (commit "é").bytes
  let inert := fun (m_ : WireBytes.Msg) => leads s m (m_.bytes ++ next) [.text (.commit "é")] "é"
  [ ("another context",inert (commit "no" (place ++ "0")) &&
      inert (signal "CommitText" "v" [wrong] (path := place ++ "0"))),
    ("another sender",inert (signal "CommitText" "v" [ibusText "no"] (sender := ":1.43")) &&
      inert (signal "CommitText" "v" [wrong] (sender := ":1.43"))),
    ("another interface",inert (signal "CommitText" "v" [ibusText "no"] (via := interface ++ "2"))),
    ("another member",inert (signal "DeleteSurroundingText" "iu" [.u32 1,.u32 1])),
    ("an answer that nobody waits for",inert (toUs (answer 99 "b" [.u32 1]))) ]

/-- A malformed message ends the service. Nothing of it reaches the field, and what follows is not read. -/
private def malformed (s : S) (m : Machine) (o : Owner) : List (String × Bool) :=
  let next := (commit "é").bytes
  let ends := fun (b : ByteArray) => leads s m (b ++ next) [] "" false
  let same := fun (good bad : WireBytes.Msg) (events : List Got) (first : String) =>
    leads s m good.bytes events first && ends bad.bytes && ends (bad.bytes true)
  let cases : List (String × Bool) := [
    ("a cursor behind the text",same (update "é" 1) (update "é" 2) [.text (.preedit "é" 1)] ""),
    ("a range behind the text",same (signal "CommitText" "v" [ibusText "é" [mark 1 1 0 1]])
      (signal "CommitText" "v" [ibusText "é" [mark 1 1 0 2]]) [.text (.commit "é")] "é"),
    ("an unknown mode",same (signal "UpdatePreeditTextWithMode" "vubu" [ibusText "é",.u32 1,.u32 1,.u32 1])
      (signal "UpdatePreeditTextWithMode" "vubu" [ibusText "é",.u32 1,.u32 1,.u32 2]) [.text (.preedit "é" 1)] ""),
    ("an unknown state of a key",same (signal "ForwardKeyEvent" "uuu" [.u32 0x62,.u32 48,.u32 0x1000])
      (signal "ForwardKeyEvent" "uuu" [.u32 0x62,.u32 48,.u32 0x2000]) [.text (.commit "b")] "b"),
    ("a string instead of a text",same (commit "é") (signal "CommitText" "v" [.var "s" (text "é")])
      [.text (.commit "é")] "é"),
    ("a text above the limit",same (commit "0123456789abcdef") (commit "0123456789abcdefg")
      [.text (.commit "0123456789abcdef")] "0123456789abcdef"),
    ("bytes that are no UTF-8",ends (signal "CommitText" "v" [rawText ⟨#[0xFF]⟩]).bytes),
    ("no message at all",ends (patch commitLittle 0 [0x6D])),
    ("padding that is not zero",ends (patch commitLittle 159 [1]))]
  let bad := (update "é" 2).bytes
  cases ++ [
    ("a composition is cancelled, and no text stays",
      leads s m ((update "ab" 1).bytes ++ bad ++ next) [.text (.preedit "ab" 1),.text .cancel] "" false),
    ("a text before it stays",leads s m (next ++ bad ++ next) [.text (.commit "é")] "é" false),
    ("a held key comes back once",Option.getD (do
      let (x,n) ← held s m o
      guard (x.blocked && !x.delivering)
      let late := (toUs (answer n "b" [.u32 0])).bytes
      -- Its answer comes too late, in the same read or in the next one.
      guard (leads x m (bad ++ late) [.key true,.text (.commit "A")] "A" false)
      let (x,m,got) ← deliver (read x bad) m
      return got == [.key true,.text (.commit "A")] && x.retired && !x.blocked &&
        leads x m (late ++ next) [] "A" false) false),
    ("a held key that already gave a text does not come back",Option.getD (do
      let (x,_) ← held s m o
      return leads x m (next ++ bad) [.text (.commit "é")] "é" false) false),
    ("a new connection hears the next message",Option.getD (do
      let (x,m,_) ← deliver (read s bad) m
      guard x.retired
      return leads (← ready m o) m next [.text (.commit "é")] "é") false) ]

/-! ## Answers -/

private def answers (s : S) (m : Machine) (o : Owner) : List (String × Bool) := Id.run do
  let some (x,n) := held s m o | return [("a held key",false)]
  let yes := fun (n : Nat) => toUs (answer n "b" [.u32 1])
  let no := fun (n : Nat) => toUs (answer n "b" [.u32 0])
  let back : List Got := [.key true,.text (.commit "A")]
  -- Nothing comes, and the right answer is still taken.
  let inert := fun (b : ByteArray) => (deliver (read x b) m).any fun (y,_,got) =>
    got.isEmpty && !y.retired && y.blocked && leads y m (no n).bytes back "A"
  return [
    ("the engine took the key",[false,true].all fun big => leads x m ((yes n).bytes big) [] ""),
    ("the engine left the key",[false,true].all fun big => leads x m ((no n).bytes big) back "A"),
    ("the answer cut into two reads",
      let b := (no n).bytes
      (List.range (b.size-1)).all fun i =>
        let y := read x (b.extract 0 (i+1))
        y.blocked && !y.delivering && !y.retired && leads y m (b.extract (i+1) b.size) back "A"),
    ("the same answer twice",
      leads x m ((no n).bytes ++ (no n).bytes ++ (commit "é").bytes) (back ++ [.text (.commit "é")]) "Aé" &&
      leads x m ((yes n).bytes ++ (no n).bytes) [] ""),
    ("the answer of an older call",inert (no (n-1)).bytes),
    ("the answer of a call that does not exist yet",inert (no (n+1)).bytes),
    ("the serial with the high byte first",inert (no (n * 0x1000000)).bytes),
    ("an answer of another connection",inert (toUs (answer n "b" [.u32 0] (sender := ":1.43"))).bytes),
    ("an answer to another connection",
      inert ({answer n "b" [.u32 0] with
        fields := (answer n "b" []).fields ++ [(6,"s",text ":1.5")]} : WireBytes.Msg).bytes),
    ("a signal with the serial of the call",inert (signal "Other" "" []).bytes),
    ("serial 0 is no message",leads x m (no 0).bytes back "A" false),
    ("a number instead of a truth value",leads x m (toUs (answer n "u" [.u32 1])).bytes back "A" false),
    ("an empty answer",leads x m (toUs (answer n "" [])).bytes back "A" false),
    ("a truth value of 2",leads x m (toUs (answer n "b" [.u32 2])).bytes back "A" false),
    ("an error",leads x m (toUs {answer n "" [] (kind := 3) with
      fields := (4,"s",text "org.freedesktop.DBus.Error.Failed") :: (answer n "" []).fields}).bytes back "A" false),
    -- The text comes before the answer. The key was used for it.
    ("a text, and the key is left",leads x m ((commit "é").bytes ++ (yes n).bytes) [.text (.commit "é")] "é") ]

/-- The answers that make a context. -/
private def contexts (m : Machine) (o : Owner) : List (String × Bool) := Id.run do
  let some s := online | return [("the start of a connection",false)]
  let s := ((s.observe o (.window (.focus true))).sync m.state).step 1 .pump
  let some n := request s "CreateInputContext" | return [("a context is asked for",false)]
  let some s := flush s | return [("the call is written",false)]
  let made := fun (m_ : WireBytes.Msg) =>
    let t := read s (toUs m_).bytes; !t.retired && (request t "SetCapabilities").isSome
  let over := fun (m_ : WireBytes.Msg) =>
    let t := read s (toUs m_).bytes; t.retired && t.diagnostic.isSome && !t.delivering
  let stem := "/org/freedesktop/IBus/InputContext_"
  let whole := (toUs (answer n "o" [text place])).bytes
  return [
    ("a context",made (answer n "o" [text place]) && made (answer n "o" [text (stem ++ "2147483647")])),
    ("a number that is none",["0","07","2147483648",""].all fun k => over (answer n "o" [text (stem ++ k)])),
    ("a string",over (answer n "s" [text place])),
    ("two paths",over (answer n "oo" [text place,text place])),
    ("somebody else",let t := read s (toUs (answer n "o" [text place] (sender := ":1.43"))).bytes
      !t.retired && t.write?.isNone && (request (read t whole) "SetCapabilities").isSome),
    ("each cut into two reads",(List.range (whole.size-1)).all fun i =>
      let t := read s (whole.extract 0 (i+1))
      !t.retired && t.write?.isNone && (request (read t (whole.extract (i+1) whole.size)) "SetCapabilities").isSome),
    -- The daemon must confirm what the client can do, before a text counts.
    ("a text before the client is set up",Option.getD (do
      let t := read s whole
      let k ← request t "SetCapabilities"
      let t ← flush t
      let (t,_,got) ← deliver (read t (commit "no").bytes) m
      guard (got.isEmpty && !t.retired)
      let t := read t (toUs (answer k "" [])).bytes
      let t ← reply t "FocusIn" "" []
      return leads t m (commit "é").bytes [.text (.commit "é")] "é") false),
    ("a value where none belongs",Option.getD (do
      let t := read s whole
      let k ← request t "SetCapabilities"
      return (read (← flush t) (toUs (answer k "b" [.u32 1])).bytes).retired) false) ]

/-- The windows with the focus in the first field, and the window. -/
def windows : IO (Option (Machine × Owner)) := do
  let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
  let .ok face := Face.parse lim bytes | return none
  let cfg : Runtime.Config Msg lim := {
    context := {fonts := .single face,constraints := .tight ⟨160,96⟩},target := {w := 160,h := 96}}
  return do
    let (m,_) ← (Windows.start app cfg).toOption
    let o ← m.state.roster.owners.head?
    let m ← dispatch m (.native o (.key {down := true,physical := 23,logical := .tab}))
    return (m,o)

/-- All of it. `Tests.IBus.Wire` runs this suite with its own checks. -/
def suite : Suite where
  name := "ibus.wire-stream"
  run := do
    let some (m,o) ← windows | return ← expect "IBus window" false
    let some s := ready m o | return ← expect "IBus connection" false
    let some b := ready m o true | return ← expect "IBus connection with the high byte first" false
    let mut n ← expect "IBus high byte first" (leads b m ((commit "é").bytes true) [.text (.commit "é")] "é")
    n := n + (← report "IBus stream" (cuts s m))
    n := n + (← report "IBus foreign" (foreign s m))
    n := n + (← report "IBus malformed" (malformed s m o))
    n := n + (← report "IBus answers" (answers s m o))
    return n + (← report "IBus contexts" (contexts m o))

end Tests.IBus.WireStream
