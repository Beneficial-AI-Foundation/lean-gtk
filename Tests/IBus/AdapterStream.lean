import Tests.IBus.WireStream

/-! # From the bytes of the daemon to the right field (review/PLAN.md §8, Plan.md §4.6 H-10, §4.9 X-6, §4.10 B-6)

The window of `Tests.IBus.WireStream` has two fields. The field changes, the window closes or a limit is met
while a message is on its way. A text then reaches the field that its context belongs to, or none.
-/

namespace Tests.IBus.AdapterStream
open LeanGtk LeanGtk.X11 Tests.IBus.WireBytes Tests.IBus.WireStream
open WindowRoster (Owner)

private abbrev Got := WireStream.Got

/-- Writes all calls. Tells member and path of each, and the serial of the last one. -/
private def calls (s : S) : Option (S × List (String × String) × Nat) := do
  let (b,start) ← s.write?
  let mut pos := start
  let mut out := []
  let mut serial := 0
  for _ in [:8] do
    if pos == b.size then return (← flush s,out,serial)
    let .done m next ← (DBus.Wire.Message.scan lim b pos).toOption | none
    out := out ++ [(← DBus.Export.text m 3,← DBus.Export.text m 1)]
    serial := m.serial.toNat
    pos := next
  none

private def tab (m : Machine) (o : Owner) : Option Machine :=
  dispatch m (.native o (.key {down := true,physical := 23,logical := .tab}))

private def context (n : Nat) : String := s!"/org/freedesktop/IBus/InputContext_{n}"

/-- The other field gets the focus. The old context is told so and is destroyed. A new one is asked for, and
the number is the serial of this call. -/
private def leave (s : S) (m : Machine) (o : Owner) (old : Nat) : Option (S × Machine × Nat) := do
  let m ← tab m o
  let s := (s.sync m.state).step 1 .pump
  let (s,sent,call) ← calls s
  guard (sent == [("FocusOut",context old),("Destroy",context old),("CreateInputContext","/org/freedesktop/IBus")])
  return (s,m,call)

/-- The answer with the new context, and the client tells it what it can do. -/
private def enter (s : S) (call new : Nat) : Option S := do
  let s := read s (toUs (answer call "o" [text (context new)])).bytes
  let s ← reply s "SetCapabilities" "" []
  reply s "FocusIn" "" []

private def commitTo (n : Nat) (s : String) : ByteArray := (commit s (context n)).bytes

/-- The bytes lead to these events, and the two fields then have these texts. -/
private def gives (s : S) (m : Machine) (b : ByteArray) (events : List Got) (fields : String × String)
    (lives := true) : Bool :=
  match deliver (read s b) m with
  | some (s,m,got) => got == events && m.state.model == fields && s.retired != lives
  | none => false

/-- Runs that should end in `some true`. -/
private def runs (xs : List (String × Option Bool)) : List (String × Bool) :=
  xs.map fun (name,ok) => (name,ok == some true)

private def fields (s : S) (m : Machine) (o : Owner) : List (String × Bool) := runs [
  ("the other field gets the text of its own context",do
    let (t,m,call) ← leave s m o 7
    -- Nothing counts before the new context is there.
    guard (gives t m (commitTo 7 "old" ++ commitTo 8 "early") [] ("",""))
    let t ← enter t call 8
    return gives t m (commitTo 7 "old" ++ commitTo 8 "é") [.text (.commit "é")] ("","é")),
  ("back to the first field, and the old context is dead",do
    let (t,m,call) ← leave s m o 7
    let t ← enter t call 8
    let (t,m,call) ← leave t m o 8
    let t ← enter t call 9
    return gives t m (commitTo 7 "no" ++ commitTo 8 "no" ++ commitTo 9 "é") [.text (.commit "é")] ("é","")),
  ("a malformed text for the old context",do
    let (t,m,call) ← leave s m o 7
    let t ← enter t call 8
    let bad := fun n => (signal "CommitText" "v" [ibusText "é" [mark 1 1 0 2]] (context n)).bytes
    return gives t m (bad 7 ++ commitTo 8 "é") [.text (.commit "é")] ("","é") &&
      gives t m (bad 8 ++ commitTo 8 "é") [] ("","") false),
  ("back before the new context was there",do
    let (t,m,call) ← leave s m o 7
    let m ← tab m o
    let t := (t.sync m.state).step 1 .pump
    guard t.write?.isNone
    -- The context for the second field comes too late. It is destroyed, and another one is asked for.
    let t := read t (toUs (answer call "o" [text (context 8)])).bytes
    let (t,sent,call) ← calls t
    guard (sent == [("Destroy",context 8),("CreateInputContext","/org/freedesktop/IBus")])
    let t ← enter t call 9
    return gives t m (commitTo 8 "no" ++ commitTo 9 "é") [.text (.commit "é")] ("é","")),
  ("a context number never comes again",do
    let (t,_,call) ← leave s m o 7
    let over := fun n => (read t (toUs (answer call "o" [text (context n)])).bytes).retired
    return over 7 && over 6 && !over 8 && !over 100),
  ("a text that waits while the field changes",do
    let t := read s (commitTo 7 "é")
    guard t.delivering
    let m ← tab m o
    let (t,none) := t.drain (ρ := Unit) m.state | none
    guard (!t.delivering && !t.retired)
    let m ← tab m o
    let (t,m,got) ← deliver t m
    return got.isEmpty && m.state.model == ("","") && !t.retired),
  -- What waits is gone at once, and the connection goes on without a drain.
  ("the field changes, and the next bytes come",do
    let (t,m,call) ← leave (read s (commitTo 7 "no")) m o 7
    let t ← enter t call 8
    return gives t m (commitTo 8 "é") [.text (.commit "é")] ("","é")),
  ("a second message waits while the field changes",do
    let t := read s (commitTo 7 "é" ++ commitTo 7 "no")
    let (t,some (.native _ (.text (.commit "é")))) := t.drain (ρ := Unit) m.state | none
    let m ← tab m o
    let (_,m,got) ← deliver t m
    return got.isEmpty && m.state.model == ("",""))]

private def windows (s : S) (m : Machine) (o : Owner) : List (String × Bool) := runs [
  ("a window that is closed while a text waits",do
    let t := read s (commitTo 7 "é")
    guard t.delivering
    let gone ← close m o
    let (t,none) := t.drain (ρ := Unit) gone.state | none
    let (_,none) := t.drain (ρ := Unit) gone.state | none
    -- The same without the close.
    return !t.delivering && gives s m (commitTo 7 "é") [.text (.commit "é")] ("é","")),
  ("a window that is closed while a key comes back",do
    let (t,n) ← held s m o
    let t := read t (toUs (answer n "b" [.u32 0])).bytes
    guard t.delivering
    let gone ← close m o
    let (t,none) := t.drain (ρ := Unit) gone.state | none
    return !t.blocked),
  ("a key that is held is given up after its window is gone",do
    let (t,_) ← held s m o
    let gone ← close m o
    let t := (t.sync gone.state).step 1 .pump
    guard (t.delivering && !t.retired)
    let (t,none) := t.drain (ρ := Unit) gone.state | none
    -- Else nothing is read any more until another window has the focus.
    return !t.delivering && !t.retired && t.readLimit > 0),
  ("another window with the same place",do
    let t := (read s (commitTo 7 "é")).observe {o with birth := o.birth+1} (.window (.focus true))
    let (t,none) := t.drain (ρ := Unit) m.state | none
    return !t.delivering),
  ("the window loses the focus and gets it back while a text waits",do
    let t := (read s (commitTo 7 "é")).observe o (.window (.focus false))
    let t := t.observe o (.window (.focus true))
    let (t,m,got) ← deliver t m
    return got.isEmpty && m.state.model == ("","") && !t.retired)]

/-- The first field holds ten bytes. Sixteen are allowed. -/
private def limits (s : S) (m : Machine) (o : Owner) : List (String × Bool) := runs [
  ("a commit that just fits, and one that does not",do
    let (s,m,_) ← deliver (read s (commitTo 7 "0123456789")) m
    guard (m.state.model == ("0123456789",""))
    return gives s m (commitTo 7 "abcdef") [.text (.commit "abcdef")] ("0123456789abcdef","") &&
      gives s m (commitTo 7 "abcdefg" ++ commitTo 7 "x") [] ("0123456789","") false),
  ("a full field and a held key",do
    let (s,m,_) ← deliver (read s (commitTo 7 "0123456789")) m
    let (t,n) ← held s m o
    -- The engine used the key for a text, so the key itself does not come back.
    let (t,m,got) ← deliver (read t (commitTo 7 "abcdefg")) m
    guard (got.isEmpty && t.retired && !t.blocked)
    return gives t m (toUs (answer n "b" [.u32 0])).bytes [] ("0123456789","") false),
  ("line ends",some (gives s m (commitTo 7 "a\nb\r\nc") [.text (.commit "a b c")] ("a b c","")))]

private def keys (s : S) (m : Machine) (o : Owner) : List (String × Bool) :=
  let forward := fun (symbol state : Nat) => (signal "ForwardKeyEvent" "uuu" [.u32 symbol,.u32 38,.u32 state]).bytes
  let after := commitTo 7 "é"
  let types := fun (state : Nat) => gives s m (forward 0x62 state ++ after)
    [.text (.commit "b"),.text (.commit "é")] ("bé","")
  let silent := fun (symbol state : Nat) => gives s m (forward symbol state ++ after) [.text (.commit "é")] ("é","")
  runs [
    -- Nothing, Shift, Caps Lock, Num Lock.
    ("a key of the engine that types",some ([0,1,2,16].all types)),
    -- Ctrl, Alt, Super as modifier 4, then Super, Hyper and Meta of IBus.
    ("a key of the engine with a modifier",some ([4,8,64,2^26,2^27,2^28].all (silent 0x62))),
    ("a release",some (silent 0x62 (2^30))),
    ("Return, Tab, an arrow and no symbol",some ([0xFF0D,0xFF09,0xFF51,0].all (silent · 0))),
    ("a key at its deadline",do
      let (t,n) ← held s m o
      let early := t.step 11 .pump
      guard (early.blocked && !early.delivering && !early.retired && t.wakeAt == some 12)
      let (t,m,got) ← deliver (early.step 12 .pump) m
      guard (got == [.key true,.text (.commit "A")] && t.retired)
      return gives t m ((toUs (answer n "b" [.u32 0])).bytes ++ after) [] ("A","") false),
    ("the field changes between a key and its character",do
      let (t,n) ← held s m o
      let t := read t (toUs (answer n "b" [.u32 0])).bytes
      let (t,some (.native _ (.key k))) := t.drain (ρ := Unit) m.state | none
      guard (t.delivering && k.down)
      let other ← tab m o
      let (_,none) := t.drain (ρ := Unit) other.state | none
      let (_,some (.native _ (.text (.commit "A")))) := t.drain (ρ := Unit) m.state | none
      return true),
    ("the field changes while a key is held",do
      let (t,n) ← held s m o
      let other ← tab m o
      let t := t.sync other.state
      guard !t.blocked
      let (_,m,got) ← deliver (read t (toUs (answer n "b" [.u32 0])).bytes) other
      return got.isEmpty && m.state.model == ("",""))]

/-- All of it. `Tests.IBus.Adapter` runs this suite with its own checks. -/
def suite : Suite where
  name := "ibus.adapter-stream"
  run := do
    let some (m,o) ← WireStream.windows | return ← expect "IBus window" false
    let some s := ready m o | return ← expect "IBus connection" false
    let mut n ← report "IBus change of field" (fields s m o)
    n := n + (← report "IBus window" (windows s m o))
    n := n + (← report "IBus full field" (limits s m o))
    return n + (← report "IBus key" (keys s m o))

end Tests.IBus.AdapterStream
