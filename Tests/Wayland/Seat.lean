import LeanGtk.Backend.Wayland.Seat
import Tests.Kit.Suite

/-! # Wayland seat wire transcripts (Plan.md §4.10 B-6) -/

namespace Tests.Wayland.Seat
open LeanGtk LeanGtk.Wayland LeanGtk.Wayland.Wire

private def lim := {Limits.default with side := 64,eventQueue := 12}

private def packet (e : Endian) (s : Schema) (args : List Arg) : Option Frame := do
  let b ← (Arguments.encode lim e s args).toOption
  (Frame.decode lim e b).toOption

private def decoded (e : Endian) (b : ByteArray) (s : Schema) (args : List Arg) :=
  (Arguments.decode lim e s b).toOption == some args

private structure Session where
  c : Client.State lim
  w : Client.Window
  o : LeanGtk.Wayland.Seat.Output lim

private def Session.step (t : Session) (f : Frame) (payload : Option ByteArray := none) (now : Nat := 0) :
    Option Session := do
  let ⟨c,.external _,#[]⟩ ← (t.c.receive f).toOption | none
  let o ← (t.o.state.receive c (fun _ => some t.w.surface) f payload now).toOption
  guard (o.deliveries.all (·.surface == t.w.surface))
  return ⟨{c with registry := o.registry},t.w,o⟩

private def Session.events (t : Session) := t.o.deliveries.toList.flatMap (·.events)

private def connect (e : Endian) : Option Session := do
  let (c,_) ← (Client.start lim e).toOption
  let mut catalog := c
  for (id,iface) in [(31,"wl_compositor"),(32,"xdg_wm_base"),(33,"wl_seat")] do
    let f ← packet e ⟨2,0,[.uint,.string false,.uint]⟩ [.uint id,.string (some iface),.uint 9]
    catalog := (← (catalog.receive f).toOption).state
  let sync ← packet e ⟨3,0,[.uint]⟩ [.uint 777]
  let ⟨c,.ready,_⟩ ← (catalog.receive sync).toOption | none
  let (c,w,_) ← (c.openWindow "Example" "demo").toOption
  let config ← packet e ⟨7,0,[.uint]⟩ [.uint 8]
  let ⟨c,.configured _,_⟩ ← (c.receive config).toOption | none
  let o ← (LeanGtk.Wayland.Seat.bindSeat c.registry).toOption
  let #[b] := o.requests | none
  guard (decoded e b ⟨2,0,[.uint,.dynamicId]⟩ [.uint 33,.dynamicId "wl_seat" 5 9])
  let t : Session := ⟨{c with registry := o.registry},w,o⟩
  let capabilities ← packet e ⟨9,0,[.uint]⟩ [.uint 7]
  let t ← t.step capabilities
  let #[p,k] := t.o.requests | none
  guard (decoded e p ⟨9,0,[.newId]⟩ [.newId 10] && decoded e k ⟨9,1,[.newId]⟩ [.newId 11])
  let t ← t.step capabilities
  guard (t.o.requests.isEmpty && t.events.isEmpty)
  return t

private def pointer (e : Endian) : Option Unit := do
  let t ← connect e
  let enter := fun id => packet e ⟨10,0,[.uint,.object false,.fixed,.fixed]⟩
    [.uint 6,.object id,.fixed 384,.fixed (-260)]
  guard (← t.step (← enter 7)).events.isEmpty
  let t ← t.step (← enter 6)
  let [⟨.pointer p,false⟩] := t.events | none
  guard (p.action == .enter && p.position.x.units == 96 && p.position.y.units == -65)
  let t ← t.step (← packet e ⟨10,2,[.uint,.fixed,.fixed]⟩
    [.uint 0xffffffff,.fixed 0x7fffffff,.fixed (-999999)])
  let [⟨.pointer motion,false⟩] := t.events | none
  guard (motion.position == ⟨64,-64⟩ && motion.gestureTimeMs == some 0xffffffff)
  let t ← t.step (← packet e ⟨10,4,[.uint,.uint,.fixed]⟩ [.uint 2,.uint 0,.fixed (-512)])
  let [⟨.scroll scroll,false⟩] := t.events | none
  guard (scroll.delta == ⟨0,-2⟩ && scroll.position == motion.position)
  let discrete ← packet e ⟨10,8,[.uint,.int]⟩ [.uint 0,.int (-1)]
  guard (← t.step discrete).events.isEmpty
  let press := fun b => packet e ⟨10,3,[.uint,.uint,.uint,.uint]⟩
    [.uint 7,.uint 3,.uint b,.uint 1]
  guard (← t.step (← press 0xffffffff)).events.isEmpty
  let t ← t.step (← press 0x110)
  let [⟨.pointer down,false⟩] := t.events | none
  guard (down.action == .down 1 && (← t.step (← press 0x110)).events.isEmpty)
  let t ← t.step (← packet e ⟨9,0,[.uint]⟩ [.uint 2])
  let [⟨.pointer cancel,true⟩,⟨.pointer leave,true⟩] := t.events | none
  let #[release] := t.o.requests | none
  guard (cancel.action == .up 1 && leave.action == .leave &&
    decoded e release ⟨10,1,[]⟩ [] && t.o.state.hover.isNone)
  let ⟨_,.none,_⟩ ← (t.c.receive (← press 0x110)).toOption | none
  let t ← t.step (← packet e ⟨9,0,[.uint]⟩ [.uint 3])
  let #[replace] := t.o.requests | none
  guard (decoded e replace ⟨9,0,[.newId]⟩ [.newId 12])

private def mapBytes := "xkb_keymap { xkb_keycodes { <AC01>=38; };
  xkb_types {}; xkb_compatibility {}; xkb_symbols { key <AC01> {[a,A]}; }; };".toUTF8.push 0

private def keyboard (e : Endian) : Option Unit := do
  let t ← connect e
  let header := fun size => packet e ⟨11,0,[.uint,.fd,.uint]⟩ [.uint 1,.fd 0,.uint size]
  let f ← header mapBytes.size.toUInt32
  guard ((t.o.state.keymapSize t.c.registry f).toOption == some mapBytes.size &&
    !(t.o.state.keymapSize t.c.registry (← header 262145)).isOk &&
    (t.step f).isNone && (t.step f (some (mapBytes.push 0))).isNone)
  let t ← t.step f (some mapBytes)
  let enter := fun b => packet e ⟨11,1,[.uint,.object false,.array]⟩ [.uint 5,.object 6,.array b]
  guard ((t.step (← enter ⟨#[1]⟩)).isNone &&
    (t.step (← enter ⟨Array.replicate 52 0⟩)).isNone)
  let key := fun value => packet e ⟨11,3,[.uint,.uint,.uint,.uint]⟩
    [.uint 77,.uint 8,.uint 30,.uint value]
  guard (← t.step (← key 1)).events.isEmpty
  let t ← t.step (← enter (e.write32 (.empty 4) 30).bytes)
  guard (t.events == [⟨.window (.focus true),false⟩] &&
    (← t.step (← key 1)).events.isEmpty && (t.step (← enter {})).isNone)
  let t ← t.step (← key 0)
  let t ← t.step (← packet e ⟨11,4,[.uint,.uint,.uint,.uint,.uint]⟩
    [.uint 10,.uint 1,.uint 0,.uint 0,.uint 0])
  let t ← t.step (← key 1)
  let [⟨.key k,false⟩,⟨.text (.commit "A"),false⟩] := t.events | none
  guard (k.logical == .character 'A' && k.down && k.modifiers.shift &&
    (← t.step (← key 1)).events.isEmpty)
  let leave ← packet e ⟨11,2,[.uint,.object false]⟩ [.uint 12,.object 6]
  let t ← t.step leave
  guard (t.events == [⟨.window (.focus false),false⟩] &&
    (← t.step (← key 0)).events.isEmpty && (t.step leave (some mapBytes)).isNone)
  let t ← t.step (← enter {})
  let stop ← (t.o.state.release t.c).toOption
  let #[p,k,s] := stop.requests | none
  guard (decoded e p ⟨10,1,[]⟩ [] && decoded e k ⟨11,0,[]⟩ [] &&
    decoded e s ⟨9,3,[]⟩ [] && (stop.registry.resolve stop.state.seat).isNone &&
    stop.deliveries.toList.flatMap (·.events) == [⟨.window (.focus false),false⟩])

private def heldBytes := "xkb_keymap { xkb_keycodes { <AC01>=38; <AC02>=39; <LFSH>=50; };
  xkb_types {}; xkb_compatibility {}; xkb_symbols { key <AC01> {[a,A]}; key <AC02> {repeat= No, [s,S]};
  key <LFSH> {[Shift_L]}; }; };".toUTF8.push 0

private def Session.again (t : Session) (now : Nat) : Option Session := do
  let o ← (t.o.state.again t.c now).toOption
  guard (o.requests.isEmpty && o.deliveries.all (·.surface == t.w.surface) &&
    o.state.serial == t.o.state.serial)
  return ⟨{t.c with registry := o.registry},t.w,o⟩

-- A focused keyboard with 10 repeats per second after 500 ms.
private def focused (e : Endian) (rate delay : Int32) : Option Session := do
  let t ← connect e
  let t ← t.step (← packet e ⟨11,0,[.uint,.fd,.uint]⟩ [.uint 1,.fd 0,.uint heldBytes.size.toUInt32]) (some heldBytes)
  let t ← t.step (← packet e ⟨11,5,[.int,.int]⟩ [.int rate,.int delay])
  guard t.events.isEmpty
  t.step (← packet e ⟨11,1,[.uint,.object false,.array]⟩ [.uint 5,.object 6,.array {}])

private def ms (n : Nat) : Nat := n*1000000

/-- A held key repeats after the delay and at the rate, with the modifiers of now, until something ends it. -/
private def held (e : Endian) : Option Unit := do
  let key := fun code value => packet e ⟨11,3,[.uint,.uint,.uint,.uint]⟩
    [.uint 77,.uint 8,.uint code,.uint value]
  let t ← focused e 10 500
  let t ← t.step (← key 30 1) none (ms 1000)
  guard (t.events.length == 2 && t.o.state.repeats.due == some (ms 1500))
  guard (← t.again (ms 1500 - 1)).events.isEmpty
  let t ← t.again (ms 1500)
  let [⟨.key k,false⟩,⟨.text (.commit "a"),false⟩] := t.events | none
  guard (k.physical == 30 && k.down && k.repeat && t.o.state.repeats.due == some (ms 1600))
  -- Shift does not repeat, and changes the next repeat.
  let t ← t.step (← key 42 1) none (ms 1550)
  let t ← t.step (← packet e ⟨11,4,[.uint,.uint,.uint,.uint,.uint]⟩
    [.uint 10,.uint 1,.uint 0,.uint 0,.uint 0]) none (ms 1550)
  -- Late by more than one repeat, there is still one.
  let t ← t.again (ms 1950)
  let [⟨.key k,false⟩,⟨.text (.commit "A"),false⟩] := t.events | none
  guard (k.repeat && k.modifiers.shift && t.o.state.repeats.due == some (ms 2050))
  -- The release of another key changes nothing, and that of the key ends it.
  let t ← t.step (← key 42 0) none (ms 1960)
  guard (t.o.state.repeats.due == some (ms 2050))
  let quiet := fun (u : Session) => u.o.state.repeats.due.isNone &&
    ((u.again (ms 9000)).any (·.events.isEmpty))
  guard (quiet (← t.step (← key 30 0)))
  guard (quiet (← t.step (← packet e ⟨11,2,[.uint,.object false]⟩ [.uint 12,.object 6])))
  guard (quiet (← t.step (← packet e ⟨9,0,[.uint]⟩ [.uint 1])))
  guard (quiet (← t.step (← packet e ⟨11,5,[.int,.int]⟩ [.int 0,.int 500])))
  guard (quiet (← t.step (← packet e ⟨11,0,[.uint,.fd,.uint]⟩
    [.uint 1,.fd 0,.uint heldBytes.size.toUInt32]) (some heldBytes)))
  -- Loss of the pointer is nothing to the keyboard.
  guard ((← t.step (← packet e ⟨9,0,[.uint]⟩ [.uint 2])).o.state.repeats.due == some (ms 2050))
  -- The window is gone.
  let (c,_) ← (t.c.closeWindow t.w.surface).toOption
  guard (quiet (← {t with c}.again (ms 5000)))
  -- Keys that the keymap does not repeat, and a rate of 0.
  guard (quiet (← (← focused e 10 500).step (← key 42 1)))
  guard (quiet (← (← focused e 10 500).step (← key 31 1)))
  let still ← (← focused e 0 500).step (← key 30 1)
  guard (still.events.length == 2 && quiet still)
  -- The largest delay is taken as it is, and the protocol has no negative numbers.
  let slow ← (← focused e 0x7fffffff 0x7fffffff).step (← key 30 1)
  guard (slow.o.state.repeats.due == some (ms 0x7fffffff))
  guard ((focused e (-1) 500).isNone && (focused e 10 (-1)).isNone)

private def stale : Option Unit := do
  let t ← connect .little
  guard ((t.step ⟨10,2,{}⟩).isNone && (← t.step ⟨11,99,{}⟩).events.isEmpty)
  let enter ← packet .little ⟨10,0,[.uint,.object false,.fixed,.fixed]⟩
    [.uint 2,.object 6,.fixed 0,.fixed 0]
  let t ← t.step enter
  let (c,_) ← (t.c.closeWindow t.w.surface).toOption
  let t := {t with c}
  let t ← t.step enter
  guard (t.events.isEmpty && t.o.state.hover.isNone)

/-- The serial of the last key, button or keyboard-enter event, in the order of arrival. -/
private def serial (e : Endian) : Option Unit := do
  let t ← connect e
  guard t.o.state.serial.isNone
  let enter := fun n => packet e ⟨11,1,[.uint,.object false,.array]⟩ [.uint n,.object 6,.array {}]
  let key := fun n value => packet e ⟨11,3,[.uint,.uint,.uint,.uint]⟩
    [.uint n,.uint 8,.uint 30,.uint value]
  let button := fun n => packet e ⟨10,3,[.uint,.uint,.uint,.uint]⟩
    [.uint n,.uint 3,.uint 0x110,.uint 1]
  -- Without focus and without a keymap the events mean nothing, but their serials count.
  let t ← t.step (← button 0xfffffffe)
  guard (t.events.isEmpty && t.o.state.serial == some 0xfffffffe)
  let t ← t.step (← key 0xffffffff 1)
  guard (t.events.isEmpty && t.o.state.serial == some 0xffffffff)
  let t ← t.step (← enter 0)
  guard (t.o.state.serial == some 0)
  let t ← t.step (← key 5 1)
  let t ← t.step (← key 4 0)
  guard (t.o.state.serial == some 4)
  for f in [← packet e ⟨10,0,[.uint,.object false,.fixed,.fixed]⟩ [.uint 9,.object 6,.fixed 0,.fixed 0],
      ← packet e ⟨11,2,[.uint,.object false]⟩ [.uint 9,.object 6],
      ← packet e ⟨11,4,[.uint,.uint,.uint,.uint,.uint]⟩ [.uint 9,.uint 0,.uint 0,.uint 0,.uint 0],
      ← packet e ⟨10,4,[.uint,.uint,.fixed]⟩ [.uint 9,.uint 0,.fixed 256],
      ← packet e ⟨9,0,[.uint]⟩ [.uint 0]] do
    guard ((← t.step f).o.state.serial == some 4)

/-! ## The events, variant by variant (docs/readers-wayland.md)

From here the bytes are written by hand: a header of two words, the object and then the size over the opcode, and the
words of the arguments. -/

/-- One word in this byte order. -/
def word (big : Bool) (x : Nat) : List UInt8 :=
  let b := [x,x/256,x/65536,x/16777216].map Nat.toUInt8
  if big then b.reverse else b

/-- A message to an object with these words of arguments. -/
def wire (big : Bool) (id op : Nat) (args : List Nat) : ByteArray :=
  (([id,(8+4*args.length)*65536+op] ++ args).flatMap (word big)).toByteArray

private def order (big : Bool) : Endian := if big then .big else .little

/-- What a step says to these bytes, and the session after it. -/
private def Session.hears (t : Session) (big : Bool) (b : ByteArray) (file : Option ByteArray := none) :
    LeanGtk.Result Session := do
  let f ← Frame.decode lim (order big) b
  let r ← t.c.receive f
  let o ← t.o.state.receive r.state (fun _ => some t.w.surface) f file
  return ⟨{r.state with registry := o.registry},t.w,o⟩

private def why {α : Type} : LeanGtk.Result α → Option Error
  | .ok _ => none
  | .error e => some e

private def seatError (text : String) : Option Error := some (.protocol "Wayland seat" text)
private def argError (place : Nat) (text : String) : Option Error := some (.malformed "Wayland arguments" place text)

/-- What a program can notice of a seat, as text. -/
private def Session.looks (t : Session) : String :=
  let s := t.o.state
  let ids := (s.pointer.map (·.id),s.keyboard.map (·.id),s.hover.map (·.id),s.focus.map (·.id))
  s!"{repr ids} {repr s.serial} {repr s.modifiers} {repr s.repeats.due} {s.keysDown} {s.keymap.map (·.size)}" ++
    s!" {repr s.stream.held} {repr s.stream.last} {s.stream.inside}"

/-- Accepted, with no event, no request and no change. -/
private def Session.ignores (t : Session) (big : Bool) (b : ByteArray) : Bool :=
  (t.hears big b).toOption.any fun u => u.events.isEmpty && u.o.requests.isEmpty && u.looks == t.looks

private def mapHeader (big : Bool) (size : Nat) (format : Nat := 1) := wire big 11 0 [format,size]

/-- The pointer at (2, 3) and the keyboard are in the window 6. The key 31 is down, and the left button. -/
private def busy (big : Bool) : Option Session := do
  let t ← connect (order big)
  let hear := fun (t : Session) b file => (t.hears big b file).toOption
  let t ← hear t (mapHeader big heldBytes.size) (some heldBytes)
  let t ← hear t (wire big 11 1 [5,6,4,31]) none
  guard (t.events == [⟨.window (.focus true),false⟩])
  let t ← hear t (wire big 10 0 [6,6,512,768]) none
  guard (t.events == [⟨.pointer ⟨.enter,⟨⟨128⟩,⟨192⟩⟩,{},none⟩,false⟩])
  hear t (wire big 10 3 [7,1000,0x110,1]) none

/-- Every event with arguments: object, opcode, its words, and how many of them stand one by one. What follows those
is one array with the length before it. -/
private def known : List (Nat × Nat × List Nat × Nat) :=
  [(9,0,[7],1),(9,1,[6,0x74616573,0x30],1),
   (10,1,[8,6],2),(10,2,[1001,512,512],3),(10,3,[9,1002,0x111,1],4),(10,4,[1003,0,2560],3),
   (10,5,[],0),(10,6,[1],1),(10,7,[1004,1],2),(10,8,[0,1],2),
   (11,2,[10,6],2),(11,3,[11,1005,30,1],4),(11,4,[12,1,0,0,0],5),(11,5,[25,600],2)]

/-- The events for which a cut at some word, or one word more, does not give the one error that belongs to it. -/
private def boundaries (big : Bool) : List String := Id.run do
  let some t := busy big | return ["no session"]
  -- An enter needs a session without the focus.
  let some u := do
    let t ← (t.hears big (wire big 10 1 [8,6])).toOption
    (t.hears big (wire big 11 2 [9,6])).toOption | return ["no leave"]
  let mut wrong := []
  let entering := [(10,0,[6,6,512,768],4),(11,1,[5,6,8,30,31],3)]
  for (t,events) in [(t,known),(u,entering)] do
    for (id,op,args,single) in events do
      -- A string is written byte by byte, so the words of the name depend on the order.
      let args := if (id,op) == (9,1) && big then [6,0x73656174,0x30000000] else args
      let say := s!"{id}.{op}"
      if (why (t.hears big (wire big id op args))).isSome then wrong := s!"{say} refused" :: wrong
      for n in [:args.length] do
        let want := if n < single then argError (4*n) "need 4 byte(s), 0 left"
          -- The zero of a string is read after its text.
          else argError (4*single)
            s!"need {args[single-1]?.getD 0 - if (id,op) == (9,1) then 1 else 0} byte(s), {4*(n-single)} left"
        if why (t.hears big (wire big id op (args.take n))) != want then wrong := s!"{say} cut at {n}" :: wrong
      if why (t.hears big (wire big id op (args ++ [0]))) !=
          argError (4*args.length) "trailing bytes or invalid arguments" then wrong := s!"{say} and a word" :: wrong
      -- The size in the header counts whole words, and those that are there.
      let b := wire big id op args
      for n in [1,2,3] do
        if why (t.hears big (b.extract 0 (b.size-n))) != some (.malformed "Wayland" (b.size-n) "incomplete message") ||
            why (t.hears big (b ++ ⟨Array.replicate n 0⟩)) != some (.malformed "Wayland" b.size "extra bytes") then
          wrong := s!"{say} with {n} bytes" :: wrong
  return wrong

/-- The keymap event has a descriptor, which takes no byte. Its bytes are as many as announced. -/
private def described (big : Bool) : Option Unit := do
  let t ← busy big
  let says := fun b file => why (t.hears big b file)
  let size := heldBytes.size
  let whole := wire big 11 0 [1,size]
  guard (says whole (some heldBytes) == none)
  guard (says (wire big 11 0 []) (some heldBytes) == argError 0 "need 4 byte(s), 0 left" &&
    says (wire big 11 0 [1]) (some heldBytes) == argError 4 "need 4 byte(s), 0 left" &&
    says (wire big 11 0 [1,size,0]) (some heldBytes) == argError 8 "trailing bytes or invalid arguments")
  guard (says whole none == seatError "missing keymap descriptor" &&
    says whole (some (heldBytes.extract 0 (size-1))) == seatError "keymap descriptor length" &&
    says whole (some (heldBytes.push 0)) == seatError "keymap descriptor length" &&
    says (wire big 11 0 [1,size-1]) (some heldBytes) == seatError "keymap descriptor length")
  -- One byte less of both is a text without its zero, and nothing is no text.
  guard (says (wire big 11 0 [1,size-1]) (some (heldBytes.extract 0 (size-1))) ==
      some (.protocol "Wayland XKB" "missing terminator") &&
    says (wire big 11 0 [1,0]) (some .empty) == some (.malformed "XKB" 0 "need 1 byte(s), 0 left"))
  -- Format 0 has no keymap, and nobody knows 2. Their bytes are not looked at.
  for format in [0,2,0xffffffff] do
    for file in [ByteArray.empty,⟨#[0xff,0,0xff]⟩,heldBytes] do
      let u ← (t.hears big (wire big 11 0 [format,file.size]) (some file)).toOption
      guard (u.o.state.keymap.isNone && u.events.isEmpty)
      let u ← (u.hears big (wire big 11 3 [11,1005,30,1])).toOption
      guard (u.events.isEmpty && u.o.state.keysDown == 2)
  let u ← (t.hears big (wire big 11 3 [11,1005,30,1])).toOption
  guard (u.events.length == 2)
  -- 256 KiB can be announced, and no byte more, before anything is read.
  let ask := fun n => t.o.state.keymapSize t.c.registry <$> (Frame.decode lim (order big) (wire big 11 0 [1,n])).toOption
  guard ((← ask 262144).toOption == some 262144 &&
    why (← ask 262145) == some (.limitExceeded .displayReply 262145 262144) &&
    why (← ask 0xffffffff) == some (.limitExceeded .displayReply 0xffffffff lim.displayReply))
  -- No other event has one.
  for (id,op,args,_) in known do
    if (id,op) != (9,1) then
      guard (says (wire big id op args) (some heldBytes) == seatError "unexpected descriptor")
      guard (says (wire big id op args) none == none)

/-- Opcodes and codes that nobody knows change nothing, whatever the body is. -/
private def unknown (big : Bool) : Option Unit := do
  let t ← busy big
  for (id,first) in [(9,2),(10,9),(11,6)] do
    for op in [first,first+1,0xffff] do
      for body in [[],[0],[0xffffffff,0xffffffff,3]] do guard (t.ignores big (wire big id op body))
  -- States, axes and buttons, each beside one that means something.
  let changes := fun args => (t.hears big args).toOption.any (·.looks != t.looks)
  for value in [2,0xffffffff] do
    -- The serial counts all the same.
    let u ← (t.hears big (wire big 11 3 [0xaa,1,30,value])).toOption
    guard (u.events.isEmpty && u.o.state.keysDown == 1 && u.o.state.serial == some 0xaa)
    -- The first button is down, and the second one is not. Neither changes.
    for code in [0x110,0x111] do
      let u ← (t.hears big (wire big 10 3 [0xab,1,code,value])).toOption
      guard (u.events.isEmpty && u.o.state.stream.held == t.o.state.stream.held && u.o.state.serial == some 0xab)
    guard (t.ignores big (wire big 10 4 [1,value,2560]))
  guard (changes (wire big 11 3 [0xaa,1,30,1]) && changes (wire big 10 3 [0xab,1,0x111,1]) &&
    changes (wire big 10 3 [0xab,1,0x110,0]))
  for (axis,delta) in [(0,(⟨⟨0⟩,⟨640⟩⟩ : Point)),(1,⟨⟨640⟩,⟨0⟩⟩)] do
    let u ← (t.hears big (wire big 10 4 [1,axis,2560])).toOption
    let [⟨.scroll s,false⟩] := u.events | none
    guard (s.delta == delta && s.position == ⟨⟨128⟩,⟨192⟩⟩)
  -- A set of devices is complete. Bits of others mean nothing, and what is not in it goes.
  guard (t.ignores big (wire big 9 0 [7]) && t.ignores big (wire big 9 0 [3]) && t.ignores big (wire big 9 0 [0xfffffffb]))
  for mask in [4,0xfffffff8] do
    let u ← (t.hears big (wire big 9 0 [mask])).toOption
    guard (u.o.requests.toList == [wire big 10 1 [],wire big 11 0 []] && u.o.state.pointer.isNone &&
      u.o.state.keyboard.isNone && u.o.state.hover.isNone && u.o.state.focus.isNone)

/-- The size of a word. A constant, so that it is made once and not at each call. -/
@[noinline] private def wordSize : Nat := 2^32

/-- Numbers with a sign, words, strings and arrays at their limits. -/
private def units (big : Bool) : Option Unit := do
  let t ← busy big
  let says := fun id op args => why (t.hears big (wire big id op args))
  let minus := fun n => wordSize - n
  -- 1/256 is a quarter of the unit here. It is rounded down.
  for (value,want) in [(4,1),(5,1),(minus 1,-1),(minus 4,-1),(minus 5,-2),(256,64),(minus 256,-64)] do
    let [⟨.scroll s,false⟩] := (← (t.hears big (wire big 10 4 [1,0,value])).toOption).events | none
    guard (s.delta == ⟨⟨0⟩,⟨want⟩⟩)
  for value in [0,1,3] do
    let events := (← (t.hears big (wire big 10 4 [1,0,value])).toOption).events
    guard (events.all fun e => match e.raw with | .scroll s => s.delta == ⟨⟨0⟩,⟨0⟩⟩ | _ => false)
  for (value,want) in [(1,0),(4,1),(minus 1,-1),(0x7fffffff,4096),(0x80000000,-4096)] do
    let [⟨.pointer p,false⟩] := (← (t.hears big (wire big 10 2 [1,value,0])).toOption).events | none
    guard (p.position == ⟨⟨want⟩,⟨0⟩⟩ && p.action == .move)
  guard (says 11 5 [minus 1,600] == seatError "negative keyboard repeat info" &&
    says 11 5 [25,0x80000000] == seatError "negative keyboard repeat info" && says 11 5 [0,0] == none)
  -- No surface has the number 0.
  for (id,op,args) in [(10,0,[6,0,0,0]),(10,1,[8,0]),(11,1,[5,0,0]),(11,2,[9,0])] do
    guard (says id op args == argError 4 "expected nonzero word")
  -- The name of the seat: null, without its zero, with one inside, and bytes that are no text.
  let named := fun n (bytes : List UInt8) => Id.run do
    let head := ([9,(12+bytes.length)*65536+1,n] : List Nat).flatMap (word big)
    why (t.hears big (head ++ bytes).toByteArray)
  guard (named 4 [0x61,0xc3,0xa9,0] == none && named 2 [0x61,0,0xff,0xff] == none && named 1 [0,0,0,0] == none)
  guard (named 0 [] == argError 0 "null string" && named 4 [0x61,0x61,0x61,0x61] == argError 4 "invalid string terminator" &&
    named 4 [0x61,0,0x61,0] == argError 4 "invalid string terminator" &&
    named 4 [0x61,0xc0,0x80,0] == argError 4 "invalid UTF-8" && named 4 [0x61,0x61,0xc3,0] == argError 4 "invalid UTF-8" &&
    named 0xffffffff [0,0,0,0] == argError 4 "need 4294967294 byte(s), 4 left")

/-- The keys that are down when the keyboard comes, and how many there may be. -/
private def snapshot (big : Bool) : Option Unit := do
  let t ← connect (order big)
  let t ← (t.hears big (mapHeader big heldBytes.size) (some heldBytes)).toOption
  let enter := fun n keys => t.hears big (wire big 11 1 ([5,6,n] ++ keys))
  let some full := (enter 48 (List.range 12)).toOption | none
  guard (full.o.state.keysDown == 12 && full.events == [⟨.window (.focus true),false⟩])
  guard (why (enter 52 (List.range 13)) == some (.limitExceeded .eventQueue 13 12))
  -- One more press at the limit, and again when a key is up.
  let press := fun (t : Session) code value => t.hears big (wire big 11 3 [7,1,code,value])
  guard (why (press full 30 1) == some (.limitExceeded .eventQueue 13 12) && full.ignores big (wire big 11 3 [5,1,3,1]))
  let less ← (press full 3 0).toOption
  let again ← (press less 30 1).toOption
  guard (less.o.state.keysDown == 11 && again.o.state.keysDown == 12 && again.events.length == 2)
  -- An array of bytes that are no words, of more than there is, and of less.
  for n in [1,2,3] do guard (why (enter n [30]) == seatError "misaligned keyboard snapshot")
  guard (why (enter 5 [30,31]) == seatError "misaligned keyboard snapshot" && (why (enter 4 [30])).isNone)
  guard (why (enter 8 [30]) == argError 12 "need 8 byte(s), 4 left" &&
    why (enter 0xfffffffc [30]) == argError 12 "need 4294967292 byte(s), 4 left" &&
    why (enter 0 [30]) == argError 12 "trailing bytes or invalid arguments")
  guard (why (enter 8 [30,30]) == seatError "duplicate snapshot key" && (why (enter 8 [30,31])).isNone &&
    why (enter 12 [30,31,30]) == seatError "duplicate snapshot key")

/-- Events for something else than the window with the focus, or for what is gone. -/
private def targets (big : Bool) : Option Unit := do
  let t ← busy big
  let says := fun id op args => why (t.hears big (wire big id op args))
  guard (says 10 0 [6,6,0,0] == seatError "missing pointer leave" && says 11 1 [6,6,0] == seatError "missing keyboard leave")
  -- Nothing is known of the surface 60. Its events are allowed, and leave this window alone.
  for (id,op,args) in [(10,0,[6,60,0,0]),(10,1,[8,60]),(11,2,[9,60])] do guard (t.ignores big (wire big id op args))
  let u ← (t.hears big (wire big 11 1 [9,60,4,30])).toOption
  guard (u.events.isEmpty && u.o.state.focus == t.o.state.focus && u.o.state.keysDown == 1)
  let gone ← (t.hears big (wire big 10 1 [8,6])).toOption
  guard (gone.o.state.hover.isNone && gone.events.length > 0 && gone.ignores big (wire big 10 1 [8,6]))
  -- Straight to the seat: a frame for an object of others, and frames for objects that this program destroyed.
  let direct := fun (s : LeanGtk.Wayland.Seat.State) (c : Client.State lim) id op args =>
    match Frame.decode lim (order big) (wire big id op args) with
    | .ok f => why (s.receive c (fun _ => some t.w.surface) f)
    | .error _ => none
  for id in [1,2,6,7,8,12,99] do guard (direct t.o.state t.c id 0 [1] == seatError "foreign seat event")
  let less ← (t.hears big (wire big 9 0 [0])).toOption
  let c := {t.c with registry := less.c.registry}
  guard (direct t.o.state c 10 2 [1,0,0] == seatError "stale pointer" &&
    direct t.o.state c 11 3 [1,1,30,1] == seatError "stale keyboard" && direct t.o.state c 9 0 [7] == none)
  let stop ← (t.o.state.release t.c).toOption
  let c := {t.c with registry := stop.registry}
  for id in [9,10,11,99] do guard (direct t.o.state c id 0 [0] == seatError "stale seat")

/-- Replay framed events through both client dispatch and the seat. -/
def suite : Suite where
  name := "wayland.seat"
  run := do
    let a ← expect "pointer coordinates, scroll and capability changes" (pointer .little).isSome
    let b ← expect "keymap descriptor, focus, text and release" (keyboard .little).isSome
    let c ← expect "big endian seat" ((pointer .big).isSome && (keyboard .big).isSome)
    let d ← expect "stale surfaces, malformed frames and unknown codes" stale.isSome
    let f ← expect "the last serial for a copy" ((serial .little).isSome && (serial .big).isSome)
    let g ← expect "a held key repeats and stops" ((held .little).isSome && (held .big).isSome)
    let mut failed := a+b+c+d+f+g
    for big in [false,true] do
      let also := if big then ", big endian" else ""
      let cuts := boundaries big
      failed := failed + (← expect s!"events cut at a word, or with one more{also}: {cuts}" cuts.isEmpty)
      for (what,test) in [("a keymap has its descriptor and nothing else has one",described),
          ("opcodes and codes that nobody knows",unknown),("signs, numbers and names",units),
          ("the keys that are down",snapshot),("other windows and what is gone",targets)] do
        failed := failed + (← expect (what ++ also) (test big).isSome)
    return failed

end Tests.Wayland.Seat
