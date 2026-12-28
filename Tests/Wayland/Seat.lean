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
    return a+b+c+d+f+g

end Tests.Wayland.Seat
