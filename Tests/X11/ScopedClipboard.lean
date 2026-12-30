import LeanGtk.App.Hello
import LeanGtk.Backend.X11.Host
import LeanGtk.Backend.X11.Multi
import LeanGtk.View.Primitives
import LeanGtk.View.Builder
import LeanGtk.Widgets.SecureField
import Tests.Kit.Suite

/-! # Acceptance of the scoped clipboard over X11 (Plan.md §4.10 B-7, §4.11 C-1, C-5, review/PLAN.md §2)

A scripted server talks to a real scoped connection: key events come in as packets, and what the server
sees is counted from the bytes of the backend. Each denied run stands beside a permitted one that differs
in one thing. `Tests/X11/Multi.lean` has the cases for stalls, slot reuse and closing windows. -/

namespace Tests.X11.ScopedClipboard
open LeanGtk LeanGtk.X11 LeanGtk.Bytes Windows.Restricted

/-- Little room for a text, so that a long one still fits in one reply of the server. -/
private def lim : Limits :=
  {Limits.default with eventQueue := 24, msgsPerFrame := 1, displayReply := 2048, clipboard := 40}

private def window : Nat := lim.activationWindow

private abbrev Owner := WindowRoster.Owner
private def a : Owner := ⟨.main,1⟩
private def b : Owner := ⟨.named "aux",1⟩

private structure Model where
  a : String := ""
  b : String := ""
  /-- What the callback of the host got, and what the command of the program got. -/
  host : List String := []
  command : List String := []
  deriving BEq

private inductive Msg where
  | a (text : String) | b (text : String) | host (text : String) | command (text : String) | key

private abbrev S := X11.Multi.State Model Msg Empty Unit lim

/-- Two windows, each with a text field. Without `first` the main one has only a label. With `asks` the
program reads the clipboard by itself at every key. With `secret` the second field is for a password. -/
private def program (first asks : Bool) (secret := false) : Program Model Msg Empty Unit where
  init := ({},[])
  update msg m := match msg with
    | .a s => ({m with a := s},[])
    | .b s => ({m with b := s},[])
    | .host s => ({m with host := m.host ++ [s]},[])
    | .command s => ({m with command := m.command ++ [s]},[])
    | .key => (m,[.clipboardRead .command])
  subscriptions _ := if asks then [.rawKeys fun _ => .key] else []
  scene m :=
    let left : View Msg := if first then TextField "A" ⟨m.a,.a⟩ else Text "A"
    (Window "A" left).addWindow b.key "B" (if secret then SecureField "B" ⟨m.b,.b⟩ else TextField "B" ⟨m.b,.b⟩)

/-! ## The server -/

private def frame (bytes : Array UInt8) : ByteArray := ⟨bytes ++ Array.replicate (32-bytes.size) 0⟩

private def setup : ByteArray := Id.run do
  let mut bytes : ByteArray := ⟨#[1,0,11,0,0,0,29,0,
     7,0,0,0, 0,0,32,0, 255,255,31,0, 0,0,0,0,
     3,0,255,255, 1,1,0,1, 32,32,8,9, 0,0,0,0,
     88,89,90,0,
     24,32,32,0,0,0,0,0,
     42,0,0,0, 44,0,0,0, 255,255,255,0, 0,0,0,0, 0,0,0,0,
     0,4,0,3, 16,1,204,0, 1,0,1,0, 53,0,0,0, 0,1,24,1,
     24,0,1,0,0,0,0,0,
     53,0,0,0, 4,8,0,1, 0,0,255,0, 0,255,0,0, 255,0,0,0, 0,0,0,0]⟩
  for n in [1:10] do bytes := bytes ++ frame #[1,0,n.toUInt8,0,0,0,0,0,100+n.toUInt8]
  -- Key 8 is v and key 9 is Tab.
  return bytes ++ frame #[1,0,10] ++ frame #[1,0,11] ++ frame #[1,0,12] ++ frame #[1,2,13,0,4] ++
    (Wire.Values.ofList 0 [118,86,0xff09,0]).words ++ frame #[1,0,14]

/-- One property that the server gives for a conversion. -/
private inductive Part where
  | text (s : String)
  | bytes (data : ByteArray)
  /-- The announcement of a text in parts. -/
  | incr (size : UInt32)
  /-- The right bytes with a wrong type, or as a wrong format. -/
  | foreign (s : String)
  | wide (s : String)

private structure Peer where
  state : S
  parts : List Part := [.text "v"]
  /-- Keep the answer to a conversion back. -/
  hold : Bool := false
  /-- Send each answer to a conversion this often, in one packet. -/
  copies : Nat := 1
  refuse : Bool := false
  names : List (ByteArray × UInt32) := []
  tops : List UInt32 := []
  left : List Part := []
  time : UInt32 := 50
  /-- The time of the next key in ms. A release and a press of the same time are a held key. -/
  clock : UInt8 := 9
  owner : UInt32 := 0
  target : UInt32 := 0
  /-- What the owner of the selection can see. -/
  conversions : Nat := 0
  claims : Nat := 0
  denials : List (Owner × Error) := []
  /-- What the host is told at a claim: now, with another text in the slot, with another window there,
  at the deadline and one nanosecond later. -/
  permits : List (List Bool) := []
  late : ByteArray := {}
  /-- All that the backend gave to the host, and what the loop counted. -/
  seen : List String := []
  stats : Driver.Stats := {}

private def packets (bytes : ByteArray) : Option (List ByteArray) := do
  let mut pos := 0
  let mut found := []
  for _ in [:bytes.size/4+1] do
    if pos == bytes.size then return found.reverse
    let size := 4*((← bytes[pos+2]?).toNat + 256*(← bytes[pos+3]?).toNat)
    guard (size > 0 && pos+size ≤ bytes.size)
    found := bytes.extract pos (pos+size) :: found
    pos := pos+size
  none

private def head (op detail : UInt8) (n : Nat) : Writer :=
  (Writer.empty 32).u8 op |>.u8 detail |>.u16le n.toUInt16

private def property (n : Nat) (w atom time : UInt32) : ByteArray :=
  ((head 28 0 n).u32le w |>.u32le atom |>.u32le time |>.zeros 16).bytes

private def Peer.part (p : Peer) (n : Nat) (part : Part) : ByteArray :=
  let incr := (p.names.lookup "INCR".toUTF8).getD 0
  let (type,format,data) : UInt32 × UInt8 × ByteArray := match part with
    | .text s => (p.target,8,s.toUTF8)
    | .bytes data => (p.target,8,data)
    | .incr size => (incr,32,((Writer.empty 4).u32le size).bytes)
    | .foreign s => (31,8,s.toUTF8)
    | .wide s => (p.target,32,s.toUTF8)
  let words := (data.size+3)/4
  ((head 1 format n).u32le words.toUInt32 |>.u32le type |>.zeros 4
    |>.u32le (data.size/(format.toNat/8)).toUInt32 |>.zeros 12).bytes ++ data ++
      ⟨Array.replicate (4*words-data.size) 0⟩

-- Answer one request, given its sequence number.
private def Peer.answer (p : Peer) (n : Nat) (bytes : ByteArray) : Peer × ByteArray := Id.run do
  let some wire := p.state.session | return (p,{})
  let .ok r := Wire.WindowRequest.decode lim wire.client.caps bytes | return (p,{})
  match r with
  | .createWindow _ id _ _ _ _ _ _ tag .. =>
    return (if tag == 2 then p else {p with tops := p.tops ++ [id]},{})
  | .internAtom _ name =>
    let id := 120 + p.names.length.toUInt32
    return ({p with names := p.names ++ [(name,id)]},((head 1 0 n).zeros 4 |>.u32le id |>.zeros 20).bytes)
  | .getInputFocus => return (p,((head 1 0 n).zeros 28).bytes)
  | .changeProperty _ w atom 31 8 data =>
    if !data.isEmpty then return (p,{})
    return ({p with time := p.time+1},property n w atom (p.time+1))
  | .setSelectionOwner w _ _ => return ({p with owner := w,claims := p.claims+1},{})
  | .getSelectionOwner _ => return (p,((head 1 0 n).zeros 4 |>.u32le p.owner |>.zeros 20).bytes)
  | .convertSelection w selection target prop time =>
    let note := ((head 31 0 n).u32le time |>.u32le w |>.u32le selection |>.u32le target
      |>.u32le (if p.refuse then 0 else prop) |>.zeros 8).bytes
    let p := {p with target,left := p.parts,conversions := p.conversions+1}
    let notes := (List.replicate p.copies note).foldl (· ++ ·) {}
    return if p.hold then ({p with late := notes},{}) else (p,notes)
  | .getProperty _ w prop .. =>
    let part :: rest := p.left | return (p,p.part n (.bytes {}))
    -- The next part is there as soon as this one was taken away.
    let more := if rest.isEmpty then {} else property n w prop (p.time+1)
    return ({p with left := rest},p.part n part ++ more)
  | _ => return (p,{})

/-- An output as a text, with everything that has one. The frames are in the bytes for the server. -/
private def shown (o : X11.Multi.Output Msg Empty) : String :=
  let one (x : Windows.Output Msg Empty) := repr (x.processed.length,x.events.length,x.plan,
    x.exit,x.frames.size,x.errors,x.refused,x.removed.length,x.added.length,
    x.records.toList.map fun (w,r) => (w == a,w == b,r.request.ticket?.isSome,Commands.denials [r]))
  let sent := repr (o.display.data,o.uploadedOwners.size,o.more,o.wakeAt,o.readLimit,o.exit,o.attach.length,
    o.fills.size,o.released,o.refused,o.withdrawn,o.claim.isSome)
  s!"{sent} {o.outputs.toList.map one}"

/-- One input, then the server until it has nothing more to say. -/
private def Peer.step (p : Peer) (input : X11.Multi.Input Msg Unit) : Option Peer := do
  let mut p := p
  let mut event := input
  let mut back := ByteArray.empty
  for _ in [:600] do
    let (state,out) ← (LeanGtk.X11.Multi.step p.state event).toOption
    guard out.exit.isNone
    p := {p with state,seen := shown out :: p.seen
                 stats := p.stats.refuse (Driver.XHost.unserved (fun _ => true) out.outputs.toList ++ out.refused)
                 denials := p.denials ++ out.outputs.toList.flatMap fun x =>
      x.records.toList.filterMap fun (o,x) => match x.request with
        | .denied e => some (o,e)
        | _ => none}
    if let some f := out.claim then
      let slot (change : Owner × Commands.Receipt Msg Empty → Owner × Commands.Receipt Msg Empty) : S :=
        {state with runtime := state.runtime.map fun rt => {rt with clipboard := rt.clipboard.map change}}
      let text := slot fun (o,r) => (o,match r.request with
        | .privileged t _ => ⟨.clipboardWrite t "two",.privileged t (.clipboardWrite "two")⟩
        | _ => r)
      p := {p with permits := p.permits ++ [[state.permitClaim f state.now,text.permitClaim f state.now,
        (slot fun (_,r) => (a,r)).permitClaim f state.now,state.permitClaim f (state.now+window),
        state.permitClaim f (state.now+window+1)]]}
    let sent ← packets out.display
    let last := (← state.session).client.seq.next-1
    for (packet,i) in sent.zipIdx do
      let n := last+1+i-sent.length
      let (next,reply) := p.answer n packet
      p := next
      -- `setup` has the answers to the first requests already.
      if n > 14 then back := back ++ reply
    if out.more then event := .pump
    else if back.isEmpty then return p
    else
      event := .display back
      back := {}
  none

/-! ## The user -/

private def profile (classes : List Capability) : Option Profile :=
  (Windows.Restricted.profile ⟨classes ++ Hello.profile.policy.grants⟩).toOption

private def all : List Capability := [.fieldPaste,.clipboardWrite,.clipboardRead]
private def fields : Scoped.Config Msg := {reads := .fields}
/-- The host lets the main window read for the program. -/
private def app : Scoped.Config Msg := {reads := .application,recipient := some ⟨⟨a,.clipboard,0⟩,1,.host⟩}

private def launch (fonts : LayoutFonts lim) (config : Scoped.Config Msg) (first := true) (asks := false)
    (classes := all) : Option Peer := do
  let cfg : X11.Backend.Config Msg lim := {startup := {title := "Test",size := ⟨88,48⟩},fonts,quantum := 3}
  let (s,_) ← (X11.Multi.startProfile (← profile classes) (.scoped config) (program first asks) cfg
    (now := 1000)).toOption
  ({state := s} : Peer).step (.display setup)

private def word (n : UInt32) : Array UInt8 := ((Writer.empty 4).u32le n).bytes.data

/-- The low byte of the last sequence number, for an event of the server. -/
private def Peer.serial (p : Peer) : UInt8 :=
  (p.state.session.map fun w => (w.client.seq.next-1).toUInt8).getD 0

/-- A key event for this window. The high bit of the type marks an event that another program sent. -/
private def Peer.packet (p : Peer) (w : Nat) (type key mask : UInt8) : ByteArray :=
  frame (#[type,key,p.serial,0,p.clock,0,0,0,42,0,0,0] ++ word (p.tops[w]?.getD 0) ++
    #[0,0,0,0,0,0,0,0,0,0,0,0,mask,0,1])

private def down (sent : Bool) : UInt8 := if sent then 130 else 2
private def up (sent : Bool) : UInt8 := if sent then 131 else 3

private def Peer.key (p : Peer) (w : Nat) (key mask : UInt8) (sent := false) : Option Peer :=
  let p := {p with clock := p.clock+1}
  p.step (.display (p.packet w (down sent) key mask ++ p.packet w (up sent) key mask))

/-- The keyboard comes to a window (9) or leaves it (10). -/
private def Peer.focus (p : Peer) (w : Nat) (type : UInt8 := 9) : Option Peer :=
  p.step (.display (frame (#[type,0,p.serial,0] ++ word (p.tops[w]?.getD 0))))

private def Peer.tab (p : Peer) (w : Nat) : Option Peer := p.key w 9 0
private def Peer.enter (p : Peer) (w : Nat) : Option Peer := p.focus w >>= (·.tab w)
private def Peer.paste (p : Peer) (w : Nat) (sent := false) : Option Peer := p.key w 8 4 sent
private def Peer.release (p : Peer) : Option Peer := p.step (.display p.late)
/-- The clock of the host, in ns since this state. -/
private def Peer.later (p : Peer) (time : Nat) : Option Peer := p.step (.clock (p.state.now+time))

private def Peer.model (p : Peer) : Model := (p.state.runtime.map (·.state.model)).getD {a := "none"}

/-- No request is left, in the loop or in the application. -/
private def Peer.rests (p : Peer) : Bool :=
  !p.state.awaiting && p.state.transfer?.isNone && p.state.runtime.any fun m => m.clipboard.isNone &&
    m.waiting.isEmpty && m.pastes.isEmpty

/-- No transfer and no authority is left. -/
private def Peer.idle (p : Peer) : Bool :=
  p.rests && p.state.runtime.any fun m => (m.state.windows.toList.all fun (_,w) => w.host.route.pasting.isNone)

private def Peer.denied (p : Peer) : List Owner := p.denials.map (·.1)

/-- This run asked `n` times, ended, and left the model at `m`. -/
private def Peer.ended (p : Peer) (m : Model) (n : Nat) (denied : List Owner := []) : Bool :=
  p.idle && p.model == m && p.conversions == n && p.denied == denied

private def verdict (r : Option Bool) : Bool := r == some true

/-! ## The cases -/

/-- The same packets twice: once from the server, and once marked as sent by another program. -/
private def synthetic (fonts : LayoutFonts lim) (sent : Bool) : Bool := verdict do
  let field ← launch fonts fields >>= (·.enter 1) >>= (·.paste 1 sent)
  let app ← launch fonts app false >>= (·.focus 0) >>= (·.paste 0 sent)
  if sent then return field.ended {} 0 && app.ended {} 0
  return field.ended {b := "v"} 1 && app.ended {host := ["v"]} 1

/-- A held key. A field pastes again after each answer and never while one is open. The callback of the
host gets one text for one press. -/
private def repeats (fonts : LayoutFonts lim) : Bool := verdict do
  let press (p : Peer) (w : Nat) := p.step (.display (p.packet w 2 8 4))
  let field ← launch fonts fields >>= (·.enter 1)
  let asked ← press {field with hold := true} 1
  let waits ← press asked 1 >>= (press · 1)
  let first ← waits.release
  let second ← press {first with hold := false} 1
  let app ← launch fonts app false >>= (·.focus 0) >>= (press · 0)
  let held ← press app 0 >>= (press · 0)
  let up ← held.step (.display (held.packet 0 3 8 4))
  let again ← press {up with clock := up.clock+1} 0
  return waits.conversions == 1 && first.model == {b := "v"} && first.conversions == 1 &&
    second.idle && second.model == {b := "vv"} && second.conversions == 2 &&
    app.ended {host := ["v"]} 1 && held.model == {host := ["v"]} && held.conversions == 1 && held.idle &&
    again.model == {host := ["v","v"]} && again.conversions == 2

/-- The program reads the clipboard at every key. Neither an unrelated key nor the paste key itself gives
that command anything. The same paste key gives the text to the field, once. -/
private def unrelated (fonts : LayoutFonts lim) : Bool := verdict do
  let p ← launch fonts app (asks := true) >>= (·.focus 1)
  let tab ← p.tab 1
  let pasted ← tab.paste 1
  let denied (p : Peer) := !p.denials.isEmpty && p.denials.all fun (o,e) => o == b && e == reason .clipboardRead
  return tab.ended {} 0 tab.denied && denied tab && denied pasted && pasted.idle &&
    pasted.model == {b := "v"} && pasted.conversions == 1

/-- What is missing in each run: the class, the mode of the host, the callback, the window of the callback
or a field with the keyboard. -/
private def missing (fonts : LayoutFonts lim) : Bool := verdict do
  let field (config : Scoped.Config Msg) (classes := all) :=
    launch fonts config (classes := classes) >>= (·.enter 1) >>= (·.paste 1)
  let own (config : Scoped.Config Msg) (classes := all) :=
    launch fonts config false (classes := classes) >>= (·.focus 0) >>= (·.paste 0)
  let none_ (p : Peer) := p.idle && p.model == {} && p.conversions == 0
  let other ← launch fonts app >>= (·.focus 1) >>= (·.paste 1)
  return (← field fields).ended {b := "v"} 1 && none_ (← field {}) &&
    none_ (← field fields [.clipboardRead,.clipboardWrite]) &&
    (← own app).ended {host := ["v"]} 1 && none_ (← own {app with recipient := none}) &&
    none_ (← own {app with reads := .fields}) && none_ (← own app [.fieldPaste,.clipboardWrite]) &&
    none_ other && none_ (← own {app with recipient := some ⟨⟨b,.clipboard,0⟩,1,.host⟩})

/-- An answer some time after the key, for a transfer that is on the wire. The wire gives up at the
deadline of the grant, so the last good answer is one nanosecond before it. -/
private def answered (fonts : LayoutFonts lim) (time : Nat) : Option Peer :=
  launch fonts fields >>= (·.enter 1) >>= (fun p => {p with hold := true}.paste 1) >>= (·.later time) >>= (·.release)

/-- A grant that waits for the wire, which gets free some time after the key. It is good at its deadline
and not one nanosecond later. -/
private def waited (fonts : LayoutFonts lim) (time : Nat) : Option Peer := do
  let wire (p : Peer) (f : MultiSession.State lim → Option (MultiSession.State lim)) : Option Peer := do
    return {p with state := {p.state with session := some (← f (← p.state.session))}}
  let p ← launch fonts fields >>= (·.enter 1)
  let p ← wire p fun w => (w.submitSelection a 99 .primary (.read .targets)).toOption
  let p ← p.step .pump >>= (·.paste 1)
  guard (p.conversions ≤ 1 && !p.state.awaiting)
  let before := p.conversions
  let p ← wire p fun w => some {w with selections := {now := w.selections.now}}
  let p ← {p with state := {p.state with now := p.state.now+time}}.step .pump
  return {p with conversions := p.conversions-before}

private def deadlines (fonts : LayoutFonts lim) : Bool := verdict do
  return (← answered fonts (window-1)).ended {b := "v"} 1 &&
    (← answered fonts window).ended {} 1 [b] && (← answered fonts (window+1)).ended {} 1 [b] &&
    (← waited fonts window).ended {b := "v"} 1 && (← waited fonts (window+1)).ended {} 0 [b]

/-- The keyboard leaves the field while the text is under way. It stays away, or it is back in the field
before the text comes. The conditions count at the time of the answer, so the second one is a paste. -/
private def blurred (fonts : LayoutFonts lim) : Bool := verdict do
  let asked ← launch fonts fields >>= (·.enter 1) >>= fun p => {p with hold := true}.paste 1
  let away ← asked.focus 1 10
  let gone ← away.release
  let window ← away.focus 1
  let unfocused ← window.release
  let back ← window.tab 1 >>= (·.release)
  let other ← away.enter 0 >>= (·.release)
  let after ← gone.enter 1
  let again ← after.step (.display asked.late)
  return away.model == {} && gone.ended {} 1 [b] && unfocused.ended {} 1 [b] && back.ended {b := "v"} 1 &&
    other.ended {} 1 [b] && again.ended {} 1 [b]

/-- The keyboard leaves while the grant waits for the wire. Nothing goes out, then or later. -/
private def blurredWait (fonts : LayoutFonts lim) (leave : Bool) : Bool := verdict do
  let wire (p : Peer) (f : MultiSession.State lim → Option (MultiSession.State lim)) : Option Peer := do
    return {p with state := {p.state with session := some (← f (← p.state.session))}}
  let p ← launch fonts fields >>= (·.enter 1)
  let p ← wire p fun w => (w.submitSelection a 99 .primary (.read .targets)).toOption
  let p ← p.step .pump >>= (·.paste 1)
  let before := p.conversions
  let p ← if leave then p.focus 1 10 else some p
  let p ← wire p fun w => some {w with selections := {now := w.selections.now}}
  let p ← p.step .pump
  let p ← if leave then p.enter 1 else some p
  let p := {p with conversions := p.conversions-before}
  return if leave then p.ended {} 0 [b] else p.ended {b := "v"} 1

/-- Answers that are no text, each beside the good one of the same shape. After every refusal the next
paste works, and the refusal does not tell the text. -/
private def malformed (fonts : LayoutFonts lim) : Bool := verdict do
  let p ← launch fonts fields >>= (·.enter 1)
  let run (parts : List Part) (refuse := false) := {p with parts,refuse}.paste 1
  let good (parts : List Part) (text : String) : Option Bool := do
    return (← run parts).ended {b := text} 1
  let bad (parts : List Part) (refuse := false) : Option Bool := do
    let q ← run parts refuse
    let next ← {q with parts := [.text "ok"],refuse := false}.paste 1
    let secret := q.denials.any fun (_,e) => ((toString e).splitOn "abc").length > 1
    return q.ended {} 1 [b] && !secret && next.model == {b := "ok"} && next.idle && next.denied == [b]
  let long (n : Nat) := String.ofList (List.replicate n 'x')
  let mut ok := true
  for (parts,text) in ([([.text "abc"],"abc"),([.bytes ⟨#[97,98,99,0xc3,0xa9]⟩],"abcé"),
      ([.text (long 40)],long 40),
      ([.incr 6,.text "abc",.text "def",.text ""],"abcdef"),
      ([.incr 40,.text (long 20),.text (long 20),.text ""],long 40)] : List (List Part × String)) do
    ok := ok && (← good parts text)
  for parts in ([[.foreign "abc"],[.wide "abcd"],[.bytes ⟨#[97,98,99,0xc3]⟩],[.bytes ⟨#[0xc0,0x80]⟩],
      [.text (long 41)],
      -- In parts: too long as announced, too long in fact, shorter than announced, and announced twice.
      [.incr 41],[.incr 40,.text (long 20),.text (long 21)],[.incr 6,.text "abc",.text ""],
      [.incr 6,.incr 6]] : List (List Part)) do
    ok := ok && (← bad parts)
  return ok && (← bad [.text "abc"] true)

/-- The three ways to start with fields that paste, each with a password field in the second window. -/
private def launches (fonts : LayoutFonts lim) : Option (List Peer) := do
  let cfg : X11.Backend.Config Msg lim := {startup := {title := "Test",size := ⟨88,48⟩},fonts,quantum := 3}
  let p := program true false (secret := true)
  let grants ← profile all
  let begun : List (Result (S × X11.Multi.Output Msg Empty)) := [X11.Multi.start p cfg (now := 1000),
    X11.Multi.startProfile grants .classOnly p cfg (now := 1000),
    X11.Multi.startProfile grants (.scoped fields) p cfg (now := 1000)]
  begun.mapM fun s => do ({state := (← s.toOption).1} : Peer).step (.display setup) >>= (·.enter 1)

/-- A refused paste does not tell how long the text was. Two texts with as many characters and another
number of bytes give the same outputs, and every failure of the wire gives the same reason. After it the next
paste works. Without scopes the field keeps its old ticket until then (`Commands.Request.fieldPaste`). -/
private def silent (fonts : LayoutFonts lim) : Bool := verdict do
  let long (c : Char) (n := 50) := String.ofList (List.replicate n c)
  let mut ok := true
  for p in ← launches fonts do
    let p := {p with seen := [],stats := {}}
    let run (parts : List Part) (refuse := false) := {p with parts,refuse}.paste 1
    let same (q r : Peer) := q.seen == r.seen && reprStr q.stats == reprStr r.stats
    let good ← run [.text (long 'é' 20)]
    ok := ok && good.idle && good.model == {b := long 'é' 20} && good.stats.refused == 0
    let x ← run [.text (long 'x')]
    let parts (c : Char) (n : Nat) := [Part.incr n.toUInt32,.text (long c),.text ""]
    let part ← run (parts 'x' 50)
    ok := ok && same x (← run [.text (long 'é')]) && same part (← run (parts 'é' 100))
    for q in [x,part,← run [.foreign "abc"],← run [.wide "abcd"],← run [.bytes ⟨#[97,98,99,0xc3]⟩],
        ← run [.incr 6,.text "abc",.text ""],← run [.incr 40,.text (long 'x' 20),.text (long 'x' 21)],
        ← run [.text "abc"] true,← {p with hold := true}.paste 1 >>= (·.later (window+1))] do
      let next ← {q with hold := false,refuse := false,parts := [.text "ok"]}.paste 1
      ok := ok && q.rests && q.model == {} && q.denied == [b] && q.stats.refused == 1 &&
        reprStr q.stats == reprStr x.stats && next.idle && next.model == {b := "ok"} && next.stats.refused == 1
  return ok

/-- The same answer two or three times, in one packet and again after the end. The field changes once, and
a later paste is not touched by it. -/
private def duplicated (fonts : LayoutFonts lim) (copies : Nat) : Bool := verdict do
  let p ← launch fonts fields >>= (·.enter 1)
  let once ← {p with copies,hold := true}.paste 1
  let done ← once.release
  let twice ← done.release >>= (·.release)
  let next ← {twice with copies := 1,parts := [.text "w"]}.paste 1
  let old ← {next with late := once.late}.release
  let new ← {old with late := next.late}.release
  return once.conversions == 1 && done.ended {b := "v"} 1 && twice.ended {b := "v"} 1 &&
    old.model == {b := "v"} && old.state.awaiting && new.ended {b := "vw"} 2

/-- Two windows ask while one transfer is under way. The second request is refused at once and does not
get the text of the first one. If the keyboard left the first window, nobody gets it. -/
private def competing (fonts : LayoutFonts lim) : Bool := verdict do
  let asked ← launch fonts fields >>= (·.enter 1) >>= fun p => {p with hold := true}.paste 1
  let both ← asked.enter 0 >>= (·.paste 0)
  let first ← both.release
  let second ← asked.focus 1 10 >>= (·.enter 0) >>= (·.paste 0)
  let id := asked.state.transfer?
  let answer ← second.release
  let next ← {answer with hold := false}.paste 0
  let alone ← asked.release
  -- The callback of the host has no field, so its transfer goes on while the other window asks.
  let host ← launch fonts app false >>= (·.focus 0) >>= fun p => {p with hold := true}.paste 0
  let field ← host.enter 1 >>= (·.paste 1)
  let served ← field.release
  let later ← {served with hold := false,parts := [.text "w"]}.paste 1
  return id.isSome && both.state.transfer? == id && first.ended {b := "v"} 1 [a] &&
    second.conversions == 1 && second.state.transfer? == id && answer.ended {} 1 [a,b] &&
    next.idle && next.model == {a := "v"} && next.conversions == 2 && alone.ended {b := "v"} 1 &&
    field.conversions == 1 && field.model == {} &&
    served.idle && served.model == {host := ["v"]} && served.conversions == 1 &&
    later.idle && later.model == {host := ["v"],b := "w"} && later.conversions == 2

/-- The window closes and opens again under the same name. The text for the old one reaches nobody, and
the new one pastes for itself. -/
private def replaced (fonts : LayoutFonts lim) : Bool := verdict do
  let asked ← launch fonts fields >>= (·.enter 1) >>= fun p => {p with hold := true}.paste 1
  let close := frame (#[161,32,asked.serial,0] ++ word (asked.tops[1]?.getD 0) ++ #[101,0,0,0,102])
  let closed ← asked.step (.display close)
  let opened ← closed.step (.reopen b.key)
  let ready ← opened.enter 2
  let late ← {ready with late := asked.late}.release
  let next ← {late with hold := false,parts := [.text "w"]}.paste 2
  let owner := next.state.runtime.bind fun m => m.state.roster.owner? b.key
  return closed.idle && closed.denied == [b] && opened.tops.length == 3 && owner.any (·.birth > b.birth) &&
    late.ended {} 1 [b] && next.ended {b := "w"} 2 [b]

/-- The slot changes while its command waits for the wire: another text, another window or, as the
control, the same command again. Only the approved one takes the clipboard. -/
private def substituted (fonts : LayoutFonts lim) (other : Option (Owner × String)) : Option Peer := do
  let wire (p : Peer) (f : MultiSession.State lim → Option (MultiSession.State lim)) : Option Peer := do
    return {p with state := {p.state with session := some (← f (← p.state.session))}}
  let p ← launch fonts fields >>= (·.enter 1) >>= (·.paste 1)
  let p ← wire p fun w => (w.submitSelection a 99 .primary (.read .targets)).toOption
  -- The command goes into the slot by hand, with a new gesture of its window: the key map has no C.
  let rt ← p.state.runtime
  let w ← rt.state.windows[b]?
  let (route,token) := w.host.route.activation.choose .key
  let w := {w with host.route.activation := route}
  let token ← token
  let command (text : String) : Commands.Receipt Msg Empty :=
    ⟨.clipboardWrite token text,.privileged token (.clipboardWrite text)⟩
  let rt := {rt with state.windows := rt.state.windows.insert b w,clipboard := some (b,command "one")}
  let p ← {p with state := {p.state with runtime := some rt}}.step .pump
  guard (p.claims == 0 && !p.state.awaiting)
  let rt ← p.state.runtime
  let rt := match other with
    | some (o,text) => {rt with clipboard := some (o,command text)}
    | none => rt
  let p ← wire {p with state := {p.state with runtime := some rt}} fun w =>
    some {w with selections := {now := w.selections.now}}
  p.step .pump

private def payloads (fonts : LayoutFonts lim) : Bool := verdict do
  let control ← substituted fonts none
  let text ← substituted fonts (some (b,"two"))
  let owner ← substituted fonts (some (a,"one"))
  return control.claims == 1 && control.permits == [[true,false,false,true,false]] && control.denied.isEmpty && control.idle &&
    text.claims == 0 && text.denied == [b] && text.idle && owner.claims == 0 && owner.denied.length == 1 &&
    owner.idle

/-- The acceptance cases of the plan, on the wire. -/
def suite : Suite where
  name := "x11.scopedClipboard"
  run := do
    let .ok face := Face.parse lim (← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf")
      | return ← expect "scoped clipboard font" false
    let fonts := LayoutFonts.single face
    let c1 ← expect "a real paste key asks once, for a field and for the host" (synthetic fonts false)
    let c2 ← expect "a paste key that another program sent asks for nothing" (synthetic fonts true)
    let c3 ← expect "a held key: one text each time in a field, one text at all for the host" (repeats fonts)
    let c4 ← expect "a command of the program gets nothing after any key" (unrelated fonts)
    let c5 ← expect "no class, mode, callback, window or field: no request" (missing fonts)
    let c6 ← expect "the exact deadline and one nanosecond beside it" (deadlines fonts)
    let c7 ← expect "the keyboard leaves before the answer, and comes back" (blurred fonts)
    let c8 ← expect "the keyboard leaves before the request goes out" (blurredWait fonts true && blurredWait fonts false)
    let c9 ← expect "malformed, oversized and refused answers" (malformed fonts)
    let d0 ← expect "a refused paste does not tell the length of the text" (silent fonts)
    let d1 ← expect "an answer two and three times" (duplicated fonts 1 && duplicated fonts 2 && duplicated fonts 3)
    let d2 ← expect "two windows ask at the same time" (competing fonts)
    let d3 ← expect "the window that asked was replaced" (replaced fonts)
    let d4 ← expect "another text or window in the slot" (payloads fonts)
    return c1+c2+c3+c4+c5+c6+c7+c8+c9+d0+d1+d2+d3+d4

end Tests.X11.ScopedClipboard
