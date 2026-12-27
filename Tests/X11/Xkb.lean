import LeanGtk.Backend.X11.Windows
import Tests.Kit.Suite

/-! # XKB on the X11 connection (Plan.md §4.10 B-3, B-6, docs/requests-plan-2.md §4.2)

A peer that has XKB, lacks it, declines it or refuses it, the notices of a new layout, and the answers
to `XkbGetMap`: good, refused, and split by a change of the layout. A real
server is asked by `scripts/x11-keys.sh`.
-/

namespace Tests.X11.Xkb
open LeanGtk LeanGtk.Bytes LeanGtk.X11 LeanGtk.X11.Wire LeanGtk.X11.MultiSession
open WindowRoster (Owner)

private abbrev S := MultiSession.State .default
private def owner : Owner := ⟨.main,1⟩

private def screen : Setup.Screen :=
  ⟨42,44,0xffffff,0,0,320,240,100,80,1,1,53,0,false,24,
    #[⟨24,#[⟨53,4,8,256,0xff0000,0xff00,0xff⟩]⟩]⟩

private def info : Setup.Info :=
  ⟨1,256,3,0,{},65535,false,false,32,32,8,9,#[⟨24,32,32⟩],#[screen]⟩

private def packet (p : Array UInt8) : ByteArray := ⟨p ++ Array.replicate (32-p.size) 0⟩

/-- How the peer treats XKB. Its opcode is 140 and its event code 85. -/
private inductive Peer where
  | absent | declines | refuses | deaf | agrees
  /-- It refuses `XkbGetMap`, answers it with nonsense, or leaves out a key of the setup. -/
  | mapless | garbled | short
  deriving DecidableEq

private def failure (n minor : UInt8) : ByteArray := packet #[0,10,n,0,0,0,0,0,minor,0,140]

/-- Key 8 is Q of `de,ru`, key 9 is AltGr. -/
private def symbols : ByteArray :=
  (Values.ofList 0 [0x71,0x51,0x6ca,0x6ea,0x40,0x7d9, 0xfe03,0,0,0,0,0]).words

private def record (layouts : UInt8) (syms : List UInt32) : ByteArray :=
  let width := syms.length / layouts.toNat
  ⟨#[0,0,0,0,layouts,width.toUInt8,syms.length.toUInt8,0]⟩ ++ (Values.ofList 0 syms).words

/-- The answer to `XkbGetMap` for these keys from key 8. -/
private def keySymbols (n : UInt8) (keys : List (UInt8 × List UInt32)) : ByteArray :=
  let body := keys.foldl (fun b (g,syms) => b ++ record g syms) .empty
  let total := keys.foldl (fun n k => n + k.2.length) 0
  ⟨#[1,3,n,0,(2 + body.size/4).toUInt8,0,0,0,0,0,8,9,2,0,0,0,24,8,total.toUInt8,0,keys.length.toUInt8] ++
    Array.replicate 19 0⟩ ++ body

private def altGr : UInt8 × List UInt32 := (1,[0xfe03])
/-- Q of `us,de,ru`. The core table above would give й for AltGr+Q in the second layout. -/
private def threeLayouts : UInt8 × List UInt32 :=
  (3,[0x71,0x51,0,0, 0x71,0x51,0x40,0x7d9, 0x6ca,0x6ea,0,0])

private def reply (peer : Peer) (n : UInt8) (request : ByteArray) : Option ByteArray :=
  match request[0]?.getD 0, request[1]?.getD 0 with
  | 16, _ => some (packet #[1,0,n,0,0,0,0,0,100+n])
  | 98, _ => some (if request.extract 8 17 == "XKEYBOARD".toUTF8 && peer != .absent then
      packet #[1,0,n,0,0,0,0,0,1,140,85] else packet #[1,0,n])
  | 20, _ => some (packet #[1,0,n])
  | 101, _ => some (packet #[1,6,n,0,12] ++ symbols)
  | 119, _ => some (packet #[1,1,n,0,2] ++ ⟨#[0,0,0,0,0,0,0,9]⟩)
  | 140, 0 => match peer with
    | .refuses => some (failure n 0)
    | .declines => some (packet #[1,0,n,0,0,0,0,0,1])
    | _ => some (packet #[1,1,n,0,0,0,0,0,1])
  | 140, 8 => match peer with
    | .mapless => some (failure n 8)
    | .garbled => some ((keySymbols n [threeLayouts,altGr]).set! 46 1)
    | .short => some (keySymbols n [threeLayouts])
    | _ => some (keySymbols n [threeLayouts,altGr])
  | 140, _ => if peer == .deaf then some (failure n 1) else none
  | 43, _ => some (packet #[1,0,n])
  | _, _ => none

private def feed (s : S) (b : ByteArray) : Option (S × Events) := do
  let .ready t _ events next ← (s.receive (Reader.ofBytes b)).toOption | none
  guard (next.atEnd && !t.client.closed)
  return (t,events)

/-- Requests by opcode, those of XKB by 1400 and their minor opcode. -/
private def pump (peer : Peer) (s : S) : Option (S × List Nat × Events) := do
  let mut state := s
  let mut codes := #[]
  let mut events := #[]
  for _ in [:100] do
    let some w ← state.poll.toOption | return (state,codes.toList,events.toList)
    let code := (w.bytes[0]?.getD 0).toNat
    codes := codes.push (if code == 140 then 1400 + (w.bytes[1]?.getD 0).toNat else code)
    state := w.state
    if let some b := reply peer w.serial.toUInt8 w.bytes then
      let (next,more) ← feed state b
      state := next
      events := events ++ more.toArray
  none

private def launch (peer : Peer) (xkb := true) : Option (S × List Nat) := do
  let client ← (Client.start .default info).toOption
  let s ← (MultiSession.start {title := "",size := ⟨200,100⟩,xkb} client).toOption
  let (s,codes,_) ← pump peer s
  guard (s.ready && s.canOpen)
  let (s,_,_) ← pump peer (← (s.openWindow owner "Keys").toOption)
  guard (s.lookup owner).isSome
  return (s,codes.dropWhile (· == 16))

private def serial (s : S) : UInt8 := (s.client.seq.next-1).toUInt8

/-- A press of key 8. `high` is the byte of the state that holds the layout. -/
private def press (s : S) (low high : UInt8) (code : UInt8 := 2) (key : UInt8 := 8) : ByteArray :=
  packet #[code,key,serial s,0,0,0,0,0,42,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,10,0,10,0,low,high,1]

private def texts (s : S) (low high : UInt8) : Option (List String) := do
  let (_,events) ← feed s (press s low high)
  return events.filterMap fun
    | (_,.text (.commit t)) => some t
    | _ => none

private def notice (s : S) (kind : UInt8) (sent := false) : ByteArray :=
  packet #[if sent then 213 else 85,kind,serial s,0]

private def usesXkb (s : S) : Option Bool := do
  return (← (← s.lookup owner).translation.keymap).usesXkb

private def exact (s : S) : Option Bool := do
  return (← (← s.lookup owner).translation.keymap).isExact

private def discovery : Bool := Id.run do
  let some (_,[98,20,98,101,119]) := launch .agrees false | return false
  let some (s,codes) := launch .agrees | return false
  -- SelectEvents comes before the tables, so no change falls between the two.
  return codes == [98,98,20,98,1400,1401,101,1408,119] && usesXkb s == some true &&
    exact s == some true && s.refusedMaps == 0 &&
    texts s 0 0 == some ["q"] && texts s 0x80 0 == some ["q"] && texts s 0x81 0 == some ["Q"] &&
    texts s 0 0x20 == some ["q"] && texts s 0x80 0x20 == some ["@"] &&
    texts s 0x81 0x20 == some ["Ω"] && texts s 0 0x40 == some ["й"]

/-- Without a usable answer the core table is read, with XKB, the refusal is counted once for each
answer, and the connection goes on and asks again after a change. -/
private def refusals : Bool :=
  [Peer.mapless,.garbled,.short].all fun peer => Id.run do
    let some (s,codes) := launch peer | return false
    let core := fun (s : S) (n : Nat) => usesXkb s == some true && exact s == some false &&
      s.refusedMaps == n && !s.reloading && s.pending == 0 && texts s 0 0 == some ["q"] &&
      texts s 0x80 0 == some ["@"] && texts s 0 0x20 == some ["й"]
    if codes != [98,98,20,98,1400,1401,101,1408,119] || !core s 1 then return false
    let some (t,[]) := feed s (notice s 0) | return false
    let some (t,[101,1408,119],[]) := pump peer t | return false
    let some (u,[]) := feed t (notice t 0) | return false
    let some (u,_,[]) := pump .agrees u | return false
    return core t 2 && exact u == some true && u.refusedMaps == 2 && texts u 0 0x40 == some ["й"]

/-- The three requests of a refresh have left. The server answers `cut` of them for `us`, changes to
`de` and answers the rest. No table is made from the mixture, and the last one is that of `de`. -/
private def split (cut : Nat) : Bool := Id.run do
  let some (s,_) := launch .agrees | return false
  let some (s,[]) := feed s (notice s 0) | return false
  let us : List UInt32 := [0x71,0x51,0,0]
  let de : List UInt32 := [0x71,0x51,0x40,0x7d9]
  let answer := fun (syms : List UInt32) (n : UInt8) (request : ByteArray) =>
    match (request[0]?.getD (0 : UInt8)).toNat with
    | 101 => some (packet #[1,4,n,0,8] ++ (Values.ofList 0 (syms ++ [0xfe03,0,0,0])).words)
    | 140 => some (keySymbols n [(1,syms),altGr])
    | _ => reply .agrees n request
  let mut state := s
  let mut sent : Array (UInt8 × ByteArray) := #[]
  for _ in [:3] do
    let .ok (some w) := state.poll | return false
    state := w.state
    sent := sent.push (w.serial.toUInt8,w.bytes)
  let handled := (sent[0]?.map (·.1)).getD 0 + cut.toUInt8 - 1
  let feedAll := fun (state : S) (syms : List UInt32) (some_ : Array (UInt8 × ByteArray)) =>
    some_.foldlM (init := state) fun s (n,b) => do
      let (t,events) ← feed s (← answer syms n b)
      guard events.isEmpty
      return t
  let some t := feedAll state us (sent.extract 0 cut) | return false
  if cut == 3 && texts t 0x80 0 != some ["q"] then return false
  let some (t,[]) := feed t (packet #[85,0,handled,0]) | return false
  let some t := feedAll t de (sent.extract cut 3) | return false
  if (usesXkb t).isSome != (cut == 0) || t.reloading != (cut != 0) then return false
  state := t
  for _ in [:10] do
    let .ok next := state.poll | return false
    let some w := next | break
    let some b := answer de w.serial.toUInt8 w.bytes | return false
    let some (t,[]) := feed w.state b | return false
    state := t
  return !state.reloading && exact state == some true && texts state 0x80 0 == some ["@"] &&
    state.refusedMaps == 0

private def without : Bool := Id.run do
  let plain := fun (s : S) => usesXkb s == some false && s.client.xkb.ready?.isNone &&
    s.client.xkb.extension?.isNone && s.client.xkb.version.isNone &&
    texts s 0 0 == some ["q"] && texts s 0x80 0 == some ["й"]
  let some (a,x) := launch .absent | return false
  let some (b,y) := launch .declines | return false
  let some (c,z) := launch .refuses | return false
  return plain a && plain b && plain c && x == [98,98,20,98,101,119] &&
    y == [98,98,20,98,1400,101,119] && z == y

/-- A refused `SelectEvents` does not end the program. The states still hold the layout. -/
private def deaf : Bool := Id.run do
  let some (s,codes) := launch .deaf | return false
  return codes == [98,98,20,98,1400,1401,101,1408,119] && usesXkb s == some true &&
    texts s 0 0x40 == some ["й"]

private def changes : Bool := Id.run do
  let some (s,_) := launch .agrees | return false
  -- Five in a row, of both kinds and a MappingNotify, as `scripts/xkb-notify-probe.py` shows them
  -- for a change of one key: one refresh. A key in between waits for it.
  let some (a,[]) := feed s (notice s 0) | return false
  let some (b,[]) := feed a (packet #[34,0,serial s,0,1,8,2]) | return false
  let some (b,[]) := feed b (notice s 1) | return false
  let some (c,[]) := feed b (press s 0 0x40) | return false
  let some (d,[]) := feed c (notice s 0) | return false
  -- Even when the request has left: the server had not seen it yet.
  let .ok (some w) := d.poll | return false
  let some (e,[]) := feed w.state (notice s 0) | return false
  let some (f,[]) := feed e (packet #[1,6,w.serial.toUInt8,0,12] ++ symbols) | return false
  let some (g,[1408,119],[(_,.key k),(_,.text (.commit "й"))]) := pump .agrees f | return false
  -- After the server has read the tables, another change needs another request.
  let .ok (some x) := a.poll | return false
  let some (h,[]) := feed x.state (notice x.state 0) | return false
  let some (i,[]) := feed h (packet #[1,6,x.serial.toUInt8,0,12] ++ symbols) | return false
  let some (j,[1408,119,101,1408,119],[]) := pump .agrees i | return false
  return k.down && a.reloading && !g.reloading && usesXkb g == some true && usesXkb j == some true &&
    (usesXkb a).isNone

private def ignored : Bool := Id.run do
  let some (s,_) := launch .agrees | return false
  let some (off,_) := launch .absent | return false
  let still := fun (s : S) (b : ByteArray) => match feed s b with
    | some (t,[]) => !t.reloading && (usesXkb t).isSome && t.pending == 0
    | _ => false
  -- Another kind, a sent event, another code, and a connection without XKB.
  let quiet := (List.range 256).all fun k => k < 2 || still s (notice s k.toUInt8)
  -- MappingNotify still works, on both connections.
  let core := fun (s : S) => match feed s (packet #[34,0,serial s,0,1,8,2]) with
    | some (t,[]) => t.reloading
    | _ => false
  return quiet && still s (notice s 0 true) && still s (notice s 1 true) &&
    still s (packet #[86,0,serial s,0]) && still off (notice off 0) && still off (notice off 1) &&
    core s && core off

/-- Bits 13 and 14 change nothing for the pointer, and never reach IBus. -/
private def layoutBits : Bool := Id.run do
  let some (s,_) := launch .agrees | return false
  let some (fresh,_) := launch .absent | return false
  let pointer := fun (s : S) (code detail low high : UInt8) => (feed s (press s low high code detail)).map (·.2)
  let same := [s,fresh].all fun s =>
    [((4 : UInt8),(1 : UInt8)),(4,4),(5,1),(6,0),(7,0),(8,0)].all fun (code,detail) =>
      [(0 : UInt8),1,4,0x80].all fun low => [(0x20 : UInt8),0x40,0x60].all fun high =>
        let plain := pointer s code detail low 0
        plain.isSome && pointer s code detail low high == plain
  let bare : Translate.State := {window := ⟨256,.window,1⟩}
  let motion := fun (state : UInt16) =>
    (Translate.step .default bare (.window bare.window 2
      ⟨6,false,some 2,.motion false ⟨100,42,256,0,0,0,1,1,state⟩ true⟩)).events
  let .ok (.ready _ _ [b] _) := s.receiveBatches (Reader.ofBytes (press s 0x80 0x40)) | return false
  let some key := b.key | return false
  return same && !(motion 5).isEmpty && motion 0x2005 == motion 5 && key.wire.state == 0x80 &&
    key.wire.symbol == 0x6ca

/-- The state of the request table rejects requests that nobody has agreed to. -/
private def guarded : Bool := Id.run do
  let .ok c := Client.start .default info | return false
  let ext : LeanGtk.X11.Xkb.Extension := ⟨140,85⟩
  return !(c.issue (.xkb ext .useExtension)).isOk && !(c.issue (.xkb ext .selectEvents)).isOk &&
    !(c.issue (.keySymbols ext 8 9)).isOk &&
    (c.issue Client.queryKeyboard).isOk

/-- Negotiation, refusals, notices of a new layout, and the layout bits of an event. -/
def suite : Suite where
  name := "x11.xkb"
  run := do
    let a ← expect "XKB is turned on before the first key table" discovery
    let b ← expect "absent, declined or refused: read as without XKB" without
    let c ← expect "refused SelectEvents leaves the connection open" deaf
    let d ← expect "one refresh for several notices" changes
    let e ← expect "other kinds and sent events are ignored" ignored
    let f ← expect "layout bits: pointer events and IBus" layoutBits
    let g ← expect "no request before an answer" guarded
    let h ← expect "XkbGetMap refused, garbled or short: the core table stays" refusals
    let mut n := a+b+c+d+e+f+g+h
    for cut in [0,1,2,3] do
      n := n + (← expect s!"a change after {cut} of the three answers leaves no mixed table" (split cut))
    return n

end Tests.X11.Xkb
