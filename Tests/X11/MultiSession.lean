import LeanGtk.Backend.X11.Windows
import Tests.Kit.Suite

/-! # Interleaved X11 client transcripts (Plan.md §4.10 B-2 through B-8) -/

namespace Tests.X11.MultiSession
open LeanGtk LeanGtk.Bytes LeanGtk.X11 LeanGtk.X11.Wire LeanGtk.X11.MultiSession
open WindowRoster (Owner)

private def lim := {Limits.default with eventQueue := 18}
private abbrev S := MultiSession.State lim
private def cfg : Startup.Config := {title := "Test",size := ⟨200,100⟩}
private def first : Owner := ⟨.main,1⟩
private def other : Owner := ⟨.named "other",1⟩

private def screen : Setup.Screen :=
  ⟨42,44,0xffffff,0,0,320,240,100,80,1,1,53,0,false,24,
    #[⟨24,#[⟨53,4,8,256,0xff0000,0xff00,0xff⟩]⟩]⟩

-- Four IDs suffice for exactly two windows with GCs and no private colormap.
private def info : Setup.Info :=
  ⟨1,256,3,0,{},65535,false,false,32,32,8,9,#[⟨24,32,32⟩],#[screen]⟩

private def packet (p : Array UInt8) : ByteArray :=
  ⟨p ++ Array.replicate (32-p.size) 0⟩

private def reply (op n : UInt8) (request : ByteArray) : Option ByteArray :=
  match op with
  | 16 => some (packet #[1,0,n,0,0,0,0,0,100+n])
  | 98 => some (if request.extract 8 20 == "BIG-REQUESTS".toUTF8 then
      packet #[1,0,n,0,0,0,0,0,1,135] else packet #[1,0,n])
  | 20 => some (packet #[1,8,n,0,3,0,0,0,31,0,0,0,0,0,0,0,12] ++ "Xft.dpi:144\n".toUTF8)
  | 135 => some (packet #[1,0,n,0,0,0,0,0,0,0,1])
  | 101 => some (packet #[1,2,n,0,4] ++ (Values.ofList 0 [97,65,98,66]).words)
  | 119 | 43 => some (packet #[1,0,n])
  | _ => none

private def feed (s : S) (b : ByteArray) : Option (S × Events) := do
  let .ready t _ events next ← (s.receive (Reader.ofBytes b)).toOption | none
  guard next.atEnd
  return (t,events)

-- Replay both entry points from the same immutable session. Grouping
-- must preserve the legacy local stream, with no missing or extra text.
private def batched (s : S) (b : ByteArray) : Option (S × List MultiSession.Batch) := do
  let .ready t _ batches next ← (s.receiveBatches (Reader.ofBytes b)).toOption | none
  let (_,events) ← feed s b
  guard (next.atEnd && flatten batches == events)
  return (t,batches)

private structure Trace where
  state : S
  codes : List UInt8
  events : Events
  packets : Array ByteArray
  batches : List MultiSession.Batch

-- A strict peer consumes each complete packet before replying, including
-- forced sequence barriers. An unexpected stall or excessive traffic fails.
private def pump (s : S) (dead := false) : Option Trace := do
  let mut state := s
  let mut packets := #[]
  let mut codes := #[]
  let mut batches := #[]
  for _ in [:100] do
    let some w ← state.poll.toOption | do
      guard (state.pending == 0 && !state.writable)
      return ⟨state,codes.toList,flatten batches.toList,packets,batches.toList⟩
    let code ← w.bytes[0]?
    guard (w.serial == state.client.seq.next && w.bytes.size ≤ lim.displayReply)
    if w.retry then
      guard (code == 43 && w.owner.isNone && !w.mapped && w.state.pending == state.pending)
    else
      guard (w.mapped == (code == 8))
      codes := codes.push code
      packets := packets.push w.bytes
    state := w.state
    let response := if dead && code == 101 then
        some (packet #[1,2,w.serial.toUInt8,0,4] ++ (Values.ofList 0 [0xfe51,0,101,69]).words)
      else reply code w.serial.toUInt8 w.bytes
    if let some bytes := response then
      let (next,raw) ← batched state bytes
      batches := batches ++ raw.toArray
      state := next
  none

private def launch (setup := info) : Option Trace := do
  let client ← (Client.start lim setup).toOption
  let s ← (MultiSession.start cfg client).toOption
  guard (!s.ready && !(s.openWindow first "Too soon").isOk)
  let trace ← pump s
  guard (trace.state.ready && trace.state.canOpen && trace.state.scale.factor == 3/2 &&
    trace.state.client.caps.big == some 65536)
  return trace

private def create (s : S) (o : Owner) (name : String) (options : WindowOptions := {}) :
    Option Trace := do
  let opening ← (s.openWindow o name options).toOption
  guard (!opening.canOpen && opening.opening? == some o && !(opening.present o #[]).isOk)
  let r ← pump opening
  guard (r.state.canOpen && (r.state.lookup o).isSome)
  return r

private def two : Option S := do
  let r ← launch
  guard (r.codes == List.replicate 9 16 ++ [98,20,135,98,101,119])
  let a ← create r.state first "Main"
  guard (a.codes == [1,55,18,18,18,18,18,8] && !(a.state.openWindow first "dup").isOk)
  let b ← create a.state other "Second" {fullScreen := true,initial := some ⟨80,60⟩}
  guard (b.codes == [1,55,18,18,18,18,18,18,8])
  let .createWindow 24 258 42 _ _ 120 90 0 1 53 _ ←
    (WindowRequest.decode lim b.state.client.caps (← b.packets[0]?)).toOption | none
  let .changeProperty 0 258 108 4 32 atoms ←
    (WindowRequest.decode lim b.state.client.caps (← b.packets[7]?)).toOption | none
  guard (atoms == Fields.w32 109 && b.state.client.ids.rows.length == 4)
  guard (!(b.state.openWindow ⟨.number 3,1⟩ "Exhausted").isOk)
  return b.state

private def op (n : UInt8) : PresentOp := ⟨⟨0,0,1,1⟩,.bgrx,⟨#[n,2,3,255]⟩⟩

private def uploads (s : S) : Bool := Id.run do
  let .ok one := s.present other #[op 9] | return false
  let .ok both := one.present first #[op 1] | return false
  let .ok (some sync) := both.poll | return false
  let .ok none := sync.state.poll | return false
  let some (ready,[]) := feed sync.state (packet #[1,0,sync.serial.toUInt8]) | return false
  let some t := pump ready | return false
  let #[x,y] := t.packets | return false
  let .ok (.putImage 2 258 259 1 1 0 0 0 24 b) := GraphicsRequest.decode lim s.client.caps x
    | return false
  let .ok (.putImage 2 256 257 1 1 0 0 0 24 a) := GraphicsRequest.decode lim s.client.caps y
    | return false
  let wrong := {(op 3) with format := .rgba}
  return sync.retry && sync.state.pending == 2 && t.codes == [72,72] &&
    b == (op 9).bytes && a == (op 1).bytes && !(s.present first #[wrong]).isOk &&
    !(s.present other (Array.replicate 19 (op 4))).isOk

private def serial (s : S) := (s.client.seq.next-1).toUInt8

private def key (code wid n : UInt8) (physical := (8 : UInt8)) (state := (0 : UInt8)) :=
  packet #[code,physical,n,0,0,0,0,0,42,0,0,0,wid,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,state,0,1]

private def routing (s : S) : Bool := Id.run do
  let n := serial s
  let some (a,[(x,.key k),(_,.text (.commit "a"))]) := feed s (key 2 0 n) | return false
  let some (b,[(y,.key h),(_,.text (.commit "a"))]) := feed a (key 2 2 n) | return false
  let some (c,[(z,.key repeated),_]) := feed b (key 2 0 n) | return false
  let changed := packet #[22,0,n,0,2,1,0,0,2,1,0,0,0,0,0,0,0,0,0,0,90,0,60,0]
  let some (d,[(owner,.window (.resized size))]) := feed c changed | return false
  let .ok main := d.raster first | return false
  let .ok second := d.raster other | return false
  let .ok (.need 5) := d.receive (Reader.ofBytes (changed.extract 0 3)) | return false
  let some (_,[]) := feed d (key 130 0 n) | return false
  return x == first && y == other && z == first && !k.repeat && !h.repeat && repeated.repeat &&
    owner == other && size == ⟨60,40⟩ && main.w == 300 && main.h == 150 &&
    second.w == 90 && second.h == 60

private def composition (s : S) : Bool := Id.run do
  let n := serial s
  let notify := fun serial => packet #[34,0,serial,0,1,8,2]
  let e := fun wid => key 2 wid n 9
  let some (a,[]) := feed s (notify n) | return false
  let some (b,[]) := feed a (key 2 0 n) | return false
  let some (c,[]) := feed b (e 2) | return false
  -- A second notification splits the deferred prefix from its suffix.
  let some (d,[]) := feed c (notify n) | return false
  let some (f,[]) := feed d (e 0) | return false
  let some t := pump f true | return false
  let [start,letter,cancel,second] := t.batches | return false
  if start.key.isSome || cancel.key.isSome ||
      letter.key.map (·.wire.symbol) != some 101 || second.key.map (·.wire.symbol) != some 101 then
    return false
  let [(x,.key begin),(y,.key _),(_,.text (.commit "e")),(z,.text .cancel),
       (w,.key _),(_,.text (.commit "e"))] := t.events | return false
  let m := serial t.state
  let some (g,[(_,.key again)]) := feed t.state (key 2 0 m) | return false
  let some (h,[(q,.text .cancel)]) := feed g (notify m) | return false
  let some (_,[]) := feed h (notify m) | return false
  return x == first && y == other && z == first && w == first && q == first &&
    begin.composition == .start && again.composition == .start

private def refresh (s : S) : Bool := Id.run do
  let n := serial s
  let some (a,[]) := feed s (packet #[34,0,n,0,1,8,2]) | return false
  let some (b,[]) := feed a (key 2 2 n) | return false
  let some (c,[]) := feed b (packet #[34,0,n,0,0]) | return false
  let some (d,[]) := feed c (key 2 0 n) | return false
  let some (e,[]) := feed d (key 3 2 n) | return false
  let some t := pump e | return false
  let [(o,.key x),(_,.text (.commit "a")),(p,.key y),(_,.text (.commit "a")),(q,.key z)] :=
    t.events | return false
  let some main := t.state.lookup first | return false
  let some doc := t.state.lookup other | return false
  let mut full := a
  for _ in [:lim.eventQueue] do
    let some (next,[]) := feed full (key 3 0 n) | return false
    full := next
  return t.codes == [101,119,101,119] && o == other && p == first && q == other &&
    x.down && !x.repeat && y.down && !y.repeat && !z.down &&
    main.translation.held != 0 && doc.translation.held == 0 &&
    main.translation.revision == 2 && doc.translation.revision == 2 &&
    (feed full (key 3 0 n)).isNone

private def filterBatches (s : S) : Bool := Id.run do
  let n := serial s
  let press := key 2 2 n 8 1
  let some (_,[]) := batched s (key 130 2 n) | return false
  let some (a,[live]) := batched s press | return false
  let some k := live.key | return false
  let some (_,[repeated]) := batched a press | return false
  if !repeated.key.any (·.native.key.repeat) then return false
  let some (b,[]) := batched s (packet #[34,0,n,0,1,8,2]) | return false
  let some (c,[]) := batched b press | return false
  let some (d,[]) := batched c (key 3 2 n) | return false
  let some (e,[]) := batched d (packet #[10,0,n,0,2,1]) | return false
  let some (f,[]) := batched e (packet #[9,0,n,0,0,1]) | return false
  let some (g,[]) := batched f (key 2 0 n) | return false
  let some t := pump g | return false
  let [down,up,lose,gain,last] := t.batches | return false
  let some x := down.key | return false
  let some y := up.key | return false
  let some z := last.key | return false
  -- Ten deferred presses fit in eighteen slots, but their twenty
  -- translated events do not. Reject the entire replay.
  let mut full := b
  for _ in [:10] do
    let some (next,[]) := batched full press | return false
    full := next
  return k.owner == other && k.wire == ⟨65,0,1⟩ && k.native.printable == some 'A' &&
    live.events == [.key k.native.key,.text (.commit "A")] &&
    down.owner == other && x.owner == other && x.native == k.native && x.wire == k.wire &&
    down.events == live.events && up.owner == other && y.owner == other &&
    y.wire == ⟨97,0,0x40000000⟩ && y.native.printable.isNone && up.events == [.key y.native.key] &&
    lose.owner == other && lose.key.isNone && lose.events == [.window (.focus false)] &&
    gain.owner == first && gain.key.isNone && gain.events == [.window (.focus true)] &&
    last.owner == first && z.owner == first && z.wire == ⟨97,0,0⟩ &&
    last.events == [.key z.native.key,.text (.commit "a")] && (pump full).isNone

private def metadata (s : S) : Bool := Id.run do
  let opts : WindowOptions := {minimum := some ⟨40,30⟩}
  let .ok a := s.update other "Rename" opts | return false
  let .ok b := a.update other "Rename" opts | return false
  let some t := pump b | return false
  let #[_,_,size,msg] := t.packets | return false
  let .ok (.changeProperty 0 258 40 41 32 data) :=
    WindowRequest.decode lim s.client.caps size | return false
  let .ok (.sendEvent false 42 0x180000 event) :=
    WindowRequest.decode lim s.client.caps msg | return false
  let n := serial t.state
  let close := packet #[161,32,n,0,2,1,0,0,101,0,0,0,102]
  let ping := packet #[161,32,n,0,0,1,0,0,101,0,0,0,103,0,0,0,9,0,0,0,0,1]
  let some (c,[(target,.window .closeRequested)]) := feed t.state close | return false
  let some (d,[]) := feed c ping | return false
  let .ok (some pong) := d.poll | return false
  return target == other && t.codes == [18,18,18,25] && b.pending == 4 &&
    data[20]? == some 60 && data[24]? == some 45 &&
    event.extract 4 20 == (Values.ofList 0 [258,108,0,109]).words &&
    pong.owner == some first && pong.bytes[0]? == some 25

private def retire (s : S) : Bool := Id.run do
  let some old := s.lookup first | return false
  let .ok a := s.present first #[op 1] | return false
  let .ok b := a.closeWindow first | return false
  let .ok c := b.present other #[op 2] | return false
  let next : Owner := ⟨first.key,2⟩
  if (b.present first #[op 3]).isOk || (b.closeWindow first).isOk ||
      (b.openWindow next "Too soon").isOk then return false
  let some (_,[]) := feed c (key 2 0 (serial s)) | return false
  let some closed := pump c | return false
  if closed.codes != [72,60,4,43,72] || closed.state.client.ids.rows.length != 2 ||
      (closed.state.openWindow first "Stale").isOk then return false
  let some reopened := create closed.state next "Reopened" | return false
  let some fresh := reopened.state.lookup next | return false
  let some (_,[]) := batched reopened.state (key 2 0 (serial s)) | return false
  let some (_,[b]) := batched reopened.state (key 2 0 (serial reopened.state)) | return false
  if b.key.map (·.owner) != some next then return false
  let some (_,[(owner,.key _),_]) := feed reopened.state (key 2 0 (serial reopened.state))
    | return false
  let .ok final := reopened.state.close | return false
  let some done := pump final | return false
  return owner == next && fresh.window.id == old.window.id && fresh.window.birth > old.window.birth &&
    fresh.gc.id == old.gc.id && !reopened.state.client.ids.live old.gc &&
    !(reopened.state.update first "Stale" {}).isOk &&
    done.codes == [60,4,43,60,4,43,43] && done.state.client.closed &&
    done.state.client.ids.rows.isEmpty && done.state.slots.isEmpty && !done.state.writable

private def privateMap : Bool := Id.run do
  let alt := {info with resourceMask := 7,screens := #[{screen with rootVisual := 54}]}
  let some r := launch alt | return false
  let some cm := r.state.colormap | return false
  let some a := create r.state first "A" | return false
  let some b := create a.state other "B" | return false
  let .ok c := b.state.closeWindow first | return false
  let some mid := pump c | return false
  let .ok final := mid.state.close | return false
  let some done := pump final | return false
  return (r.codes.filter (· == 78)).length == 1 && cm.kind == .colormap &&
    mid.state.client.ids.live cm && mid.state.client.ids.rows.length == 3 &&
    done.codes == [60,4,43,79,43] && done.state.client.closed && done.state.client.ids.rows.isEmpty

private def loss (s : S) : Bool := Id.run do
  let n := serial s
  let some (next,[(a,.window .disconnected),(b,.window .disconnected)]) :=
    feed s (packet #[17,0,n,0,2,1,0,0,2,1]) | return false
  return next.client.closed && !next.writable && !next.ready &&
    a == first && b == other && !(next.present first #[op 0]).isOk

/-- Discovery, two top levels on one client, interleaved input and teardown. -/
def suite : Suite where
  name := "x11.multiSession"
  run := do
    let some s := two | return ← expect "shared discovery and independent window creation" false
    let a ← expect "ordered pixel destinations across a forced barrier" (uploads s)
    let b ← expect "per-window held keys, geometry, fragmented input" (routing s)
    let c ← expect "deferred interleaved events across superseded mappings" (refresh s)
    let d ← expect "title, mapped hints, full-screen exit, ping and delete owner" (metadata s)
    let e ← expect "release fence, XID reuse, stale events and full teardown" (retire s)
    let f ← expect "one private colormap released after all windows" privateMap
    let g ← expect "unexpected resource loss disconnects all owners" (loss s)
    let h ← expect "Compose cancellation at buffered and live keyboard map boundaries" (composition s)
    let i ← expect "live and deferred keys, focus ordering and expanded budget" (filterBatches s)
    return a+b+c+d+e+f+g+h+i

end Tests.X11.MultiSession
