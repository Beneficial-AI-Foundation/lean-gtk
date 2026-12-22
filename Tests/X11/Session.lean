import LeanGtk.Backend.X11.Session
import Tests.Kit.Suite

/-! # Synthetic startup and steady-state transcripts (Plan.md §4.10) -/

namespace Tests.X11.Session
open LeanGtk LeanGtk.Bytes LeanGtk.X11 LeanGtk.X11.Wire

-- Tests.X11.Setup's synthetic server with just two keycodes.
private def packet : ByteArray :=
  ⟨#[1,0,11,0,0,0,29,0,
     7,0,0,0, 0,0,32,0, 255,255,31,0, 0,0,0,0,
     3,0,255,255, 1,1,0,1, 32,32,8,9, 0,0,0,0,
     88,89,90,0,
     24,32,32,0,0,0,0,0,
     42,0,0,0, 44,0,0,0, 255,255,255,0, 0,0,0,0, 0,0,0,0,
     0,4,0,3, 16,1,204,0, 1,0,1,0, 53,0,0,0, 0,1,24,1,
     24,0,1,0,0,0,0,0,
     53,0,0,0, 4,8,0,1, 0,0,255,0, 0,255,0,0, 255,0,0,0, 0,0,0,0]⟩

private def lim := {Limits.default with eventQueue := 8}
private def cfg : Startup.Config := {title := "Test",size := ⟨200,100⟩}
private abbrev S := X11.Session.State lim

private def frame (b : Array UInt8) : ByteArray := ⟨b ++ Array.replicate (32 - b.size) 0⟩

private def reply (code n : UInt8) : Option ByteArray :=
  match code with
  | 16 => some (frame #[1,0,n,0,0,0,0,0,100+n])
  | 98 => some (frame #[1,0,n,0,0,0,0,0,1,135])
  | 20 => some (frame #[1,8,n,0,3,0,0,0,31,0,0,0,0,0,0,0,12] ++ "Xft.dpi:144\n".toUTF8)
  | 135 => some (frame #[1,0,n,0,0,0,0,0,0,0,1])
  | 101 => some (frame #[1,2,n,0,4] ++ (Values.ofList 0 [97,65,98,66]).words)
  | 119 | 43 => some (frame #[1,0,n])
  | _ => none

private def accept (s : S) (bytes : ByteArray) : Option (S × List RawEvent) := do
  let .ready next _ events rest ← (s.receive (Reader.ofBytes bytes)).toOption | none
  guard rest.atEnd
  return (next,events)

-- Act as a local peer. Return each solicited response and never respond to a void.
private def pump (s : S) (codes : List UInt8) : Option S := do
  let mut state := s
  for code in codes do
    let some write ← state.poll.toOption | none
    guard (write.bytes[0]? == some code)
    state := write.state
    if code == 1 then
      let .createWindow 24 0x200000 42 _ _ 300 150 0 1 53 attrs ←
        (WindowRequest.decode lim state.client.caps write.bytes).toOption | none
      guard (attrs.mask == 0x280a)
    if let some b := reply code write.serial.toUInt8 then
      state := (← accept state b).1
  return state

private def startup : Option S := do
  let .need 2 ← (Startup.connect lim cfg (Reader.ofBytes (packet.extract 0 6))).toOption | none
  let .ready initial rest ← (Startup.connect lim cfg (Reader.ofBytes packet)).toOption | none
  guard rest.atEnd
  let s ← pump initial (List.replicate 7 16 ++ [98,20,135,1,55,101,119,18,18,18,18,18,8])
  let some raster := s.raster.toOption | none
  let .none ← s.poll.toOption | none
  guard (s.ready && !s.writable && s.pending == 0 && raster.w == 300 && raster.h == 150 &&
    s.scale.factor == 3/2 && s.client.caps.big == some 65536 &&
    (s.translation.bind (·.keymap)).isSome && s.target?.isSome)
  return s

private def steady (s : S) : Bool := Id.run do
  let op : PresentOp := ⟨⟨0,0,1,1⟩,.bgrx,⟨#[1,2,3,255]⟩⟩
  if (s.present (Array.replicate 9 op)).isOk then return false
  let .ok a := s.present #[op,op] | return false
  let some b := pump a [72] | return false
  let .ok (some sync) := b.poll | return false
  let .ok none := sync.state.poll | return false
  if !sync.retry || sync.state.pending != 1 || sync.bytes[0]? != some 43 then return false
  let some (c,[]) := accept sync.state (frame #[1,0,sync.serial.toUInt8]) | return false
  let some d := pump c [72] | return false
  let .ok e := d.setTitle "New" | return false
  let .ok f := e.setTitle "New" | return false
  let some g := pump f [18,18] | return false
  let .ok closing := g.close | return false
  let some done := pump closing [60,4,43] | return false
  return f.pending == 2 && done.client.closed && done.client.ids.rows.isEmpty &&
    !done.ready && !done.writable && !(done.present #[op]).isOk

private def eventLoop (s : S) : Bool := Id.run do
  let n := (s.client.seq.next-1).toUInt8
  let key := frame #[2,8,n,0,0,0,0,0,42,0,0,0,0,0,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]
  let some (a,[.key _,.text (.commit "a")]) := accept s key | return false
  let some (b,[]) := accept a (frame #[34,0,n,0,1,8,2]) | return false
  let some (c,[]) := accept b (frame #[34,0,n,0,0]) | return false
  -- A press and release arrive between MappingNotify and its replies.
  -- A superseded pair must neither drop nor replay either transition twice.
  let some (held,[]) := accept c key | return false
  let some (released,[]) := accept held (key.set! 0 3) | return false
  let some waiting := pump released [101,119,101] | return false
  let .ok (some mods) := waiting.poll | return false
  let some packet := reply 119 mods.serial.toUInt8 | return false
  let some (d,[.key down,.text (.commit "a"),.key up]) := accept mods.state packet | return false
  if !down.down || up.down || down.physical != up.physical then return false
  let mut full := c
  for _ in [:lim.eventQueue] do
    let some (next,[]) := accept full key | return false
    full := next
  if (accept full key).isSome then return false
  let serial := (d.client.seq.next-1).toUInt8
  let close := frame #[161,32,serial,0,0,0,32,0,101,0,0,0,102]
  let some (_,[.window .closeRequested]) := accept d close | return false
  return c.pending == 2 && d.pending == 0 && (d.translation.bind (·.keymap)).isSome

/-- Cover setup, DPI, negotiated lengths, properties, keyboard, retries and teardown. -/
def suite : Suite where
  name := "x11.session"
  run := do
    let some s := startup | return ← expect "setup to MapWindow" false
    let a ← expect "presentation barrier, title and graceful close" (steady s)
    let b ← expect "key, mapping races and WM_DELETE_WINDOW" (eventLoop s)
    return a+b

end Tests.X11.Session
