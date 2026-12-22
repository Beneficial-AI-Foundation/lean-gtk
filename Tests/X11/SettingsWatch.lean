import LeanGtk.Backend.X11.Loop
import Tests.Kit.Suite

/-! # XSETTINGS through the shared sequence queue (Plan.md §4.9–10) -/

namespace Tests.X11.SettingsWatch
open LeanGtk LeanGtk.Bytes LeanGtk.X11 LeanGtk.X11.Wire LeanGtk.X11.SettingsWatch

private def lim := {Limits.default with eventQueue := 5,displayReply := 128}
private def caps : Request.Caps := ⟨65535,none⟩
private def screen : Setup.Screen :=
  ⟨42,44,0xffffff,0,0,320,240,100,80,1,1,53,0,false,24,
    #[⟨24,#[⟨53,4,8,256,0xff0000,0xff00,0xff⟩]⟩]⟩
private def info : Setup.Info :=
  ⟨1,256,15,0,{},65535,false,false,32,32,8,9,#[⟨24,32,32⟩],#[screen]⟩
private def atoms : Atoms.Cache lim where
  entries := [("MANAGER".toUTF8,80),("_XSETTINGS_S0".toUTF8,81),("_XSETTINGS_SETTINGS".toUTF8,82)]
  entryBound := by decide
  bytesBound := by decide

private structure Trace where
  state : State lim
  seq : Sequence.State := {}

private def frame (a : Array UInt8) : ByteArray := ⟨a ++ Array.replicate (32-a.size) 0⟩
private def attrs (n mask : UInt8) : ByteArray :=
  frame #[1,0,n,0,3,0,0,0,53,0,0,0,1] ++ ⟨#[255,255,127,0,mask,0,0,0,0,0,0,0]⟩
private def owner (n id : UInt8) := frame #[1,0,n,0,0,0,0,0,id]
private def failure (n op : UInt8) := frame #[0,3,n,0,90,0,0,0,0,0,op]
private def property (n serial enabled : UInt8) (after : UInt8 := 0) : ByteArray :=
  frame #[1,8,n,0,11,0,0,0,82,0,0,0,after,0,0,0,44] ++
  ⟨#[0,0,0,0,serial,0,0,0,1,0,0,0,0,0,20,0]⟩ ++ "Gtk/EnableAnimations".toUTF8 ++
  ⟨#[serial,0,0,0,enabled,0,0,0]⟩
private def announce (n : UInt8) (selection : UInt8 := 81) :=
  frame #[161,32,n,0,42,0,0,0,80,0,0,0,11,0,0,0,selection,0,0,0,77]
private def notify (n : UInt8) (deleted : UInt8 := 0) (code : UInt8 := 28) :=
  frame #[code,0,n,0,90,0,0,0,82,0,0,0,17,0,0,0,deleted]
private def grab : ByteArray := ⟨#[36,0,1,0]⟩
private def release : ByteArray := ⟨#[37,0,1,0]⟩
private def query : ByteArray := ⟨#[23,0,2,0,81,0,0,0]⟩
private def select (id low high : UInt8) : ByteArray :=
  ⟨#[2,0,4,0,id,0,0,0,0,8,0,0,low,0,high,0]⟩
private def read : ByteArray := ⟨#[20,0,6,0,90,0,0,0,82,0,0,0,82,0,0,0,0,0,0,0,24,0,0,0]⟩

private def Trace.send (s : Trace) (expected : ByteArray) : Option Trace := do
  let some w ← (s.state.poll s.seq caps).toOption | none
  guard (w.bytes == expected)
  return ⟨w.state,w.seq⟩

private def Trace.receive (s : Trace) (packet : ByteArray) : Option Trace := do
  let d ← (Packet.exactBuffer (s.seq.read lim) packet).toOption
  guard (s.state.matchesDelivery d)
  return ⟨s.state.delivered d,d.state⟩

private def Trace.event (s : Trace) (packet : ByteArray) : Option Trace := do
  let e ← (ServerEvent.decode lim packet).toOption
  let n ← Client.eventSerial s.seq e
  return {s with state := s.state.observe n e}

private def Trace.idle (s : Trace) : Bool :=
  match s.state.poll s.seq caps with | .ok none => true | _ => false

private def discovery : Option Trace := do
  let s : Trace := {state := ← (start info 0 atoms).toOption}
  let s ← s.send ⟨#[3,0,2,0,42,0,0,0]⟩
  let s ← s.receive (attrs 1 8)
  let s ← s.send (select 42 8 2 ++ grab ++ query)
  guard (s.state.grabbed && s.seq.count == 3)
  return s

private def claimed : Option Trace := do
  let s ← (← discovery).receive (owner 4 90)
  let s ← s.send ⟨#[3,0,2,0,90,0,0,0]⟩
  let s ← s.receive (attrs 5 16)
  let s ← s.send (select 90 16 66 ++ release ++ query)
  guard (!s.state.grabbed && s.state.owner == some 90)
  return s

private def attached : Option Trace := do
  let s ← (← claimed).receive (owner 8 90)
  let s ← s.send read
  let s ← s.receive (property 9 255 0)
  guard (s.state.serial.isNone)
  let s ← (← s.send query).receive (owner 10 90)
  guard (s.idle && s.state.preferences.reduceMotion == some true && s.state.serial == some 255)
  return s

private def discoveryRaces : Option Unit := do
  let s ← (← discovery).receive (owner 4 0)
  let s ← (← s.send (release ++ query)).receive (owner 6 0)
  guard (s.idle && !s.state.grabbed && s.state.owner.isNone)
  let s ← s.event (announce 6 88)
  guard s.idle
  let s ← (← s.event (announce 6)).send (grab ++ query)
  -- The announcement advertises 77. Only the server can authorize 90.
  let s ← s.receive (owner 8 90)
  let s ← s.send ⟨#[3,0,2,0,90,0,0,0]⟩
  let s ← (← s.receive (failure 9 3)).send (release ++ query)
  guard (!s.state.grabbed)
  let s ← s.receive (owner 11 0)
  guard s.idle
  let s ← (← discovery).receive (owner 4 42)
  let s ← (← s.send (release ++ query)).receive (owner 6 42)
  guard (s.idle && s.state.owner.isNone)
  let s ← (← claimed).receive (failure 6 2)
  let s ← s.receive (owner 8 0)
  guard (s.idle && s.state.owner.isNone && !s.state.grabbed)

private def refresh : Option Unit := do
  let s ← (← attached).event (notify 10 0 156)
  guard s.idle
  let s ← (← s.event (notify 10)).send read
  let mut repeated := s
  for _ in [:30] do repeated ← repeated.event (notify 11)
  let s ← (← repeated.receive (property 11 1 1)).send query
  let s ← s.receive (owner 12 90)
  guard (s.state.serial == some 255)
  let s ← (← s.send read).receive (property 13 0 1)
  let s ← (← s.send query).receive (owner 14 90)
  guard (s.state.serial == some 0 && s.state.preferences.reduceMotion == some false && s.idle)
  let s ← s.event (notify 14 1)
  guard (s.state.preferences == {})
  let s ← (← s.send read).receive (property 15 9 0 4)
  let s ← (← s.send query).receive (owner 16 90)
  guard (s.idle && s.state.serial.isNone && s.state.preferences == {})

private def retirement : Option Unit := do
  let s ← attached
  let (w,m) := s.state.otherMask 90 32
  guard (m == 0x420020 && (w.otherMask 42 1).2 == 0x20001)
  let s ← (← ({s with state := w} : Trace).event (announce 10)).send read
  let s ← (← s.receive (property 11 8 1)).send query
  let s ← s.receive (owner 12 91)
  guard (s.state.preferences == {})
  let s ← s.send (select 90 32 0 ++ ⟨#[43,0,1,0]⟩)
  let s ← s.receive (frame #[1,0,14])
  let _ ← s.send (grab ++ query)
  let s ← (← (← attached).event (notify 10)).send read
  let s ← s.event (frame #[17,0,11,0,90,0,0,0,90])
  guard (s.state.owner.isNone && s.state.preferences == {})
  let s ← s.receive (property 11 3 1)
  let _ ← s.send (grab ++ query)
  pure ()

private def pressure : Option Unit := do
  let s : Trace := {state := ← (start info 0 atoms).toOption}
  let mut seq := s.seq
  for i in [:4] do
    let some x ← (seq.issue lim caps (.graphics .noOperation) i).toOption | none
    seq := x.state
  let s ← ({s with seq} : Trace).send ⟨#[43,0,1,0]⟩
  guard (s.seq.locked && !s.state.grabbed)
  let s ← s.receive (frame #[1,0,5])
  let _ ← s.send ⟨#[3,0,2,0,42,0,0,0]⟩
  pure ()

-- Simulate extra same-connection traffic before the release batch, even
-- though the normal scheduler should defer all unrelated writes.
private def grabbedFence : Option Unit := do
  let s ← discovery
  let stop ← s.state.shutdown s.seq caps
  guard (stop.bytes == release && stop.serial == 5)
  let s ← s.receive (owner 4 90)
  let s ← s.send ⟨#[3,0,2,0,90,0,0,0]⟩
  let s ← s.receive (attrs 5 16)
  let mut seq := s.seq
  for i in [:4] do
    let some x ← (seq.issue lim caps (.graphics .noOperation) i).toOption | none
    seq := x.state
  let s ← ({s with seq} : Trace).send ⟨#[43,0,1,0]⟩
  guard (s.seq.locked && s.state.grabbed && s.idle)
  let s ← s.receive (frame #[1,0,10])
  guard (!s.seq.locked && s.state.grabbed)
  let s ← s.send (select 90 16 66 ++ release ++ query)
  guard (!s.state.grabbed && (s.state.shutdown s.seq caps).isNone)
  let _ ← (← s.receive (owner 13 90)).send read
  pure ()

-- Only a BadWindow for the actual pending manager ID may survive. Even
-- after queuing UngrabServer the driver stays exclusive until the reply.
private def integration : Option Unit := do
  let c ← (Client.start lim info).toOption
  let t ← (← discovery).receive (owner 4 90)
  let t ← t.send ⟨#[3,0,2,0,90,0,0,0]⟩
  let client := {c with seq := t.seq,settings := some t.state}
  let .ready bad (.response _) _ ← (client.receiveSettings
    (Reader.ofBytes (frame #[0,3,5,0,91,0,0,0,0,0,3]))).toOption | none
  guard bad.closed
  let .ready ok .ignored _ ← (client.receiveSettings (Reader.ofBytes (failure 5 3))).toOption | none
  guard (!ok.closed && ok.settings.any (·.critical))
  let some (released,b) ← ok.pollSettings.toOption | none
  guard (b == release ++ query && released.settings.any (·.critical))
  let .ready done .ignored _ ← (released.receiveSettings (Reader.ofBytes (owner 7 0))).toOption | none
  guard (!done.closed && !done.settings.any (·.critical))
  let .ready hint .ignored _ ← (done.receiveSettings (Reader.ofBytes (announce 7))).toOption | none
  let some (_,again) ← hint.pollSettings.toOption | none
  guard (again == grab ++ query)

private def deadline : Option Unit := do
  let initial : Driver.Loop.State Unit Unit Unit Unit Unit := {}
  let out : X11.Multi.Output Unit Unit := {display := grab ++ query}
  let held ← (initial.sent out 1 none 123 true).toOption
  let next ← (held.sent out 2 none 400000123 true).toOption
  guard (next.grabUntil == some 500000123 && !(next.sent out 1 none 500000123 true).isOk)
  let released ← (next.sent out 1 none 450000123).toOption
  guard released.grabUntil.isNone

/-- Real request bytes and decoded, correlated manager, property and error packets. -/
def suite : Suite where
  name := "x11.settings-watch"
  run := do
    let a ← expect "root watch, MANAGER and BadWindow release" discoveryRaces.isSome
    let b ← expect "coalescing, deletion, truncated snapshots" refresh.isSome
    let c ← expect "owner recheck, masks, destruction during a read" retirement.isSome
    let d ← expect "sequence pressure displaces the whole batch" pressure.isSome
    let e ← expect "same-client fence while grabbed, shutdown release" grabbedFence.isSome
    let f ← expect "recover only correlated manager loss and keep foreign events out" integration.isSome
    let g ← expect "progress does not renew the exclusive deadline" deadline.isSome
    return a+b+c+d+e+f+g

end Tests.X11.SettingsWatch
