import LeanGtk.Backend.X11.Wm
import Tests.Kit.Suite

/-! # Synthetic X11 ICCCM and EWMH transcripts (Plan.md §3.4, §4.10) -/

namespace Tests.X11.Wm

open LeanGtk LeanGtk.X11 LeanGtk.X11.Wire LeanGtk.Bytes

private def screen : Setup.Screen :=
  ⟨10,11,0xffffff,0,0,320,240,100,80,1,1,12,0,false,24,
    #[⟨24,#[⟨12,4,8,256,0xff0000,0xff00,0xff⟩]⟩]⟩

private def info : Setup.Info :=
  ⟨1,256,15,0,{},65535,false,false,32,32,8,255,#[⟨24,32,32⟩],
    #[screen,{screen with root := 20}]⟩

private def init : Option (Client.State .default × Ids.Handle) := do
  let mut s ← (Client.start .default info 1).toOption
  for name in Wm.atomNames do
    let .sent req ← (s.intern name).toOption | none
    let n := s.seq.next.toUInt8
    let reply : ByteArray := ⟨#[1,0,n,0,0,0,0,0,100+n] ++ Array.replicate 23 0⟩
    let .ready next (.response _) _ ← (req.state.receive (Reader.ofBytes reply)).toOption | none
    s := next
  let some write ← (s.issue (.window
    (.createWindow 24 0 20 0 0 20 20 0 1 12 (.ofList 0 [])))).toOption | none
  return (write.state,← write.created)

private def cfg : Wm.Config :=
  { instanceName := "été", className := "Test", hints := ⟨(8,4),some (800,600)⟩
    process := some ⟨1234,"host.example.org"⟩ }

private def configure : Bool := Id.run do
  let some (s,h) := init | return false
  let .ok ops := Wm.properties s.atoms h cfg | return false
  let [.changeProperty 0 w 101 4 32 ps, .changeProperty 0 _ 67 31 8 cls,
       .changeProperty 0 _ 40 41 32 hints, .changeProperty 0 _ 36 31 8 machine,
       .changeProperty 0 _ 104 6 32 pid] := ops | return false
  if w != h.id || ps != ⟨#[102,0,0,0,103,0,0,0]⟩ || cls != ⟨#[233,116,233,0,84,101,115,116,0]⟩ ||
      machine != "host.example.org".toUTF8 || pid != ⟨#[210,4,0,0]⟩ || hints.size != 72 ||
      hints[0]? != some 48 || hints.extract 20 36 !=
        ⟨#[8,0,0,0,4,0,0,0,32,3,0,0,88,2,0,0]⟩ then return false
  let mut t := s
  for op in ops do
    let .ok (some a) := t.issue (.window op) [h] | return false
    if a.retry then return false
    t := a.state
  return t.ids.live h && t.ids.rows.length == 1

private def reject : Bool := Id.run do
  let some (s,h) := init | return false
  for invalid in [{cfg with instanceName := "a\x00b"}, {cfg with className := "漢"},
      {cfg with hints := ⟨(5,1),some (4,4)⟩}, {cfg with process := some ⟨1,"not.a host"⟩},
      {cfg with process := some ⟨0,"host.example"⟩}] do
    if (Wm.properties s.atoms h invalid).isOk then return false
  return !(Wm.properties (lim := .default) {} h cfg).isOk

private def messages : Bool := Id.run do
  let some (s,h) := init | return false
  let ping : ByteArray := ⟨#[161,32,5,0,0,1,0,0,101,0,0,0,103,0,0,0,
    99,1,0,0,0,1,0,0,123,2,0,0,128,45,11,34]⟩
  let .ok (.ready t m _) := s.receive (Reader.ofBytes ping) | return false
  let .pong owner req := Wm.handle t m | return false
  let .sendEvent false 20 0x180000 echoed := req | return false
  if owner != h || echoed.extract 0 8 != ⟨#[33,32,5,0,20,0,0,0]⟩ ||
      echoed.extract 8 32 != ping.extract 8 32 then return false
  let .ok (some a) := t.issue (.window req) [owner] | return false
  if a.bytes[0]? != some 25 || !a.state.ids.live h then return false
  let event := fun data => ServerEvent.mk 33 true (some 5) (.clientMessage h.id 101 data)
  let del := event (.words 102 81 0 0 0)
  let .close target 81 := Wm.handle t (t.route del) | return false
  for bad in [event (.words 103 81 20 0 0), event (.words 55 81 h.id 0 0),
      event (.bytes .empty), {del with sent := false}, {del with sequence := some 4},
      {del with data := .clientMessage h.id 104 (.words 102 0 0 0 0)}] do
    let .ignore := Wm.handle t (t.route bad) | return false
  let .ok (some b) := t.issue (.window (.destroyWindow h.id)) [h] | return false
  let .ignore := Wm.handle b.state m | return false
  return target == h && !(b.state.issue (.window req) [owner]).isOk

private def dpi : Bool := Id.run do
  let some (s,_) := init | return false
  let .ok (.getProperty false 10 23 31 0 n) := Wm.resourceQuery s | return false
  if 32 + n.toNat * 4 > Limits.default.displayReply then return false
  let resources : ByteArray := ⟨#[255,10]⟩ ++
    "!Xft.dpi: 88\nXft.dpi:96\n Xft.dpi :\t120.5\r\nother.Xft.dpi: 24".toUTF8
  let get := fun x => (Wm.scale .default x).factor
  for bad in ["Xft.dpi:0","Xft.dpi:-1","Xft.dpi:72oops","Xft.dpi:123456789",
      "Xft.dpi:9.1.23","Xft.dpi:1_44","Xft.dpi:144.2_5","Xft.dpi:+144","!Xft.dpi:144"] do
    if get (.property 8 31 0 bad.toUTF8) != 1 then return false
  return get (.property 8 31 0 resources) == 241/192 &&
    get (.property 8 31 0 "Xft.dpi:144".toUTF8) == 3/2 &&
    get (.property 8 31 4 resources) == 1 && get (.property 8 42 0 resources) == 1 &&
    (Wm.scale {Limits.default with displayReply := 32} (.property 8 31 0 resources)).factor == 1

/-- Send actual property and ping requests through the connection guard. -/
def suite : Suite where
  name := "x11.wm"
  run := do
    let a ← expect "class, hints, protocols and PID" configure
    let b ← expect "invalid attributes" reject
    let c ← expect "delete intent and root ping with live generation" messages
    let d ← expect "screen-zero resource query and exact fractional dpi" dpi
    return a + b + c + d

end Tests.X11.Wm
