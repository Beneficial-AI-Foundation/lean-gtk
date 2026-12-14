import LeanGtk.Backend.X11.WmState
import Tests.Kit.Suite

/-! # Window size and full-screen wire traces (Plan.md §4.10 B-2/B-5, R-PDF-9) -/

namespace Tests.X11.WmState
open LeanGtk LeanGtk.X11 LeanGtk.X11.Wire LeanGtk.Bytes
open LeanGtk.X11.WmState

private def screen : Setup.Screen :=
  ⟨10,11,0xffffff,0,0,320,240,100,80,1,1,12,0,false,24,
    #[⟨24,#[⟨12,4,8,256,0xff0000,0xff00,0xff⟩]⟩]⟩

private def info : Setup.Info :=
  ⟨1,256,15,0,{},65535,false,false,32,32,8,255,#[⟨24,32,32⟩],
    #[screen,{screen with root := 20}]⟩

private def cfg : Startup.Config := {title := "Document",screen := 1,size := ⟨100,80⟩}
private def scale : Scale := ⟨3/2,by decide +kernel⟩
private def opts : WindowOptions := {
  minimum := some ⟨11,8⟩,maximum := some ⟨400,200⟩,initial := some ⟨101,77⟩,fullScreen := true}

private def connect (names : List ByteArray := startupAtoms) :
    Option (Client.State .default × Ids.Handle) := do
  let mut c ← (Client.start .default info cfg.screen).toOption
  for name in names do
    let .sent req ← (c.intern name).toOption | none
    let n := c.seq.next.toUInt8
    let reply : ByteArray := ⟨#[1,0,n,0,0,0,0,0,100+n] ++ Array.replicate 23 0⟩
    let .ready next (.response _) _ ← (req.state.receive (Reader.ofBytes reply)).toOption | none
    c := next
  let geom ← (opening .default cfg scale opts c.choice.pixels).toOption
  let some write ← (c.issue (.window (Startup.window c.choice geom.target 11))).toOption | none
  return (write.state,← write.created)

private def send (c : Client.State .default) (w : Ids.Handle) (ops : List WindowRequest) :
    Option (Client.State .default) := do
  let mut client := c
  for op in ops do
    let some issued ← (client.issue (.window op) [w]).toOption | none
    guard (!issued.retry && issued.bytes.size ≤ Limits.default.displayReply)
    let decoded ← (WindowRequest.decode .default client.caps issued.bytes).toOption
    guard (decoded == op)
    client := issued.state
  return client

private def withdrawn : Bool := Id.run do
  let some (c,w) := connect | return false
  let .ok geom := opening .default cfg scale opts c.choice.pixels | return false
  let .ok p := initial c w cfg scale opts | return false
  let [.changeProperty 0 _ 101 4 32 _,.changeProperty 0 _ 67 31 8 _,
    .changeProperty 0 id 40 41 32 data,.changeProperty 0 _ 39 31 8 _,
    .changeProperty 0 _ 105 106 8 title,.changeProperty 0 top 108 4 32 states] := p.requests
    | return false
  let some mappedClient := send c w (p.requests ++ [.mapWindow w.id]) | return false
  let .ok same := mapped mappedClient p.state scale {opts with initial := none} | return false
  return startupAtoms == Startup.atomNames ++ atomNames && geom.logical == ⟨101,77⟩ &&
    geom.target.w == 152 && geom.target.h == 116 && id == w.id && top == w.id &&
    data.size == 72 && data[0]? == some 56 && data.extract 1 20 == ⟨Array.replicate 19 0⟩ &&
    data.extract 20 36 == ⟨#[17,0,0,0,12,0,0,0,88,2,0,0,44,1,0,0]⟩ &&
    data.extract 36 72 == ⟨Array.replicate 36 0⟩ && title == cfg.title.toUTF8 &&
    states == ⟨#[109,0,0,0]⟩ && same.requests.isEmpty && same.state.fullScreen

private def transitions : Bool := Id.run do
  let some (c,w) := connect | return false
  let .ok p := initial c w cfg scale {} | return false
  let some ready := send c w (p.requests ++ [.mapWindow w.id]) | return false
  let .ok entering := mapped ready p.state scale {fullScreen := true} | return false
  let [.sendEvent false 20 0x180000 data] := entering.requests | return false
  let expected : ByteArray := ⟨#[33,32,0,0,0,1,0,0,108,0,0,0,1,0,0,0,
    109,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]⟩
  let some into := send ready w entering.requests | return false
  let .ok leaving := mapped into entering.state scale {minimum := some ⟨50,40⟩} | return false
  let [.changeProperty 0 _ 40 41 32 changed,.sendEvent false 20 0x180000 back] :=
    leaving.requests | return false
  let some after := send into w leaving.requests | return false
  let .ok scaled := mapped after leaving.state .one {minimum := some ⟨50,40⟩} | return false
  let [.changeProperty 0 _ 40 41 32 resized] := scaled.requests | return false
  let .ok reset := mapped after scaled.state .one {} | return false
  let [.changeProperty 0 _ 40 41 32 restored] := reset.requests | return false
  return p.requests.length == 5 && data == expected && w.id == 256 &&
    changed[0]? == some 24 && changed[20]? == some 75 && changed[24]? == some 60 &&
    back == expected.extract 0 12 ++ ⟨#[0,0,0,0]⟩ ++ expected.extract 16 32 && resized[20]? == some 50 && restored[20]? == some 1 &&
    !leaving.state.fullScreen && after.ids.live w

private def limits : Bool := Id.run do
  let some (c,w) := connect | return false
  let .ok p := initial c w cfg scale opts | return false
  let low := {c with info.maxRequestLength := 23}
  let exact := {c with info.maxRequestLength := 24}
  let extended := {low with big.maxWords := some 25}
  let .ok big := initial extended w cfg scale opts | return false
  let some op := big.requests[2]? | return false
  let .ok bytes := op.encode .default extended.caps | return false
  let tiny := {c with info.maxRequestLength := 10}
  let fits := {c with info.maxRequestLength := 11}
  let off := {opts with fullScreen := false}
  return !(initial low w cfg scale opts).isOk && (initial exact w cfg scale opts).isOk &&
    bytes.size == 100 && bytes.extract 0 8 == ⟨#[18,0,0,0,25,0,0,0]⟩ &&
    !(mapped tiny p.state scale off).isOk && (mapped fits p.state scale off).isOk &&
    !(op.encode {Limits.default with displayReply := 95} c.caps).isOk &&
    (op.encode {Limits.default with displayReply := 96} c.caps).isOk

private def failures : Bool := Id.run do
  let some (missing,other) := connect Startup.atomNames | return false
  let some (c,w) := connect | return false
  let .ok p := initial c w cfg scale opts | return false
  let .ok (some dead) := c.issue (.window (.destroyWindow w.id)) [w] | return false
  let .ok update := mapped c p.state scale {opts with fullScreen := false} | return false
  let [op] := update.requests | return false
  return !(initial missing other cfg scale {}).isOk &&
    !(initial c {w with kind := .gc} cfg scale opts).isOk &&
    !(initial c {w with birth := w.birth+1} cfg scale opts).isOk &&
    !(mapped c.close p.state scale opts).isOk && !(mapped dead.state p.state scale opts).isOk &&
    !(c.issue (.window op)).isOk && !(dead.state.issue (.window op) [w]).isOk

private def geometry : Bool := Id.run do
  let policy : Wm.SizeHints := ⟨(32,10),some (700,280)⟩
  let .ok h := hints .default scale opts policy | return false
  let .ok clamped := opening .default {cfg with size := ⟨2,400⟩} scale
    {opts with initial := none} .bgrx | return false
  let over : Limits := {Limits.default with side := 70000}
  return h.minimum == (32,12) && h.maximum == some (600,280) &&
    clamped.logical == ⟨11,200⟩ && clamped.target.w == 17 && clamped.target.h == 300 &&
    !(hints .default scale {minimum := some ⟨3,4⟩,maximum := some ⟨2,7⟩}).isOk &&
    !(hints .default scale opts ⟨(601,10),none⟩).isOk &&
    !(hints over .one {maximum := some ⟨65536,1⟩}).isOk &&
    !(hints {Limits.default with side := 599} scale opts).isOk &&
    !(opening .default {cfg with wm.hints := ⟨(300,32),none⟩} scale opts .bgrx).isOk

/-- Byte-accurate ICCCM and EWMH requests, including actual client authorization. -/
def suite : Suite where
  name := "x11.wmState"
  run := do
    let a ← expect "initial class, scaled bounds, title and full-screen property" withdrawn
    let b ← expect "root-directed ADD and REMOVE, scale and bound changes" transitions
    let c ← expect "standard, extended and local encoding limits" limits
    let d ← expect "missing atoms, foreign authority and retired generations" failures
    let e ← expect "intersect logical and host bounds, reject overflow" geometry
    return a+b+c+d+e

end Tests.X11.WmState
