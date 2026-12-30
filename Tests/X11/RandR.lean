import LeanGtk.Backend.X11.Scale
import Tests.Kit.Suite
import Tests.X11.RandRReader

/-! # RandR 1.5 packets, event targeting and per-window scale -/

namespace Tests.X11.RandR
open LeanGtk LeanGtk.Bytes LeanGtk.X11 LeanGtk.X11.Wire LeanGtk.X11.RandR

private def ext : Extension := ⟨140,90⟩
private def caps : Request.Caps := ⟨4096,none⟩
private def version : Version := ⟨1,5⟩

private def requests : Bool := Id.run do
  let .ok (some e) := discover (.extension true 140 90 147) | return false
  let .ok none := discover (.extension false 0 0 0) | return false
  let .ok discovery := GraphicsRequest.encode .default caps query | return false
  let .ok v := encode .default caps e 9 none .queryVersion | return false
  let .ok events := encode .default caps e 9 (some version) (.selectInput true) | return false
  let .ok active := encode .default caps e 9 (some version) .getMonitors | return false
  return discovery.data == #[98,0,4,0,5,0,0,0,82,65,78,68,82,0,0,0] &&
    v.data == #[140,0,3,0,1,0,0,0,5,0,0,0] &&
    events.data == #[140,4,3,0,9,0,0,0,71,0,0,0] &&
    active.data == #[140,42,3,0,9,0,0,0,1,0,0,0] &&
    !(discover (.extension true 127 90 0)).isOk && !(discover (.extension true 140 127 0)).isOk &&
    !(encode .default caps e 0 (some version) .getMonitors).isOk &&
    !(encode .default caps e 9 (some ⟨1,4⟩) .getMonitors).isOk &&
    !(encode .default caps e 9 none (.selectInput true)).isOk &&
    !(encode .default caps e 9 (some ⟨2,0⟩) .getMonitors).isOk

private def response : ByteArray :=
  let w := (((Writer.empty 92).u8 1).u8 0).u16le 42
  let w := ((((w.u32le 15).u32le 111).u32le 2).u32le 3).zeros 12
  let w := (((w.u32le 11).u8 1).u8 0).u16le 2
  let w := (((w.i16le (-960)).i16le 0).u16le 960).u16le 480
  let w := (((w.u32le 254).u32le 127).u32le 21).u32le 22
  let w := (((w.u32le 12).u8 0).u8 1).u16le 1
  let w := (((w.i16le 0).i16le 0).u16le 1440).u16le 720
  ((w.u32le 254).u32le 127 |>.u32le 23).bytes

private def left : Monitor := ⟨11,true,false,-960,0,960,480,254,127,#[21,22]⟩
private def right : Monitor := ⟨12,false,true,0,0,1440,720,254,127,#[23]⟩

private def replies : Bool := Id.run do
  let ver := (Writer.empty 32).u8 1 |>.u8 0 |>.u16le 4 |>.u32le 0 |>.u32le 1 |>.u32le 5 |>.zeros 16
  let .ok (.version got) := decode .default 4 .version ver.bytes | return false
  let .ok (.monitors snap) := decode .default 42 .monitors response | return false
  for i in [:response.size] do
    if (decode .default 42 .monitors (response.extract 0 i)).isOk then return false
  for (i,n) in [(0,2),(4,14),(12,3),(16,2),(32,0),(36,2),(38,4),(56,0),(64,11),(68,1)] do
    if (decode .default 42 .monitors (response.set! i n)).isOk then return false
  return got == version && snap == ⟨111,#[left,right]⟩ &&
    !(decode .default 41 .monitors response).isOk &&
    !(decode .default 42 .version response).isOk &&
    !(decode .default 42 .monitors (response ++ ver.bytes)).isOk &&
    !(decode {Limits.default with displayReply := 91} 42 .monitors response).isOk &&
    !(decode {Limits.default with children := 4} 42 .monitors response).isOk

private def invalidations : Bool := Id.run do
  for (code,detail,offset,expected) in [(90,1,16,Change.screen),(91,0,8,.crtc),
      (91,1,12,.output),(91,5,8,.resource)] do
    let data := ByteArray.mk (Array.replicate 32 0)
    let data := ((data.set! 0 code).set! 1 detail).set! offset 9
    let data := if code == 90 then data.set! 12 9 else data
    let .ok event := ServerEvent.decode .default data | return false
    let .ok synthetic := ServerEvent.decode .default (data.set! 0 (code+128)) | return false
    if change? ext 9 event != some expected || (change? ext 10 event).isSome ||
        (change? ext 9 synthetic).isSome || (change? ⟨140,92⟩ 9 event).isSome then return false
  return (change? ext 9 ⟨91,false,some 0,.unknown 5 {}⟩).isNone &&
    (change? ext 9 ⟨91,false,some 0,.unknown 2 (ByteArray.mk (Array.replicate 28 0))⟩).isNone

private def choices : Bool := Id.run do
  let tie : IRect := ⟨-100,10,100,110⟩
  let moved : IRect := ⟨-99,10,101,110⟩
  let a := {left with primary := false}
  let monitors := #[right,left]
  return MonitorScale.choose monitors (some tie) == some left &&
    MonitorScale.choose #[right,a] (some tie) == some a &&
    MonitorScale.choose #[a,right] (some tie) == some a &&
    MonitorScale.choose monitors (some moved) == some right &&
    MonitorScale.choose monitors none == some left &&
    (MonitorScale.choose monitors (some ⟨1440,0,1500,100⟩)).isNone &&
    (MonitorScale.choose monitors (some ⟨-1,0,-1,10⟩)).isNone &&
    MonitorScale.overlap moved right == 10100

private def scales : Bool := Id.run do
  let some fallback := Scale.ofRat? (7/4) | return false
  let factor := fun (m : Monitor) => (MonitorScale.resolve none fallback #[m] none).factor
  let monitors := #[left,right]
  let window : IRect := ⟨0,0,640,480⟩
  return factor left == 1 && factor right == 3/2 &&
    factor {left with width := 1000, height := 500} == 1 &&
    factor {left with width := 1080, height := 540} == 5/4 &&
    factor {left with width := 1920, height := 960} == 2 &&
    factor {left with widthMM := 0} == 7/4 && factor {left with heightMM := 20} == 7/4 &&
    factor {left with widthMM := 0xffffffff} == 7/4 &&
    (MonitorScale.resolve none fallback #[] none).factor == 7/4 &&
    (MonitorScale.resolve none fallback monitors (some window)).factor == 3/2 &&
    (MonitorScale.resolve (some .one) fallback monitors (some window)).factor == 1

/-- Compare fixed request bytes, exercise every truncation and simulate a monitor move. -/
def suite : Suite where
  name := "x11.randr"
  run := do
    let a ← expect "RandR discovery, negotiation and exact requests" requests
    let b ← expect "RandR replies, truncation, malformed counts and budgets" replies
    let c ← expect "real root notifications only" invalidations
    let d ← expect "monitor geometry, stable tie breaks and absence" choices
    let e ← expect "rational quarter steps, missing dimensions, explicit scale" scales
    -- The replies written by hand from the protocol document.
    let f ← Tests.X11.RandRReader.suite.run
    return a+b+c+d+e+f

end Tests.X11.RandR
