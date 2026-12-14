import LeanGtk.Backend.Wayland.Wire.Frame
import Tests.Kit.Suite

/-! # Wayland framing vectors and stream splits (Plan.md §4.10 B-1, B-2) -/

namespace Tests.Wayland.Frame
open LeanGtk LeanGtk.Wayland.Wire

-- wl_display.get_registry(new_id 2), then a synthetic empty event.
private def packets : Bool := Id.run do
  for e in [Endian.little,.big] do
    let first : ByteArray := match e with
      | .little => ⟨#[1,0,0,0,1,0,12,0,2,0,0,0]⟩
      | .big => ⟨#[0,0,0,1,0,12,0,1,0,0,0,2]⟩
    let second : ByteArray := match e with
      | .little => ⟨#[2,0,0,0,1,0,8,0]⟩
      | .big => ⟨#[0,0,0,2,0,8,0,1]⟩
    let f : Frame := ⟨1,1,first.extract 8 12⟩
    let g : Frame := ⟨2,1,⟨#[]⟩⟩
    if (Frame.encode .default e f).toOption != some first ||
        (Frame.encode .default e g).toOption != some second then return false
    let stream := first ++ second
    if (Frame.scan .default e stream).toOption != some (.done f 12) ||
        (Frame.scan .default e stream 12).toOption != some (.done g 20) ||
        (Frame.decode .default e stream).isOk then return false
    for n in [:20] do
      let part := stream.extract 0 n
      let start := if n < 12 then 0 else 12
      let target := if n < 8 then 8 else if n < 12 then 12 else 20
      if (Frame.scan .default e part start).toOption != some (.need target) ||
          (Frame.decode .default e part).isOk != (n == 12) then return false
  return true

private def malformed : Bool := Id.run do
  for n in [0,4,7,9,10,11,13] do
    if (Frame.scan .default .little ⟨#[1,0,0,0,0,0,n,0]⟩).isOk then return false
  let lim := {Limits.default with displayReply := 11}
  return !(Frame.scan .default .little ⟨#[0,0,0,0,0,0,8,0]⟩).isOk &&
    !(Frame.scan lim .big ⟨#[0,0,0,1,0,12,0,0]⟩).isOk &&
    !(Frame.scan {lim with displayReply := 7} .little ⟨#[]⟩).isOk &&
    !(Frame.scan lim .little ⟨#[]⟩ 1).isOk &&
    !(Frame.encode lim .big ⟨0,0,⟨#[]⟩⟩).isOk &&
    !(Frame.encode lim .little ⟨1,0,⟨#[0]⟩⟩).isOk

private def maximum : Bool := Id.run do
  let f : Frame := ⟨0xff000001,65535,⟨Array.replicate 65524 23⟩⟩
  let .ok b := Frame.encode .default .big f | return false
  return b.size == 65532 && b.extract 0 8 == ByteArray.mk #[255,0,0,1,255,252,255,255] &&
    (Frame.decode .default .big b).toOption == some f &&
    !(Frame.encode .default .big {f with body := f.body ++ ⟨#[0,0,0,0]⟩}).isOk

/-- Host orders, stream progress, malformed headers and half-word limits. -/
def suite : Suite where
  name := "wayland.frame"
  run := do
    let a ← expect "two messages, both host orders and every stream split" packets
    let b ← expect "null sender, invalid sizes, offsets and local caps" malformed
    let c ← expect "maximum aligned size, maximum opcode and overflow" maximum
    return a+b+c

end Tests.Wayland.Frame
