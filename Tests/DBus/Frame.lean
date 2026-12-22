import LeanGtk.Backend.DBus.Wire.Frame
import Tests.Kit.Suite

/-! # D-Bus fixed headers, incremental framing and bounds (Plan.md §4.10 B-1, B-2) -/

namespace Tests.DBus.Frame
open LeanGtk LeanGtk.DBus.Wire

-- A method return with REPLY_SERIAL 42, SIGNATURE "y" and a byte argument.
private def sample (e : Endian) : Frame :=
  let fields := match e with
    | .little => #[5,1,117,0,42,0,0,0,8,1,103,0,1,121,0]
    | .big => #[5,1,117,0,0,0,0,42,8,1,103,0,1,121,0]
  ⟨e,2,0,0x01020304,⟨fields⟩,⟨#[17]⟩⟩

private def expected (e : Endian) : ByteArray :=
  match e with
  | .little => ⟨#[108,2,0,1,1,0,0,0,4,3,2,1,15,0,0,0,
      5,1,117,0,42,0,0,0,8,1,103,0,1,121,0,0,17]⟩
  | .big => ⟨#[66,2,0,1,0,0,0,1,1,2,3,4,0,0,0,15,
      5,1,117,0,0,0,0,42,8,1,103,0,1,121,0,0,17]⟩

private def packets : Bool := Id.run do
  let stream := expected .little ++ expected .big
  if (Frame.decode .default stream).isOk then return false
  for e in [Endian.little,.big] do
    let start := if e == .little then 0 else 33
    let b := expected e
    if (Frame.encode .default (sample e)).toOption != some b ||
        (Frame.decode .default b).toOption != some (sample e) ||
        (Frame.scan .default stream start).toOption != some (.done (sample e) (start+33)) then
      return false
    for n in [:33] do
      let part := stream.extract 0 (start+n)
      let target := start + (if n < 16 then 16 else 33)
      if (Frame.scan .default part start).toOption != some (.need target) ||
          (Frame.decode .default (b.extract 0 n)).isOk then return false
  return true

private def bad : Bool := Id.run do
  let b := expected .little
  for (i,x) in [(0,0),(1,0),(3,2),(31,1)] do
    if (Frame.scan .default (b.set! i x)).isOk then return false
  let lim := {Limits.default with displayReply := 200000000}
  for b in [ByteArray.mk #[108,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
      ⟨#[66,1,0,1,0,0,0,0,0,0,0,1,4,0,0,1]⟩,
      ⟨#[66,1,0,1,8,0,0,0,0,0,0,1,0,0,0,0]⟩,
      ⟨#[108,1,0,1,255,255,255,255,1,0,0,0,255,255,255,255]⟩] do
    if (Frame.scan lim b).isOk then return false
  let small := {lim with displayReply := 32}
  return !(Frame.encode small (sample .little)).isOk &&
    !(Frame.scan small (b.extract 0 16)).isOk &&
    !(Frame.scan {lim with displayReply := 15} {}).isOk &&
    !(Frame.scan lim b 34).isOk && !(Frame.encode lim {(sample .big) with serial := 0}).isOk

private def padding : Bool := Id.run do
  for i in [:17] do
    let f : Frame := ⟨.big,241,255,1,⟨Array.replicate i 7⟩,{}⟩
    let .ok b := Frame.encode .default f | return false
    if b.size != 16+8*((i+7)/8) || (Frame.decode .default b).toOption != some f then return false
    for j in [16+i:b.size] do
      if b[j]? != some 0 || (Frame.scan .default (b.set! j 1)).isOk then return false
  return true

/-- Big and little endian, arbitrary stream offsets, early rejection and every alignment. -/
def suite : Suite where
  name := "dbus.frame"
  run := do
    let a ← expect "two orders, all strict prefixes and a 33-byte first frame" packets
    let b ← expect "invalid controls, oversized declarations and small limits" bad
    let c ← expect "unknown kind and flags, exact zero padding" padding
    return a+b+c

end Tests.DBus.Frame
