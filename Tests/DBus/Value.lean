import LeanGtk.Backend.DBus.Wire.Value
import Tests.Kit.Suite

/-! # D-Bus wire value fixtures (Plan.md §4.10 B-1, B-2) -/

namespace Tests.DBus.Value
open LeanGtk LeanGtk.DBus.Wire

private def fixture (e : Endian) (tag : String) (args : List DBus.Wire.Value)
    (wire : ByteArray) : Bool := Id.run do
  let .ok sig := Signature.ofString tag | return false
  let .ok decoded := Value.decode .default e sig wire | return false
  if !Value.sameList decoded args || (Value.encode .default e sig args).toOption != some wire then
    return false
  for n in [:wire.size] do
    if (Value.decode .default e sig (wire.extract 0 n)).isOk then return false
  return !(Value.decode .default e sig (wire.push 0)).isOk

-- The first two examples are from the D-Bus specification, Marshalling.
private def examples : Bool :=
  fixture .little "sss" [.atom (.string "foo"),.atom (.string "+"),.atom (.string "bar")]
    ⟨#[3,0,0,0,102,111,111,0,1,0,0,0,43,0,0,0,3,0,0,0,98,97,114,0]⟩ &&
  fixture .big "at" [.array [.atom (.uint64 5)]]
    ⟨#[0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,5]⟩ &&
  fixture .little "a{sv}" [.dict [(.string "k",.variant "b" (.atom (.boolean true)))]]
    ⟨#[16,0,0,0,0,0,0,0,1,0,0,0,107,0,1,98,0,0,0,0,1,0,0,0]⟩ &&
  fixture .little "a(uy)y" [.array [],.atom (.byte 7)] ⟨#[0,0,0,0,0,0,0,0,7]⟩ &&
  fixture .big "y(nq)" [.atom (.byte 9),.record [.atom (.int16 (-2)),.atom (.uint16 256)]]
    ⟨#[9,0,0,0,0,0,0,0,255,254,1,0]⟩ &&
  fixture .little "" [] ⟨#[]⟩

private def rejects (tag : String) (wire : ByteArray) (lim := Limits.default) : Bool :=
  match Signature.ofString tag with
  | .error _ => false
  | .ok sig => !(Value.decode lim .little sig wire).isOk

private def malformed : Bool :=
  rejects "s" ⟨#[2,0,0,0,192,128,0]⟩ && rejects "s" ⟨#[1,0,0,0,0,0]⟩ &&
  rejects "o" ⟨#[2,0,0,0,47,47,0]⟩ && rejects "b" ⟨#[2,0,0,0]⟩ &&
  rejects "at" ⟨#[0,0,0,0,1,0,0,0]⟩ && rejects "g" ⟨#[1,117,1]⟩ &&
  rejects "v" ⟨#[2,121,121,0,1,2]⟩ && rejects "auy" ⟨#[3,0,0,0,0,0,0,0]⟩ &&
  rejects "a{yy}" ⟨#[10,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,1,3]⟩ &&
  rejects "ay" ⟨#[1,0,0,4]⟩ && rejects "yy" ⟨#[1,2]⟩ { Limits.default with nodes := 1 } &&
  rejects "yy" ⟨#[1,2]⟩ { Limits.default with displayReply := 1 }

private def coverage : Bool := Id.run do
  let .ok sig := Signature.ofString "iuxthdsog" | return false
  let vs := [Atom.int32 (-3),.uint32 42,.int64 (-9223372036854775808),.uint64 0x123456789abcdef0,
    .unixFd 5,.double 0x7ff8000000000011,.string "世界",.objectPath "/a_1",.signature "a{sv}"]
  let fields := [DBus.Wire.Value.record [.atom (.byte 5),.variant "u" (.atom (.uint32 42))]]
  for e in [Endian.little,.big] do
    if !(Value.encode .default e sig (vs.map .atom)).isOk then return false
    let wire : ByteArray := if e == .little then ⟨#[5,1,117,0,42,0,0,0]⟩ else ⟨#[5,1,117,0,0,0,0,42]⟩
    if (Value.encodeFields .default e fields).toOption != some wire then return false
  let .ok t := Signature.ofString "v" | return false
  let mut v := DBus.Wire.Value.variant "y" (.atom (.byte 1))
  for _ in [:63] do v := .variant "v" v
  return (Value.encode .default .little t [v]).isOk &&
    !(Value.encode .default .little t [.variant "v" v]).isOk &&
    !(Value.encode .default .little t [.variant "u" (.atom (.int32 0))]).isOk

/-- Known encodings, invalid data, dynamic depth and scalar coverage. -/
def suite : Suite where
  name := "dbus.value"
  run := do
    let a ← expect "exact wire examples and all truncations" examples
    let b ← expect "malformed scalars, padding, lengths, duplicates and limits" malformed
    let c ← expect "both orders, header elements and 64 nested variants" coverage
    return a+b+c

end Tests.DBus.Value
