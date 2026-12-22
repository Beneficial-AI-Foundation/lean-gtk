import LeanGtk.Backend.DBus.Wire.Message
import Tests.Kit.Suite

/-! # D-Bus typed message examples (Plan.md §4.10 B-1/B-2) -/

namespace Tests.DBus.Message
open LeanGtk LeanGtk.DBus.Wire
open LeanGtk.DBus.Wire.Message (field)

private def reply := field 5 "u" (.atom (.uint32 42))
private def sig (tag : String) := field 8 "g" (.atom (.signature tag))
private def path := field 1 "o" (.atom (.objectPath "/"))
private def member := field 3 "s" (.atom (.string "Ping"))
private def iface := field 2 "s" (.atom (.string "org.example.Peer"))
private def err := field 4 "s" (.atom (.string "org.example.Error"))

private def packets : Bool := Id.run do
  for e in [Endian.little,.big] do
    let b : ByteArray := match e with
      | .little => ⟨#[108,2,0,1,1,0,0,0,4,3,2,1,15,0,0,0,
          5,1,117,0,42,0,0,0,8,1,103,0,1,121,0,0,17]⟩
      | .big => ⟨#[66,2,0,1,0,0,0,1,1,2,3,4,0,0,0,15,
          5,1,117,0,0,0,0,42,8,1,103,0,1,121,0,0,17]⟩
    let m : Message := ⟨e,2,0,0x01020304,[reply,sig "y"],[.atom (.byte 17)]⟩
    if (Message.encode .default m).toOption != some b then return false
    let .ok (.done got 66) := Message.scan .default (b ++ b) 33 | return false
    if got.serial != m.serial || !Value.sameList got.fields m.fields ||
        !Value.sameList got.body m.body || (Message.decode .default (b ++ b)).isOk then return false
    for n in [:33] do
      let .ok (.need endPos) := Message.scan .default (b.extract 0 n) | return false
      if endPos != (if n < 16 then 16 else 33) then return false
    for (pos,x) in [(1,1),(16,0),(16,2),(24,10),(29,117),(31,1)] do
      if (Message.decode .default (b.set! pos x)).isOk then return false
  return true

private def headers : Bool := Id.run do
  let call : Message := ⟨.little,1,0,1,[path,member],[]⟩
  for (k,fs) in [(1,[path,member]),(2,[reply]),(3,[reply,err]),(4,[member,iface,path,reply]),
      (99,[field 10 "b" (.atom (.boolean true))])] do
    let m := {call with kind := k,fields := fs,flags := 128}
    let .ok b := Message.encode .default m | return false
    if !(Message.decode .default b).isOk then return false
  for (k,fs) in [(1,[path]),(1,[member]),(2,[]),(3,[reply]),(3,[err]),(4,[path,member]),
      (2,[reply,reply]),(2,[field 5 "u" (.atom (.uint32 0))]),
      (2,[reply,field 6 "s" (.atom (.string "bad"))]),
      (1,[path,member,field 2 "s" (.atom (.string "org.freedesktop.DBus.Local"))]),
      (1,[field 1 "o" (.atom (.objectPath "/org/freedesktop/DBus/Local")),member])] do
    let .ok fields := Value.encodeFields .default .little fs | return false
    let .ok wire := Frame.encode .default ⟨.little,k,0,1,fields,⟨#[]⟩⟩ | return false
    if (Message.decode .default wire).isOk ||
        (Message.encode .default {call with kind := k,fields := fs}).isOk then return false
  return !(Message.encode .default {call with serial := 0}).isOk

private def descriptors : Bool := Id.run do
  let fields := [reply,sig "a{hv}",field 9 "u" (.atom (.uint32 2))]
  let body := fun i j => [DBus.Wire.Value.dict [(.unixFd i,.variant "h" (.atom (.unixFd j)))]]
  let m : Message := ⟨.little,2,0,1,fields,body 0 1⟩
  let .ok b := Message.encode .default m 2 | return false
  return (Message.decode .default b 2).isOk && !(Message.decode .default b 1).isOk &&
    !(Message.decode .default b 3).isOk && !(Message.encode .default m).isOk &&
    !(Message.encode .default {m with body := body 2 0} 2).isOk &&
    !(Message.encode .default {m with body := body 0 2} 2).isOk &&
    !(Message.encode .default {m with fields := field 10 "h" (.atom (.unixFd 2)) :: fields} 2).isOk

/-- Exercise typed messages against byte fixtures and both codec directions. -/
def suite : Suite where
  name := "dbus.message"
  run := do
    let a ← expect "actual method returns, splits and byte mutations" packets
    let b ← expect "required fields, extensions, names and serials" headers
    let c ← expect "ancillary counts and nested descriptor indices" descriptors
    return a+b+c

end Tests.DBus.Message
