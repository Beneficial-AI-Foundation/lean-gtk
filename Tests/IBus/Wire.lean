import LeanGtk.Backend.IBus.Wire
import Tests.IBus.WireReader
import Tests.IBus.WireStream
import Tests.Kit.Suite

/-! # IBus context wire fixtures (Plan.md §3.7, §4.6 H-10, §4.10) -/
namespace Tests.IBus.Wire
open LeanGtk LeanGtk.DBus LeanGtk.IBus.Wire

private def owner := ":1.42"
private def stem := "/org/freedesktop/IBus/InputContext_"
private def path := "/org/freedesktop/IBus/InputContext_7"
private def word (u : UInt32) := DBus.Wire.Value.atom (.uint32 u)
private def str (s : String) := DBus.Wire.Value.atom (.string s)
private def header (k : UInt8) (s : String) := Wire.Message.field k "s" (str s)
private def reply (peer : String) (n : UInt32) (tag : String) (args : List Wire.Value) :
    Wire.Message :=
  let fields := [header 7 peer,header 6 ":1.3",Wire.Message.field 5 "u" (word n)]
  ⟨.little,2,1,8,Export.withSignature tag fields,args⟩

private def createdMessage := reply owner 2 "o" [.atom (.objectPath path)]
private def context := created .default owner 2 createdMessage
private def signal (name tag : String) (args : List Wire.Value) (peer := owner) (p := path) :
    Wire.Message :=
  let fields := [Wire.Message.field 1 "o" (.atom (.objectPath p)),header 2 "org.freedesktop.IBus.InputContext",
    header 3 name,header 7 peer]
  ⟨.big,4,0,6,Export.withSignature tag fields,args⟩

private def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

-- Hand-laid little-endian D-Bus body, independent of the IBus encoder.
-- Text at 16, attribute list at 64, av payload [92,152), attribute at
-- 112. One single underline covers just the second character of "aé".
private def commitBytes : ByteArray :=
  ByteArray.mk #[10] ++ "(sa{sv}sv)".toUTF8 ++ zeros 5 ++
  ByteArray.mk #[8,0,0,0] ++ "IBusText".toUTF8 ++ zeros 12 ++
  ByteArray.mk #[3,0,0,0,97,195,169,0,10] ++ "(sa{sv}av)".toUTF8 ++ zeros 5 ++
  ByteArray.mk #[12,0,0,0] ++ "IBusAttrList".toUTF8 ++ zeros 8 ++
  ByteArray.mk #[60,0,0,0,12] ++ "(sa{sv}uuuu)".toUTF8 ++ zeros 7 ++
  ByteArray.mk #[13,0,0,0] ++ "IBusAttribute".toUTF8 ++ zeros 7 ++
  ByteArray.mk #[1,0,0,0,1,0,0,0,1,0,0,0,2,0,0,0]

private def sample : LeanGtk.IBus.Wire.Text := ⟨"aé",[⟨1,1,1,2⟩]⟩

private def vectors : Bool := Id.run do
  let .ok c := context | return false
  let extra := ByteArray.mk #[2,0,0,0,1,0,0,0,1,0,0,0]
  let cases : List (Signal × ByteArray) := [
    (.commit sample,commitBytes),
    (.update ⟨sample,2,true,none⟩,commitBytes ++ extra.extract 0 8),
    (.update ⟨sample,2,true,some .commit⟩,commitBytes ++ extra),
    (.forward ⟨0x61,38,0x40000001⟩,⟨#[97,0,0,0,38,0,0,0,1,0,0,64]⟩)]
  for (e,expected) in cases do
    let .ok (name,tag,args) := e.encode .default | return false
    let .ok sig := Wire.Signature.ofString tag | return false
    let .ok data := Wire.Value.encode .default .little sig args | return false
    if data != expected then return false
    let .ok body := Wire.Value.decode .default .little sig expected | return false
    let .ok bytes := (signal name tag body).encode .default | return false
    let .ok msg := Wire.Message.decode .default bytes | return false
    let .ok (some actual) := c.signal .default msg | return false
    if actual != e || (Wire.Message.decode .default (bytes.extract 0 (bytes.size-1))).isOk then
      return false
  return true

private def calls : Bool := Id.run do
  let .ok hello := Client.hello .default | return false
  let .ok greeting := (reply Client.bus 1 "s" [str ":1.3"]).encode .default | return false
  let .ok (.done live (.registered _) _) := hello.state.receive greeting | return false
  let .ok call := create .default owner "test" | return false
  let .ok issued := live.call call | return false
  let .ok req := Wire.Message.decode .default issued.bytes | return false
  if Export.text req 3 != some "CreateInputContext" || Export.text req 6 != some owner ||
      Export.text req 1 != some "/org/freedesktop/IBus" then return false
  let .ok result := createdMessage.encode .default | return false
  let .ok (.done ready (.returned n msg) _) := issued.state.receive result | return false
  let .ok c := created .default owner n msg | return false
  let key : LeanGtk.IBus.Wire.Key := ⟨0xff0d,28,0x40000004⟩
  let .ok press := c.call (.key key) | return false
  let .ok pending := ready.call press | return false
  let .ok msg := Wire.Message.decode .default pending.bytes | return false
  if !key.release || Export.text msg 3 != some "ProcessKeyEvent" || Export.text msg 1 != some path ||
      Export.text msg 8 != some "uuu" || !Wire.Value.sameList msg.body [word 0xff0d,word 28,word 0x40000004] then
    return false
  let handled := reply owner pending.serial "b" [.atom (.boolean false)]
  let .ok bytes := handled.encode .default | return false
  let .ok (.done done (.returned id answer) _) := pending.state.receive bytes | return false
  let .ok false := c.handled id answer | return false
  for op in [Request.focusIn,.focusOut,.reset,.setCapabilities,.cursor (-20) 10 1 13,
             .clientCommitPreedit true,.destroy] do
    let .ok call := c.call op | return false
    if !(done.call call).isOk then return false
  return !(c.handled (id+1) answer).isOk && !(c.handled id (reply ":1.43" id "b" [.atom (.boolean true)])).isOk &&
    !(c.call (.key ⟨0,0,0x80000000⟩)).isOk && !(c.call (.cursor 0 0 1 (-1))).isOk &&
    !(create .default service "test").isOk && !(created .default owner 1 createdMessage).isOk &&
    !(created .default owner 2 (reply owner 2 "o" [.atom (.objectPath "/other")])).isOk &&
    (created .default owner 2 (reply owner 2 "o" [.atom (.objectPath (stem ++ "2147483647"))])).isOk &&
    ["1_0","07","0","2147483648","","1_"].all fun n =>
      !(created .default owner 2 (reply owner 2 "o" [.atom (.objectPath (stem ++ n))])).isOk

private def reject : Bool := Id.run do
  let .ok c := context | return false
  let .ok v := sample.encode .default | return false
  let .ok none := c.signal .default (signal "CommitText" "v" [v] ":1.99") | return false
  let .ok none := c.signal .default (signal "CommitText" "v" [v] owner "/other") | return false
  let .ok none := c.signal .default (signal "Unknown" "" []) | return false
  let .ok (some .hidePreedit) := c.signal .default (signal "HidePreeditText" "" []) | return false
  let .ok (some .showPreedit) := c.signal .default (signal "ShowPreeditText" "" []) | return false
  let cursor := fun n => [v,word n,Wire.Value.atom (.boolean true)]
  for m in [signal "CommitText" "s" [str "forged"],signal "CommitText" "v" [.variant "s" (str "bad")],
            signal "UpdatePreeditText" "vub" (cursor 3),
            signal "UpdatePreeditTextWithMode" "vubu" (cursor 2 ++ [word 2]),
            signal "ForwardKeyEvent" "uuu" [word 1,word 1],signal "HidePreeditText" "u" [word 0]] do
    if (c.signal .default m).isOk then return false
  for a in [Attribute.mk 1 5 0 2,⟨2,0x1000000,0,2⟩,⟨3,0,2,1⟩,⟨1,1,1,3⟩,⟨5,0,1,2⟩] do
    if ({sample with attributes := [a]}.encode .default).isOk then return false
  let .ok sig := Wire.Signature.ofString "v" | return false
  for offset in [20,68,116,136,140,144,148] do
    let data := ByteArray.mk (commitBytes.data.setIfInBounds offset (if offset == 148 then 3 else 90))
    let .ok [bad] := Wire.Value.decode .default .little sig data | return false
    if (LeanGtk.IBus.Wire.Text.decode .default bad).isOk then return false
  let accent : LeanGtk.IBus.Wire.Text := ⟨"é",[⟨1,1,0,2⟩]⟩
  let update := Signal.update ⟨accent,2,true,none⟩
  return (update.encode .default).isOk &&
    !(sample.encode {Limits.default with displayReply := 151}).isOk &&
    !(LeanGtk.IBus.Wire.Text.decode {Limits.default with children := 0} v).isOk &&
    !(LeanGtk.IBus.Wire.Text.decode {Limits.default with paragraphBytes := 2} v).isOk &&
    !((Signal.update ⟨sample,2,true,none⟩).encode {Limits.default with displayReply := 159}).isOk

/-- Context lifecycle, literal body vectors and rejection paths. -/
def suite : Suite where
  name := "ibus.wire"
  run := do
    let a ← expect "IBus serialized text, preedit and forwarded key vectors" vectors
    let b ← expect "IBus context, keys and correlated replies" calls
    let d ← expect "IBus scalar ranges, attachments, bounds and peer isolation" reject
    -- The messages written by hand, alone and through the connection.
    let e ← Tests.IBus.WireReader.suite.run
    let f ← Tests.IBus.WireStream.suite.run
    return a+b+d+e+f

end Tests.IBus.Wire
