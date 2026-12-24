import LeanGtk.Backend.AtSpi.Interfaces
import Tests.Kit.Suite

/-! # AT-SPI presentation interface wire calls (Plan.md §4.9, §4.10) -/
namespace Tests.AtSpi.Interfaces
open LeanGtk LeanGtk.AtSpi LeanGtk.DBus

private def owner : WindowRoster.Owner := ⟨.main,2⟩
private def peer := ":1.3"
private def id (i : Nat) : NodeId := ⟨IdPath.root.child i,.text,none⟩
private def frame : Rect := ⟨⟨-1⟩,⟨64⟩,⟨641⟩,⟨192⟩⟩
private def field : A11y.Entry := {
  id := id 1,children := #[],role := .textField,name := "Name",value := some "Aα😀"
  bounds := frame,visibleBounds := {frame with x0 := 2,x1 := 6}
  hidden := false,disabled := false,focused := true,checked := none,expanded := none
  actions := [.focus,.setValue] }
private def slider := {field with
  id := id 2,role := .slider,name := "Level",
  actions := [.increment,.decrement,.point],value := some "1/2",focused := false}
private def secret := {field with id := id 3,role := .secureField,value := some "••",actions := []}
private def parent := {field with
  id := id 0,role := .window,actions := [],value := none,
  bounds := ⟨-10,0,100,40⟩,visibleBounds := ⟨-10,0,100,40⟩,children := #[id 1,id 2,id 3]}
private def options : AtSpi.Options where
  origin _ := some ⟨100,200⟩
  authorizeAction who _ := who == peer
  editor _ _ := {caret := some 2,selections := some #[(1,3)],bounds := fun _ _ => some frame}
  numeric _ _ := some {
    minimum := some 0,maximum := some 1,current := 1/2,increment := some (1/10)
    set := some fun _ => some (.point ⟨4,2⟩) }

private structure Server where
  snap : Snapshot
  table : Export.Table

private def prepare (opt := options) : Result Server := do
  let s ← build .default ":1.2" "Test" [(owner,⟨id 0,[parent,field,slider,secret]⟩)]
  let methods ← s.methods .default (s.interfaces .default opt)
  return ⟨s,← Export.build .default methods⟩

private def i (n : Int32) := Wire.Value.atom (.int32 n)
private def u (n : UInt32) := Wire.Value.atom (.uint32 n)
private def str (s : String) := Wire.Value.atom (.string s)
private def double (n : UInt64) := Wire.Value.atom (.double n)

private structure Delivery where
  reply : Wire.Message
  intent : Option Intent

private def Server.call (srv : Server) (node : Nat) (iface name sig : String)
    (args : List Wire.Value) (who := peer) : Option Delivery := do
  let path ← srv.snap.path? owner (id node)
  let fields := [Wire.Message.field 1 "o" (.atom (.objectPath path)),Wire.Message.field 2 "s" (str iface),
    Wire.Message.field 3 "s" (str name),Wire.Message.field 7 "s" (str who)]
  let m : Wire.Message := ⟨.little,1,0,9,Export.withSignature sig fields,args⟩
  let request ← (Wire.Message.decode .default (← (m.encode .default).toOption)).toOption
  let routed := srv.table.route who request
  let some reply := routed.reply | none
  let reply ← (Wire.Message.decode .default (← ({reply with serial := 99}.encode .default).toOption)).toOption
  let some (.atom (.uint32 9)) := Wire.Message.lookup reply.fields 5 | none
  let intent := routed.action.bind fun code => srv.snap.intent .default options code who request
  guard (intent.isSome == routed.action.isSome)
  return ⟨reply,intent⟩

private def Server.check (s : Server) (node : Nat) (iface name sig : String) (args : List Wire.Value)
    (output : String) (expected : List Wire.Value) : Bool := Id.run do
  let some d := s.call node iface name sig args | return false
  return d.reply.kind == 2 && Export.text d.reply 8 == some output &&
    Wire.Value.sameList d.reply.body expected

private def rectangles : Bool := Id.run do
  let .ok s := prepare | return false
  let some path := s.snap.path? owner secret.id | return false
  let rect := fun x y => [Wire.Value.record [i x,i y,i 12,i 2]]
  let some bad := s.call 1 component "GetExtents" "u" [u 3] | return false
  let .ok noOrigin := prepare {} | return false
  let some missing := noOrigin.call 1 component "GetExtents" "u" [u 0] | return false
  return s.check 1 component "GetExtents" "u" [u 1] "(iiii)" (rect (-1) 1) &&
    s.check 1 component "GetExtents" "u" [u 0] "(iiii)" (rect 99 201) &&
    s.check 1 component "GetExtents" "u" [u 2] "(iiii)" (rect 9 1) &&
    s.check 1 component "Contains" "iiu" [i 6,i 2,u 1] "b" [.atom (.boolean false)] &&
    s.check 1 component "Contains" "iiu" [i 2,i 2,u 1] "b" [.atom (.boolean true)] &&
    s.check 0 component "GetAccessibleAtPoint" "iiu" [i 4,i 2,u 1] "(so)" [reference ":1.2" path] &&
    bad.reply.kind == 3 && missing.reply.kind == 3

private def actions : Bool := Id.run do
  let .ok s := prepare | return false
  let some focus := s.call 1 component "GrabFocus" "" [] | return false
  let some inc := s.call 2 action "DoAction" "i" [i 0] | return false
  let some no := s.call 2 action "DoAction" "i" [i 0] ":1.7" | return false
  let some (.atom (.boolean false)) := no.reply.body.head? | return false
  let some r := inc.intent | return false
  let .ok removed := build .default ":1.2" "Test" [] (some s.snap) | return false
  let .ok new := build .default ":1.2" "Test" [(owner,⟨id 2,[slider]⟩)] (some removed) | return false
  return focus.intent.map Intent.request == some .focus && r.owner == owner &&
    r.id == slider.id && r.request == .increment && (new.path? owner r.id) != some r.path &&
    no.intent.isNone && s.check 2 action "GetName" "i" [i 2] "s" [str "point"] &&
    s.check 2 action "DoAction" "i" [i 2] "b" [.atom (.boolean false)] &&
    s.check 2 action "DoAction" "i" [i (-1)] "b" [.atom (.boolean false)]

private def characters : Bool := Id.run do
  let .ok s := prepare | return false
  let some edit := s.call 1 editable "InsertText" "isi" [i 2,str "λ",i 2] | return false
  let some split := s.call 1 editable "InsertText" "isi" [i 2,str "λ",i 1] | return false
  let some bad := s.call 1 AtSpi.text "GetText" "ii" [i 1,i 4] | return false
  return s.check 1 AtSpi.text "GetText" "ii" [i 1,i (-1)] "s" [str "α😀"] &&
    s.check 1 AtSpi.text "GetCharacterAtOffset" "i" [i 2] "i" [i 0x1f600] &&
    s.check 1 AtSpi.text "GetStringAtOffset" "iu" [i 1,u 0] "sii" [str "α",i 1,i 2] &&
    s.check 1 AtSpi.text "GetSelection" "i" [i 0] "ii" [i 1,i 3] &&
    s.check 3 AtSpi.text "GetText" "ii" [i 0,i (-1)] "s" [str "••"] &&
    s.check 3 properties "Get" "ss" [str AtSpi.text,str "CaretOffset"] "v" [.variant "i" (i (-1))] &&
    edit.intent.map Intent.request == some (.setValue "Aαλ😀") && split.intent.isNone &&
    bad.reply.kind == 3

private def numbers : Bool := Id.run do
  let .ok s := prepare | return false
  let set := fun bits => s.call 2 properties "Set" "ssv"
    [str value,str "CurrentValue",.variant "d" (double bits)]
  let some accepted := set 0x3fe0000000000000 | return false
  let some large := set 0x4000000000000000 | return false
  let some nan := set 0x7ff8000000000000 | return false
  return s.check 2 properties "Get" "ss" [str value,str "MinimumIncrement"] "v"
      [.variant "d" (double 0x3fb999999999999a)] &&
    accepted.intent.map Intent.request == some (.point ⟨4,2⟩) && accepted.reply.kind == 2 &&
    large.reply.kind == 3 && nan.reply.kind == 3 && (doubleBits (-1/2)) == some 0xbfe0000000000000 &&
    [0,1,0x0010000000000000,0x7fefffffffffffff].all fun n =>
      ((number n).bind doubleBits) == some n

-- Without a numeric answer of the program, the displayed value counts if it is a number.
private def inferred : Bool :=
  let get := fun s => (currentValueBits {options with numeric := fun _ _ => none} owner
    {slider with value := some s}).map some
  [("1/2",(1/2 : Rat)),("-5",-5),("007",7),("3 / 10",3),("-6/4",-3/2)].all (fun (s,x) =>
      get s == some (doubleBits x)) &&
    ["1_0","-1_0","1/1_0","1_0/3","1_0 / 20","+5","","-","1/0","--5"].all fun s => (get s).isNone

/-- Use real wire calls, routing and typed replies for each interface. -/
def suite : Suite where
  name := "atspi.interfaces"
  run := do
    let a ← expect "coordinate spaces, clipping and paint order" rectangles
    let b ← expect "action policy, indices and lifetime" actions
    let c ← expect "scalar offsets, redaction and UTF-8 byte lengths" characters
    let d ← expect "finite numeric properties and guarded writes" numbers
    let e ← expect "numbers in displayed values" inferred
    return a+b+c+d+e

end Tests.AtSpi.Interfaces
