import LeanGtk.Backend.AtSpi.Accessible
import Tests.Kit.Suite

/-! # AT-SPI Accessible over encoded D-Bus calls (Plan.md §4.9, §4.10) -/
namespace Tests.AtSpi.Accessible
open LeanGtk LeanGtk.AtSpi LeanGtk.DBus

private def owner : WindowRoster.Owner := ⟨.main,7⟩
private def bus := ":1.45"
private def app := "/org/a11y/atspi/accessible/root"
private def iface := "org.a11y.atspi.Accessible"
private def prop := "org.freedesktop.DBus.Properties"
private def rootId : NodeId := ⟨.root,.group,none⟩
private def key : NodeId := ⟨IdPath.root.child 0 (some (.string "α")),.button,some "x"⟩
private def sibling : NodeId := ⟨IdPath.root.child 1,.text,none⟩
private def entry : A11y.Entry := {
  id := key,children := #[],role := .checkBox,name := "Test ✅",value := some ""
  bounds := ⟨⟨-3⟩,⟨1⟩,⟨100⟩,⟨80⟩⟩,visibleBounds := ⟨⟨0⟩,⟨1⟩,⟨50⟩,⟨80⟩⟩
  hidden := false,disabled := false,focused := true,checked := some false
  expanded := some true,actions := [.activate,.focus] }
private def tree (children : List A11y.Entry) : A11y.Tree :=
  ⟨rootId,{entry with id := rootId,role := .group,children := (children.map (·.id)).toArray}::children⟩

private def snapshot (items : List A11y.Entry) (old : Option Snapshot := none) :=
  build .default bus "Test" [(owner,tree items)] old

private def lifetime : Bool := Id.run do
  let other := {entry with id := sibling}
  let .ok a := snapshot [entry,other] | return false
  let .ok b := snapshot [other,{entry with name := "renamed"}] (some a) | return false
  let .ok c := snapshot [other] (some b) | return false
  let .ok d := snapshot [other,entry] (some c) | return false
  let newOwner := {owner with birth := 8}
  let .ok e := build .default bus "Test" [(newOwner,tree [entry])] (some d) | return false
  let some path := a.path? owner key | return false
  return b.path? owner key == some path && (c.path? owner key).isNone &&
    d.path? owner key != some path && d.path? owner key != e.path? newOwner key &&
    a.path? owner sibling == d.path? owner sibling && (e.path? owner key).isNone

private def malformed : Bool := Id.run do
  let bad := fun t => !(build .default bus "Test" [(owner,t)]).isOk
  let t := tree [entry]
  return bad (tree [entry,entry]) && bad (tree [{entry with children := #[rootId]}]) &&
    bad {t with entries := t.entries.reverse} && bad {t with entries := t.entries.take 1} &&
    bad (tree [{entry with disabled := true}]) && bad (tree [{entry with name := "a\x00"}]) &&
    bad (tree [{entry with role := .secureField,value := some "raw"}]) &&
    !(build .default bus "Test" [(owner,t),(owner,t)]).isOk &&
    !(build {Limits.default with treeDepth := 1} bus "Test" [(owner,t)]).isOk

private def str (s : String) := Wire.Value.atom (.string s)
private def ref (name p : String) := Wire.Value.record [str name,.atom (.objectPath p)]

private def invoke (table : Export.Table) (p i name sig : String) (body : List Wire.Value) :
    Result Wire.Message := do
  let fields := [Wire.Message.field 1 "o" (.atom (.objectPath p)),Wire.Message.field 2 "s" (str i),
    Wire.Message.field 3 "s" (str name),Wire.Message.field 7 "s" (str ":1.9")]
  let call : Wire.Message := ⟨.big,1,0,42,Export.withSignature sig fields,body⟩
  let wire ← call.encode .default
  let response := table.route ":1.9" (← Wire.Message.decode .default wire)
  let some reply := response.reply | throw (.invalidArgument "no AT-SPI reply")
  -- The router leaves the outbound serial for Client.emit. Assign one
  -- for this mock transport while preserving the incoming REPLY_SERIAL.
  let reply := {reply with serial := 9}
  let m ← Wire.Message.decode .default (← reply.encode .default)
  let some (.atom (.uint32 42)) := Wire.Message.lookup m.fields 5
    | throw (.invalidArgument "serial mismatch")
  return m

private def read : Bool := Id.run do
  let .ok s := snapshot [entry] | return false
  let .ok exports := s.methods .default | return false
  let .ok table := Export.build .default exports | return false
  let some top := s.path? owner rootId | return false
  let some p := s.path? owner key | return false
  let check := fun path interface member sig args output expected => Id.run do
    let .ok reply := invoke table path interface member sig args | return false
    return reply.kind == 2 && Export.text reply 8 == some output &&
      Wire.Value.sameList reply.body expected
  let get := fun path n v => check path prop "Get" "ss" [str iface,str n] "v" [v]
  let .ok m := invoke table p prop "GetAll" "s" [str iface] | return false
  let [.dict props] := m.body | return false
  let some (.variant "s" (.atom (.string name))) := props.lookup (.string "Name") | return false
  let .ok attrs := invoke table p iface "GetAttributes" "" [] | return false
  let [.dict pairs] := attrs.body | return false
  let some (.atom (.string "-3,1,100,80")) := pairs.lookup (.string "leangtk-bounds-64") | return false
  let some (.atom (.string "0,1,50,80")) := pairs.lookup (.string "leangtk-visible-bounds-64")
    | return false
  let some (.atom (.string "")) := pairs.lookup (.string "leangtk-value") | return false
  return name == entry.name && props.length == 8 &&
    check app iface "GetChildren" "" [] "a(so)" [.array [ref bus top]] &&
    check top iface "GetChildAtIndex" "i" [.atom (.int32 0)] "(so)" [ref bus p] &&
    get app "Parent" (.variant "(so)" (ref "" "/org/a11y/atspi/null")) &&
    get p "Parent" (.variant "(so)" (ref bus top)) && get p "AccessibleId" (.variant "s" (str p)) &&
    check p iface "GetIndexInParent" "" [] "i" [.atom (.int32 0)] &&
    check p iface "GetApplication" "" [] "(so)" [ref bus app] &&
    check p iface "GetRole" "" [] "u" [.atom (.uint32 7)] &&
    check p iface "GetState" "" [] "au" [.array [.atom (.uint32 0x43001f00),.atom (.uint32 512)]]

private def errors : Bool := Id.run do
  let .ok s := build .default bus "Test" [(owner,tree [entry])] none true | return false
  let .ok methods := s.methods .default | return false
  let .ok table := Export.build .default methods | return false
  let some p := s.path? owner key | return false
  let .ok m := invoke table p prop "Get" "ss" [str iface,str "AccessibleId"] | return false
  let [.variant "s" (.atom (.string "v16:button+1:x1:ks2:α"))] := m.body | return false
  let fails := fun i member sig args why => Id.run do
    let .ok reply := invoke table app i member sig args | return false
    return reply.kind == 3 && Export.text reply 4 == some ("org.freedesktop.DBus.Error." ++ why)
  return fails iface "GetChildAtIndex" "i" [.atom (.int32 (-1))] "InvalidArgs" &&
    fails iface "GetChildAtIndex" "i" [.atom (.int32 1)] "InvalidArgs" &&
    fails iface "GetChildAtIndex" "s" [str "0"] "InvalidArgs" &&
    fails prop "Get" "ss" [str iface,str "Absent"] "UnknownProperty" &&
    fails prop "GetAll" "s" [str "other.Name"] "UnknownInterface" &&
    fails prop "Set" "ssv" [str iface,str "Name",.variant "s" (str "new")] "PropertyReadOnly"

/-- A window with a root and this many children, and room for `nodes`: how many objects, identities and links to
children the table has, or the error. -/
private def sized (nodes children : Nat) : Result (Nat × Nat × Nat) := do
  let items := (List.range children).map fun i =>
    {entry with id := ⟨IdPath.root.child i,.button,none⟩}
  let s ← build {Limits.default with nodes} bus "Test" [(owner,tree items)]
  return (s.objects.size,s.identities,(s.objects.map (·.children.size)).sum)

/-- Real calls, errors, private identity mode, topology and lifetime checks. -/
def suite : Suite where
  name := "atspi.accessible"
  run := do
    let a ← expect "owner and node lifetimes" lifetime
    let b ← expect "reject malformed trees and secrets" malformed
    let c ← expect "Accessible methods, properties and exact edges" read
    let d ← expect "opt-in identity, index and property errors" errors
    -- A check of the announced nodes without the application would let the second one pass.
    let e ← expect "a table as large as the limit, and larger by one"
      (sized 5 3 matches .ok (5,4,4) && sized 4 3 matches .error (.limitExceeded .nodes 5 4))
    return a+b+c+d+e

end Tests.AtSpi.Accessible
