import LeanGtk.Backend.DBus.Export
import LeanGtk.Core.Decimal

/-! # IBus context calls and text signals (Plan.md §3.7, §4.6 H-10, §4.10)

The [context XML](https://github.com/ibus/ibus/blob/main/bus/inputcontext.c)
uses D-Bus variants holding [serializable objects](https://github.com/ibus/ibus/blob/main/src/ibusserializable.c).
See [text](https://github.com/ibus/ibus/blob/main/src/ibustext.c),
[lists](https://github.com/ibus/ibus/blob/main/src/ibusattrlist.c),
[attributes](https://github.com/ibus/ibus/blob/main/src/ibusattribute.c) and
[masks](https://github.com/ibus/ibus/blob/main/src/ibustypes.h).
Only explicitly bound unique owners receive keystrokes. Never send surrounding
text. The service must skip key filtering for secret editors and invalidate
the context on owner loss. Messages here have already passed D-Bus framing.
-/
namespace LeanGtk.IBus.Wire
open DBus
private abbrev V := DBus.Wire.Value
private abbrev Message := DBus.Wire.Message

/-- Resolve this name before creating a context. -/
def service := "org.freedesktop.IBus"

/-- Interface of context methods and signals. -/
def inputContext := "org.freedesktop.IBus.InputContext"

/-- Preedit and focus capability bits only. -/
def capabilities : UInt32 := 9

private def bad (s : String) := Error.protocol "IBus" s
private def str (s : String) : V := .atom (.string s)
private def word (u : UInt32) : V := .atom (.uint32 u)
private def bool (b : Bool) : V := .atom (.boolean b)

private def checkString (lim : Limits) (s : String) : Result Unit := do
  lim.check .paragraphBytes s.utf8ByteSize
  lim.check .displayReply s.utf8ByteSize
  if s.contains '\x00' then throw (bad "embedded NUL")

/-- Half-open character range. Offsets count Unicode scalars, independently
of UTF-8 bytes and grapheme segmentation. -/
structure Attribute where
  kind : UInt32
  value : UInt32
  start : UInt32
  stop : UInt32
  deriving DecidableEq, Repr

private def Attribute.check (a : Attribute) (n : Nat) : Result Unit := do
  if a.start > a.stop || a.stop.toNat > n then throw (bad "attribute range")
  let valid : Bool := match a.kind with
    | 1 => a.value ≤ 4
    | 2 | 3 => a.value ≤ 0xffffff
    | 4 => a.value ≤ 7 || a.value == 256
    | _ => false
  unless valid do throw (bad "attribute kind or value")

private def Attribute.wire (a : Attribute) : V :=
  .variant "(sa{sv}uuuu)" (.record [str "IBusAttribute",.dict [],word a.kind,
    word a.value,word a.start,word a.stop])

/-- Serializable IBusText with ordered, potentially overlapping decorations. -/
structure Text where
  text : String
  attributes : List Attribute := []
  deriving DecidableEq, Repr

private def Text.check (lim : Limits) (t : Text) : Result Unit := do
  checkString lim t.text
  lim.check .children t.attributes.length
  lim.check .nodes (10 + 8*t.attributes.length)
  let n := t.text.length
  for a in t.attributes do a.check n

private def checkVariant (lim : Limits) (v : V) : Result Unit := do
  let sig ← DBus.Wire.Signature.ofString "v"
  discard <| DBus.Wire.Value.encode lim .little sig [v]

/-- Construct exactly one variant, with an empty attachment map on each
object. The D-Bus codec checks actual size, nesting and node budgets. -/
def Text.encode (lim : Limits) (t : Text) : Result V := do
  t.check lim
  let attrs := DBus.Wire.Value.variant "(sa{sv}av)" (.record [str "IBusAttrList",.dict [],
    .array (t.attributes.map Attribute.wire)])
  let v := DBus.Wire.Value.variant "(sa{sv}sv)" (.record [str "IBusText",.dict [],str t.text,attrs])
  checkVariant lim v
  return v

/-- Decode only this object family. Opaque attachment maps are checked by
the value codec but never interpreted or copied into editor state. -/
def Text.decode (lim : Limits) (v : V) : Result Text := do
  let .variant "(sa{sv}sv)" (.record [.atom (.string "IBusText"),.dict _,.atom (.string s),
      .variant "(sa{sv}av)" (.record [.atom (.string "IBusAttrList"),.dict _,.array xs])]) := v
    | throw (bad "invalid IBusText or IBusAttrList")
  checkString lim s
  lim.check .children xs.length
  lim.check .nodes (10 + 8*xs.length)
  let n := s.length
  let mut attrs := []
  for x in xs do
    let .variant "(sa{sv}uuuu)" (.record [.atom (.string "IBusAttribute"),.dict _,
        .atom (.uint32 k),.atom (.uint32 value),.atom (.uint32 start),.atom (.uint32 stop)]) := x
      | throw (bad "invalid IBusAttribute")
    let a : Attribute := ⟨k,value,start,stop⟩
    a.check n
    attrs := a::attrs
  checkVariant lim v
  return ⟨s,attrs.reverse⟩

/-- Untranslated key symbol, physical keycode and IBus modifier bits. -/
structure Key where
  symbol : UInt32
  code : UInt32
  state : UInt32
  deriving DecidableEq, Repr

/-- The release flag is distinct from all ordinary modifier keys. -/
def Key.release (k : Key) : Bool := k.state &&& 0x40000000 != 0

private def Key.args (k : Key) : Result (List V) := do
  if k.state &&& 0x5f001fff != k.state then throw (bad "reserved key state bits")
  return [word k.symbol,word k.code,word k.state]

/-- The daemon creates one object per input context. Bind it to the
unique sender, never just to a reassignable well-known address. -/
structure Context where
  private mk ::
  owner : String
  path : String
  deriving DecidableEq, Repr

/-- A service request suitable for Pump.Request.call. -/
def create (lim : Limits) (owner clientName : String) : Result Client.Call := do
  checkString lim clientName
  unless DBus.Wire.validUniqueName owner && !clientName.isEmpty do
    throw (bad "missing IBus owner or client")
  return {destination := owner,path := "/org/freedesktop/IBus",interface := some service,
          member := "CreateInputContext",signature := "s",body := [str clientName]}

-- Consume only a call return already correlated by Client.receive.
private def reply (owner : String) (serial : UInt32) (sig : String) (m : Message) :
    Result Unit := do
  unless serial != 0 && DBus.Wire.validUniqueName owner && m.kind == 2 &&
      Export.text m 7 == some owner && (Export.text m 8).getD "" == sig do
    throw (bad "unexpected reply")
  let some (.atom (.uint32 n)) := DBus.Wire.Message.lookup m.fields 5 | throw (bad "missing reply serial")
  if n != serial then throw (bad "wrong reply serial")

/-- Check the daemon's context path template and positive decimal suffix. -/
def created (lim : Limits) (owner : String) (serial : UInt32) (m : Message) : Result Context := do
  reply owner serial "o" m
  let [.atom (.objectPath path)] := m.body | throw (bad "expected context path")
  lim.check .displayReply path.utf8ByteSize
  let stem := "/org/freedesktop/IBus/InputContext_"
  unless path.startsWith stem && path.utf8ByteSize ≤ stem.utf8ByteSize+10 do
    throw (bad "unexpected context path")
  let suffix := (path.drop stem.length).toString
  let some i := Decimal.nat? 0x7fffffff suffix | throw (bad "invalid context number")
  if i == 0 || toString i != suffix then throw (bad "invalid context number")
  return ⟨owner,path⟩

/-- Supported methods on a live context. -/
inductive Request where
  | focusIn | focusOut | reset | destroy
  | setCapabilities
  | clientCommitPreedit (enabled : Bool)
  | cursor (x y width height : Int32)
  | key (event : Key)
  deriving DecidableEq, Repr

/-- Build a call addressed directly to the daemon that created this context. -/
def Context.call (c : Context) (request : Request) : Result Client.Call := do
  let method := fun (member sig : String) (args : List V) =>
    {destination := c.owner,path := c.path,interface := some inputContext,
     member,signature := sig,body := args : Client.Call}
  match request with
  | .focusIn => return method "FocusIn" "" []
  | .focusOut => return method "FocusOut" "" []
  | .reset => return method "Reset" "" []
  | .destroy => return {method "Destroy" "" [] with interface := some "org.freedesktop.IBus.Service"}
  | .setCapabilities => return method "SetCapabilities" "u" [word capabilities]
  | .clientCommitPreedit enabled =>
    let args := [str inputContext,str "ClientCommitPreedit",.variant "(b)" (.record [bool enabled])]
    return {method "Set" "ssv" args with interface := some "org.freedesktop.DBus.Properties"}
  | .cursor x y w h =>
    if w < 0 || h < 0 then throw (bad "negative cursor extent")
    return method "SetCursorLocation" "iiii" ([x,y,w,h].map fun i => .atom (.int32 i))
  | .key k => return method "ProcessKeyEvent" "uuu" (← k.args)

/-- Verify the response to a ProcessKeyEvent. False releases that key to
the application. A malformed reply never authorizes a key. -/
def Context.handled (c : Context) (serial : UInt32) (m : Message) : Result Bool := do
  reply c.owner serial "b" m
  let [.atom (.boolean b)] := m.body | throw (bad "expected handled boolean")
  return b

/-- Check any supported context method returning no values. -/
def Context.acknowledged (c : Context) (serial : UInt32) (m : Message) : Result Unit := do
  reply c.owner serial "" m
  unless m.body.isEmpty do throw (bad "unexpected arguments in context reply")

/-- Engine policy for preedit on focus loss. -/
inductive Mode where
  | clear | commit
  deriving DecidableEq, Repr

/-- A preedit cursor counts characters, including separate combining marks. -/
structure Composition where
  value : Text
  cursor : UInt32
  visible : Bool
  mode : Option Mode := none
  deriving DecidableEq, Repr

/-- Only text, visibility and forwarded keys enter the input service. -/
inductive Signal where
  | commit (value : Text)
  | update (composition : Composition)
  | showPreedit | hidePreedit
  | forward (event : Key)
  deriving DecidableEq, Repr

private def cursorOK (t : Text) (i : UInt32) : Result Unit := do
  if i.toNat > t.text.length then throw (bad "preedit cursor outside text")

private def Signal.parts (lim : Limits) (e : Signal) : Result (String × String × List V) := do
  match e with
  | .commit t => return ("CommitText","v",[← t.encode lim])
  | .update p =>
    let value ← p.value.encode lim
    cursorOK p.value p.cursor
    let args := [value,word p.cursor,bool p.visible]
    match p.mode with
    | none => return ("UpdatePreeditText","vub",args)
    | some m => return ("UpdatePreeditTextWithMode","vubu",args ++ [word (if m == .clear then 0 else 1)])
  | .showPreedit => return ("ShowPreeditText","",[])
  | .hidePreedit => return ("HidePreeditText","",[])
  | .forward k => return ("ForwardKeyEvent","uuu",← k.args)

/-- Encode signal arguments in member/signature/body order. Check the
budget for the entire body, including cursor, visibility and mode. -/
def Signal.encode (lim : Limits) (e : Signal) : Result (String × String × List V) := do
  let args ← e.parts lim
  let sig ← DBus.Wire.Signature.ofString args.2.1
  discard <| DBus.Wire.Value.encode lim .little sig args.2.2
  return args

/-- Ignore unrelated traffic. Check the bound peer, context, interface,
member and exact static and dynamic types before delivering a known event. -/
def Context.signal (c : Context) (lim : Limits) (m : Message) : Result (Option Signal) := do
  if m.kind != 4 || Export.text m 7 != some c.owner || Export.text m 1 != some c.path ||
      Export.text m 2 != some inputContext then return none
  let some member := Export.text m 3 | throw (bad "missing signal member")
  let tag := (Export.text m 8).getD ""
  match member,tag,m.body with
  | "CommitText","v",[t] => return some (.commit (← Text.decode lim t))
  | "ShowPreeditText","",[] => return some .showPreedit
  | "HidePreeditText","",[] => return some .hidePreedit
  | "ForwardKeyEvent","uuu",[.atom (.uint32 v),.atom (.uint32 k),.atom (.uint32 s)] =>
    let key : Key := ⟨v,k,s⟩
    discard key.args
    return some (.forward key)
  | "UpdatePreeditText","vub",[v,.atom (.uint32 i),.atom (.boolean b)] =>
    let t ← Text.decode lim v
    cursorOK t i
    return some (.update ⟨t,i,b,none⟩)
  | "UpdatePreeditTextWithMode","vubu",[v,.atom (.uint32 i),.atom (.boolean b),.atom (.uint32 u)] =>
    let t ← Text.decode lim v
    cursorOK t i
    let mode ← match u with
      | 0 => pure Mode.clear
      | 1 => pure Mode.commit
      | _ => throw (bad "unknown preedit mode")
    return some (.update ⟨t,i,b,some mode⟩)
  | "CommitText",_,_ | "UpdatePreeditText",_,_ | "UpdatePreeditTextWithMode",_,_
  | "ShowPreeditText",_,_ | "HidePreeditText",_,_ | "ForwardKeyEvent",_,_ =>
    throw (bad "invalid signal signature or arguments")
  | _,_,_ => return none

end LeanGtk.IBus.Wire
