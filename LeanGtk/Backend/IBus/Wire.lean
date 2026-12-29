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

/-- The error of every reader here for a value of the wrong form. -/
def bad (s : String) := Error.protocol "IBus" s
private def str (s : String) : V := .atom (.string s)
private def word (u : UInt32) : V := .atom (.uint32 u)
private def bool (b : Bool) : V := .atom (.boolean b)

/-- Limits and NUL of a text. The size is compared before a character is read. -/
def checkString (lim : Limits) (s : String) : Result Unit := do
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

/-- Order, end and known meaning of a decoration of a text of `n` characters. -/
def Attribute.check (a : Attribute) (n : Nat) : Result Unit := do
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

/-- One decoration of a text of `n` characters. Its attachments are not visited. -/
def Attribute.decode (n : Nat) (x : V) : Result Attribute := do
  let .variant "(sa{sv}uuuu)" (.record [.atom (.string "IBusAttribute"),.dict _,
      .atom (.uint32 k),.atom (.uint32 value),.atom (.uint32 start),.atom (.uint32 stop)]) := x
    | throw (bad "invalid IBusAttribute")
  let a : Attribute := ⟨k,value,start,stop⟩
  a.check n
  return a

/-- Decode only this object family. The attachment maps are never interpreted, visited or copied into
editor state. That they are well-formed, and that the whole value is within the budgets of bytes, nodes
and depth, was checked by the D-Bus codec for the message that brought it (`Message.Represents`). -/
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
    attrs := (← Attribute.decode n x)::attrs
  return ⟨s,attrs.reverse⟩

/-- Untranslated key symbol, physical keycode and IBus modifier bits. -/
structure Key where
  symbol : UInt32
  code : UInt32
  state : UInt32
  deriving DecidableEq, Repr

/-- The release flag is distinct from all ordinary modifier keys. -/
def Key.release (k : Key) : Bool := k.state &&& 0x40000000 != 0

/-- The three words of a key, if its state has only known bits. -/
def Key.args (k : Key) : Result (List V) := do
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

/-- Kind, sender, signature and serial of an answer. Consume only a call return already correlated by
Client.receive. -/
def reply (owner : String) (serial : UInt32) (sig : String) (m : Message) :
    Result Unit := do
  unless serial != 0 && DBus.Wire.validUniqueName owner && m.kind == 2 &&
      Export.text m 7 == some owner && (Export.text m 8).getD "" == sig do
    throw (bad "unexpected reply")
  let some (.atom (.uint32 n)) := DBus.Wire.Message.lookup m.fields 5 | throw (bad "missing reply serial")
  if n != serial then throw (bad "wrong reply serial")

/-- What the path of every input context starts with. Its number follows. -/
def contextStem : String := "/org/freedesktop/IBus/InputContext_"

/-- Check the daemon's context path template and positive decimal suffix. Behind the stem at most ten bytes
are read. -/
def contextOf (lim : Limits) (owner : String) (body : List V) : Result Context := do
  let [.atom (.objectPath path)] := body | throw (bad "expected context path")
  lim.check .displayReply path.utf8ByteSize
  unless path.startsWith contextStem && path.utf8ByteSize ≤ contextStem.utf8ByteSize+10 do
    throw (bad "unexpected context path")
  let suffix := (path.drop contextStem.length).toString
  let some i := Decimal.nat? 0x7fffffff suffix | throw (bad "invalid context number")
  if i == 0 || toString i != suffix then throw (bad "invalid context number")
  return ⟨owner,path⟩

/-- The context that the daemon made for this call. -/
def created (lim : Limits) (owner : String) (serial : UInt32) (m : Message) : Result Context := do
  reply owner serial "o" m
  contextOf lim owner m.body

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

/-- A cursor may stand before each character and after the last. -/
def cursorOK (t : Text) (i : UInt32) : Result Unit := do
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

/-! ## What the readers accept (Plan.md §4.10 B-1, B-6; docs/readers-ibus.md)

The wire form of a value is a relation, because attachments are free. Each reader is compared with it. -/

/-- What an object of IBus can carry beside its fields: pairs of a name and a value. -/
abbrev Attachments := List (DBus.Wire.Atom × DBus.Wire.Value)

/-- The values that the format gives to the four kinds of decoration. -/
def Attribute.Known (a : Attribute) : Prop :=
  (a.kind = 1 ∧ a.value ≤ 4) ∨ ((a.kind = 2 ∨ a.kind = 3) ∧ a.value ≤ 0xffffff) ∨
  (a.kind = 4 ∧ (a.value ≤ 7 ∨ a.value = 256))

/-- A decoration of a text of `n` characters: a known one, and a range inside the text. -/
def Attribute.Valid (n : Nat) (a : Attribute) : Prop :=
  a.start.toNat ≤ a.stop.toNat ∧ a.stop.toNat ≤ n ∧ a.Known

/-- The form of a decoration on the wire. -/
def Attribute.object (a : Attribute) (extra : Attachments) : DBus.Wire.Value :=
  .variant "(sa{sv}uuuu)" (.record [.atom (.string "IBusAttribute"),.dict extra,.atom (.uint32 a.kind),
    .atom (.uint32 a.value),.atom (.uint32 a.start),.atom (.uint32 a.stop)])

/-- The form of a text on the wire, with any attachments of the text, of the list and of each decoration. -/
def Text.Written (t : Text) (v : DBus.Wire.Value) : Prop :=
  ∃ (a b : Attachments) (items : List (Attribute × Attachments)), t.attributes = items.map (·.1) ∧
    v = .variant "(sa{sv}sv)" (.record [.atom (.string "IBusText"),.dict a,.atom (.string t.text),
      .variant "(sa{sv}av)" (.record [.atom (.string "IBusAttrList"),.dict b,
        .array (items.map fun x => x.1.object x.2)])])

/-- What a text must hold: the limits of bytes and of decorations, no NUL, and good decorations. -/
def Text.Fits (lim : Limits) (t : Text) : Prop :=
  t.text.utf8ByteSize ≤ lim.paragraphBytes ∧ t.text.utf8ByteSize ≤ lim.displayReply ∧
  '\x00' ∉ t.text.toList ∧ t.attributes.length ≤ lim.children ∧
  10 + 8 * t.attributes.length ≤ lim.nodes ∧ ∀ a ∈ t.attributes, a.Valid t.text.length

private theorem check_ok {lim : Limits} {k : LimitKind} {n : Nat} {u : Unit} :
    lim.check k n = .ok u ↔ n ≤ lim.get k := Limits.check_eq_ok_iff lim k n

/-- Both limits hold and there is no NUL. -/
theorem checkString_ok {lim : Limits} {s : String} {u : Unit} :
    checkString lim s = .ok u ↔ s.utf8ByteSize ≤ lim.paragraphBytes ∧
      s.utf8ByteSize ≤ lim.displayReply ∧ '\x00' ∉ s.toList := by
  simp only [checkString,bind,Except.bind]
  cases a : lim.check .paragraphBytes s.utf8ByteSize with
  | error e =>
    have := (Limits.check_eq_error a).2
    simp only [Limits.get] at this
    simp; omega
  | ok =>
  cases b : lim.check .displayReply s.utf8ByteSize with
  | error e =>
    have := (Limits.check_eq_error b).2
    simp only [Limits.get] at this
    simp; omega
  | ok =>
  have a' := check_ok.mp a
  have b' := check_ok.mp b
  simp only [Limits.get] at a' b'
  by_cases h : '\x00' ∈ s.toList <;> simp [h,a',b',String.contains_char_eq,pure,Except.pure]

/-- The check of a decoration is `Valid`. -/
theorem Attribute.check_ok {a : Attribute} {n : Nat} {u : Unit} : a.check n = .ok u ↔ a.Valid n := by
  obtain ⟨kind,value,start,stop⟩ := a
  have range : (decide (start > stop) || decide (stop.toNat > n)) = true ↔ ¬ (start.toNat ≤ stop.toNat ∧ stop.toNat ≤ n) := by
    simp only [Bool.or_eq_true,decide_eq_true_eq,GT.gt,UInt32.lt_iff_toNat_lt]; omega
  simp only [check,Valid,Known,bind,Except.bind,pure,Except.pure,range]
  by_cases r : start.toNat ≤ stop.toNat ∧ stop.toNat ≤ n
  · simp only [r,not_true_eq_false,↓reduceIte,and_self,true_and]
    split
    · simp
    · simp
    · simp
    · simp [← UInt32.not_lt,Decidable.imp_iff_not_or]
    · rename_i a b c d
      simp only [Bool.false_eq_true,↓reduceIte,reduceCtorEq,false_iff]
      rintro (⟨rfl,_⟩ | ⟨rfl | rfl,_⟩ | ⟨rfl,_⟩) <;> contradiction
  · simp only [r,not_false_eq_true,↓reduceIte]
    exact ⟨fun h => (nomatch h),fun h => (r ⟨h.1,h.2.1⟩).elim⟩

/-- A decoration is read from exactly its written forms. -/
theorem Attribute.decode_ok {n : Nat} {x : V} {a : Attribute} :
    Attribute.decode n x = .ok a ↔ a.Valid n ∧ ∃ extra, x = a.object extra := by
  constructor
  · intro ok
    simp only [Attribute.decode,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i good
    cases ok
    exact ⟨check_ok.mp good,_,rfl⟩
  · rintro ⟨valid,extra,rfl⟩
    have good : a.check n = .ok () := check_ok.mpr valid
    simp only [Attribute.decode,object,bind,Except.bind,pure,Except.pure]
    rw [show (⟨a.kind,a.value,a.start,a.stop⟩ : Attribute) = a from rfl,good]

private theorem loop_ok {n : Nat} (xs : List V) (acc out : List Attribute) :
    (forIn xs acc fun x r => do
      let a ← Attribute.decode n x
      pure (ForInStep.yield (a::r)) : Result (List Attribute)) = .ok out ↔
    ∃ items : List (Attribute × Attachments), xs = items.map (fun x => x.1.object x.2) ∧
      out = (items.map (·.1)).reverse ++ acc ∧ ∀ i ∈ items, i.1.Valid n := by
  induction xs generalizing acc with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨[],rfl,rfl,fun _ h => nomatch h⟩
    · rintro ⟨items,eq,rfl,_⟩
      cases items with
      | nil => rfl
      | cons => contradiction
  | cons x xs ih =>
    rw [List.forIn_cons]
    cases d : Attribute.decode n x with
    | error e =>
      simp only [bind,Except.bind,reduceCtorEq,false_iff]
      rintro ⟨items,eq,_,valid⟩
      cases items with
      | nil => contradiction
      | cons i items =>
        simp only [List.map_cons,List.cons.injEq] at eq
        have := Attribute.decode_ok.mpr ⟨valid i (.head _),i.2,eq.1⟩
        rw [d] at this; contradiction
    | ok a =>
      simp only [bind,Except.bind,pure,Except.pure]
      refine (ih (a::acc)).trans ⟨?_,?_⟩
      · rintro ⟨items,rfl,rfl,valid⟩
        obtain ⟨good,extra,rfl⟩ := Attribute.decode_ok.mp d
        refine ⟨(a,extra)::items,rfl,by simp,fun i m => ?_⟩
        rcases List.mem_cons.mp m with rfl | m
        · exact good
        · exact valid i m
      · rintro ⟨items,eq,rfl,valid⟩
        cases items with
        | nil => contradiction
        | cons i items =>
          simp only [List.map_cons,List.cons.injEq] at eq
          have := Attribute.decode_ok.mpr ⟨valid i (.head _),i.2,eq.1⟩
          rw [d] at this; cases this
          exact ⟨items,eq.2,by simp,fun j m => valid j (.tail _ m)⟩

/-- The reader accepts exactly the written forms of the texts that hold the limits. -/
theorem Text.decode_iff {lim : Limits} {v : V} {t : Text} :
    Text.decode lim v = .ok t ↔ t.Written v ∧ t.Fits lim := by
  constructor
  · intro ok
    simp only [Text.decode,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i a s b xs
    split at ok <;> try contradiction
    rename_i text
    split at ok <;> try contradiction
    rename_i few
    split at ok <;> try contradiction
    rename_i nodes
    split at ok <;> try contradiction
    rename_i out loop
    cases ok
    obtain ⟨items,rfl,rfl,valid⟩ := (loop_ok _ _ _).mp loop
    have text := checkString_ok.mp text
    have few := check_ok.mp few
    have nodes := check_ok.mp nodes
    simp only [Limits.get,List.length_map] at few nodes
    refine ⟨⟨a,b,items,by simp,rfl⟩,text.1,text.2.1,text.2.2,by simpa using few,by simpa using nodes,?_⟩
    intro a m
    simp only [List.append_nil,List.reverse_reverse,List.mem_map] at m
    obtain ⟨i,m,rfl⟩ := m
    exact valid i m
  · rintro ⟨⟨a,b,items,attrs,rfl⟩,size,room,nul,few,nodes,valid⟩
    rw [attrs] at few nodes valid
    simp only [List.length_map] at few nodes
    have text : checkString lim t.text = .ok () := checkString_ok.mpr ⟨size,room,nul⟩
    have few' : lim.check .children (items.map fun x => x.1.object x.2).length = .ok () :=
      check_ok.mpr (by simpa [Limits.get] using few)
    have nodes' : lim.check .nodes (10+8*(items.map fun x => x.1.object x.2).length) = .ok () :=
      check_ok.mpr (by simpa [Limits.get] using nodes)
    have loop := (loop_ok (n := t.text.length) _ [] _).mpr
      ⟨items,rfl,rfl,fun i m => valid i.1 (List.mem_map.mpr ⟨i,m,rfl⟩)⟩
    simp only [bind,Except.bind,pure,Except.pure] at loop
    simp only [Text.decode,bind,Except.bind,pure,Except.pure,text,few',nodes',loop]
    simp only [List.append_nil,List.reverse_reverse,← attrs]

/-- Only the bits that IBus gives a meaning: modifiers, buttons, its own marks and the release. -/
def Key.Known (k : Key) : Prop := k.state &&& 0x5f001fff = k.state

/-- A key is refused only for its state. -/
theorem Key.args_ok {k : Key} : (∃ xs, k.args = .ok xs) ↔ k.Known := by
  unfold Key.args Key.Known
  by_cases h : k.state &&& 0x5f001fff = k.state <;> simp [h,bind,Except.bind,pure,Except.pure]

/-- The cursor may stand behind the last character. -/
theorem cursorOK_ok {t : Text} {i : UInt32} {u : Unit} : cursorOK t i = .ok u ↔ i.toNat ≤ t.text.length := by
  unfold cursorOK
  by_cases h : i.toNat ≤ t.text.length
  · simp [h,Nat.not_lt.mpr h,pure,Except.pure]
  · simp [h,Nat.lt_of_not_le h]

/-- The signals of a context that are read. -/
def members : List String := ["CommitText","UpdatePreeditText","UpdatePreeditTextWithMode",
  "ShowPreeditText","HidePreeditText","ForwardKeyEvent"]

/-- Member, signature and arguments of a signal on the wire. -/
def Signal.Written (e : Signal) (member tag : String) (body : List DBus.Wire.Value) : Prop :=
  match e with
  | .commit t => member = "CommitText" ∧ tag = "v" ∧ ∃ v, t.Written v ∧ body = [v]
  | .update p => ∃ v, p.value.Written v ∧
    let args := [v,.atom (.uint32 p.cursor),.atom (.boolean p.visible)]
    match p.mode with
    | none => member = "UpdatePreeditText" ∧ tag = "vub" ∧ body = args
    | some .clear => member = "UpdatePreeditTextWithMode" ∧ tag = "vubu" ∧ body = args ++ [.atom (.uint32 0)]
    | some .commit => member = "UpdatePreeditTextWithMode" ∧ tag = "vubu" ∧ body = args ++ [.atom (.uint32 1)]
  | .showPreedit => member = "ShowPreeditText" ∧ tag = "" ∧ body = []
  | .hidePreedit => member = "HidePreeditText" ∧ tag = "" ∧ body = []
  | .forward k => member = "ForwardKeyEvent" ∧ tag = "uuu" ∧
      body = [.atom (.uint32 k.symbol),.atom (.uint32 k.code),.atom (.uint32 k.state)]

/-- What a signal must hold. The cursor counts characters, and may stand behind the last one. -/
def Signal.Fits (lim : Limits) : Signal → Prop
  | .commit t => t.Fits lim
  | .update p => p.value.Fits lim ∧ p.cursor.toNat ≤ p.value.text.length
  | .showPreedit | .hidePreedit => True
  | .forward k => k.Known

/-- A signal from the owner and the path of this context, on the interface of contexts. -/
def Context.Addressed (c : Context) (m : DBus.Wire.Message) : Prop :=
  m.kind = 4 ∧ Export.text m 7 = some c.owner ∧ Export.text m 1 = some c.path ∧
    Export.text m 2 = some inputContext

private theorem addressed_iff (c : Context) (m : Message) :
    (m.kind != 4 || Export.text m 7 != some c.owner || Export.text m 1 != some c.path ||
      Export.text m 2 != some inputContext) = true ↔ ¬ c.Addressed m := by
  simp only [Bool.or_eq_true,bne_iff_ne,ne_eq,Context.Addressed]
  grind

private theorem addressed_false {c : Context} {m : Message} (here : c.Addressed m) :
    (m.kind != 4 || Export.text m 7 != some c.owner || Export.text m 1 != some c.path ||
      Export.text m 2 != some inputContext) = false :=
  Bool.eq_false_iff.mpr fun h => (addressed_iff c m).mp h here

/-- An accepted signal is exactly the written form of what it says. -/
theorem Context.signal_iff {c : Context} {lim : Limits} {m : Message} {e : Signal} :
    c.signal lim m = .ok (some e) ↔ c.Addressed m ∧ ∃ member, Export.text m 3 = some member ∧
      e.Written member ((Export.text m 8).getD "") m.body ∧ e.Fits lim := by
  constructor
  · intro ok
    simp only [Context.signal,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · cases ok
    rename_i here
    have here := Classical.byContradiction fun h => here ((addressed_iff c m).mpr h)
    split at ok <;> try contradiction
    rename_i member name
    refine ⟨here,member,name,?_⟩
    clear name here
    generalize (Export.text m 8).getD "" = tag at *
    generalize m.body = body at *
    split at ok
    · split at ok <;> try contradiction
      rename_i t read
      cases ok
      obtain ⟨w,f⟩ := Text.decode_iff.mp read
      exact ⟨⟨rfl,rfl,_,w,rfl⟩,f⟩
    · cases ok; exact ⟨⟨rfl,rfl,rfl⟩,trivial⟩
    · cases ok; exact ⟨⟨rfl,rfl,rfl⟩,trivial⟩
    · split at ok <;> try contradiction
      rename_i args
      cases ok
      refine ⟨⟨rfl,rfl,rfl⟩,Key.args_ok.mp ?_⟩
      revert args
      cases Key.args ⟨_,_,_⟩ with
      | error => intro h; cases h
      | ok xs => exact fun _ => ⟨xs,rfl⟩
    · split at ok <;> try contradiction
      rename_i t read
      split at ok <;> try contradiction
      rename_i cur
      cases ok
      obtain ⟨w,f⟩ := Text.decode_iff.mp read
      exact ⟨⟨_,w,rfl,rfl,rfl⟩,f,cursorOK_ok.mp cur⟩
    · split at ok <;> try contradiction
      rename_i t read
      split at ok <;> try contradiction
      rename_i cur
      obtain ⟨w,f⟩ := Text.decode_iff.mp read
      split at ok <;> cases ok
      · exact ⟨⟨_,w,rfl,rfl,rfl⟩,f,cursorOK_ok.mp cur⟩
      · exact ⟨⟨_,w,rfl,rfl,rfl⟩,f,cursorOK_ok.mp cur⟩
    all_goals cases ok
  · rintro ⟨here,member,name,w,f⟩
    simp only [Context.signal,bind,Except.bind,pure,Except.pure,addressed_false here,Bool.false_eq_true,
      ↓reduceIte,name]
    cases e with
    | commit t =>
      obtain ⟨rfl,tag,v,w,body⟩ := w
      simp only [tag,body,Text.decode_iff.mpr ⟨w,f⟩]
    | update p =>
      obtain ⟨value,cursor,visible,mode⟩ := p
      obtain ⟨v,w,rest⟩ := w
      have read := Text.decode_iff.mpr ⟨w,f.1⟩
      have cur : cursorOK value cursor = .ok () := cursorOK_ok.mpr f.2
      rcases mode with _ | _ | _
      all_goals
        obtain ⟨rfl,tag,body⟩ := rest
        simp only [tag,body,List.cons_append,List.nil_append,read,cur]
    | showPreedit => obtain ⟨rfl,tag,body⟩ := w; simp only [tag,body]
    | hidePreedit => obtain ⟨rfl,tag,body⟩ := w; simp only [tag,body]
    | forward k =>
      obtain ⟨rfl,tag,body⟩ := w
      obtain ⟨xs,args⟩ := Key.args_ok.mpr f
      simp only [tag,body]
      rw [show (⟨k.symbol,k.code,k.state⟩ : Key) = k from rfl,args]
      rfl

/-- Only what is for somebody else, and members that are not read, are passed over in silence. -/
theorem Context.signal_none {c : Context} {lim : Limits} {m : Message} :
    c.signal lim m = .ok none ↔ ¬ c.Addressed m ∨
      ∃ member, Export.text m 3 = some member ∧ member ∉ members := by
  by_cases here : c.Addressed m
  · simp only [Context.signal,bind,Except.bind,pure,Except.pure,addressed_false here,Bool.false_eq_true,
      ↓reduceIte,here,not_true_eq_false,false_or]
    cases name : Export.text m 3 with
    | none => simp
    | some member =>
      simp only [Option.some.injEq,exists_eq_left']
      generalize (Export.text m 8).getD "" = tag
      generalize m.body = body
      constructor
      · intro ok
        split at ok
        all_goals first
          | (repeat' first | contradiction | split at ok) <;> done
          | (simp only [members,List.mem_cons,List.not_mem_nil,or_false,not_or]; grind)
      · intro other
        simp only [members,List.mem_cons,List.not_mem_nil,or_false,not_or] at other
        split
        all_goals first
          | rfl
          | simp at other
  · simp only [here,not_false_eq_true,true_or,iff_true]
    simp only [Context.signal,(addressed_iff c m).mpr here,↓reduceIte]
    rfl
private theorem digits_size (n : Nat) (h : n ≤ 0x7fffffff) : (toString n).utf8ByteSize ≤ 10 := by
  have few : (toString n).toList.length ≤ 10 := by
    simp only [Nat.toString_eq_repr,Nat.toList_repr]
    exact (Nat.length_toDigits_le_iff (by omega) (by omega)).mpr (by omega)
  have one : ∀ c ∈ (toString n).toList, c.utf8Size = 1 := by
    intro c m
    have d := Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega) (by simpa using m)
    simp only [Char.isDigit,Bool.and_eq_true,decide_eq_true_eq] at d
    rw [Char.utf8Size]
    have : c.val ≤ 127 := UInt32.le_trans d.2 (by decide)
    simp [this]
  have sum : ∀ cs : List Char, (∀ c ∈ cs, c.utf8Size = 1) → (String.ofList cs).utf8ByteSize = cs.length := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons c cs ih =>
      intro h
      rw [String.ofList_cons,String.utf8ByteSize_append,String.utf8ByteSize_singleton,h c (.head _),
        ih fun x m => h x (.tail _ m),List.length_cons,Nat.add_comm]
  have := sum _ one
  rw [String.ofList_toList] at this
  omega

private theorem nat?_toString {most n : Nat} (h : n ≤ most) : Decimal.nat? most (toString n) = some n := by
  rw [Decimal.nat?_eq]
  have d : Decimal.digits (toString n) = true := by
    simp only [Decimal.digits,Bool.and_eq_true]
    constructor
    · simp
    · simpa using fun c hc => Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega) hc
  have v : (toString n).toNat? = some n := by simp [Nat.toNat?_repr]
  rw [d,v]; simp [h]

/-- An answer of this service to this call, with this signature. -/
def Answers (owner : String) (serial : UInt32) (sig : String) (m : DBus.Wire.Message) : Prop :=
  serial ≠ 0 ∧ DBus.Wire.validUniqueName owner = true ∧ m.kind = 2 ∧ Export.text m 7 = some owner ∧
    (Export.text m 8).getD "" = sig ∧ DBus.Wire.Message.lookup m.fields 5 = some (.atom (.uint32 serial))

/-- The check of an answer is `Answers`. -/
theorem reply_ok {owner sig : String} {serial : UInt32} {m : Message} {u : Unit} :
    reply owner serial sig m = .ok u ↔ Answers owner serial sig m := by
  unfold reply Answers
  simp only [bind,Except.bind,pure,Except.pure]
  by_cases h : (serial != 0 && DBus.Wire.validUniqueName owner && m.kind == 2 &&
      Export.text m 7 == some owner && (Export.text m 8).getD "" == sig) = true
  · simp only [h,↓reduceIte]
    simp only [Bool.and_eq_true,bne_iff_ne,ne_eq,beq_iff_eq] at h
    simp only [h,ne_eq,not_false_eq_true,true_and]
    split
    · rename_i n look
      by_cases e : n = serial <;> simp [look,e]
    · rename_i no
      simp only [reduceCtorEq,false_iff]
      exact fun look => no _ look
  · simp only [h]
    simp only [Bool.and_eq_true,bne_iff_ne,ne_eq,beq_iff_eq] at h
    simp only [Bool.false_eq_true,↓reduceIte]
    exact ⟨fun h => (nomatch h),fun a => (h ⟨⟨⟨⟨a.1,a.2.1⟩,a.2.2.1⟩,a.2.2.2.1⟩,a.2.2.2.2.1⟩).elim⟩

/-- The answer to a key is exactly one boolean. -/
theorem Context.handled_iff {c : Context} {serial : UInt32} {m : Message} {b : Bool} :
    c.handled serial m = .ok b ↔ Answers c.owner serial "b" m ∧ m.body = [.atom (.boolean b)] := by
  simp only [Context.handled,bind,Except.bind,pure,Except.pure]
  cases r : reply c.owner serial "b" m with
  | error e => simp only [reduceCtorEq,false_iff]; intro h; rw [reply_ok (u := ()) |>.mpr h.1] at r; cases r
  | ok u =>
    simp only [reply_ok.mp r,true_and]
    split
    · rename_i x body; simp [body]
    · rename_i no; simp only [reduceCtorEq,false_iff]; exact fun h => no _ h

/-- An acknowledgment has no argument. -/
theorem Context.acknowledged_iff {c : Context} {serial : UInt32} {m : Message} {u : Unit} :
    c.acknowledged serial m = .ok u ↔ Answers c.owner serial "" m ∧ m.body = [] := by
  simp only [Context.acknowledged,bind,Except.bind,pure,Except.pure]
  cases r : reply c.owner serial "" m with
  | error e => simp only [reduceCtorEq,false_iff]; intro h; rw [reply_ok (u := ()) |>.mpr h.1] at r; cases r
  | ok u =>
    simp only [reply_ok.mp r,true_and]
    cases body : m.body <;> simp

/-- Each answer that a caller waits for can be written. -/
theorem Answers.exists {owner : String} (named : DBus.Wire.validUniqueName owner = true) {serial : UInt32}
    (some_ : serial ≠ 0) (sig : String) (body : List DBus.Wire.Value) :
    ∃ m, Answers owner serial sig m ∧ m.body = body :=
  ⟨⟨.little,2,0,1,[DBus.Wire.Message.field 5 "u" (word serial),DBus.Wire.Message.field 7 "s" (str owner),
    DBus.Wire.Message.field 8 "g" (.atom (.signature sig))],body⟩,⟨some_,named,rfl,rfl,rfl,rfl⟩,rfl⟩

/-- A position up to the number of characters is a boundary: the text is what stands before it and what stands
behind it, and exactly so many characters stand before. -/
theorem boundary (s : String) {i : Nat} (inside : i ≤ s.length) :
    ∃ before after : String, s = before ++ after ∧ before.length = i := by
  refine ⟨String.ofList (s.toList.take i),String.ofList (s.toList.drop i),?_,?_⟩
  · rw [← String.ofList_append,List.take_append_drop,String.ofList_toList]
  · rw [String.length_ofList,List.length_take,String.length_toList]; omega

/-- The path that the daemon gives to its context number `n`. -/
def contextPath (n : Nat) : String := contextStem ++ toString n

/-- A context is accepted exactly for the path that the daemon gives to a number from 1 to 2^31 − 1. -/
theorem created_iff {lim : Limits} {owner : String} {serial : UInt32} {m : Message} {c : Context} :
    created lim owner serial m = .ok c ↔ Answers owner serial "o" m ∧ c.owner = owner ∧
      c.path.utf8ByteSize ≤ lim.displayReply ∧ m.body = [.atom (.objectPath c.path)] ∧
      ∃ n, 0 < n ∧ n ≤ 0x7fffffff ∧ c.path = contextPath n := by
  simp only [created,contextOf,bind,Except.bind,pure,Except.pure]
  cases r : reply owner serial "o" m with
  | error e => simp only [reduceCtorEq,false_iff]; intro h; rw [reply_ok (u := ()) |>.mpr h.1] at r; cases r
  | ok u =>
    simp only [reply_ok.mp r,true_and]
    split
    · rename_i path body
      constructor
      · intro ok
        generalize big : 0x7fffffff = top at ok ⊢
        split at ok <;> try contradiction
        rename_i room
        split at ok <;> try contradiction
        rename_i head
        split at ok
        case h_2 => exact absurd ok (by simp)
        rename_i i num
        have sound := (Decimal.nat?_sound num).2.1
        clear num
        split at ok
        · exact absurd ok (by simp)
        rename_i canon
        cases ok
        simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne,ne_eq,not_or,Decidable.not_not] at canon
        simp only [Bool.and_eq_true] at head
        have pre : contextStem.toList <+: path.toList := by simpa using head.1
        refine ⟨rfl,(Limits.check_eq_ok_iff ..).mp room,body,i,by omega,sound,?_⟩
        apply String.toList_injective
        obtain ⟨t,e⟩ := pre
        have rest : (path.drop contextStem.length).toString.toList = t := by
          rw [show (path.drop contextStem.length).toString.toList =
            path.toList.drop contextStem.length by simp,← e]
          exact List.drop_left
        rw [contextPath,String.toList_append,canon.2,rest,e]
      · rintro ⟨rfl,room,same,n,pos,most,eq⟩
        rw [body] at same
        simp only [List.cons.injEq,DBus.Wire.Value.atom.injEq,DBus.Wire.Atom.objectPath.injEq,and_true] at same
        subst same
        have room' : lim.check .displayReply c.path.utf8ByteSize = .ok () := (Limits.check_eq_ok_iff ..).mpr room
        have head : (c.path.startsWith contextStem &&
            decide (c.path.utf8ByteSize ≤ contextStem.utf8ByteSize + 10)) = true := by
          rw [eq,contextPath,Bool.and_eq_true]
          refine ⟨by simp,?_⟩
          have := digits_size n most
          simp only [String.utf8ByteSize_append,decide_eq_true_eq]; omega
        have rest : (c.path.drop contextStem.length).toString = toString n := by
          apply String.toList_injective
          rw [show (c.path.drop contextStem.length).toString.toList =
            c.path.toList.drop contextStem.length by simp,eq,contextPath,String.toList_append]
          exact List.drop_left
        simp only [room',head,↓reduceIte,rest,nat?_toString most]
        have : (n == 0 || toString n != toString n) = false := by simp; omega
        simp only [this,Bool.false_eq_true,↓reduceIte]
    · rename_i no
      simp only [reduceCtorEq,false_iff]
      exact fun h => no _ h.2.2.1
/-- What is written is a text that holds the limits, in its written form. -/
theorem Text.encode_ok {lim : Limits} {t : Text} {v : V} (ok : t.encode lim = .ok v) :
    t.Written v ∧ t.Fits lim := by
  simp only [Text.encode,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i good
  split at ok <;> try contradiction
  cases ok
  refine ⟨⟨[],[],t.attributes.map fun a => (a,[]),by simp [Function.comp_def],?_⟩,?_⟩
  · simp only [List.map_map]; rfl
  simp only [Text.check,bind,Except.bind,pure,Except.pure] at good
  split at good <;> try contradiction
  rename_i text
  split at good <;> try contradiction
  rename_i few
  split at good <;> try contradiction
  rename_i nodes
  split at good <;> try contradiction
  rename_i loop
  have text := checkString_ok.mp text
  have few := check_ok.mp few
  have nodes := check_ok.mp nodes
  simp only [Limits.get] at few nodes
  refine ⟨text.1,text.2.1,text.2.2,few,nodes,?_⟩
  clear text few nodes good
  revert loop
  generalize t.text.length = n
  generalize t.attributes = xs
  intro loop
  induction xs with
  | nil => exact fun _ h => nomatch h
  | cons x xs ih =>
    rw [List.forIn_cons] at loop
    simp only [bind,Except.bind,pure,Except.pure] at loop
    split at loop <;> try contradiction
    rename_i first
    split at first <;> try contradiction
    rename_i one
    cases first
    exact List.forall_mem_cons.mpr ⟨Attribute.check_ok.mp one,ih loop⟩

/-- Each text has a written form. -/
theorem Text.written (t : Text) : ∃ v, t.Written v :=
  ⟨_,[],[],t.attributes.map fun a => (a,[]),by simp [Function.comp_def],rfl⟩

/-- For each signal that holds the limits there is a message that a given context reads as this signal. -/
theorem Context.signal_exists (c : Context) {lim : Limits} {e : Signal} (fits : e.Fits lim) :
    ∃ m, c.signal lim m = .ok (some e) := by
  have written : ∃ member tag body, e.Written member tag body := by
    cases e with
    | commit t => obtain ⟨v,w⟩ := t.written; exact ⟨_,_,_,rfl,rfl,v,w,rfl⟩
    | update p =>
      obtain ⟨t,i,b,mode⟩ := p
      obtain ⟨v,w⟩ := t.written
      rcases mode with _ | _ | _ <;> exact ⟨_,_,_,v,w,rfl,rfl,rfl⟩
    | showPreedit | hidePreedit | forward => exact ⟨_,_,_,rfl,rfl,rfl⟩
  obtain ⟨member,tag,body,w⟩ := written
  let fields := [DBus.Wire.Message.field 1 "o" (.atom (.objectPath c.path)),
    DBus.Wire.Message.field 2 "s" (str inputContext),DBus.Wire.Message.field 3 "s" (str member),
    DBus.Wire.Message.field 7 "s" (str c.owner),DBus.Wire.Message.field 8 "g" (.atom (.signature tag))]
  exact ⟨⟨.little,4,0,1,fields,body⟩,Context.signal_iff.mpr ⟨⟨rfl,rfl,rfl,rfl⟩,member,rfl,w,fits⟩⟩

end LeanGtk.IBus.Wire
