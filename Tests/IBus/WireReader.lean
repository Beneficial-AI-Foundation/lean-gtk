import LeanGtk.Backend.IBus.Wire
import Tests.IBus.WireBytes

/-! # The readers of IBus, one whole message at a time (review/PLAN.md §8, Plan.md §4.6 H-10, §4.10 B-1, B-6)

The messages come from `Tests.IBus.WireBytes`, in both byte orders. What they mean and what is refused
was taken from `docs/readers-ibus.md`: `CommitText`, `UpdatePreeditText` with and without a mode,
`ShowPreeditText`, `HidePreeditText`, `ForwardKeyEvent`, and the three kinds of answers. A refused
message stands beside an accepted one that differs in one place.
-/

namespace Tests.IBus.WireReader
open LeanGtk Tests.IBus.WireBytes
open LeanGtk.IBus.Wire (Signal Context Attribute)
open LeanGtk.DBus.Wire (Message)

/-- What becomes of a message. -/
private inductive Verdict where
  /-- The D-Bus codec refuses it, so no reader of IBus sees it. -/
  | broken
  | refused
  | limited (kind : LimitKind) (value bound : Nat)
  | ignored
  | heard (s : Signal)
  deriving DecidableEq

private def context : Option Context :=
  match Message.decode Limits.default ((answer 5 "o" [text place]).bytes) with
  | .ok m => (LeanGtk.IBus.Wire.created Limits.default peer 5 m).toOption
  | .error _ => none

private def judge (c : Context) (m : Message) (lim := Limits.default) : Verdict :=
  match c.signal lim m with
  | .ok none => .ignored
  | .ok (some s) => .heard s
  | .error (.limitExceeded k v b) => .limited k v b
  | .error _ => .refused

private def hear (c : Context) (b : ByteArray) (lim := Limits.default) : Verdict :=
  match Message.decode Limits.default b with
  | .error _ => .broken
  | .ok m => judge c m lim

/-- The same verdict in both byte orders. -/
private def both (c : Context) (m : Msg) (v : Verdict) (lim := Limits.default) : Bool :=
  hear c m.bytes lim == v && hear c (m.bytes true) lim == v

/-! ## Texts -/

/-- 𝄞, e, a combining acute accent, and x: 4 characters, 5 units of UTF-16, 8 bytes, 3 graphemes. -/
private def music : String := "𝄞e\u0301x"

private def commit (t : T) : Msg := signal "CommitText" "v" [t]
private def update (t : T) (cursor : Nat) (visible : Nat := 1) : Msg :=
  signal "UpdatePreeditText" "vub" [t,.u32 cursor,.u32 visible]
private def moded (t : T) (cursor visible mode : Nat) : Msg :=
  signal "UpdatePreeditTextWithMode" "vubu" [t,.u32 cursor,.u32 visible,.u32 mode]
private def forward (symbol code state : Nat) : Msg :=
  signal "ForwardKeyEvent" "uuu" [.u32 symbol,.u32 code,.u32 state]

private def extra : Extra :=
  [("a","s",text "b"),("","u",.u32 7),("list","as",.arr 4 [text "x",text "yz"]),
    ("deep","v",.var "(ub)" (.struct [.u32 1,.u32 0]))]

private def accepted (c : Context) : List (String × Bool) :=
  let ok := fun (m : Msg) (s : Signal) => both c m (.heard s)
  let marked := fun (m : T) (a : Attribute) => ok (commit (ibusText music [m])) (.commit ⟨music,[a]⟩)
  [ ("the message written out, lowest byte first",hear c commitLittle == .heard (.commit ⟨"é",[]⟩)),
    ("the message written out, highest byte first",hear c forwardBig == .heard (.forward ⟨0x61,30,0x40000001⟩)),
    ("an empty text",ok (commit (ibusText "")) (.commit ⟨"",[]⟩)),
    ("a text outside the BMP",ok (commit (ibusText music)) (.commit ⟨music,[]⟩)),
    ("a line end stays in the text",ok (commit (ibusText "a\nb")) (.commit ⟨"a\nb",[]⟩)),
    ("the order of the decorations",
      ok (commit (ibusText music [mark 1 1 0 4,mark 2 0xFFFFFF 1 3,mark 3 0 2 2,mark 4 256 0 1]))
        (.commit ⟨music,[⟨1,1,0,4⟩,⟨2,0xFFFFFF,1,3⟩,⟨3,0,2,2⟩,⟨4,256,0,1⟩]⟩)),
    ("attachments of the text",
      ok (commit (rawText music.toUTF8 (list [mark 1 1 0 4]) extra)) (.commit ⟨music,[⟨1,1,0,4⟩]⟩)),
    ("attachments of the list",
      ok (commit (rawText music.toUTF8 (list [mark 1 1 0 4] extra))) (.commit ⟨music,[⟨1,1,0,4⟩]⟩)),
    ("attachments of a decoration",
      ok (commit (ibusText music [mark 1 1 0 4 extra,mark 1 0 0 0])) (.commit ⟨music,[⟨1,1,0,4⟩,⟨1,0,0,0⟩]⟩)),
    ("attachments of all three",
      ok (update (rawText music.toUTF8 (list [mark 1 1 0 4 extra] extra) extra) 3)
        (.update ⟨⟨music,[⟨1,1,0,4⟩]⟩,3,true,none⟩)),
    ("each cursor, also inside a grapheme",(List.range 5).all fun i =>
      ok (update (ibusText music) i) (.update ⟨⟨music,[]⟩,i.toUInt32,true,none⟩)),
    ("a hidden composition",ok (update (ibusText "a") 1 0) (.update ⟨⟨"a",[]⟩,1,false,none⟩)),
    ("clear at the loss of the focus",ok (moded (ibusText "a") 0 1 0) (.update ⟨⟨"a",[]⟩,0,true,some .clear⟩)),
    ("commit at the loss of the focus",ok (moded (ibusText "a") 1 0 1) (.update ⟨⟨"a",[]⟩,1,false,some .commit⟩)),
    ("show",ok (signal "ShowPreeditText" "" []) .showPreedit),
    ("hide",ok (signal "HidePreeditText" "" []) .hidePreedit),
    ("each range inside the text",(List.range 5).all fun a => (List.range 5).all fun b =>
      a > b || marked (mark 1 1 a b) ⟨1,1,a.toUInt32,b.toUInt32⟩),
    ("each value of an underline",(List.range 5).all fun v => marked (mark 1 v 0 1) ⟨1,v.toUInt32,0,1⟩),
    ("each hint",((List.range 8) ++ [256]).all fun v => marked (mark 4 v 0 1) ⟨4,v.toUInt32,0,1⟩),
    ("the ends of a colour",[2,3].all fun k => [0,0xFFFFFF].all fun v =>
      marked (mark k v 0 1) ⟨k.toUInt32,v.toUInt32,0,1⟩),
    ("a key with every number",ok (forward 0xFFFFFFFF 0xFFFFFFFE 0) (.forward ⟨0xFFFFFFFF,0xFFFFFFFE,0⟩)) ]

private def refused (c : Context) : List (String × Bool) :=
  let bad := fun (m : Msg) => both c m .refused
  let marked := fun (m : T) => bad (commit (ibusText music [m]))
  let object := fun (sig : String) (fields : List T) => bad (commit (.var sig (.struct fields)))
  let none_ : T := .arr 8 []
  let t := ibusText "a"
  [ ("a cursor that fits units of UTF-16",bad (update (ibusText music) 5)),
    ("a cursor that fits bytes",bad (update (ibusText music) 8)),
    ("a cursor of −1",bad (update (ibusText music) 0xFFFFFFFF)),
    ("a cursor behind an empty text",bad (update (ibusText "") 1) && !bad (update (ibusText "") 0)),
    ("a cursor behind the text, with a mode",bad (moded (ibusText "a") 2 1 0)),
    ("a mode of 2",bad (moded (ibusText "a") 1 1 2)),
    ("a mode of 256",bad (moded (ibusText "a") 1 1 256)),
    ("a range that fits units of UTF-16",marked (mark 1 1 0 5)),
    ("a range that fits bytes",marked (mark 1 1 0 8)),
    ("a range that ends before it starts",marked (mark 1 1 2 1)),
    ("a range behind the text",marked (mark 1 1 5 5)),
    ("an end of −1",marked (mark 1 1 0 0xFFFFFFFF)),
    ("only the last decoration is wrong",bad (commit (ibusText music [mark 1 1 0 4,mark 1 1 0 5]))),
    ("only the first decoration is wrong",bad (commit (ibusText music [mark 1 1 0 5,mark 1 1 0 4]))),
    ("unknown decorations",[0,5,256,0xFFFFFFFF].all fun k => marked (mark k 0 0 1)),
    ("an underline of 5",marked (mark 1 5 0 1)),
    ("colours with a high byte",[2,3].all fun k => marked (mark k 0x1000000 0 1) && marked (mark k 0xFFFFFFFF 0 1)),
    ("unknown hints",[8,255,257,0xFFFFFFFF].all fun v => marked (mark 4 v 0 1)),
    ("a text without its name",object "(a{sv}sv)" [none_,text "a",list []]),
    ("another name for a text",["IBusTex","IBusTextX","ibustext","","IBusAttrList"].all fun n =>
      object "(sa{sv}sv)" [text n,none_,text "a",list []]),
    ("a text without a list",object "(sa{sv}s)" [text "IBusText",none_,text "a"]),
    ("a text with a field too many",object "(sa{sv}svu)" [text "IBusText",none_,text "a",list [],.u32 0]),
    ("a string instead of the list",object "(sa{sv}sv)" [text "IBusText",none_,text "a",.var "s" (text "")]),
    ("a text instead of the list",object "(sa{sv}sv)" [text "IBusText",none_,text "a",t]),
    ("a number instead of the text",object "(sa{sv}uv)" [text "IBusText",none_,.u32 1,list []]),
    ("other attachments",object "(sa{ss}sv)" [text "IBusText",none_,text "a",list []]),
    ("another name for the list",
      bad (commit (rawText "a".toUTF8 (.var "(sa{sv}av)" (.struct [text "IBusText",none_,.arr 1 []]))))),
    ("a list of strings",
      bad (commit (rawText "a".toUTF8 (.var "(sa{sv}as)" (.struct [text "IBusAttrList",none_,.arr 4 []]))))),
    ("a decoration that is a string",marked (.var "s" (text "IBusAttribute"))),
    ("a decoration that is a text",marked t),
    ("another name for a decoration",
      marked (.var "(sa{sv}uuuu)" (.struct [text "IBusText",none_,.u32 1,.u32 1,.u32 0,.u32 1]))),
    ("a decoration with three numbers",
      marked (.var "(sa{sv}uuu)" (.struct [text "IBusAttribute",none_,.u32 1,.u32 1,.u32 0]))),
    ("a decoration with five numbers",
      marked (.var "(sa{sv}uuuuu)" (.struct [text "IBusAttribute",none_,.u32 1,.u32 1,.u32 0,.u32 1,.u32 0]))),
    ("a decoration with signed numbers",
      marked (.var "(sa{sv}iiii)" (.struct [text "IBusAttribute",none_,.u32 1,.u32 1,.u32 0,.u32 1]))),
    ("a string as text",bad (commit (.var "s" (text "a")))),
    ("a list as text",bad (commit (list []))),
    ("a variant around the text",bad (commit (.var "v" t))) ]

/-- Bits 0 to 12, 24 to 28 and 30 have a meaning. -/
private def keys (c : Context) : List (String × Bool) :=
  let known := (List.range 13) ++ [24,25,26,27,28,30]
  (List.range 32).map (fun bit =>
    let m := forward 0x61 30 (2^bit)
    (s!"state bit {bit}",if known.contains bit then both c m (.heard (.forward ⟨0x61,30,(2^bit).toUInt32⟩))
      else both c m .refused)) ++
  [ ("all known bits",both c (forward 1 2 0x5F001FFF) (.heard (.forward ⟨1,2,0x5F001FFF⟩))),
    ("one unknown bit beside them",both c (forward 1 2 0x5F003FFF) .refused) ]

/-! ## Signals as a whole -/

private def shapes (c : Context) : List (String × Bool) :=
  let t := ibusText "a"
  let members : List (String × String × List T) := [("CommitText","v",[t]),
    ("UpdatePreeditText","vub",[t,.u32 1,.u32 1]),
    ("UpdatePreeditTextWithMode","vubu",[t,.u32 1,.u32 1,.u32 0]),("ShowPreeditText","",[]),("HidePreeditText","",[]),
    ("ForwardKeyEvent","uuu",[.u32 1,.u32 1,.u32 1])]
  let others : List (String × List T) := [("u",[.u32 1]),("s",[text "a"]),("uu",[.u32 1,.u32 1]),
    ("uuuu",[.u32 1,.u32 1,.u32 1,.u32 1]),("vv",[t,t]),("vu",[t,.u32 1]),("vuu",[t,.u32 1,.u32 1]),
    ("vubb",[t,.u32 1,.u32 1,.u32 1]),("uuu",[.u32 1,.u32 1,.u32 1]),("iii",[.u32 1,.u32 1,.u32 1]),
    ("uvb",[.u32 1,t,.u32 1])]
  let bare := fun (f : List (UInt8 × String × T) → List (UInt8 × String × T)) =>
    let m := signal "CommitText" "v" [t]
    ({m with fields := f m.fields} : Msg).bytes
  let heard := fun (v : Verdict) => match v with | .heard _ => true | _ => false
  members.flatMap (fun (member,sig,body) =>
    let whole := signal member sig body
    -- A damaged context, sender or interface: the message is for somebody else, whatever is in it.
    let foreign := fun (body : List T) (sig : String) =>
      [signal member sig body (path := place ++ "0"),
        signal member sig body (path := "/org/freedesktop/IBus/InputContext_8"),
        signal member sig body (path := "/org/freedesktop/IBus"),signal member sig body (sender := ":1.43"),
        signal member sig body (sender := ":1.420"),
        signal member sig body (sender := "org.freedesktop.IBus"),
        signal member sig body (via := "org.freedesktop.IBus"),signal member sig body (via := interface ++ "2")]
    [ (s!"{member}: accepted",heard (hear c whole.bytes) && heard (hear c (whole.bytes true))),
      (s!"{member}: every other signature",
        (("",[]) :: ("v",[t]) :: others).all fun (s,b) => s == sig || both c (signal member s b) .refused),
      (s!"{member}: foreign",(foreign body sig).all (both c · .ignored)),
      (s!"{member}: foreign and malformed",(foreign [.u32 1] "u").all (both c · .ignored)),
      (s!"{member}: another spelling",both c (signal (member ++ "s") sig body) .ignored &&
        both c (signal member.toLower sig body) .ignored),
      -- A call with the same contents. Serial and flags stay.
      (s!"{member}: a call and no signal",both c {whole with kind := 1} .ignored),
      (s!"{member}: every proper prefix",[false,true].all fun big => (List.range (whole.bytes big).size).all fun i =>
        hear c ((whole.bytes big).extract 0 i) == .broken),
      (s!"{member}: one byte too many",[false,true].all fun big => hear c ((whole.bytes big).push 0) == .broken) ]) ++
  [ ("DeleteSurroundingText is not asked for",both c (signal "DeleteSurroundingText" "iu" [.u32 1,.u32 1]) .ignored),
    ("signals of a panel",both c (signal "UpdateAuxiliaryText" "vb" [t,.u32 1]) .ignored),
    -- The codec demands a member. The reader does so itself too.
    ("no member",hear c (bare fun fields => fields.filter (·.1 != 3)) == .broken &&
      match Message.decode Limits.default (signal "CommitText" "v" [t]).bytes with
      | .ok m =>
        let without := m.fields.filter fun | .record (.atom (.byte 3) :: _) => false | _ => true
        without.length + 1 == m.fields.length && judge c {m with fields := without} == .refused
      | .error _ => false),
    ("no signature for a body",hear c (bare fun fields => fields.filter (·.1 != 8)) == .broken),
    ("a body that is one byte longer than it says",
      [91,93].all fun n => hear c (patch commitLittle 4 [n]) == .broken),
    ("a length with the high byte first",hear c (patch commitLittle 4 [0,0,0,92]) == .broken),
    ("padding that is not zero",hear c (patch commitLittle 159 [1]) == .broken &&
      hear c (patch commitLittle (160+12) [1]) == .broken && hear c (patch commitLittle (160+36) [1]) == .broken),
    ("a truth value of 2",hear c (update t 1 2).bytes == .broken),
    ("a text that is no UTF-8",[#[0xFF],#[0xC3],#[0xC0,0xAF],#[0xED,0xA0,0x80],#[0xF4,0x90,0x80,0x80]].all
      fun b => hear c (commit (rawText ⟨b⟩)).bytes == .broken),
    ("a zero in a text",hear c (commit (rawText ⟨#[0x61,0,0x62]⟩)).bytes == .broken &&
      judge c (match Message.decode Limits.default commitLittle with
        | .ok m => {m with body := [LeanGtk.DBus.Wire.Value.variant "(sa{sv}sv)" (.record [
            .atom (.string "IBusText"),.dict [],.atom (.string "a\x00b"),.variant "(sa{sv}av)"
              (.record [.atom (.string "IBusAttrList"),.dict [],.array []])])]}
        | .error _ => ⟨.little,1,0,1,[],[]⟩) == .refused) ]

/-! ## Limits -/

private def limits (c : Context) : List (String × Bool) :=
  let d := Limits.default
  let m := commit (ibusText music [mark 1 1 0 4,mark 1 1 0 4])
  let good := Verdict.heard (.commit ⟨music,[⟨1,1,0,4⟩,⟨1,1,0,4⟩]⟩)
  -- 8 bytes and two decorations: 10 + 8 · 2 nodes.
  [ ("exactly the bytes of a paragraph",both c m good {d with paragraphBytes := 8}),
    ("one byte above a paragraph",both c m (.limited .paragraphBytes 8 7) {d with paragraphBytes := 7}),
    ("exactly the bytes of an answer",both c m good {d with displayReply := 8}),
    ("one byte above an answer",both c m (.limited .displayReply 8 7) {d with displayReply := 7}),
    ("exactly the decorations",both c m good {d with children := 2}),
    ("one decoration too many",both c m (.limited .children 2 1) {d with children := 1}),
    ("exactly the nodes",both c m good {d with nodes := 26}),
    ("one node too many",both c m (.limited .nodes 26 25) {d with nodes := 25}),
    ("the limits hold for a composition too",
      both c (update (ibusText music) 4) (.limited .paragraphBytes 8 7) {d with paragraphBytes := 7} &&
      both c (moded (ibusText music) 4 1 1) (.limited .paragraphBytes 8 7) {d with paragraphBytes := 7}) ]

/-! ## Answers -/

private def answers (c : Context) : List (String × Bool) :=
  let stem := "/org/freedesktop/IBus/InputContext_"
  let read := fun {α : Type} (f : Message → Result α) (m : Msg) => [false,true].map fun big =>
    match Message.decode Limits.default (m.bytes big) with
    | .ok d => some (f d)
    | .error _ => none
  let path := fun (m : Msg) (lim : Limits) => (read (LeanGtk.IBus.Wire.created lim peer 5) m).map fun
    | some (.ok c) => if c.owner == peer then some c.path else none
    | _ => none
  let makes := fun (p : String) => path (answer 5 "o" [text p]) Limits.default == [some p,some p]
  let fails := fun {α : Type} (f : Message → Result α) (m : Msg) =>
    (read f m).all fun | some (.error _) => true | _ => false
  let nameless := fun (m : Msg) => fails (LeanGtk.IBus.Wire.created Limits.default peer 5) m
  let handled := fun (m : Msg) => (read (c.handled 5) m).map fun | some (.ok b) => some b | _ => none
  let empty := fun (m : Msg) => (read (c.acknowledged 5) m).all fun | some (.ok _) => true | _ => false
  let yes := answer 5 "b" [.u32 1]
  -- The same change for each of the three kinds of answers.
  let stale : List (String × (Msg → Msg)) := [
    ("another serial",fun m => {m with fields := (5,"u",.u32 6) :: m.fields.tail}),
    ("the serial with the high byte first",fun m => {m with fields := (5,"u",.u32 0x05000000) :: m.fields.tail}),
    ("another sender",fun m => {m with fields := m.fields.map fun f => if f.1 == 7 then (7,"s",text ":1.4") else f}),
    ("no sender",fun m => {m with fields := m.fields.filter (·.1 != 7)}),
    ("an error",fun m => {m with kind := 3,fields := (4,"s",text "org.freedesktop.DBus.Error.Failed") :: m.fields}),
    ("a signal",fun m => {m with kind := 4,fields :=
      [(1,"o",text place),(2,"s",text interface),(3,"s",text "X")] ++ m.fields}),
    ("a call",fun m => {m with kind := 1,fields := [(1,"o",text place),(3,"s",text "X")] ++ m.fields})]
  stale.flatMap (fun (name,f) =>
    [ (s!"a context from {name}",nameless (f (answer 5 "o" [text place]))),
      (s!"a key from {name}",fails (c.handled 5) (f yes)),
      (s!"an empty answer from {name}",fails (c.acknowledged 5) (f (answer 5 "" [])))]) ++
  [ ("the first and the last context",makes (stem ++ "1") && makes (stem ++ "2147483647")),
    ("numbers that are none",["0","2147483648","4294967297","07","1_0","","a","7a"].all fun n =>
      nameless (answer 5 "o" [text (stem ++ n)])),
    ("eleven digits",nameless (answer 5 "o" [text (stem ++ "21474836470")])),
    ("another place",["/","/org/freedesktop/IBus","/org/freedesktop/IBus/InputContext",
      "/org/freedesktop/IBus/inputContext_7",
      "/a/org/freedesktop/IBus/InputContext_7","/org/freedesktop/IBus/InputContext_7/a"].all fun p =>
      nameless (answer 5 "o" [text p])),
    ("a string that looks like the path",nameless (answer 5 "s" [text place])),
    ("two paths",nameless (answer 5 "oo" [text place,text place])),
    ("no path",nameless (answer 5 "" [])),
    ("exactly the bytes of the path",
      path (answer 5 "o" [text place]) {Limits.default with displayReply := 36} == [some place,some place]),
    ("one byte above the limit",
      path (answer 5 "o" [text place]) {Limits.default with displayReply := 35} == [none,none]),
    ("the engine took the key",handled yes == [some true,some true]),
    ("the engine left the key",handled (answer 5 "b" [.u32 0]) == [some false,some false]),
    ("a number instead of a truth value",fails (c.handled 5) (answer 5 "u" [.u32 1])),
    ("two truth values",fails (c.handled 5) (answer 5 "bb" [.u32 1,.u32 1])),
    ("no truth value",fails (c.handled 5) (answer 5 "" [])),
    ("an empty answer",empty (answer 5 "" [])),
    ("an answer with a value where none belongs",fails (c.acknowledged 5) yes),
    -- The codec compares a signature with its body. The reader checks both itself too.
    ("a signature that does not go with the body",
      match Message.decode Limits.default yes.bytes,Message.decode Limits.default (answer 5 "" []).bytes with
      | .ok m,.ok e =>
        let says := fun (s : String) => {m with fields := m.fields.map fun
          | .record [.atom (.byte 8),_] => LeanGtk.DBus.Wire.Message.field 8 "g" (.atom (.signature s)) | f => f}
        (c.handled 5 (says "b")).isOk && !(c.handled 5 (says "u")).isOk && !(c.handled 5 (says "bb")).isOk &&
          (c.acknowledged 5 e).isOk && !(c.acknowledged 5 {e with body := m.body}).isOk
      | _,_ => false),
    -- D-Bus forbids serial 0, so only the reader can be asked.
    ("no call has serial 0",
      match Message.decode Limits.default yes.bytes with
      | .ok m =>
        let zero := {m with fields := m.fields.map fun
          | .record [.atom (.byte 5),_] => LeanGtk.DBus.Wire.Message.field 5 "u" (.atom (.uint32 0)) | f => f}
        !(c.handled 0 zero).isOk && !(c.handled 5 zero).isOk && (c.handled 5 m).isOk
      | .error _ => false) ]

/-- All of it. `Tests.IBus.Wire` runs this suite with its own checks. -/
def suite : Suite where
  name := "ibus.wire-reader"
  run := do
    let some c := context | return ← expect "IBus context from a written answer" false
    let mut n ← expect "IBus writer against the bytes by hand" agrees
    n := n + (← report "IBus accepted" (accepted c))
    n := n + (← report "IBus refused" (refused c))
    n := n + (← report "IBus key" (keys c))
    n := n + (← report "IBus signal" (shapes c))
    n := n + (← report "IBus limits" (limits c))
    return n + (← report "IBus answer" (answers c))

end Tests.IBus.WireReader
