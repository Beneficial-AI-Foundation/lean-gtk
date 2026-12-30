import LeanGtk.Backend.IBus.Adapter
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives
import LeanGtk.Widgets.SecureField
import Tests.Kit.Gen
import Tests.Kit.Suite

/-! # What the adapter lets into a field (review/PLAN.md §8, Plan.md §4.6 H-10, §4.9 X-6, §4.10 B-6)

One output at a time, on installed windows. A limit of 16 bytes for a paragraph and 7 for the queue. The rules
are those of `docs/readers-ibus.md`: an output for another ticket or field is nothing at all, a text that does
not suit the editor is refused, and a held key comes back at most once and in its order.
-/

namespace Tests.IBus.AdapterReader
open LeanGtk LeanGtk.IBus LeanGtk.IBus.Adapter Tests.Kit
open LeanGtk.IBus.Service (Ticket Output)

private def lim : Limits := {Limits.default with paragraphBytes := 16,eventQueue := 7}

/-- What the window shows. -/
private inductive Mode where
  | plain | secure | disabled | hidden | inDisabled | inHidden | gone
  deriving DecidableEq

private abbrev Msg := Sum Mode String
private abbrev W := Runtime.State (Mode × String) Msg lim
private abbrev A := Adapter.State lim

private def app : Program (Mode × String) Msg Empty Unit where
  init := ((.plain,""),[])
  update msg s := match msg with
    | .inl mode => ((mode,s.2),[])
    | .inr text => ((s.1,text),[])
  scene s :=
    let b : Binding String Msg := ⟨s.2,.inr⟩
    Window "Field" (match s.1 with
      | .plain => TextField "Name" b
      | .secure => SecureField "Name" b
      | .disabled => (TextField "Name" b).disabled
      | .hidden => (TextField "Name" b).hidden
      | .inDisabled => (VStack (TextField "Name" b)).disabled
      | .inHidden => (VStack (TextField "Name" b)).hidden
      | .gone => Text "no field")

private def owner : WindowRoster.Owner := ⟨.main,1⟩

private def send (w : W) (e : RawEvent) : W := (Runtime.step app w (.native e)).1
private def shows (w : W) (mode : Mode) : W := (Runtime.step app w (.retry [{message := .inl mode}])).1
private def press (logical : LogicalKey) (modifiers : Modifiers := {}) : RawEvent :=
  .key {physical := 38,logical,modifiers,down := true}

/-- What becomes of an output. -/
private inductive Verdict where
  /-- Nothing is delivered, and it is no error. -/
  | dropped
  | refused
  | gives (d : Delivery)
  deriving DecidableEq

/-- A field that has the focus, its adapter and the ticket. -/
private structure Field where
  s : A
  w : W
  t : Ticket

private def field (w : W) : Option Field := do
  let (s,some (.focus 1 (some _))) := (start lim 5).sync owner w | none
  return ⟨s,w,← s.ticket⟩

private def Field.verdict (f : Field) (out : Output) : Verdict :=
  match f.s.accept owner f.w out with
  | .error _ => .refused
  | .ok (_,none) => .dropped
  | .ok (_,some d) => .gives d

private def Field.text (f : Field) (e : TextEvent) : Verdict := f.verdict (.text f.t e)

/-- The text event arrives as it is. -/
private def Field.takes (f : Field) (e : TextEvent) : Bool := f.text e == .gives (.text e)

/-- 4 characters, 5 units of UTF-16, 8 bytes. The accent belongs to the e. -/
private def music : String := "𝄞e\u0301x"

/-! ## Texts -/

private def texts (f : Field) : List (String × Bool) :=
  let sixteen := "0123456789abcdef"
  let full := {f with w := send f.w (.text (.commit "0123456789"))}
  let marked := {full with w := send full.w (press (.character 'a') {control := true})}
  let turned := fun (a b : String) => f.text (.commit a) == .gives (.text (.commit b))
  [ ("a commit",f.takes (.commit "é") && f.takes (.commit music) && f.takes (.commit "")),
    ("line ends of a commit become one space each",turned "a\nb" "a b" && turned "a\r\nb" "a b" &&
      turned "a\rb" "a b" && turned "a\u2028b" "a b" && turned "a\u2029b" "a b" && turned "\n\n" "  "),
    ("the end of a composition",f.takes .cancel),
    ("each cursor",(List.range 5).all fun i => f.takes (.preedit music i)),
    ("a cursor in units of UTF-16",f.text (.preedit music 5) == .refused),
    ("a cursor in bytes",f.text (.preedit music 8) == .refused),
    ("a cursor behind an empty text",f.takes (.preedit "" 0) && f.text (.preedit "" 1) == .refused),
    ("exactly the bytes of a paragraph",f.takes (.commit sixteen) && f.takes (.preedit sixteen 16) &&
      f.takes (.commit "éééééééé")),
    ("one byte above",f.text (.commit (sixteen ++ "g")) == .refused &&
      f.text (.preedit (sixteen ++ "g") 0) == .refused && f.text (.commit "ééééééééa") == .refused),
    -- The bytes that came count, and not those that are left of them.
    ("line ends do not make room",f.takes (.commit "0123456789abcde ") &&
      f.text (.commit "0123456789abcde\r\n") == .refused && turned "0123456789abcd\r\n" "0123456789abcd "),
    ("a zero",f.text (.commit "a\x00b") == .refused && f.text (.preedit "a\x00b" 0) == .refused),
    ("the test field holds ten bytes",full.w.model.2 == "0123456789" && marked.w.model.2 == "0123456789"),
    ("a commit that just fits",full.takes (.commit "abcdef")),
    ("a commit that exceeds the field",full.text (.commit "abcdefg") == .refused),
    ("the bytes count and not the characters",full.takes (.commit "ééé") && full.text (.commit "éééa") == .refused),
    ("a commit in place of the selection",marked.takes (.commit sixteen)),
    ("a refused text leaves everything",full.s.held == 0 && full.takes (.commit "x")) ]

/-- `displayReply` alone. The editor would take more. -/
private def answerLimit (_ : Unit) : Bool :=
  let small : Limits := {Limits.default with displayReply := 3}
  match TextBuffer.ofString small "" with
  | .ok b =>
    let input := TextInput.start b
    (checkText input (.commit "abc")).isOk && !(checkText input (.commit "abcd")).isOk &&
      (checkText input (.preedit "éa" 2)).isOk && !(checkText input (.preedit "éé" 2)).isOk
  | .error _ => false

/-! ## Tickets and fields -/

private def tickets (f : Field) : List (String × Bool) :=
  let out := fun (t : Ticket) => [Output.text t (.commit "x"),.text t (.commit "a\x00b"),
    .text t (.preedit "x" 9),.forward t ⟨97,30,0⟩,.forward t ⟨97,30,0x2000⟩,.key t 1 .fallback]
  let silent := fun (f : Field) (t : Ticket) => (out t).all fun o => f.verdict o == .dropped
  let other := fun (mode : Mode) => {f with w := shows f.w mode}
  let elsewhere := fun (o : WindowRoster.Owner) (o' : Output) =>
    match f.s.accept o f.w o' with | .ok (_,none) => true | _ => false
  let modes := [Mode.secure,.disabled,.hidden,.inDisabled,.inHidden,.gone]
  let away := f.s.blur
  let back := away.1.sync owner f.w
  let again := (back.1.blur.1.sync owner f.w).1
  [ ("the ticket of now",f.takes (.commit "x")),
    ("another generation",silent f {f.t with generation := 0} && silent f {f.t with generation := 2}),
    ("another window",(out f.t).all (elsewhere {owner with birth := 2})),
    ("a field that is not one now",modes.all fun m => silent (other m) f.t),
    -- A dead key was pressed, and the field waits for the next one.
    ("a composition on this side",
      let dead : KeyEvent := {physical := 40,logical := .other 0xFE51,down := true,composition := .start}
      let w := send f.w (.key dead)
      silent {f with w} f.t && (focused owner w).isNone),
    ("no ticket for such a field",modes.all fun m => (focused owner (other m).w).isNone &&
      ((start lim 5).sync owner (other m).w).1.ticket.isNone),
    ("a closed window",let w := send f.w (.window .closed); silent {f with w} f.t && (focused owner w).isNone),
    ("no field after the loss of the focus",away.2.isSome && silent {f with s := away.1} f.t),
    ("back to the same field",match back.1.ticket with
      | some t => t != f.t && t.target == f.t.target && silent {f with s := back.1} f.t &&
        {f with s := back.1,t}.takes (.commit "x")
      | none => false),
    ("and once more",match again.ticket,back.1.ticket with
      | some t,some u => t != u && t != f.t && silent {f with s := again} u && silent {f with s := again} f.t
      | _,_ => false),
    ("nothing changes while the field stays",
      (f.s.sync owner f.w).2.isNone && (f.s.sync owner f.w).1.ticket == some f.t) ]

/-- A key of the engine stays marked as one. Bits 0 to 12, 24 to 28 and 30 have a meaning. -/
private def forwards (f : Field) : List (String × Bool) :=
  let known := (List.range 13) ++ [24,25,26,27,28,30]
  (List.range 32).map fun bit =>
    let k : Wire.Key := ⟨97,30,(2^bit).toUInt32⟩
    (s!"bit {bit}",f.verdict (.forward f.t k) == if known.contains bit then .gives (.synthetic k) else .dropped)

/-! ## Held keys -/

private def native (c : Char) : Native := ⟨{physical := 38,logical := .character c,down := true},some c⟩
private def wire (c : Char) : Wire.Key := ⟨c.toNat.toUInt32,30,0⟩

/-- Keys 1, 2 and 3 are held since 10, 20 and 30. -/
private def three (f : Field) : Option Field := do
  let (s,some (.key _ 1 _)) ← (f.s.offer owner f.w 10 (native 'a') (wire 'a')).toOption | none
  let (s,some (.key _ 2 _)) ← (s.offer owner f.w 20 (native 'b') (wire 'b')).toOption | none
  let (s,some (.key _ 3 _)) ← (s.offer owner f.w 30 (native 'c') (wire 'c')).toOption | none
  return {f with s}

private def keys (f : Field) : List (String × Bool) := Id.run do
  let some h := three f | return [("three keys",false)]
  let answer := fun (h : Field) (id : Nat) (o : Service.Outcome) =>
    match h.s.accept owner h.w (.key h.t id o) with
    | .ok (s,d) => some ({h with s},d)
    | .error _ => none
  -- The number of keys that are left, and what is delivered.
  let sees := fun (h : Field) (id : Nat) (o : Service.Outcome) (left : Nat) (d : Option Delivery) =>
    (answer h id o).any fun (n,e) => n.s.held == left && e == d
  let back := fun (c : Char) => some (Delivery.fallback f.t (native c))
  let all := fun (o : Service.Outcome) => (do
    let (a,x) ← answer h 1 o
    let (b,y) ← answer a 2 o
    let (c,z) ← answer b 3 o
    return (c,[x,y,z]) : Option (Field × List (Option Delivery)))
  let fails := fun (s : A) (n : Native) (k : Wire.Key) => !(s.offer owner f.w 40 n k).isOk
  let takes := fun (s : A) (n : Native) (k : Wire.Key) =>
    match s.offer owner f.w 40 n k with | .ok (_,some _) => true | _ => false
  let up : Native := ⟨{physical := 38,logical := .character 'a',down := false},none⟩
  let five := (h.s.offer owner f.w 40 (native 'd') (wire 'd')).toOption.bind fun (s,_) =>
    (s.offer owner f.w 50 (native 'e') (wire 'e')).toOption.map (·.1)
  return [
    ("in their order",(all .fallback).any fun (h,xs) => h.s.held == 0 && xs == [back 'a',back 'b',back 'c']),
    ("taken by the engine",(all .handled).any fun (h,xs) => h.s.held == 0 && xs == [none,none,none]),
    ("dropped",(all .discarded).any fun (h,xs) => h.s.held == 0 && xs == [none,none,none]),
    ("only the first one can be answered",sees h 2 .fallback 3 none && sees h 3 .fallback 3 none &&
      sees h 0 .fallback 3 none && sees h 4 .fallback 3 none),
    ("an answer that comes twice",(answer h 1 .fallback).any fun (n,d) => d == back 'a' && sees n 1 .fallback 2 none &&
      sees n 1 .handled 2 none && sees n 2 .fallback 1 (back 'b')),
    ("an answer for another ticket",sees {h with t := {h.t with generation := 2}} 1 .fallback 3 none),
    ("an answer while the field is secret",sees {h with w := shows h.w .secure} 1 .fallback 2 none),
    ("texts leave the keys",match h.s.accept owner h.w (.text h.t (.commit "x")) with
      | .ok (s,some _) => s.held == 3 && s.ticket == some h.t && s.deadline? == some 15
      | _ => false),
    ("a change of the field drops them",h.s.blur.1.held == 0 && sees {h with s := h.s.blur.1} 1 .fallback 0 none &&
      sees {h with s := (h.s.blur.1.sync owner h.w).1} 1 .fallback 0 none),
    ("the deadline is that of the first key",h.s.deadline? == some 15 && (h.s.timeout 14).isNone &&
      h.s.timeout 15 == some (.timeout h.t 1) &&
      (answer h 1 .handled).any fun (n,_) => n.s.deadline? == some 25 && (n.s.timeout 24).isNone &&
        n.s.timeout 25 == some (.timeout h.t 2)),
    -- 7 places, and three stay free.
    ("exactly the queue",five.any fun s => s.held == 5 && fails s (native 'f') (wire 'f')),
    ("one key before the queue is full",(h.s.offer owner f.w 40 (native 'd') (wire 'd')).toOption.any fun (s,_) =>
      takes s (native 'e') (wire 'e')),
    ("a release",takes f.s up {wire 'a' with state := 0x40000000}),
    ("a press that says release",fails f.s (native 'a') {wire 'a' with state := 0x40000000}),
    ("a release that says press",fails f.s up (wire 'a')),
    ("a release with a character",fails f.s {up with printable := some 'a'} {wire 'a' with state := 0x40000000}),
    ("a state bit without a meaning",fails f.s (native 'a') {wire 'a' with state := 0x2000} &&
      takes f.s (native 'a') {wire 'a' with state := 0x1000}),
    ("no field",match f.s.offer owner (shows f.w .secure) 40 (native 'a') (wire 'a') with
      | .ok (s,none) => s.held == 0 | _ => false),
    ("a field that the adapter does not follow",fails (start lim 5) (native 'a') (wire 'a')) ]

/-! ## Long runs -/

/-- One use of the adapter. A number selects an older or newer ticket, key or text. -/
private inductive Use where
  | window (mode : Mode)
  | blur
  | sync
  | offer (c : Char)
  | key (back id : Nat) (outcome : Service.Outcome)
  | text (back bytes : Nat)
  | timeout (late : Nat)

/-- What the documents say about the adapter, without its code. Tickets are numbered from 1. -/
private structure Model where
  /-- The number of the ticket of now. 0 without a field. -/
  now : Nat := 0
  count : Nat := 0
  next : Nat := 1
  clock : Nat := 0
  held : List (Nat × Char × Nat) := []

private structure Walk where
  f : Field
  m : Model := {}
  /-- The tickets so far, the newest first, with their numbers. -/
  tickets : List (Nat × Ticket) := []
  mode : Mode := .plain
  /-- How many texts and keys came through, and how many uses did nothing. -/
  passed : Nat := 0
  silent : Nat := 0

/-- Follows the field, and compares the new ticket. -/
private def Walk.moved (r : Walk) (s : A) (some_ : Bool) : Option Walk := do
  let changes := some_ != (r.m.now != 0)
  let count := if changes then r.m.count+1 else r.m.count
  let m := if changes then {r.m with count,now := if some_ then count else 0,held := []} else r.m
  guard (s.held == m.held.length && s.ticket.isSome == some_)
  match s.ticket with
  | none => return {r with f := {r.f with s},m}
  | some t =>
    if changes then
      guard (r.tickets.all (·.2 != t))
      return {r with f := {r.f with s,t},m,tickets := (count,t) :: r.tickets}
    guard (r.tickets.head?.map (·.2) == some t)
    return {r with f := {r.f with s,t},m}

private def Walk.use (r : Walk) (u : Use) : Option Walk := do
  let live := r.m.now != 0 && r.mode == .plain
  let same := fun (s : A) (m : Model) => s.held == m.held.length && s.ticket.isSome == (m.now != 0)
  match u with
  | .window mode => return {r with f := {r.f with w := shows r.f.w mode},mode}
  | .blur => r.moved r.f.s.blur.1 false
  | .sync => r.moved (r.f.s.sync owner r.f.w).1 (r.mode == .plain)
  | .offer c =>
    let m := {r.m with clock := r.m.clock+1}
    match r.f.s.offer owner r.f.w m.clock (native c) (wire c) with
    | .ok (s,some (.key t id k)) =>
      guard (live && m.held.length < 5 && id == m.next && t == r.f.t && k == wire c)
      let m := {m with next := m.next+1,held := m.held ++ [(id,c,m.clock+5)]}
      guard (same s m)
      return {r with f := {r.f with s},m}
    | .ok (s,_) => guard (r.mode != .plain && same s m); return {r with m,silent := r.silent+1}
    | .error _ => guard (r.mode == .plain && (r.m.now == 0 || m.held.length ≥ 5)); return {r with m}
  | .key back id outcome =>
    let some (n,t) := r.tickets[back]? | return r
    let id := (r.m.held.head?.map (·.1)).getD 1 + id
    let hit := n == r.m.now && r.m.held.head?.any (·.1 == id)
    let .ok (s,d) := r.f.s.accept owner r.f.w (.key t id outcome) | none
    let m := if hit then {r.m with held := r.m.held.drop 1} else r.m
    let expected := if hit && live && outcome == .fallback then
      r.m.held.head?.map fun (_,c,_) => Delivery.fallback t (native c) else none
    guard (d == expected && same s m)
    let passed := r.passed + (if d.isSome then 1 else 0)
    let silent := r.silent + (if hit then 0 else 1)
    return {r with f := {r.f with s},m,passed,silent}
  | .text back bytes =>
    let some (n,t) := r.tickets[back]? | return r
    let e := TextEvent.commit (String.ofList (List.replicate bytes 'x'))
    let hit := n == r.m.now && live
    match r.f.s.accept owner r.f.w (.text t e) with
    | .error _ => guard (hit && bytes > 16); return r
    | .ok (s,d) =>
      guard (same s r.m && d == if hit then some (.text e) else none)
      guard (!hit || bytes ≤ 16)
      return {r with passed := r.passed + (if hit then 1 else 0),silent := r.silent + (if hit then 0 else 1)}
  | .timeout late =>
    let time := r.m.clock+late
    let expected := r.m.held.head?.bind fun (id,_,deadline) =>
      if time ≥ deadline then some (Service.Input.timeout r.f.t id) else none
    guard (r.f.s.timeout time == expected && r.f.s.deadline? == r.m.held.head?.map (·.2.2))
    return r

private def someUse : Gen Use := do
  match ← Gen.nat 19 with
  | 0 | 1 => return .window .secure
  | 2 | 3 | 4 => return .window .plain
  | 5 => return .blur
  | 6 | 7 | 8 => return .sync
  | 9 | 10 | 11 | 12 => return .offer (Char.ofNat (97 + (← Gen.nat 25)))
  | 13 | 14 | 15 =>
    let outcome := match ← Gen.nat 3 with
      | 0 => Service.Outcome.handled | 1 => .discarded | _ => .fallback
    return .key ((← Gen.nat 5) / 3) ((← Gen.nat 5) / 4) outcome
  | 16 | 17 => return .text ((← Gen.nat 5) / 3) (← Gen.natRange 0 20)
  | _ => return .timeout (← Gen.nat 8)

/-- Walks of 60 uses from fixed seeds. The number of the first walk that goes wrong, or what they did. -/
private def walks (f : Field) (count : Nat) : Except Nat (Nat × Nat) := do
  let mut passed := 0
  let mut silent := 0
  for i in [:count] do
    let r : Walk := {f,m := {now := 1,count := 1},tickets := [(1,f.t)]}
    match ((Gen.vector 60 someUse).sample (6500+i)).foldlM Walk.use r with
    | some r => passed := passed+r.passed; silent := silent+r.silent
    | none => throw (6500+i)
  return (passed,silent)

/-- All of it. `Tests.IBus.Adapter` runs this suite with its own checks. -/
def suite : Suite where
  name := "ibus.adapter-reader"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "adapter font" false
    let (w,_) := Runtime.start app {
      context := {fonts := .single face,constraints := .tight ⟨160,60⟩},target := {w := 160,h := 60}}
    let before ← expect "adapter: no ticket without the focus" (focused owner w).isNone
    let some f := field (send w (.key {physical := 23,logical := .tab,down := true}))
      | return ← expect "adapter field" false
    let mut n := before + (← expect "adapter: bytes of an answer" (answerLimit ()))
    for (group,xs) in [("text",texts f),("ticket",tickets f),("forwarded key",forwards f),("held key",keys f)] do
      for (name,ok) in xs do n := n + (← expect s!"adapter {group}: {name}" ok)
    match walks f 400 with
    | .error seed => return n + (← expect s!"adapter: a long run, seed {seed}" false)
    -- Both kinds of uses are there often.
    | .ok (passed,silent) => return n + (← expect "adapter: long runs" (passed > 400 && silent > 400))

end Tests.IBus.AdapterReader
