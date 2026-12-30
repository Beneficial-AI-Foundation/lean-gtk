import LeanGtk.Core.Error
import Tests.Kit.Suite

/-! # IBus messages as bytes, without the library (review/PLAN.md §8, Plan.md §4.10 B-1, B-6)

A small writer for the part of D-Bus that IBus uses, after the D-Bus specification ("Type system",
"Marshaling", "Message protocol"), and the serialized objects of IBus after its C sources, as
`docs/readers-ibus.md` lists them. Nothing here uses the codec of lean-gtk. Two messages are also
written out byte by byte, and the writer must give the same bytes.
-/

namespace Tests.IBus.WireBytes
open LeanGtk

/-! ## Values -/

/-- A D-Bus value. An array says how its elements are aligned. -/
inductive T where
  | byte (n : UInt8)
  | u32 (n : Nat)
  /-- A string or an object path: any bytes, so that a test can also write bad ones. -/
  | str (s : ByteArray)
  | sig (s : String)
  | var (sig : String) (v : T)
  | struct (fields : List T)
  | arr (alignment : Nat) (items : List T)

/-- Zeros up to a multiple of `n`. The start of the message is the origin. -/
def align (n : Nat) (b : ByteArray) : ByteArray := b ++ ⟨Array.replicate ((n - b.size % n) % n) 0⟩

/-- A number of four bytes, highest byte first if `big`. -/
def four (big : Bool) (n : Nat) : List UInt8 :=
  let low := (List.range 4).map fun i => (n / 256^i % 256).toUInt8
  if big then low.reverse else low

/-- `b` with the bytes `xs` from `start` on. -/
def patch (b : ByteArray) (start : Nat) (xs : List UInt8) : ByteArray :=
  (xs.zipIdx start).foldl (fun b (x,i) => b.set! i x) b

mutual
/-- Appends a value. -/
def T.write (big : Bool) : T → ByteArray → ByteArray
  | .byte n, b => b.push n
  | .u32 n, b => align 4 b ++ ⟨(four big n).toArray⟩
  | .str s, b => (align 4 b ++ ⟨(four big s.size).toArray⟩ ++ s).push 0
  | .sig s, b => (b.push s.utf8ByteSize.toUInt8 ++ s.toUTF8).push 0
  | .var s v, b => v.write big ((b.push s.utf8ByteSize.toUInt8 ++ s.toUTF8).push 0)
  | .struct fields, b => T.writeAll big fields (align 8 b)
  | .arr n items, b =>
    let b := align 4 b
    -- The padding before the first element is there without elements too, and it does not count.
    let start := align n (b ++ ⟨#[0,0,0,0]⟩)
    let full := T.writeAll big items start
    patch full b.size (four big (full.size - start.size))
/-- Appends values one after the other. -/
def T.writeAll (big : Bool) : List T → ByteArray → ByteArray
  | [], b => b
  | v::vs, b => T.writeAll big vs (v.write big b)
end

/-- A string of the program. -/
def text (s : String) : T := .str s.toUTF8

/-! ## Messages -/

/-- The parts of a message. A field is a code, a signature and a value. -/
structure Msg where
  kind : UInt8 := 4
  serial : Nat := 9
  fields : List (UInt8 × String × T)
  body : List T := []

/-- The whole message. -/
def Msg.bytes (m : Msg) (big := false) : ByteArray :=
  let body := T.writeAll big m.body .empty
  let head : ByteArray := ⟨#[if big then 0x42 else 0x6C,m.kind,0,1]⟩
  let head := T.writeAll big [.u32 body.size,.u32 m.serial,
    .arr 8 (m.fields.map fun (code,sig,v) => .struct [.byte code,.var sig v])] head
  align 8 head ++ body

/-- The connection of the daemon. -/
def peer : String := ":1.42"
/-- The context of the tests. -/
def place : String := "/org/freedesktop/IBus/InputContext_7"
/-- The interface of the signals. -/
def interface : String := "org.freedesktop.IBus.InputContext"

/-- A signal of an input context. -/
def signal (member sig : String) (body : List T) (path := place) (sender := peer)
    (via := interface) : Msg where
  fields := [(1,"o",text path),(2,"s",text via),(3,"s",text member),(7,"s",text sender)] ++
    if sig == "" then [] else [(8,"g",.sig sig)]
  body := body

/-- An answer to the call with this serial. -/
def answer (serial : Nat) (sig : String) (body : List T) (sender := peer) (kind : UInt8 := 2) : Msg where
  kind := kind
  fields := [(5,"u",.u32 serial),(7,"s",text sender)] ++ if sig == "" then [] else [(8,"g",.sig sig)]
  body := body

/-! ## Objects of IBus -/

/-- Attachments: a dictionary of names and variants. -/
abbrev Extra := List (String × String × T)

private def attached (xs : Extra) : T := .arr 8 (xs.map fun (name,sig,v) => .struct [text name,.var sig v])

/-- `IBusAttribute`. -/
def mark (kind value start stop : Nat) (extra : Extra := []) : T :=
  .var "(sa{sv}uuuu)" (.struct [text "IBusAttribute",attached extra,.u32 kind,.u32 value,.u32 start,.u32 stop])

/-- `IBusAttrList`. -/
def list (marks : List T) (extra : Extra := []) : T :=
  .var "(sa{sv}av)" (.struct [text "IBusAttrList",attached extra,.arr 1 marks])

/-- `IBusText` with any bytes as its text. -/
def rawText (s : ByteArray) (attributes : T := list []) (extra : Extra := []) : T :=
  .var "(sa{sv}sv)" (.struct [text "IBusText",attached extra,.str s,attributes])

/-- `IBusText`. -/
def ibusText (s : String) (marks : List T := []) : T := rawText s.toUTF8 (list marks)

/-! ## Two messages written out -/

private def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- `CommitText` with "é", lowest byte first: 160 bytes of header and 92 of body. -/
def commitLittle : ByteArray :=
  ⟨#[0x6C,4,0,1, 92,0,0,0, 9,0,0,0, 143,0,0,0]⟩ ++
  -- 16: path
  ⟨#[1,1,0x6F,0, 36,0,0,0]⟩ ++ "/org/freedesktop/IBus/InputContext_7".toUTF8 ++ zeros 4 ++
  -- 64: interface
  ⟨#[2,1,0x73,0, 33,0,0,0]⟩ ++ "org.freedesktop.IBus.InputContext".toUTF8 ++ zeros 7 ++
  -- 112: member
  ⟨#[3,1,0x73,0, 10,0,0,0]⟩ ++ "CommitText".toUTF8 ++ zeros 6 ++
  -- 136: sender
  ⟨#[7,1,0x73,0, 5,0,0,0]⟩ ++ ":1.42".toUTF8 ++ zeros 3 ++
  -- 152: signature "v", and one byte of padding before the body
  ⟨#[8,1,0x67,0, 1,0x76,0, 0]⟩ ++
  -- 0 of the body: the signature of the text, padded to 16
  ⟨#[10]⟩ ++ "(sa{sv}sv)".toUTF8 ++ zeros 5 ++
  -- 16: its name, 32: no attachments, 40: the text
  ⟨#[8,0,0,0]⟩ ++ "IBusText".toUTF8 ++ zeros 4 ++ zeros 8 ++ ⟨#[2,0,0,0, 0xC3,0xA9,0]⟩ ++
  -- 47: the signature of the list, padded to 64
  ⟨#[10]⟩ ++ "(sa{sv}av)".toUTF8 ++ zeros 6 ++
  -- 64: its name, 84: no attachments, 88: no decorations
  ⟨#[12,0,0,0]⟩ ++ "IBusAttrList".toUTF8 ++ zeros 4 ++ zeros 4 ++ zeros 4

/-- `ForwardKeyEvent` for the release of "a" with Shift, highest byte first. -/
def forwardBig : ByteArray :=
  ⟨#[0x42,4,0,1, 0,0,0,12, 0,0,0,9, 0,0,0,145]⟩ ++
  ⟨#[1,1,0x6F,0, 0,0,0,36]⟩ ++ "/org/freedesktop/IBus/InputContext_7".toUTF8 ++ zeros 4 ++
  ⟨#[2,1,0x73,0, 0,0,0,33]⟩ ++ "org.freedesktop.IBus.InputContext".toUTF8 ++ zeros 7 ++
  ⟨#[3,1,0x73,0, 0,0,0,15]⟩ ++ "ForwardKeyEvent".toUTF8 ++ zeros 1 ++
  ⟨#[7,1,0x73,0, 0,0,0,5]⟩ ++ ":1.42".toUTF8 ++ zeros 3 ++
  ⟨#[8,1,0x67,0, 3,0x75,0x75,0x75,0]⟩ ++ zeros 7 ++
  ⟨#[0,0,0,0x61, 0,0,0,30, 0x40,0,0,1]⟩

/-- The writer gives the bytes that were written by hand. -/
def agrees : Bool :=
  (signal "CommitText" "v" [ibusText "é"]).bytes == commitLittle && commitLittle.size == 252 &&
    (signal "ForwardKeyEvent" "uuu" [.u32 0x61,.u32 30,.u32 0x40000001]).bytes true == forwardBig &&
    forwardBig.size == 180

/-- Prints the labels of the checks that do not hold, and counts them. -/
def report (group : String) (xs : List (String × Bool)) : IO Nat := do
  let mut n := 0
  for (name,ok) in xs do n := n + (← Tests.expect s!"{group}: {name}" ok)
  return n

end Tests.IBus.WireBytes
