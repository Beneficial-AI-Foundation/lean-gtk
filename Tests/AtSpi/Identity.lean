import LeanGtk.Tree.Node

/-! # Private Gallery AccessibleId reader (Plan.md §3.7, §4.9)

Independent of the exporter. The test profile admits up to 64 KiB per ID,
256 path components and 64 levels of typed keys. Counts are canonical
decimal terminated by a colon. Field lengths count UTF-8 bytes.
-/
namespace Tests.AtSpi.Identity
open LeanGtk

private abbrev Parser := StateT (ByteArray × Nat) Option

private def octet : Parser UInt8 := fun (b,i) => do
  return (← b[i]?, b,i+1)

private def count : Parser Nat := do
  let mut n := 0
  for i in [:11] do
    let c ← octet
    if c == 58 then
      guard (i > 0)
      return n
    guard (48 ≤ c && c ≤ 57 && (i == 0 || n != 0))
    n := 10*n + (c.toNat - 48)
  failure

private def field : Parser String := do
  let n ← count
  let (b,i) ← get
  guard (i+n ≤ b.size)
  set (b,i+n)
  let some s := String.fromUTF8? (b.extract i (i+n)) | failure
  return s

private def kind (s : String) : Option NodeKind := match s with
  | "group" => some .group | "text" => some .text | "button" => some .button
  | "textField" => some .textField | "image" => some .image | "spacer" => some .spacer
  | "vstack" => some .vstack | "hstack" => some .hstack | "zstack" => some .zstack
  | "grid" => some .grid | "scrollView" => some .scrollView | "padding" => some .padding
  | "frame" => some .frame | "background" => some .background | "overlay" => some .overlay
  | "stateful" => some .stateful | "forEach" => some .forEach | "environment" => some .environment
  | _ => if s.startsWith "custom:" then some (.custom (s.drop 7).toString) else none

private def tag : Parser Char := do return Char.ofNat (← octet).toNat

private def key : Nat → Parser Value
  | 0 => failure
  | depth+1 => do
    match ← tag with
    | 'u' => return .unit
    | 't' => return .bool true
    | 'f' => return .bool false
    | 's' => return .string (← field)
    | 'i' =>
      let s ← field
      guard (s.utf8ByteSize ≤ 128)
      let some n := s.toInt? | failure
      guard (s == toString n)
      return .int n
    | 'v' => return .variant (← field) (← key depth)
    | c =>
      guard (c == 'r' || c == 'l' || c == 'b')
      let (b,i) ← get
      let n ← count
      guard (n ≤ b.size-i)
      if c == 'b' then
        let mut bytes := ByteArray.empty
        for _ in [:n] do
          let v ← count
          guard (v ≤ 255)
          bytes := bytes.push v.toUInt8
        return .bytes bytes
      if c == 'l' then
        let mut xs := []
        for _ in [:n] do xs := (← key depth) :: xs
        return .list xs.reverse
      let mut xs := []
      for _ in [:n] do xs := (← field,← key depth) :: xs
      return .record xs.reverse

private def identity : Parser NodeId := do
  guard ((← tag) == 'v')
  guard ((← tag) == '1')
  let some k := kind (← field) | failure
  let stateTag ← match ← tag with
    | '-' => pure none
    | '+' => some <$> field
    | _ => failure
  let n ← count
  guard (n ≤ 256)
  let mut parts : List IdPart := []
  for _ in [:n] do
    match ← tag with
    | 'p' => parts := .position (← count) :: parts
    | 'k' => parts := .key (← key 64) :: parts
    | _ => failure
  return ⟨⟨parts.reverse⟩,k,stateTag⟩

/-- Parse one complete v1 identifier from the explicitly granted private bus. -/
def decode (s : String) : Option NodeId := do
  guard (s.utf8ByteSize ≤ 65536 && !s.contains '\x00')
  let (id,_,endPos) ← identity.run (s.toUTF8,0)
  guard (endPos == s.utf8ByteSize)
  return id

end Tests.AtSpi.Identity
