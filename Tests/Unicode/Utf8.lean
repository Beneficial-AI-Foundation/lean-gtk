import LeanGtk.Text.Unicode.Utf8
import Tests.Kit.Suite

/-! # UTF-8 boundary and replacement vectors (Plan.md §4.4 T-1, §9) -/

namespace Tests.Unicode.Utf8

open LeanGtk LeanGtk.Utf8

private def vector (name : String) (bytes : Array UInt8) (expected : String) (valid : Bool) :
    IO Nat := do
  let b : ByteArray := ⟨bytes⟩
  let mut n ← expect name (decode b == expected && validate b == valid)
  for i in [:b.size + 1] do
    let st := feed (.ready "") (b.extract 0 i)
    n := n + (← expect s!"{name} split at {i}" (finish (feed st (b.extract i b.size)) == expected))
  return n

private def run : IO Nat := do
  let mut n ← vector "empty" #[] "" true
  n := n + (← vector "NUL and ASCII" #[0,65,127] (String.ofList [Char.ofNat 0,'A',Char.ofNat 127]) true)
  n := n + (← vector "leading BOM preserved" #[239,187,191,65] ((String.singleton (Char.ofNat 0xFEFF)).push 'A') true)
  n := n + (← vector "valid replacement character" #[239,191,189] "�" true)
  n := n + (← vector "scalar boundaries"
    #[194,128,223,191,224,160,128,237,159,191,238,128,128,239,191,191,
      240,144,128,128,244,143,191,191]
    (String.ofList ([128,2047,2048,0xD7FF,0xE000,0xFFFF,0x10000,0x10FFFF].map Char.ofNat)) true)
  n := n + (← vector "isolated continuations" #[128,191] "��" false)
  n := n + (← vector "overlong encodings" #[192,128,224,159,191,240,143,191,191] "���������" false)
  n := n + (← vector "surrogate" #[237,160,128] "���" false)
  n := n + (← vector "above U+10FFFF" #[244,144,128,128,245,255] "������" false)
  n := n + (← vector "EOF after lead" #[194] "�" false)
  n := n + (← vector "EOF after two bytes" #[226,130] "�" false)
  n := n + (← vector "EOF after three bytes" #[240,144,128] "�" false)
  n := n + (← vector "retry ASCII, valid lead and invalid lead" #[65,226,130,66,240,144,194,162,194,255] "A�B�¢��" false)
  let lim := { Limits.default with paragraphBytes := 3 }
  n := n + (← expect "repair fits" <| match decodeParagraph lim ⟨#[255]⟩ with
    | .ok s => s == "�"
    | _ => false)
  n := n + (← expect "repair exceeds limit" <| match decodeParagraph lim ⟨#[255,255]⟩ with
    | .error (.limitExceeded .paragraphBytes 6 3) => true
    | _ => false)
  n := n + (← expect "input exceeds limit before repair" <| match decodeParagraph lim ⟨#[255,255,255,255]⟩ with
    | .error (.limitExceeded .paragraphBytes 4 3) => true
    | _ => false)
  return n

/-- Scalar boundaries, malformed subparts, split input and paragraph limits. -/
def suite : Suite := ⟨"Unicode.Utf8", run⟩

end Tests.Unicode.Utf8
