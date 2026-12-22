import LeanGtk.Core.Error

/-! # Explicit Unix bus endpoints (Plan.md §3.4, §3.7, §4.10)

[D-Bus server address format](https://dbus.freedesktop.org/doc/dbus-specification.html#addresses).
Accept one explicit connectable endpoint. No fallback to another address,
environment lookup, filesystem search, subprocess or network transport.
Keep percent-decoded bytes even when they do not form UTF-8.
-/

namespace LeanGtk.DBus

/-- Abstract names exclude the leading zero supplied by the socket shim.
Filesystem paths are absolute and exclude the final terminator. -/
inductive Endpoint where
  | path (bytes : ByteArray)
  | abstractName (bytes : ByteArray)
  deriving DecidableEq

/-- Optional server identity is normalized to lowercase hexadecimal. -/
structure Address where
  endpoint : Endpoint
  guid : Option String := none
  deriving DecidableEq

namespace Address

private def nibble (x : UInt8) : Option UInt8 :=
  if 48 ≤ x && x ≤ 57 then some (x-48)
  else if 65 ≤ x && x ≤ 70 then some (x-55)
  else if 97 ≤ x && x ≤ 102 then some (x-87)
  else none

/-- A server UUID is exactly sixteen hex-encoded bytes. -/
def guid? (bytes : ByteArray) : Option String := do
  guard (bytes.size == 32 && bytes.data.all (fun b => (nibble b).isSome))
  return (← String.fromUTF8? bytes).toLower

private def literal (x : UInt8) : Bool :=
  let c := Char.ofNat x.toNat
  c.isAlpha || c.isDigit || "-_/.*".contains c

private def invalid := Error.invalidArgument "invalid Unix D-Bus address"

private def unescape (s : String) : Result ByteArray := do
  let mut out := ByteArray.empty
  let mut high : Option UInt8 := none
  let mut escaped := false
  for x in s.toUTF8.data do
    if escaped then
      let some d := nibble x | throw invalid
      match high with
      | none => high := some d
      | some hi =>
        let byte := 16 * hi + d
        if byte == 0 then throw invalid
        out := out.push byte
        escaped := false
        high := none
    else if x == 37 then escaped := true
    else if literal x then out := out.push x
    else throw invalid
  if escaped || out.size == 0 then throw invalid
  return out

/-- Parse one Linux Unix socket endpoint. The 108-byte socket name field
reserves one byte for the path terminator or abstract namespace marker.
Even a fully escaped endpoint and GUID fit in 512 ASCII bytes. -/
def parse (lim : Limits) (text : String) : Result Address := do
  lim.check .displayReply text.utf8ByteSize
  if text.utf8ByteSize > 512 then throw invalid
  if !text.startsWith "unix:" then throw (.unsupported "expected local Unix D-Bus address")
  let mut endpoint : Option Endpoint := none
  let mut guid : Option String := none
  for item in (text.drop 5).toString.splitOn "," do
    let [key,raw] := item.splitOn "=" | throw invalid
    let bytes ← unescape raw
    if key == "guid" then
      if guid.isSome then throw invalid
      let some id := guid? bytes | throw invalid
      guid := some id
    else
      if endpoint.isSome || bytes.size > 107 then throw invalid
      if key == "path" && bytes[0]? == some 47 then endpoint := some (.path bytes)
      else if key == "abstract" then endpoint := some (.abstractName bytes)
      else throw invalid
  let some ep := endpoint | throw invalid
  return ⟨ep,guid⟩

end Address
end LeanGtk.DBus
