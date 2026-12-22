import LeanGtk.Backend.DBus.Wire.Signature
import Tests.Kit.Suite

/-! # D-Bus complete types, names and binary signatures (Plan.md §4.10 B-1/B-2) -/

namespace Tests.DBus.Signature
open LeanGtk LeanGtk.DBus.Wire

private def grammar : Bool := Id.run do
  let .ok args := Signature.ofString "a{oa{sa{sv}}}(is)v" | return false
  if args.types != [.dict .objectPath (.dict .string (.dict .string .variant)),
      .record (.basic .int32) [.basic .string],.variant] || args.single.isOk then return false
  let .ok tag := Signature.ofString "a(ii)" | return false
  let .ok (.array (.record (.basic .int32) [.basic .int32])) := tag.single | return false
  let .ok empty := Signature.ofString "" | return false
  if empty.single.isOk || !empty.types.isEmpty then return false
  let .ok all := Signature.ofString "ybnqiuxtdsoghva{sv}(y)ao" | return false
  if all.types.map Ty.alignment != [1,4,2,2,4,4,8,8,8,4,4,1,4,1,4,8,4] then return false
  if all.types.filterMap Ty.elementAlignment != [8,4] then return false
  return ["a","aa","()","(y","(s))","a()","r","e","m","*","?"," ","é","a{sv",
    "{sv}","a{}","a{s}","a{ssi}","a{vs}","a{(i)s}","a{ays}","a{a{ss}s}",
    "(a{sv})}","a({sv})","a{sv}}","a{ss}a","a{sa}"].all fun t =>
      !(Signature.ofString t).isOk

private def copies (n : Nat) (c : Char) := String.ofList (List.replicate n c)

private def bounds : Bool := Id.run do
  let structs := fun n => copies n '(' ++ "y" ++ copies n ')'
  let both := copies 32 'a' ++ structs 32
  let siblings := structs 32 ++ structs 32
  let .ok limit := Signature.ofString (copies 255 's') | return false
  if limit.encode.size != 257 || (Signature.ofString (copies 256 's')).isOk then return false
  if !(Signature.ofString both).isOk || !(Signature.ofString siblings).isOk then return false
  if (Signature.ofString ("a" ++ both)).isOk || (Signature.ofString (structs 33)).isOk then
    return false
  let dicts := String.join (List.replicate 32 "a{s") ++ "y" ++ copies 32 '}'
  return (Signature.ofString dicts).isOk && !(Signature.ofString ("(" ++ dicts ++ ")")).isOk

private def field : Bool := Id.run do
  let data : ByteArray := ⟨#[0xff,5,97,123,115,118,125,0,0xfe]⟩
  let .ok (s,next) := Signature.read (.ofBytesAt data 1) | return false
  if s.types != [.dict .string .variant] || s.encode != data.extract 1 8 ||
      next.pos != 8 || next.remaining != 1 then return false
  let .ok (empty,stop) := Signature.read (.ofBytes ⟨#[0,0]⟩) | return false
  if !stop.atEnd || !empty.types.isEmpty then return false
  for i in [:8] do
    if (Signature.read (.ofBytes (data.extract 1 i))).isOk then return false
  let invalid : List ByteArray :=
    [⟨#[1,0,0]⟩,⟨#[2,121,0,0]⟩,⟨#[1,121,1]⟩,⟨#[255,1,0]⟩,⟨#[1,255,0]⟩]
  return invalid.all fun b => !(Signature.read (.ofBytes b)).isOk

private def names : Bool :=
  validMember "_1" && validMember (copies 255 'a') && !validMember (copies 256 'a') &&
  !validMember "1foo" && !validMember "" && !validMember "a.b" && !validMember "ß" &&
  validInterface "org.a11y.atspi.Accessible" && validErrorName "org.example._Error" &&
  !validInterface "x" && !validInterface "a.1x" && !validInterface "a.b-c" &&
  validUniqueName ":1.42" && !validWellKnownName ":1.42" &&
  validBusName "org.example.-name" && !validBusName "org.2bad" &&
  validBusName (":1." ++ copies 252 '9') && !validBusName (":1." ++ copies 253 '9') &&
  ["",":a",":.1",".a","a.","a..b","a:b.c","org.δ"].all (fun n => !validBusName n) &&
  validObjectPath "/" && validObjectPath "/1/child_2" && validObjectPath ("/" ++ copies 300 'Z') &&
  ["","a","//","/x//y","/x/","/x-y","/x.y","/ö"].all (fun p => !validObjectPath p)

/-- Exercise all wire tags, nesting boundaries, acceptance and framing errors. -/
def suite : Suite where
  name := "dbus.signature"
  run := do
    let g ← expect "complete types and alignments" grammar
    let b ← expect "nesting and length limits" bounds
    let f ← expect "bounded binary field and NUL" field
    let n ← expect "interface, error, member, bus names and paths" names
    return g+b+f+n

end Tests.DBus.Signature
