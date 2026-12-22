import LeanGtk.Backend.DBus.Auth
import Tests.Kit.Suite

/-! # Explicit addresses and EXTERNAL wire exchange (Plan.md §3.7, §4.10) -/

namespace Tests.DBus.Auth
open LeanGtk LeanGtk.DBus

private def guid := "0123456789abcdef0123456789abcdef"
private def address := Address.mk (.path "/tmp/bus".toUTF8) (some guid)
private def okLine := ("OK " ++ guid ++ "\r\n").toUTF8

private def addresses : Bool := Id.run do
  if (Address.parse .default ("unix:guid=" ++ guid.toUpper ++ ",path=%2ftmp/bus")).toOption !=
      some address then return false
  if (Address.parse .default "unix:abstract=a%2cb%3B%3d%ff").toOption !=
      some ⟨.abstractName ⟨#[97,44,98,59,61,255]⟩,none⟩ then return false
  for part in ["","path=","path=rel","path=/a,abstract=b","path=/a,path=/b","tmpdir=/tmp",
      "runtime=yes","path=/bus;unix:path=/b","path=/a%","path=/a%1","path=/a%1G","path=/a%00b",
      "path=/a b","path=/a,guid=0","path=/a,guid=" ++ guid ++ ",guid=" ++ guid,
      "abstract=" ++ String.ofList (List.replicate 108 'x')] do
    if (Address.parse .default ("unix:" ++ part)).isOk then return false
  return !(Address.parse .default "tcp:host=localhost").isOk &&
    !(Address.parse {Limits.default with displayReply := 8} "unix:path=/a").isOk

private def exchange : Bool := Id.run do
  let .ok (sent,s) := Auth.start .default address 1000 | return false
  if sent != ByteArray.empty.push 0 ++ "AUTH EXTERNAL 31303030\r\n".toUTF8 then return false
  let tail := ByteArray.mk #[108,2,0,1,0,0,0,0]
  for n in [:37] do
    let .ok (.more wait) := Auth.feed .default s (okLine.extract 0 n) | return false
    if wait.pending.size != n || (Auth.eof wait).isOk then return false
    let .ok (.ready id beginBytes rest) :=
      Auth.feed .default wait (okLine.extract n 37 ++ tail) | return false
    if id != guid || beginBytes != "BEGIN\r\n".toUTF8 || rest != tail then return false
  let .ok (root,_) := Auth.start .default address 0 | return false
  return root == ByteArray.empty.push 0 ++ "AUTH EXTERNAL 30\r\n".toUTF8

private def rejects : Bool := Id.run do
  let .ok (_,s) := Auth.start .default address 42 | return false
  for line in ["REJECTED EXTERNAL\r\n","ERROR bad\r\n","DATA\r\n","AGREE_UNIX_FD\r\n",
      "OK bad\r\n","OK " ++ guid ++ "\n","OK " ++ guid ++ "0\r\n"] do
    if (Auth.feed .default s line.toUTF8).isOk then return false
  for (pos,x) in [(0,0),(2,9),(3,255),(34,103),(35,10),(36,13)] do
    if (Auth.feed .default s (okLine.set! pos x)).isOk then return false
  let .error (.protocol _ "server GUID mismatch") := Auth.feed .default s (okLine.set! 3 49)
    | return false
  return !(Auth.start {Limits.default with displayReply := 36} address 1).isOk &&
    !(Auth.feed {Limits.default with displayReply := 37} s ⟨Array.replicate 38 65⟩).isOk

/-- Parsing and real wire exchange, including split CRLF and coalesced data. -/
def suite : Suite where
  name := "dbus.auth"
  run := do
    let a ← expect "one explicit Unix endpoint, escaping and GUID syntax" addresses
    let b ← expect "UID 1000 and root, every truncated prefix, exact BEGIN and suffix" exchange
    let c ← expect "unexpected commands, binary bytes, malformed lines and wrong GUID" rejects
    return a+b+c

end Tests.DBus.Auth
