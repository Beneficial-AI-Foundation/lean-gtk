import LeanGtk.Backend.DBus.Address
import LeanGtk.Core.Bytes.Reader

/-! # Local Unix D-Bus EXTERNAL (Plan.md §3.4, §3.7, §4.10)

[Authentication protocol](https://dbus.freedesktop.org/doc/dbus-specification.html#auth-protocol).
Send the initial credentials byte and decimal UID in hexadecimal. Only
EXTERNAL is enabled. Any rejection, challenge or unexpected response is
terminal. The driver closes on error, writes BEGIN on success, then passes
the unconsumed suffix to the binary decoder. No FD negotiation.
-/

namespace LeanGtk.DBus.Auth
open Bytes

/-- Accumulate at most the incomplete portion of an OK response. -/
structure Waiting where
  private mk ::
  expected : Option String
  pending : ByteArray
  deriving DecidableEq

/-- The driver writes the returned bytes before entering the next phase. -/
inductive Step where
  | more (state : Waiting)
  | ready (guid : String) (send remainder : ByteArray)
  deriving DecidableEq

/-- Start on an already connected socket. The caller supplies the local UID.
Each ASCII digit has hex encoding 3 followed by the same digit. -/
def start (lim : Limits) (address : Address) (uid : UInt32) : Result (ByteArray × Waiting) := do
  let mut bytes := ByteArray.empty.push 0 ++ "AUTH EXTERNAL ".toUTF8
  for digit in (toString uid).toUTF8.data do
    bytes := (bytes.push 51).push digit
  bytes := bytes ++ "\r\n".toUTF8
  lim.check .displayReply bytes.size
  lim.check .displayReply 37
  let expected ← match address.guid with
    | none => pure none
    | some id => do
      if id.utf8ByteSize != 32 then throw (.invalidArgument "D-Bus server GUID")
      let some guid := Address.guid? id.toUTF8 | throw (.invalidArgument "D-Bus server GUID")
      pure (some guid)
  return (bytes,⟨expected,ByteArray.empty⟩)

private def bad (pos : Nat) (msg : String) := Error.malformed "D-Bus EXTERNAL" pos msg

private def accepts (pos : Nat) (x : UInt8) : Bool :=
  match pos with
  | 0 => x == 79
  | 1 => x == 75
  | 2 => x == 32
  | 35 => x == 13
  | 36 => x == 10
  | _ => (48 ≤ x && x ≤ 57) || (65 ≤ x && x ≤ 70) || (97 ≤ x && x ≤ 102)

/-- Incrementally check OK, a space, the 32 hexadecimal digits and CRLF.
An invalid prefix fails immediately. Binary data in the same receive is
never interpreted as authentication text. -/
def feed (lim : Limits) (s : Waiting) (chunk : ByteArray) : Result Step := do
  lim.check .displayReply chunk.size
  lim.check .displayReply 37
  let mut r := Reader.ofBytes chunk "D-Bus EXTERNAL"
  let mut line := s.pending
  for _ in [:min chunk.size (37-line.size)] do
    let (x,next) ← r.u8
    if !accepts line.size x then
      if line.size == 0 && x == 82 then throw (.protocol "D-Bus" "EXTERNAL rejected")
      throw (bad line.size "unexpected authentication response")
    line := line.push x
    r := next
  if line.size < 37 then return .more ⟨s.expected,line⟩
  let some guid := Address.guid? (line.extract 3 35) | throw (bad 3 "invalid GUID")
  if let some expected := s.expected then
    if expected != guid then throw (.protocol "D-Bus" "server GUID mismatch")
  let (rest,_) ← r.bytesN r.remaining
  return .ready guid "BEGIN\r\n".toUTF8 rest

/-- EOF in the waiting phase always means a truncated handshake. -/
def eof (s : Waiting) : Result Step := .error (bad s.pending.size "truncated authentication response")

end LeanGtk.DBus.Auth
