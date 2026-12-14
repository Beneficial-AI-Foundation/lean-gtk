import LeanGtk.Backend.DBus.Address

/-! # Local socket parameters and readiness (Plan.md §3.4, §4.11 C-0)

The native shim receives exactly the bytes of the Linux sockaddr_un name.
The filesystem namespace includes one trailing zero. The abstract namespace
starts with one zero and its length does not include a trailing terminator.
-/

namespace LeanGtk.Driver.Posix

/-- Build the exact name and recheck manually constructed endpoints.
The 108-byte limit includes the filesystem terminator or abstract marker. -/
def socketName (endpoint : DBus.Endpoint) : Option ByteArray := do
  let (path,bytes) := match endpoint with
    | .path b => (true,b)
    | .abstractName b => (false,b)
  guard (bytes.size > 0 && bytes.size ≤ 107 && !bytes.data.contains 0)
  if path then
    guard (bytes[0]? == some 47)
    return bytes.push 0
  else return ByteArray.empty.push 0 ++ bytes

/-- Map a display number to a filesystem name in the local X11 directory. -/
def displayName (n : Nat) : Option ByteArray := do
  guard (n ≤ 0xffffffff)
  socketName (.path s!"/tmp/.X11-unix/X{n}".toUTF8)

/-- Readiness flags may coincide. Drain readable bytes even on hangup.
All false means timeout. On interruption recompute any absolute deadline. -/
structure Ready where
  readable : Bool
  writable : Bool
  hangup : Bool
  error : Bool
  interrupted : Bool
  deriving DecidableEq, Repr

/-- Decode one byte of readiness flags. -/
def Ready.decode (n : UInt16) : Ready :=
  let bit := fun mask => n &&& mask != 0
  ⟨bit 1,bit 2,bit 4,bit 8,bit 16⟩

/-- One byte of flags per input socket, in caller order. -/
def Ready.pair (n : UInt16) : Ready × Ready := (decode n,decode (n >>> 8))

/-- The native poll timeout is a signed int. Reserve all ones for infinity. -/
def timeout (ms : Option Nat) : Option UInt32 := do
  guard (!ms.any (· > 0x7fffffff))
  return (ms.getD 0xffffffff).toUInt32

end LeanGtk.Driver.Posix
