import LeanGtk.Backend.Wayland.Wire.Arguments
import Tests.Kit.Suite

/-! # Wayland typed argument fixtures (Plan.md §4.10 B-1/B-2) -/

namespace Tests.Wayland.Arguments
open LeanGtk LeanGtk.Wayland.Wire

private def bindSchema : Schema := ⟨2,0,[.uint,.dynamicId]⟩
private def bindArgs : List Arg := [.uint 9,.dynamicId "wl_shm" 1 3]

-- wl_registry.bind(9, "wl_shm", 1, 3)
private def bindPacket : ByteArray := ⟨#[2,0,0,0,0,0,32,0,9,0,0,0,7,0,0,0,
  119,108,95,115,104,109,0,0,1,0,0,0,3,0,0,0]⟩

private def pool : Schema := ⟨3,0,[.newId,.fd,.int]⟩
private def poolArgs : List Arg := [.newId 4,.fd 0,.int 4096]

-- wl_shm.create_pool(4, fd, 4096). No bytes for the file descriptor.
private def poolPacket : ByteArray := ⟨#[3,0,0,0,0,0,16,0,4,0,0,0,0,16,0,0]⟩

private def stream : Bool := Id.run do
  let b := bindPacket ++ poolPacket
  if (Arguments.encode .default .little bindSchema bindArgs).toOption != some bindPacket ||
      (Arguments.encode .default .little pool poolArgs).toOption != some poolPacket ||
      (Arguments.scan .default .little bindSchema b 0 1).toOption != some (.done bindArgs 32 0) ||
      (Arguments.scan .default .little pool b 32 0).toOption != some (.needFDs 1) ||
      (Arguments.scan .default .little pool b 32 2).toOption != some (.done poolArgs 48 1) ||
      (Arguments.decode .default .little pool poolPacket 2).isOk ||
      (Arguments.decode .default .little pool poolPacket).isOk then return false
  for n in [32:48] do
    let expected := if n < 40 then 40 else 48
    if (Arguments.scan .default .little pool (b.extract 0 n) 32 1).toOption !=
        some (.needBytes expected) then return false
  return true

private def mixed : Bool := Id.run do
  let s : Schema := ⟨1,7,[.fd,.fixed,.object true,.string true,.array,.fd,.string false]⟩
  let xs := [Arg.fd 0,.fixed (-384),.object 0,.string none,.array ⟨#[1,2,3]⟩,.fd 1,.string (some "é")]
  let b := ByteArray.mk #[0,0,0,1,0,36,0,7,255,255,254,128,0,0,0,0,0,0,0,0,
    0,0,0,3,1,2,3,0,0,0,0,3,195,169,0,0]
  if (Arguments.encode .default .big s xs).toOption != some b ||
      (Arguments.decode .default .big s ((b.set! 27 42).set! 35 88) 2).toOption != some xs ||
      (Arguments.scan .default .big s b 0 1).toOption != some (.needFDs 2) then return false
  for (i,v) in [(23,255),(31,0),(32,192),(33,0),(34,1)] do
    if (Arguments.decode .default .big s (b.set! i v) 2).isOk then return false
  return true

private def rejects : Bool := Id.run do
  for (pos,v) in [(0,3),(4,1),(12,255),(16,0),(22,1),(24,0),(28,0)] do
    if (Arguments.decode .default .little bindSchema (bindPacket.set! pos v)).isOk then return false
  let lim := {Limits.default with nodes := 2}
  if (Arguments.decode lim .little pool poolPacket 1).isOk ||
      (Arguments.decode .default .little {pool with types := [.newId]} poolPacket).isOk then
    return false
  for (t,x) in [(ArgType.object false,Arg.object 0),(.string false,.string none),
      (.newId,.newId 0),(.fd,.fd 1),(.uint,.int 1),(.dynamicId,.dynamicId "foo" 0 1)] do
    if (Arguments.encode .default .little ⟨1,1,[t]⟩ [x]).isOk then return false
  return true

/-- Real request layouts, arbitrary padding, stream splits and invalid inputs. -/
def suite : Suite where
  name := "wayland.arguments"
  run := do
    let a ← expect "bind then create_pool, independent byte and descriptor queues" stream
    let b ← expect "big-endian fixed, nulls, array, two slots and UTF-8" mixed
    let c ← expect "invalid arguments, missing slots, wrong schema and budgets" rejects
    return a+b+c

end Tests.Wayland.Arguments
