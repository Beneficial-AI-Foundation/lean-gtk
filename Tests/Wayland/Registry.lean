import LeanGtk.Backend.Wayland.Registry
import Tests.Kit.Suite

/-! # Core events, versioned binds and ID reuse (Plan.md §4.10 B-4) -/

namespace Tests.Wayland.Registry
open LeanGtk LeanGtk.Wayland.Wire LeanGtk.Wayland.Registry

private def globals : Bool := Id.run do
  let .ok (s,bytes) := start .default .little | return false
  if bytes != ByteArray.mk #[1,0,0,0,1,0,12,0,2,0,0,0] then return false
  -- wl_registry.global(9, "wl_shm", 1)
  let .ok f := Frame.decode .default .little ⟨#[2,0,0,0,0,0,28,0,9,0,0,0,7,0,0,0,
      119,108,95,115,104,109,0,0,1,0,0,0]⟩ | return false
  let .ok (a,.announced g) := s.receive f | return false
  if (a.receive f).isOk || a.find? "wl_shm" != some g ||
      (a.bindGlobal g "wl_shm" 2 3).isOk || (a.bindGlobal g "wl_seat" 1 2).isOk then return false
  let .ok (b,h,bind) := a.bindGlobal g "wl_shm" 1 2 | return false
  if bind != ByteArray.mk #[2,0,0,0,0,0,32,0,9,0,0,0,7,0,0,0,
      119,108,95,115,104,109,0,0,1,0,0,0,3,0,0,0] then return false
  let .ok (c,.removed gone) := b.receive ⟨2,1,⟨#[9,0,0,0]⟩⟩ | return false
  if gone != g || (c.global? 9).isSome || (c.resolve h).isNone then return false
  let .ok (d,.announced fresh) := c.receive f | return false
  return fresh != g && !(d.bindGlobal g "wl_shm" 1 1).isOk &&
    (d.bindGlobal fresh "wl_shm" 1 1).isOk

private def lifetime : Bool := Id.run do
  let .ok (s,_) := start .default .big | return false
  let .ok (a,g) := s.announce 1 "wl_compositor" 6 | return false
  let .ok (b,parent,_) := a.bindGlobal g "wl_compositor" 3 4 | return false
  let .ok (c,h) := b.child parent "wl_surface" 6 | return false
  let some entry := c.resolve h | return false
  if entry.version != 4 || h.id != 4 || (c.deleteId 4).isOk || (c.retire display).isOk then
    return false
  let .ok d := c.retire h | return false
  if (d.retire h).isOk || (d.child h "wl_callback" 1).isOk then return false
  let .ok (e,h2) := d.child parent "wl_surface" 6 | return false
  if h2.id != 5 then return false
  let .ok (after,.deleted 4) := e.receive ⟨1,1,⟨#[0,0,0,4]⟩⟩ | return false
  if (after.deleteId 4).isOk then return false
  let .ok (last,h3) := after.child parent "wl_surface" 6 | return false
  return h3.id == 4 && h3 != h && (last.resolve h).isNone && (last.resolve h2).isSome &&
    (last.resolve h3).isSome && !(last.retire h).isOk

private def bounds : Bool := Id.run do
  let lim := {Limits.default with nodes := 3}
  let .ok (s,_) := start lim .little | return false
  if (s.server 3 "wl_data_offer" 1).isOk || (s.server 0xff000001 "wl_data_offer" 1).isOk ||
      (s.announce 1 "wl_seat" 0).isOk || (s.announce 1 "bad name" 1).isOk ||
      (s.receive ⟨2,0,⟨#[1,0,0,0]⟩⟩).isOk || (s.receive ⟨2,1,⟨#[9,0,0,0]⟩⟩).isOk then
    return false
  let .ok (a,h) := s.server 0xff000000 "wl_data_offer" 1 | return false
  if (a.allocate "wl_surface" 1).isOk || (a.deleteId h.id).isOk then return false
  let .ok b := a.retire h | return false
  let .ok (c,k) := b.server h.id "wl_data_offer" 1 | return false
  return (c.resolve h).isNone && (c.resolve k).isSome && !(start {lim with nodes := 1} .big).isOk

/-- Real global and bind bytes, hotplug races, slot lifetimes and limits. -/
def suite : Suite where
  name := "wayland.registry"
  run := do
    let a ← expect "registry bytes, negotiated version and withdrawal" globals
    let b ← expect "client tombstone, delete_id and stale handle after reuse" lifetime
    let c ← expect "dense server range, slot bounds and malformed events" bounds
    return a+b+c

end Tests.Wayland.Registry
