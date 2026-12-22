import LeanGtk.Backend.Wayland.Shm
import Tests.Kit.Suite

/-! # Wayland shared-memory transcripts (Plan.md §3.4 B-9) -/

namespace Tests.Wayland.Shm
open LeanGtk LeanGtk.Wayland LeanGtk.Wayland.Wire LeanGtk.Wayland.Shm

private def lim := {Limits.default with side := 16384}

private def decoded (e : Endian) (b : ByteArray) (s : Schema) (args : List Arg) (fds := 0) :=
  (Arguments.decode lim e s b fds).toOption == some args

private def binding (e : Endian) : Option (Registry.State lim × Binding) := do
  let (r,_) ← (Registry.start lim e).toOption
  guard (!(bindShm r).isOk)
  let (r,_) ← (r.announce 7 "wl_shm" 2).toOption
  let (r,b,packet) ← (bindShm r).toOption
  guard (decoded e packet ⟨2,0,[.uint,.dynamicId]⟩ [.uint 7,.dynamicId "wl_shm" 1 3])
  let offer := fun n => Frame.mk 3 0 (e.write32 (.empty 4) n).bytes
  let b ← (b.format r (offer 1)).toOption
  guard (!(b.create r 2 1).isOk && !(b.format r ⟨3,0,{}⟩).isOk)
  let b ← (b.format r (offer 0)).toOption
  let b ← (b.format r (offer 42)).toOption
  guard b.argb
  return (r,b)

private def transcript (e : Endian) (version : UInt32) (damage : UInt16) : Option Unit := do
  let (r,b) ← binding e
  let (r,window) ← (r.allocate "wl_surface" version).toOption
  let (r,p,plan) ← (b.create r 2 1).toOption
  let pool : Schema := ⟨3,0,[.newId,.fd,.int]⟩
  let args := [Arg.newId 5,.fd 0,.int 16]
  guard (p.size == 16 && plan.createPool.size == 16 &&
    decoded e plan.createPool pool args 1 && !(Arguments.decode lim e pool plan.createPool).isOk)
  let buffer := fun packet id offset => decoded e packet
    ⟨5,0,[.newId,.int,.int,.int,.int,.uint]⟩
    [.newId id,.int offset,.int 2,.int 1,.int 8,.uint 0]
  guard (buffer plan.first 6 0 && buffer plan.second 7 8)
  let pixels ← Surface.ofBytes? 2 1 ⟨#[1,2,3,4,55,44,33,255]⟩
  let (p,a) ← (p.submit r window pixels).toOption
  guard (a.bytes == ⟨#[3,2,1,4,33,44,55,255]⟩ && a.offset == 0 &&
    decoded e a.attach ⟨4,1,[.object true,.int,.int]⟩ [.object 6,.int 0,.int 0] &&
    decoded e a.damage ⟨4,damage,[.int,.int,.int,.int]⟩ [.int 0,.int 0,.int 2,.int 1] &&
    decoded e a.commit ⟨4,6,[]⟩ [])
  let (p,c) ← (p.submit r window pixels).toOption
  guard (c.offset == 8 && c.buffer.id == 7 && !(p.submit r window pixels).isOk &&
    !(p.destroy r).isOk)
  for event in [Frame.mk 5 0 {},⟨6,1,{}⟩,⟨6,0,⟨#[0,0,0,0]⟩⟩] do
    guard (!(p.release r event).isOk)
  let p ← (p.release r ⟨7,0,{}⟩).toOption
  guard (!(p.release r ⟨7,0,{}⟩).isOk && !(p.destroy r).isOk)
  let (p,d) ← (p.submit r window pixels).toOption
  guard (d.buffer == c.buffer && d.offset == 8)
  let p ← (p.release r ⟨6,0,{}⟩).toOption
  let p ← (p.release r ⟨7,0,{}⟩).toOption
  let (t,#[x,y,z]) ← (p.destroy r).toOption | none
  guard (decoded e x ⟨6,0,[]⟩ [] && decoded e y ⟨7,0,[]⟩ [] && decoded e z ⟨5,1,[]⟩ [] &&
    (t.resolve p.handle).isNone && (t.resolve d.buffer).isNone &&
    !(p.submit t window pixels).isOk && !(p.destroy t).isOk)

private def invalid : Option Unit := do
  let (r,b) ← binding .little
  guard (!(b.create r 0 1).isOk && !(b.create r 1 16385).isOk &&
    !(b.create r 16384 16384).isOk && (b.create r 16384 16383).isOk)
  let (r,h) ← (r.allocate "wl_surface" 1).toOption
  let (r,p,_) ← (b.create r 1 1).toOption
  let large ← Surface.ofBytes? 1 2 ⟨Array.replicate 8 0⟩
  let broken ← Surface.ofBytes? 1 1 ⟨#[0,0,2,1]⟩
  guard (!(p.submit r h large).isOk && !(p.submit r h broken).isOk)
  let stale ← (r.retire h).toOption
  let valid ← Surface.ofBytes? 1 1 ⟨#[1,0,0,1]⟩
  guard (!(p.submit stale h valid).isOk)

/-- Check descriptors, pixel bytes, damage versions and slot ownership. -/
def suite : Suite where
  name := "wayland.shm"
  run := do
    let a ← expect "double buffering, out-of-order release and retirement" (transcript .little 4 9).isSome
    let b ← expect "big-endian wire, little-endian pixels, legacy damage" (transcript .big 1 2).isSome
    let c ← expect "signed length, dimensions, stale handle and alpha" invalid.isSome
    return a+b+c

end Tests.Wayland.Shm
