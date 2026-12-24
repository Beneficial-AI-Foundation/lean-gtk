import LeanGtk.App.Runtime
import LeanGtk.Backend.Mac.Surfaces

/-! # AppKit layer surfaces with damage (Plan.md §4.10 B-8, §8.4 "present", R-4, R-10)

The model runs the very program that the driver runs, `Mac.Surfaces.present`,
on a simulated shim. Before every frame an adversary chooses which surfaces
are reported in use, whether creation, each write and the assignment succeed,
the contents of a new surface and what a failed write leaves behind. The
model of a shim call is trusted, as is the C code (Plan.md §3.4). A surface
that was created during the frame is not in use before it is assigned.
-/

namespace LeanGtk.Spec
namespace MacPresent
open Mac.Surfaces
open Wayland.Shm (Area Covers)

/-- One surface: its size in pixels and its tightly packed bytes. -/
structure Plane where
  w : Nat
  h : Nat
  bytes : ByteArray

/-- What the layer shows. It keeps a surface whose slot was released. -/
inductive Layer where
  | empty
  | image (w h : Nat) (rgba : ByteArray)
  | slot (i : Nat)
  | kept (plane : Plane)

/-- What the system answers during one frame. Zero means success. -/
structure Answers where
  busy : UInt32
  create : UInt32
  fill : ByteArray
  write : UInt32 → ByteArray → UInt32
  torn : ByteArray
  assign : UInt32

/-- The shim's state. `fault` records a call that must never happen: a write
into a surface that is in use, that the layer shows or that does not exist, a
write that is not whole rows inside the surface, a second surface in one slot,
a slot outside the shim's table or an assignment of an empty slot. -/
structure Native where
  answers : Answers
  /-- Surfaces in use during this frame. -/
  held : Nat → Bool := fun _ => false
  surfaces : Nat → Option Plane := fun _ => none
  layer : Layer := .empty
  fault : Bool := false

/-- Replace one slot. -/
def Native.put (n : Native) (i : Nat) (p : Plane) : Native :=
  {n with surfaces := fun j => if j = i then some p else n.surfaces j}

/-- The layer keeps the released surface that it shows. -/
def Native.clear (n : Native) : Native :=
  {n with
    surfaces := fun _ => none
    layer := match n.layer with
      | .slot i => match n.surfaces i with
        | some p => .kept p
        | none => .empty
      | l => l}

/-- A new surface has arbitrary contents. -/
def Native.create (n : Native) (i w h : Nat) : UInt32 × Native :=
  if (n.surfaces i).isSome ∨ cap ≤ i then (22,{n with fault := true})
  else if n.answers.create = 0 then
    (0,{n.put i ⟨w,h,Buf.build (4*w*h) (Buf.rd n.answers.fill)⟩ with
      held := fun j => if j = i then false else n.held j})
  else (n.answers.create,n)

/-- Whether the layer shows this slot. -/
def Native.showing (n : Native) (i : Nat) : Bool :=
  match n.layer with
  | .slot j => i == j
  | _ => false

/-- Write whole rows. A failed write leaves arbitrary contents. -/
def Native.write (n : Native) (i row : Nat) (code : UInt32) (bytes : ByteArray) : UInt32 × Native :=
  match n.surfaces i with
  | none => (22,{n with fault := true})
  | some p =>
    if n.held i ∨ n.showing i ∨ bytes.size % (4*p.w) ≠ 0 ∨
        4*p.w*row + bytes.size > 4*p.w*p.h then (22,{n with fault := true})
    else if code = 0 then
      (0,n.put i {p with bytes := bytes.copySlice 0 p.bytes (4*p.w*row) bytes.size})
    else (code,n.put i {p with bytes := Buf.build (4*p.w*p.h) (Buf.rd n.answers.torn)})

/-- Assign an existing surface. -/
def Native.assign (n : Native) (i : Nat) : UInt32 × Native :=
  if (n.surfaces i).isNone then (22,{n with fault := true})
  else if n.answers.assign = 0 then (0,{n with layer := .slot i})
  else (n.answers.assign,n)

/-- The shim's surface calls. -/
def native : Ops (StateM Native) where
  inUse := fun n => (n.answers.busy,n)
  create := fun i w h n => n.create i.toNat w.toNat h.toNat
  write := fun i row bytes n => n.write i.toNat row.toNat (n.answers.write row bytes) bytes
  assign := fun i n => n.assign i.toNat
  clear := fun n => ((),n.clear)

/-- The shim's image path. A failure ends the program, so it is not modelled. -/
def image (w h : UInt32) (bytes : ByteArray) : StateM Native Unit :=
  fun n => ((),{n with layer := .image w.toNat h.toNat bytes})

/-- The backend's surfaces, the shim and the frame presented last. -/
structure World where
  pool : Pool := {}
  native : Native
  shown : Option Surface := none

/-- One frame of any size with its damage and the system's answers. -/
structure Frame where
  image : Surface
  damage : IRect
  answers : Answers

/-- Present one frame. -/
def World.step (lim : Limits) (w : World) (f : Frame) : World :=
  let start := {w.native with answers := f.answers,held := fun i => f.answers.busy.toNat.testBit i}
  let r := (present lim MacPresent.native MacPresent.image w.pool f.image f.damage).run start
  {pool := r.1.1,native := r.2,shown := some f.image}

/-- The size fits the shim's fields and the damage covers what changed since
the frame presented last. See `mac_present_runtime`. -/
def Honest (w : World) (f : Frame) : Prop :=
  f.image.w < 2^32 ∧ f.image.h < 2^32 ∧ Covers w.shown f.image f.damage

/-- States after any honest history that starts with an empty window. -/
inductive Reachable (lim : Limits) : World → Prop where
  | start (answers : Answers) : Reachable lim {native := {answers}}
  | step {w : World} (f : Frame) (h : Reachable lim w) (honest : Honest w f) :
      Reachable lim (w.step lim f)

/-- The layer shows the whole frame: its RGBA bytes as an image, or its BGRA
bytes as a surface of the same size. -/
def Native.Shows (n : Native) (s : Surface) : Prop :=
  match n.layer with
  | .empty => False
  | .image w h bytes => w = s.w ∧ h = s.h ∧ bytes = s.bytes
  | .slot i => n.surfaces i = some ⟨s.w,s.h,PixelFormat.bgra.toServerRow s.bytes⟩
  | .kept p => p = ⟨s.w,s.h,PixelFormat.bgra.toServerRow s.bytes⟩

/-- The bytes that a native readback copies from the layer. -/
def Native.raw (n : Native) : Option ByteArray :=
  match n.layer with
  | .empty => none
  | .image _ _ bytes => some bytes
  | .slot i => (n.surfaces i).map (·.bytes)
  | .kept p => some p.bytes

end MacPresent

open Mac.Surfaces MacPresent
open Wayland.Shm (Area Covers)

/-- PRIMARY SPEC
After any history of frames, resizes, in-use answers and failures, the layer
shows exactly the whole of the last frame, although a reused surface receives
only the rows it missed (B-8, R-10). -/
def mac_present_contents : Prop :=
  ∀ (lim : Limits) (w : World), Reachable lim w → ∀ (f : MacPresent.Frame), Honest w f →
    (w.step lim f).native.Shows f.image

/-- PRIMARY SPEC
No surface is ever written while it is reported in use or shown by the layer.
Every write is whole rows inside an existing surface, no slot is filled twice
and only existing surfaces are assigned. While the size stays the same, a
surface reported in use keeps its contents (B-8). -/
def mac_present_busy : Prop :=
  ∀ (lim : Limits) (w : World), Reachable lim w → w.native.fault = false ∧
    ∀ (f : MacPresent.Frame), Honest w f → w.pool.width = f.image.w → w.pool.height = f.image.h →
      ∀ i p, w.native.surfaces i = some p → f.answers.busy.toNat.testBit i = true →
        (w.step lim f).native.surfaces i = some p

/-- PRIMARY SPEC
At most three surfaces exist, all of the current size. Each remembers at most
sixteen damaged areas, no more than `Limits.eventQueue`, all inside the
surface (B-8, §3.7). -/
def mac_present_bounds : Prop :=
  ∀ (lim : Limits) (w : World), Reachable lim w →
    w.pool.slots.length ≤ 3 ∧
    (∀ i, (w.native.surfaces i).isSome ↔ i < w.pool.slots.length) ∧
    (∀ i p, w.native.surfaces i = some p → p.w = w.pool.width ∧ p.h = w.pool.height ∧
      p.bytes.size = 4 * p.w * p.h) ∧
    ∀ ds, some ds ∈ w.pool.slots → ds.length ≤ min 16 lim.eventQueue ∧
      ∀ a ∈ ds, a.Inside w.pool.width w.pool.height

/-- PRIMARY SPEC
The damage that the backend passes on is honest. It covers every pixel that
differs from the frame presented last, also when an empty frame, which is
never presented, was published in between (R-4). -/
def mac_present_runtime : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
      (s : Runtime.State σ μ lim) (e : HostInput μ ρ) (cs : List (Cmd μ ε)),
    let (n,out) := Runtime.stepWith mode p s e cs
    out.published →
    ∃ b, n.front = some b ∧ ∀ shown : Option Surface,
      (∀ c, s.front = some c → c.surface.w ≠ 0 → c.surface.h ≠ 0 → shown = some c.surface) →
      b.surface.w ≠ 0 → b.surface.h ≠ 0 →
      Covers shown b.surface (Mac.Surfaces.damage (s.front.map (·.surface)) b.surface out.present)

/-- SECONDARY SPEC
The optional check of a presented frame compares the bytes that the layer
really holds. After the change to the frame's byte order they equal the frame
exactly if the layer holds the right bytes for its kind of contents (R-10). -/
def mac_present_readback : Prop :=
  (∀ (lim : Limits) (w : World), Reachable lim w → ∀ s, w.shown = some s →
    ∃ raw, w.native.raw = some raw ∧ w.pool.decode raw = s.bytes) ∧
  ∀ (p : Pool) (s : Surface) (raw : ByteArray), p.decode raw = s.bytes ↔
    raw = if p.shown.isSome then PixelFormat.bgra.toServerRow s.bytes else s.bytes

end LeanGtk.Spec
