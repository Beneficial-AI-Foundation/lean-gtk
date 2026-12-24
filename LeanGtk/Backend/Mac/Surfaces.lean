import LeanGtk.App.Frame
import LeanGtk.Backend.Wayland.Shm

/-! # Reused layer surfaces (Plan.md §3.4, §4.3 R-10, §4.10 B-8, §8.4 "present")

A frame reaches the layer through one of at most three shared surfaces
(IOSurface). Convert the rows that the chosen surface has missed to BGRA,
write them into it once, then assign the surface to the layer. Zero-copy
means that nothing is copied after this one write.

Every decision is made here. The shim creates surfaces, says which are in
use, writes checked row ranges, assigns and releases. Never write a surface
that is reported in use or that the layer still shows: after an assignment
the window server may not have picked it up yet, so its answer alone is not
enough. When no surface can be had, hand the whole RGBA frame to the image
path. The damage areas are those of the Wayland pool, widened to whole rows.
-/

namespace LeanGtk.Mac.Surfaces
open LeanGtk.Wayland.Shm (Area Missed absorb)

attribute [local csimp] LeanGtk.Transfer.rectBytes_eq_fast

/-- Most surfaces alive at once: one shown, one pending and one to write.
The shim's `LGTK_MAC_SURFACES` is the same number. -/
def cap : Nat := 3

/-- Native primitives. Slots are numbered from zero. `create`, `write` and
`assign` return zero or an errno value, and a failure is not fatal. -/
structure Ops (m : Type → Type) where
  /-- Bit `i` is set if surface `i` is in use. -/
  inUse : m UInt32
  /-- Slot, width and height of a new BGRA surface with unknown contents. -/
  create : UInt32 → UInt32 → UInt32 → m UInt32
  /-- Slot, first row and the bytes of whole, tightly packed rows. -/
  write : UInt32 → UInt32 → ByteArray → m UInt32
  /-- Make the surface in this slot the contents of the layer. -/
  assign : UInt32 → m UInt32
  /-- Release every slot. The layer keeps what it shows. -/
  clear : m Unit

/-- The surfaces of one size. `slots` lists what each one has missed since it
was last current, and `shown` is the one that the layer shows. -/
structure Pool where
  width : Nat := 0
  height : Nat := 0
  slots : List Missed := []
  shown : Option Nat := none
  deriving DecidableEq

/-- How a frame reached the layer. -/
inductive Outcome where
  /-- Through the image path, with a copy of the whole frame. -/
  | image
  /-- Through a surface created for this frame. -/
  | created
  /-- Through a surface that showed an earlier frame. -/
  | reused
  deriving DecidableEq, Repr

/-- One rectangle around all native uploads of a runtime step. -/
def changed (ops : Array PresentOp) : IRect := ops.foldl (fun r op => r ∪ op.rect) .empty

/-- Damage relative to the frame shown last, given the runtime's previous
front. An empty front is never presented, so any change of size counts as
full damage. -/
def damage (old : Option Surface) (image : Surface) (ops : Array PresentOp) : IRect :=
  match old with
  | some o => if o.w = image.w ∧ o.h = image.h then changed ops else image.bounds
  | none => image.bounds

/-- The whole rows that contain the damage. -/
def band (w h : Nat) (d : IRect) : Area :=
  let a := Area.clip w h d
  if a.isEmpty then ⟨0,0,0,0⟩ else ⟨0,a.y0,w,a.y1⟩

/-- The first surface after the shown one that may be written. Going round
gives the window server the most time to let go of a replaced surface. -/
def Pool.pick (p : Pool) (busy : UInt32) : Option Nat :=
  let start := (p.shown.map (· + 1)).getD 0
  ((List.range p.slots.length).map fun k => (start + k) % p.slots.length).find? fun i =>
    p.shown != some i && !busy.toNat.testBit i

/-- Rows to write into slot `i` before it can show the new frame. -/
def Pool.areas (lim : Limits) (p : Pool) (i : Nat) (d : IRect) : List Area :=
  (absorb lim p.width p.height (band p.width p.height d) (p.slots[i]?.getD none)).getD
    [⟨0,0,p.width,p.height⟩]

/-- Every surface misses this frame, except the one that now shows it. -/
def Pool.advance (lim : Limits) (p : Pool) (d : IRect) (target : Option Nat) : Pool :=
  let slots := p.slots.map (absorb lim p.width p.height (band p.width p.height d))
  {p with slots := match target with | some i => slots.set i (some []) | none => slots,shown := target}

/-- Nothing is known about a surface after a failed write. -/
def Pool.forget (p : Pool) (i : Nat) : Pool := {p with slots := p.slots.set i none}

/-- The converted bytes of whole rows. -/
def rows (s : Surface) (a : Area) : ByteArray := Surface.rectBytes .bgra s a.rect

variable {m : Type → Type} [Monad m]

/-- Write areas in order and stop at the first failure. -/
def upload (ops : Ops m) (slot : Nat) (s : Surface) : List Area → m Bool
  | [] => pure true
  | a :: as => do
    let code ← ops.write slot.toUInt32 a.y0.toUInt32 (rows s a)
    if code = 0 then upload ops slot s as else pure false

/-- Surfaces of another size are useless. Release them before new ones. -/
def resize (ops : Ops m) (p : Pool) (w h : Nat) : m Pool :=
  if p.width = w ∧ p.height = h then pure p else do
    ops.clear
    pure {width := w,height := h}

/-- Take a surface that may be written, or create one below the cap. -/
def reserve (ops : Ops m) (p : Pool) : m (Pool × Option Nat) := do
  let busy ← if p.slots.isEmpty then pure 0 else ops.inUse
  match p.pick busy with
  | some i => pure (p,some i)
  | none =>
    if p.slots.length < cap then do
      let code ← ops.create p.slots.length.toUInt32 p.width.toUInt32 p.height.toUInt32
      if code = 0 then pure ({p with slots := p.slots ++ [none]},some p.slots.length)
      else pure (p,none)
    else pure (p,none)

/-- Show one complete frame. The damage must cover every pixel that differs
from the frame shown last, if that had the same size. `image` is the
fallback and takes the whole RGBA frame. -/
def present (lim : Limits) (ops : Ops m) (image : UInt32 → UInt32 → ByteArray → m Unit)
    (p : Pool) (s : Surface) (d : IRect) : m (Pool × Outcome) := do
  let p ← resize ops p s.w s.h
  let r ← reserve ops p
  let fallback := fun (q : Pool) => do
    image s.w.toUInt32 s.h.toUInt32 s.bytes
    pure (q.advance lim d none,Outcome.image)
  match r.2 with
  | none => fallback r.1
  | some i =>
    let ok ← upload ops i s (r.1.areas lim i d)
    if ok then
      let code ← ops.assign i.toUInt32
      if code = 0 then
        pure (r.1.advance lim d (some i),if i < p.slots.length then .reused else .created)
      else fallback (r.1.forget i)
    else fallback (r.1.forget i)

/-- Native readback returns the bytes that the layer really holds, BGRA for a
surface and RGBA for an image. Bring them into the order of the frame. -/
def Pool.decode (p : Pool) (raw : ByteArray) : ByteArray :=
  if p.shown.isSome then PixelFormat.bgra.fromServerRow raw else raw

end LeanGtk.Mac.Surfaces
