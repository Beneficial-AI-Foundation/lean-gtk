import LeanGtk.Backend.Wayland.Registry
import LeanGtk.Graphics.Fast.Transfer

/-! # Wayland double-buffered shared memory (Plan.md §3.4, §4.10 B-9, §8.4 "present")

Core wayland.xml, wl_shm v1. The caller threads the connection registry
through each transaction. Keep the old mapping on resize until its busy
buffers have been released. Only the transport owns descriptors and maps.

`Pool.submit` is the reference: it rewrites a whole slot and damages the whole
surface. `Pool.refresh` makes the same reservation, but a `History` remembers
which areas each slot has missed since it was last current. It writes just
those areas and this frame's damage, and reports only the latter (R-4, R-10).
-/

namespace LeanGtk.Wayland.Shm

attribute [local csimp] LeanGtk.Transfer.rectBytes_eq_fast

open Wire
open Registry (Handle)

variable {lim : Limits}

private def bad := Error.protocol "Wayland"

/-- Retain just the one format we can use, even for a long offer list. -/
structure Binding where
  private mk ::
  shm : Handle "wl_shm"
  argb : Bool

/-- Subscribe to wl_shm.format. Version 1 has no destructor. -/
def bindShm (r : Registry.State lim) : Result (Registry.State lim × Binding × ByteArray) := do
  let some g := r.find? "wl_shm" | throw (.unsupported "missing wl_shm")
  let (r,h,packet) ← r.bindGlobal g "wl_shm" 1 1
  return (r,⟨h,false⟩,packet)

/-- Consume one format announcement. ARGB8888 is enum value zero. -/
def Binding.format (s : Binding) (r : Registry.State lim) (event : Frame) : Result Binding := do
  if (r.resolve s.shm).isNone then throw (bad "stale wl_shm")
  let [.uint code] ← Arguments.unpack lim r.endian ⟨s.shm.id,0,[.uint]⟩ event
    | throw (bad "invalid wl_shm.format")
  return {s with argb := s.argb || code == 0}

/-- One buffer occupying exactly half the mapping. -/
structure Buffer where
  private mk ::
  handle : Handle "wl_buffer"
  busy : Bool

/-- Two disjoint slots. All dimensions, strides and offsets fit signed
protocol fields before conversion to wire integers. -/
structure Pool (lim : Limits) where
  private mk ::
  handle : Handle "wl_shm_pool"
  width : Nat
  height : Nat
  first : Buffer
  second : Buffer
  bounded : width ≤ lim.side ∧ height ≤ lim.side ∧ 2 * (4 * width * height) ≤ 0x7fffffff

/-- Exact backing file length required before sending create_pool. -/
def Pool.size (p : Pool lim) := 2 * (4 * p.width * p.height)

/-- Send one backing descriptor with createPool, then send both buffer
requests without descriptors. The slot number does not occupy wire bytes. -/
structure Creation where
  createPool : ByteArray
  first : ByteArray
  second : ByteArray

private def checked (lim : Limits) (a b c : ByteArray) : Result Unit := do
  lim.check .eventQueue 3
  lim.check .displayReply (a.size + b.size + c.size)

private def signed (n : Nat) := n.toUInt32.toInt32

/-- Plan both slots atomically. Reject a pool whose total byte length
does not fit the protocol, even if the individual surfaces would fit. -/
def Binding.create (s : Binding) (r : Registry.State lim) (w h : Nat) :
    Result (Registry.State lim × Pool lim × Creation) := do
  if !s.argb then throw (.unsupported "wl_shm ARGB8888 not advertised")
  lim.check .side w
  lim.check .side h
  if w == 0 || h == 0 then throw (bad "empty wl_shm buffer")
  let stride := 4 * w
  let len := stride * h
  if ok : w ≤ lim.side ∧ h ≤ lim.side ∧ 2 * len ≤ 0x7fffffff then
    let (r,p) ← r.child s.shm "wl_shm_pool" 1
    let (r,a) ← r.child p "wl_buffer" 1
    let (r,b) ← r.child p "wl_buffer" 1
    let init ← Arguments.encode lim r.endian ⟨s.shm.id,0,[.newId,.fd,.int]⟩
      [.newId p.id,.fd 0,.int (signed (2 * len))]
    let buffer := fun id offset => Arguments.encode lim r.endian
      ⟨p.id,0,[.newId,.int,.int,.int,.int,.uint]⟩
      [.newId id,.int (signed offset),.int (signed w),.int (signed h),.int (signed stride),.uint 0]
    let x ← buffer a.id 0
    let y ← buffer b.id len
    checked lim init x y
    return (r,⟨p,w,h,⟨a,false⟩,⟨b,false⟩,ok⟩,⟨init,x,y⟩)
  else throw (bad "wl_shm pool exceeds signed byte length")

/-- The offset and bytes are for a single write into the named mapping.
Write before attaching, then queue attach, damage and commit in order. -/
structure Upload where
  pool : Handle "wl_shm_pool"
  buffer : Handle "wl_buffer"
  offset : Nat
  bytes : ByteArray
  attach : ByteArray
  damage : ByteArray
  commit : ByteArray

-- Colour channels of pixel (x, y) are at most its alpha.
private def premulAt (s : Surface) (x y : Nat) : Bool :=
  let o := Surface.off s.w x y
  let a := Buf.rd s.bytes (o + 3)
  Buf.rd s.bytes o ≤ a && Buf.rd s.bytes (o + 1) ≤ a && Buf.rd s.bytes (o + 2) ≤ a

private def premulRows (s : Surface) (x0 y0 x1 y1 : Nat) : Bool :=
  Nat.all (y1-y0) fun j _ => Nat.all (x1-x0) fun i _ => premulAt s (x0+i) (y0+j)

private def premul (s : Surface) : Bool := premulRows s 0 0 s.w s.h

/-- wayland.xml specifies little-endian ARGB8888 pixels independent of
the byte order of the messages. Preserve alpha, including translucent pixels. -/
def argb (s : Surface) := PixelFormat.bgra.toServerRow s.bytes

/-- A write to either slot stays within its own half of the pool. -/
theorem upload_bounds (p : Pool lim) (s : Surface) (hw : s.w = p.width) (hh : s.h = p.height) :
    (argb s).size = 4 * p.width * p.height ∧
    4 * p.width * p.height + (argb s).size = p.size ∧ p.size ≤ 0x7fffffff := by
  rw [argb,PixelFormat.size_toServerRow,s.size_eq,hw,hh]
  exact ⟨rfl,(Nat.two_mul _).symm,p.bounded.2.2⟩

-- Everything but the pixels. The last component is the damage opcode.
private def Pool.reserve (p : Pool lim) (r : Registry.State lim) (surface : Handle "wl_surface")
    (s : Surface) : Result (Pool lim × Upload × UInt16) := do
  if p.first.busy && p.second.busy then throw (bad "both wl_buffers busy")
  let some entry := r.resolve surface | throw (bad "stale wl_surface")
  if (r.resolve p.handle).isNone then throw (bad "stale wl_shm_pool")
  if s.w != p.width || s.h != p.height then throw (bad "wrong wl_buffer size")
  let (next,b,offset) := if p.first.busy then
    ({p with second := {p.second with busy := true}},p.second,4 * p.width * p.height)
    else ({p with first := {p.first with busy := true}},p.first,0)
  if (r.resolve b.handle).isNone then throw (bad "stale wl_buffer")
  let a ← Arguments.encode lim r.endian ⟨surface.id,1,[.object true,.int,.int]⟩
    [.object b.handle.id,.int 0,.int 0]
  let opcode := if entry.version ≥ 4 then 9 else 2
  let d ← Arguments.encode lim r.endian ⟨surface.id,opcode,[.int,.int,.int,.int]⟩
    [.int 0,.int 0,.int (signed p.width),.int (signed p.height)]
  let c ← Arguments.encode lim r.endian ⟨surface.id,6,[]⟩ []
  checked lim a d c
  return (next,⟨p.handle,b.handle,offset,.empty,a,d,c⟩,opcode)

/-- Reserve an idle slot for a configured surface. Queue the shell ack
before this batch. Busy slots remain immutable until wl_buffer.release. -/
def Pool.submit (p : Pool lim) (r : Registry.State lim) (surface : Handle "wl_surface")
    (s : Surface) : Result (Pool lim × Upload) := do
  let (next,u,_) ← p.reserve r surface s
  if !premul s then throw (bad "non-premultiplied wl_buffer")
  return (next,{u with bytes := argb s})

/-- Accept only a well-formed release for a live busy slot of this pool. -/
def Pool.release (p : Pool lim) (r : Registry.State lim) (event : Frame) : Result (Pool lim) := do
  let first := event.objectId == p.first.handle.id
  let b := if first then p.first else p.second
  if (r.resolve p.handle).isNone || (r.resolve b.handle).isNone || !b.busy then
    throw (bad "stale or idle wl_buffer")
  let _ ← Arguments.unpack lim r.endian ⟨b.handle.id,0,[]⟩ event
  let idle := {b with busy := false}
  return if first then {p with first := idle} else {p with second := idle}

/-- Destroy idle buffers before their pool. The caller can now discard
the mapping. Object IDs still await wl_display.delete_id. -/
def Pool.destroy (p : Pool lim) (r : Registry.State lim) :
    Result (Registry.State lim × Array ByteArray) := do
  if p.first.busy || p.second.busy then throw (bad "wl_buffer still in use")
  let r ← r.retire p.first.handle
  let r ← r.retire p.second.handle
  let r ← r.retire p.handle
  let a ← Arguments.encode lim r.endian ⟨p.first.handle.id,0,[]⟩ []
  let b ← Arguments.encode lim r.endian ⟨p.second.handle.id,0,[]⟩ []
  let c ← Arguments.encode lim r.endian ⟨p.handle.id,1,[]⟩ []
  checked lim a b c
  return (r,#[a,b,c])

/-- An exhausted pool never yields a mapping write. -/
theorem Pool.busy (p : Pool lim) (r : Registry.State lim) (surface : Handle "wl_surface")
    (s : Surface) (a : p.first.busy = true) (b : p.second.busy = true) :
    ∃ err, p.submit r surface s = .error err := by
  unfold submit reserve
  rw [a,b]
  exact ⟨_,rfl⟩

/-! ## Partial updates -/

/-- A half-open pixel rectangle inside a buffer. -/
structure Area where
  x0 : Nat
  y0 : Nat
  x1 : Nat
  y1 : Nat
  deriving DecidableEq, Repr

namespace Area

/-- Pixel membership. -/
def Has (a : Area) (x y : Nat) : Prop := a.x0 ≤ x ∧ x < a.x1 ∧ a.y0 ≤ y ∧ y < a.y1

/-- Ordered corners within a `w × h` buffer. -/
def Inside (w h : Nat) (a : Area) : Prop := a.x0 ≤ a.x1 ∧ a.x1 ≤ w ∧ a.y0 ≤ a.y1 ∧ a.y1 ≤ h

/-- No pixels. -/
def isEmpty (a : Area) : Bool := a.x1 ≤ a.x0 || a.y1 ≤ a.y0

/-- The same corners in device coordinates. -/
def rect (a : Area) : IRect := ⟨a.x0,a.y0,a.x1,a.y1⟩

/-- Crop arbitrary device damage to the buffer. -/
def clip (w h : Nat) (r : IRect) : Area :=
  ⟨Surface.clipLo r.x0 w,Surface.clipLo r.y0 h,Surface.clipHi r.x0 r.x1 w,Surface.clipHi r.y0 r.y1 h⟩

/-- Number of pixels. -/
def pixels (a : Area) : Nat := (a.y1-a.y0) * (a.x1-a.x0)

/-- Corner-wise inclusion. -/
def within (a b : Area) : Bool := b.x0 ≤ a.x0 && a.x1 ≤ b.x1 && b.y0 ≤ a.y0 && a.y1 ≤ b.y1

/-- One more mapping write is charged like this many copied pixels (4 KiB). -/
def writeCost : Nat := 1024

/-- Copy whole rows in one write if skipping their unchanged ends saves less
than a write per row. The result never exceeds whole rows. -/
def cost (w : Nat) (a : Area) : Nat := (a.y1-a.y0) * min w (a.x1-a.x0+writeCost)

/-- Pieces that are contiguous in memory: full-width bands or single rows. -/
def pieces (w : Nat) (a : Area) : List Area :=
  if a.isEmpty then []
  else if w ≤ a.x1-a.x0+writeCost then [⟨0,a.y0,w,a.y1⟩]
  else (List.range (a.y1-a.y0)).map fun j => ⟨a.x0,a.y0+j,a.x1,a.y0+j+1⟩

end Area

/-- Areas in which a slot differs from the frame shown last. None means that
nothing is known about the slot and all of it must be written. -/
abbrev Missed := Option (List Area)

/-- Most areas remembered per slot before falling back to a full copy. -/
def areaCap (lim : Limits) : Nat := min 16 lim.eventQueue

/-- Add one frame's damage. Drop areas that another one contains. Forget the
list if it exceeds the area cap or costs as much as a full copy. -/
def absorb (lim : Limits) (w h : Nat) (d : Area) : Missed → Missed
  | none => none
  | some ds =>
    if d.isEmpty || ds.any d.within then some ds else
    let next := d :: ds.filter fun a => !a.within d
    if next.length ≤ areaCap lim ∧ (next.map (Area.cost w)).sum ≤ w*h then some next else none

/-- What each slot has missed. Start with an empty history for every new pool. -/
structure History where
  first : Missed := none
  second : Missed := none
  deriving DecidableEq

/-- Areas to write into the slot that the next submission will reserve. -/
def History.areas (t : History) (p : Pool lim) (d : IRect) : List Area :=
  (absorb lim p.width p.height (.clip p.width p.height d)
    (if p.first.busy then t.second else t.first)).getD [⟨0,0,p.width,p.height⟩]

/-- The reserved slot becomes current. The other one misses this damage. -/
def History.advance (t : History) (p : Pool lim) (d : IRect) : History :=
  let skip := absorb lim p.width p.height (.clip p.width p.height d)
  if p.first.busy then ⟨skip t.first,some []⟩ else ⟨some [],skip t.second⟩

/-- Damage relative to the frame shown last. A new pool damages everything.
Never report an empty area: some compositors defer the frame callback of an
undamaged commit indefinitely. One pixel keeps the pacing alive. -/
def History.sent (t : History) (p : Pool lim) (d : IRect) : Area :=
  if t.first.isNone && t.second.isNone then ⟨0,0,p.width,p.height⟩ else
  let a := Area.clip p.width p.height d
  if a.isEmpty then .clip p.width p.height ⟨0,0,1,1⟩ else a

/-- One write into the mapping, at an absolute byte offset. -/
structure Patch where
  offset : Nat
  bytes : ByteArray

/-- The converted pixels of a contiguous piece of the slot at `base`. -/
def patch (s : Surface) (base : Nat) (a : Area) : Patch :=
  ⟨base + Surface.off s.w a.x0 a.y0,Surface.rectBytes .bgra s a.rect⟩

/-- All writes that bring the slot at `base` up to date. -/
def patches (s : Surface) (base : Nat) (as : List Area) : List Patch :=
  (as.flatMap (Area.pieces s.w)).map (patch s base)

-- The four coordinates have the same encoded size whatever their values. If
-- the rectangle could not be encoded, damage the whole buffer instead.
private def damagePacket (lim : Limits) (e : Endian) (surface : Handle "wl_surface")
    (opcode : UInt16) (whole : ByteArray) (a : Area) : ByteArray :=
  match Arguments.encode lim e ⟨surface.id,opcode,[.int,.int,.int,.int]⟩
    [.int (signed a.x0),.int (signed a.y0),.int (signed (a.x1-a.x0)),.int (signed (a.y1-a.y0))] with
  | .ok b => if b.size = whole.size then b else whole
  | .error _ => whole

/-- A partial submission. Apply the patches in place of `upload.bytes`,
which is empty, and before sending any request. -/
structure Refresh (lim : Limits) where
  pool : Pool lim
  history : History
  upload : Upload
  patches : List Patch

/-- Reserve the same slot as `submit`, but write only what it lacks. The
caller's damage must cover every pixel that differs from the last frame
submitted from this pool. A new pool ignores it and copies everything. -/
def Pool.refresh (p : Pool lim) (t : History) (r : Registry.State lim)
    (surface : Handle "wl_surface") (s : Surface) (d : IRect) : Result (Refresh lim) := do
  let (next,u,opcode) ← p.reserve r surface s
  let as := t.areas p d
  if !as.all (fun a => premulRows s a.x0 a.y0 a.x1 a.y1) then
    throw (bad "non-premultiplied wl_buffer")
  let damage := damagePacket lim r.endian surface opcode u.damage (t.sent p d)
  return ⟨next,t.advance p d,{u with damage},patches s u.offset as⟩

/-! ### Correctness of partial updates -/

/-- The mapping after a list of writes. -/
def written (mem : ByteArray) (ps : List Patch) : ByteArray :=
  ps.foldl (fun m p => p.bytes.copySlice 0 m p.offset p.bytes.size) mem

/-- Cropping keeps ordered corners in the buffer. -/
private theorem Area.clip_inside (w h : Nat) (r : IRect) : (Area.clip w h r).Inside w h := by
  simp only [Area.clip,Area.Inside,Surface.clipHi,Surface.clipLo]
  omega

/-- Cropping keeps exactly the pixels of the buffer. -/
private theorem Area.clip_has {w h x y : Nat} (r : IRect) (hx : x < w) (hy : y < h) :
    (Area.clip w h r).Has x y ↔ r.contains ⟨x,y⟩ := by
  have a := Surface.clip_mem (a := r.x0) (b := r.x1) hx
  have b := Surface.clip_mem (a := r.y0) (b := r.y1) hy
  simp only [Area.clip,Area.Has,GRect.contains]
  omega

private theorem not_empty {a : Area} {x y : Nat} (h : a.Has x y) : a.isEmpty = false := by
  simp only [Area.Has] at h
  simp only [Area.isEmpty,Bool.or_eq_false_iff,decide_eq_false_iff_not]
  omega

private theorem within_has {a b : Area} {x y : Nat} (h : a.within b = true) (k : a.Has x y) :
    b.Has x y := by
  simp only [Area.within,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [Area.Has] at *
  omega

/-- A slot's list is short, in range and cheaper than a full copy. -/
def Bounded (lim : Limits) (w h : Nat) (m : Missed) : Prop :=
  ∀ ds, m = some ds → ds.length ≤ areaCap lim ∧ (∀ a ∈ ds, a.Inside w h) ∧
    (ds.map (Area.cost w)).sum ≤ w*h

/-- Absorbing damage preserves the bounds. -/
private theorem absorb_bounded {lim : Limits} {w h : Nat} {d : Area} {m : Missed}
    (hd : d.Inside w h) (hm : Bounded lim w h m) : Bounded lim w h (absorb lim w h d m) := by
  intro t ht
  cases m with
  | none => simp [absorb] at ht
  | some ds =>
    have old := hm ds rfl
    simp only [absorb] at ht
    split at ht
    · cases ht; exact old
    · split at ht
      · rename_i ok
        cases ht
        refine ⟨ok.1,?_,ok.2⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact hd
        · exact old.2.1 a (List.mem_filter.mp ha).1
      · contradiction

/-- Neither the new damage nor any earlier area is forgotten. -/
private theorem absorb_has {lim : Limits} {w h x y : Nat} {d : Area} {ds t : List Area}
    (ok : absorb lim w h d (some ds) = some t) (k : d.Has x y ∨ ∃ a ∈ ds, a.Has x y) :
    ∃ a ∈ t, a.Has x y := by
  simp only [absorb] at ok
  split at ok
  · rename_i c
    cases ok
    rcases k with k|k
    · rw [not_empty k,Bool.false_or,List.any_eq_true] at c
      obtain ⟨b,hb,c⟩ := c
      exact ⟨b,hb,within_has c k⟩
    · exact k
  · split at ok
    · cases ok
      rcases k with k|⟨a,ha,k⟩
      · exact ⟨d,List.mem_cons_self,k⟩
      · cases c : a.within d with
        | true => exact ⟨d,List.mem_cons_self,within_has c k⟩
        | false => exact ⟨a,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨ha,by simp [c]⟩),k⟩
    · contradiction

private def Contiguous (w : Nat) (a : Area) : Prop := (a.x0 = 0 ∧ a.x1 = w) ∨ a.y1 = a.y0+1

private theorem pieces_ok {w h : Nat} {a b : Area} (ha : a.Inside w h) (hb : b ∈ a.pieces w) :
    b.Inside w h ∧ Contiguous w b ∧ b.isEmpty = false := by
  simp only [Area.Inside,Contiguous] at *
  unfold Area.pieces at hb
  split at hb
  · contradiction
  rename_i ne
  simp only [Area.isEmpty,Bool.or_eq_true,decide_eq_true_eq] at ne
  split at hb
  · rw [List.mem_singleton] at hb
    subst hb
    simp only [Area.isEmpty,Bool.or_eq_false_iff,decide_eq_false_iff_not]
    refine ⟨?_,by simp,?_⟩ <;> omega
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    rw [List.mem_range] at hj
    simp only [Area.isEmpty,Bool.or_eq_false_iff,decide_eq_false_iff_not]
    refine ⟨?_,by simp,?_⟩ <;> omega

private theorem pieces_has {w h x y : Nat} {a : Area} (ha : a.Inside w h) (k : a.Has x y) :
    ∃ b ∈ a.pieces w, b.Has x y := by
  have ne := not_empty k
  simp only [Area.Has,Area.Inside] at *
  unfold Area.pieces
  rw [ne]
  simp only [Bool.false_eq_true,↓reduceIte]
  split
  · exact ⟨_,List.mem_singleton_self _,by simp only; omega⟩
  · refine ⟨_,List.mem_map.mpr ⟨y-a.y0,List.mem_range.mpr (by omega),rfl⟩,?_⟩
    simp only
    omega

private theorem pieces_pixels (w : Nat) (a : Area) :
    ((a.pieces w).map Area.pixels).sum ≤ a.cost w := by
  unfold Area.pieces
  split
  · simp
  split
  · rename_i k
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Area.pixels,Area.cost,
      Nat.sub_zero,Nat.add_zero,Nat.min_eq_left k,Nat.le_refl]
  · rename_i k
    have e : ∀ n, (((List.range n).map fun j => (⟨a.x0,a.y0+j,a.x1,a.y0+j+1⟩ : Area)).map
        Area.pixels).sum = n * (a.x1-a.x0) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ,List.map_append,List.map_append,List.sum_append,ih]
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Area.pixels,Nat.succ_mul]
        rw [show a.y0+n+1-(a.y0+n) = 1 by omega,Nat.one_mul,Nat.add_zero]
    rw [e,Area.cost]
    exact Nat.mul_le_mul_left _ (by omega)

private theorem pieces_length (w : Nat) (a : Area) : (a.pieces w).length ≤ a.y1-a.y0 := by
  unfold Area.pieces
  split
  · simp
  rename_i ne
  simp only [Area.isEmpty,Bool.or_eq_true,decide_eq_true_eq] at ne
  split
  · simp only [List.length_singleton]; omega
  · simp

private theorem rd_argb (s : Surface) {x y k : Nat} (hx : x < s.w) (hy : y < s.h) (hk : k < 4) :
    Buf.rd (argb s) (Surface.off s.w x y + k) =
      PixelFormat.bgra.encode (fun c => Buf.rd s.bytes (Surface.off s.w x y + c)) k := by
  have fit := Surface.off_add_le (w := s.w) (h := s.h) (x := x) (n := 1) hx hy
  exact PixelFormat.rd_toServerRow _ _ hk (by rw [s.size_eq]; unfold Surface.off at *; omega)

/-- A converted image has four bytes per pixel. -/
theorem size_argb (s : Surface) : (argb s).size = 4 * s.w * s.h := by
  rw [argb,PixelFormat.size_toServerRow,s.size_eq]

private theorem patch_spec (s : Surface) (base : Nat) (a : Area) (ha : a.Inside s.w s.h)
    (hc : Contiguous s.w a) :
    (patch s base a).bytes.size = 4 * a.pixels ∧
    (a.isEmpty = false → Surface.off s.w a.x0 a.y0 + 4 * a.pixels ≤ 4 * s.w * s.h) ∧
    ∀ m, m < 4 * a.pixels →
      Buf.rd (patch s base a).bytes m = Buf.rd (argb s) (Surface.off s.w a.x0 a.y0 + m) := by
  have raw := Surface.rectBytes_spec_raw .bgra s a.rect
  simp only [Area.Inside,Contiguous] at ha hc
  have ex : Surface.clipLo a.rect.x0 s.w = a.x0 := by simp only [Area.rect,Surface.clipLo]; omega
  have ey : Surface.clipLo a.rect.y0 s.h = a.y0 := by simp only [Area.rect,Surface.clipLo]; omega
  have fx : Surface.clipHi a.rect.x0 a.rect.x1 s.w = a.x1 := by
    simp only [Area.rect,Surface.clipHi,Surface.clipLo]; omega
  have fy : Surface.clipHi a.rect.y0 a.rect.y1 s.h = a.y1 := by
    simp only [Area.rect,Surface.clipHi,Surface.clipLo]; omega
  simp only [ex,ey,fx,fy] at raw
  obtain ⟨size,bytes,_⟩ := raw
  have total : 4 * (a.x1-a.x0) * (a.y1-a.y0) = 4 * a.pixels := by
    rw [Area.pixels,Nat.mul_assoc,Nat.mul_comm (a.x1-a.x0)]
  refine ⟨size.trans total,?_,?_⟩
  · intro ne
    simp only [Area.isEmpty,Bool.or_eq_false_iff,decide_eq_false_iff_not] at ne
    rcases hc with ⟨h0,h1⟩|h1
    · have m := Nat.mul_le_mul_right s.w ha.2.2.2
      have e : a.y0 * s.w + (a.y1-a.y0) * s.w = a.y1 * s.w := by
        rw [← Nat.add_mul]; congr 1; omega
      rw [Nat.mul_assoc,Nat.mul_comm s.w s.h]
      simp only [Surface.off,Area.pixels,h0,h1,Nat.sub_zero]
      omega
    · have fit := Surface.off_add_le (w := s.w) (h := s.h) (x := a.x0) (y := a.y0) (n := a.x1-a.x0)
        (by omega) (by omega)
      rw [Area.pixels,h1,show a.y0+1-a.y0 = 1 by omega,Nat.one_mul]
      exact fit
  · intro m hm
    have pos : 0 < a.x1-a.x0 := by
      apply Nat.pos_of_ne_zero
      intro z
      simp [Area.pixels,z] at hm
    obtain ⟨n,en⟩ : ∃ n, n = m/4 := ⟨_,rfl⟩
    obtain ⟨i,ei⟩ : ∃ i, i = n % (a.x1-a.x0) := ⟨_,rfl⟩
    obtain ⟨j,ej⟩ : ∃ j, j = n / (a.x1-a.x0) := ⟨_,rfl⟩
    have hi : i < a.x1-a.x0 := ei ▸ Nat.mod_lt _ pos
    have hj : j < a.y1-a.y0 := ej ▸ (Nat.div_lt_iff_lt_mul pos).mpr (by
      simp only [Area.pixels] at hm; omega)
    have hn : j * (a.x1-a.x0) + i = n := by
      rw [ei,ej,Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hk : m % 4 < 4 := Nat.mod_lt _ (by decide)
    have hm' : m = 4 * (j * (a.x1-a.x0) + i) + m % 4 := by rw [hn]; omega
    have pixel := bytes i j (m%4) hi hj hk
    rw [← hm'] at pixel
    have pos : Surface.off s.w a.x0 a.y0 + m = Surface.off s.w (a.x0+i) (a.y0+j) + m%4 := by
      rcases hc with ⟨h0,h1⟩|h1
      · simp only [h0,h1,Nat.sub_zero] at hn hm' ⊢
        simp only [Surface.off,Nat.add_mul]
        omega
      · have : j = 0 := by omega
        simp only [this,Nat.zero_mul,Nat.zero_add] at hm'
        simp only [Surface.off,this,Nat.add_zero]
        omega
    rw [pos,rd_argb s (by omega) (by omega) hk]
    refine pixel.trans ?_
    have inb : s.InB (↑(a.x0+i)) (↑(a.y0+j)) := ⟨by omega,by omega,by omega,by omega⟩
    congr 1
    funext c
    rw [Surface.chanAt_of_inB inb]
    simp only [Int.toNat_natCast]

private theorem off_range {w h x y k : Nat} {a : Area} (hx : x < w) (hk : k < 4)
    (ha : a.Inside w h) (hc : Contiguous w a) (has : a.Has x y) :
    Surface.off w a.x0 a.y0 ≤ Surface.off w x y + k ∧
      Surface.off w x y + k < Surface.off w a.x0 a.y0 + 4 * a.pixels := by
  simp only [Area.Inside,Contiguous,Area.Has] at *
  rcases hc with ⟨h0,h1⟩|h1
  · have lo := Nat.mul_le_mul_right w has.2.2.1
    have hi := Nat.mul_le_mul_right w (Nat.succ_le_of_lt has.2.2.2)
    have e : a.y0 * w + (a.y1-a.y0) * w = a.y1 * w := by rw [← Nat.add_mul]; congr 1; omega
    rw [Nat.succ_mul] at hi
    simp only [Surface.off,Area.pixels,h0,h1,Nat.sub_zero]
    omega
  · have : y = a.y0 := by omega
    subst this
    simp only [Surface.off,Area.pixels,h1,show a.y0+1-a.y0 = 1 by omega,Nat.one_mul]
    omega

private def Piece (w h : Nat) (a : Area) : Prop :=
  a.Inside w h ∧ Contiguous w a ∧ a.isEmpty = false

-- Each write leaves other bytes alone and replaces its range by image bytes.
private theorem write_one (s : Surface) (base : Nat) (mem : ByteArray) (a : Area)
    (ha : Piece s.w s.h a) (fit : base + 4 * s.w * s.h ≤ mem.size) (n : Nat) :
    let p := patch s base a
    let m := p.bytes.copySlice 0 mem p.offset p.bytes.size
    m.size = mem.size ∧ Buf.rd m n =
      if base + Surface.off s.w a.x0 a.y0 ≤ n ∧
          n < base + Surface.off s.w a.x0 a.y0 + 4 * a.pixels
      then Buf.rd (argb s) (n-base) else Buf.rd mem n := by
  obtain ⟨size,fits,bytes⟩ := patch_spec s base a ha.1 ha.2.1
  have fits := fits ha.2.2
  intro p m
  have room : p.offset + p.bytes.size ≤ mem.size := by
    show base + Surface.off s.w a.x0 a.y0 + (patch s base a).bytes.size ≤ _
    omega
  refine ⟨Buf.size_copySlice _ _ _ _ _ room,?_⟩
  show Buf.rd (p.bytes.copySlice 0 mem p.offset p.bytes.size) n = _
  rw [Buf.rd_copySlice _ _ _ _ _ (by omega) room]
  show (if base + Surface.off s.w a.x0 a.y0 ≤ n ∧
    n < base + Surface.off s.w a.x0 a.y0 + (patch s base a).bytes.size then _ else _) = _
  rw [size]
  split
  · rename_i k
    rw [Nat.zero_add]
    refine (bytes _ (show n - (base + Surface.off s.w a.x0 a.y0) < _ by omega)).trans ?_
    congr 1
    omega
  · rfl

private theorem write_all (s : Surface) (base : Nat) (as : List Area) (mem : ByteArray)
    (ha : ∀ a ∈ as, Piece s.w s.h a) (fit : base + 4 * s.w * s.h ≤ mem.size) :
    let m := written mem (as.map (patch s base))
    m.size = mem.size ∧
    (∀ n, n < base ∨ base + 4 * s.w * s.h ≤ n → Buf.rd m n = Buf.rd mem n) ∧
    ∀ x y k, x < s.w → y < s.h → k < 4 →
      (Buf.rd mem (base + (Surface.off s.w x y + k)) = Buf.rd (argb s) (Surface.off s.w x y + k) ∨
        ∃ a ∈ as, a.Has x y) →
      Buf.rd m (base + (Surface.off s.w x y + k)) = Buf.rd (argb s) (Surface.off s.w x y + k) := by
  induction as generalizing mem with
  | nil =>
    refine ⟨rfl,fun _ _ => rfl,fun x y k _ _ _ h => ?_⟩
    rcases h with h|⟨_,h,_⟩
    · exact h
    · contradiction
  | cons a as ih =>
    have pa := ha a List.mem_cons_self
    have one := write_one s base mem a pa fit
    have fits := (patch_spec s base a pa.1 pa.2.1).2.1 pa.2.2
    have rest := ih ((patch s base a).bytes.copySlice 0 mem (patch s base a).offset
      (patch s base a).bytes.size) (fun b hb => ha b (List.mem_cons_of_mem _ hb))
      (by rw [(one 0).1]; exact fit)
    refine ⟨rest.1.trans (one 0).1,fun n hn => (rest.2.1 n hn).trans ?_,?_⟩
    · rw [(one n).2]
      exact Buf.ite_neg (by omega)
    · intro x y k hx hy hk h
      apply rest.2.2 x y k hx hy hk
      rcases h with h|⟨b,hb,has⟩
      · left
        rw [(one _).2]
        split
        · rw [Nat.add_sub_cancel_left]
        · exact h
      · rcases List.mem_cons.mp hb with rfl|hb
        · left
          have r := off_range hx hk pa.1 pa.2.1 has
          rw [(one _).2,Buf.ite_pos (by omega),Nat.add_sub_cancel_left]
        · exact .inr ⟨b,hb,has⟩

/-- Byte offset of the slot that the next submission reserves. -/
def Pool.base (p : Pool lim) : Nat := if p.first.busy then 4 * p.width * p.height else 0

/-- The slot at `base` shows `s` except in the areas it has missed. An
unknown slot promises nothing. -/
def Lacks (mem : ByteArray) (base : Nat) (s : Surface) (m : Missed) : Prop :=
  ∀ ds, m = some ds → ∀ x y k, x < s.w → y < s.h → k < 4 → (¬ ∃ a ∈ ds, a.Has x y) →
    Buf.rd mem (base + (Surface.off s.w x y + k)) = Buf.rd (argb s) (Surface.off s.w x y + k)

/-- The history tells the truth about a mapping, given the frame submitted
last. Unless it knows nothing, that frame has the size of the pool. -/
structure Coherent (p : Pool lim) (t : History) (mem : ByteArray) (shown : Option Surface) :
    Prop where
  size : mem.size = p.size
  first : Bounded lim p.width p.height t.first
  second : Bounded lim p.width p.height t.second
  known : t.first ≠ none ∨ t.second ≠ none → ∃ s, shown = some s ∧ s.w = p.width ∧
    s.h = p.height ∧ s.Premul ∧ Lacks mem 0 s t.first ∧
    Lacks mem (4 * p.width * p.height) s t.second

/-- Nothing needs to be known about a new mapping. -/
theorem Coherent.fresh {p : Pool lim} {mem : ByteArray} (h : mem.size = p.size)
    (shown : Option Surface) : Coherent p {} mem shown :=
  ⟨h,fun _ h => by contradiction,fun _ h => by contradiction,fun h => by simp at h⟩

/-- Damage covers every pixel whose raw bytes differ from the last frame of
the same size. Nothing is required after a change of size. -/
def Covers (shown : Option Surface) (s : Surface) (d : IRect) : Prop :=
  ∀ o, shown = some o → o.w = s.w → o.h = s.h → ∀ x y : Nat, x < s.w → y < s.h →
    ¬ d.contains ⟨x,y⟩ → ∀ k, k < 4 → o.chanAt x y k = s.chanAt x y k

private theorem all_iff (n : Nat) (f : Nat → Bool) :
    Nat.all n (fun i _ => f i) = true ↔ ∀ i, i < n → f i = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.all_succ,Bool.and_eq_true,ih]
    constructor
    · intro h i hi
      by_cases e : i = n
      · exact e ▸ h.2
      · exact h.1 i (by omega)
    · exact fun h => ⟨fun i hi => h i (by omega),h n (by omega)⟩

private theorem rows_iff (s : Surface) (x0 y0 x1 y1 : Nat) :
    premulRows s x0 y0 x1 y1 = true ↔
      ∀ x y, x0 ≤ x → x < x1 → y0 ≤ y → y < y1 → premulAt s x y = true := by
  unfold premulRows
  rw [all_iff _ fun j => Nat.all (x1-x0) fun i _ => premulAt s (x0+i) (y0+j)]
  constructor
  · intro h x y a b c d
    have := (all_iff _ _).mp (h (y-y0) (by omega)) (x-x0) (by omega)
    rwa [show x0+(x-x0) = x by omega,show y0+(y-y0) = y by omega] at this
  · intro h j hj
    exact (all_iff _ fun i => premulAt s (x0+i) (y0+j)).mpr fun i hi =>
      h _ _ (by omega) (by omega) (by omega) (by omega)

private theorem at_iff (s : Surface) {x y : Nat} (hx : x < s.w) (hy : y < s.h) :
    premulAt s x y = true ↔ ∀ k, k < 3 → (s.chanAt x y k).toNat ≤ (s.chanAt x y 3).toNat := by
  have inb : s.InB x y := ⟨by omega,by omega,by omega,by omega⟩
  simp only [premulAt,Bool.and_eq_true,decide_eq_true_eq,UInt8.le_iff_toNat_le,
    Surface.chanAt_of_inB inb,Int.toNat_natCast]
  constructor
  · intro h k hk
    match k,hk with
    | 0,_ => exact h.1.1
    | 1,_ => exact h.1.2
    | 2,_ => exact h.2
  · exact fun h => ⟨⟨h 0 (by decide),h 1 (by decide)⟩,h 2 (by decide)⟩

private theorem premul_iff (s : Surface) : premul s = true ↔ s.Premul := by
  unfold premul
  rw [rows_iff]
  constructor
  · intro h x y k hk
    by_cases inb : s.InB x y
    · have ⟨a,b,c,d⟩ := inb
      have := (at_iff s (x := x.toNat) (y := y.toNat) (by omega) (by omega)).mp
        (h _ _ (by omega) (by omega) (by omega) (by omega)) k hk
      rwa [show ((x.toNat : Nat) : Int) = x by omega,show ((y.toNat : Nat) : Int) = y by omega] at this
    · simp only [Surface.chanAt_of_not_inB inb]; exact Nat.le_refl _
  · exact fun h x y _ hx _ hy => (at_iff s hx hy).mpr fun k hk => h x y k hk

private theorem reserve_ok {p next : Pool lim} {r : Registry.State lim}
    {surface : Handle "wl_surface"} {s : Surface} {u : Upload} {opcode : UInt16}
    (ok : p.reserve r surface s = .ok (next,u,opcode)) :
    s.w = p.width ∧ s.h = p.height ∧ u.offset = p.base ∧ u.bytes = .empty ∧
    next.width = p.width ∧ next.height = p.height ∧
    (if p.first.busy then p.second.busy = false ∧ u.buffer = p.second.handle ∧
        next = {p with second := {p.second with busy := true}}
      else u.buffer = p.first.handle ∧ next = {p with first := {p.first with busy := true}}) := by
  simp only [Pool.reserve,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok
  · contradiction
  rename_i free
  split at ok <;> try contradiction
  split at ok
  · contradiction
  split at ok
  · contradiction
  rename_i dims
  simp only [Bool.or_eq_true,bne_iff_ne,ne_eq,not_or,Decidable.not_not] at dims
  cases b : p.first.busy <;> simp only [b,Bool.false_eq_true,↓reduceIte] at ok ⊢ <;>
    (repeat (split at ok <;> try contradiction)) <;>
    cases ok <;> simp_all [Pool.base]

private theorem whole_has {w h x y : Nat} (hx : x < w) (hy : y < h) :
    (⟨0,0,w,h⟩ : Area).Has x y := ⟨Nat.zero_le _,hx,Nat.zero_le _,hy⟩

private theorem areas_bounded {p : Pool lim} {t : History}
    (a : Bounded lim p.width p.height t.first) (b : Bounded lim p.width p.height t.second)
    (d : IRect) : (∀ a ∈ t.areas p d, a.Inside p.width p.height) ∧
      ((t.areas p d).map (Area.cost p.width)).sum ≤ p.width * p.height ∧
      (t.areas p d).length ≤ max 1 (areaCap lim) := by
  have m : Bounded lim p.width p.height (if p.first.busy then t.second else t.first) := by
    split <;> assumption
  have all := absorb_bounded (Area.clip_inside p.width p.height d) m
  unfold History.areas
  cases e : absorb lim p.width p.height (.clip p.width p.height d)
      (if p.first.busy then t.second else t.first) with
  | none =>
    simp only [Option.getD_none,List.mem_singleton,forall_eq,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,List.length_singleton]
    refine ⟨by simp [Area.Inside],?_,by omega⟩
    simp only [Area.cost,Nat.sub_zero,Nat.add_zero]
    rw [Nat.mul_comm p.width]
    exact Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  | some ds =>
    have := all ds e
    exact ⟨this.2.1,this.2.2,by simp only [Option.getD_some]; omega⟩

/-- Partial writes never copy more than the image, take at most one write per
row and area, and stay within the slot being updated. -/
theorem patches_bounded {p : Pool lim} {t : History} {s : Surface}
    (hw : s.w = p.width) (hh : s.h = p.height)
    (a : Bounded lim p.width p.height t.first) (b : Bounded lim p.width p.height t.second)
    (d : IRect) :
    let ps := patches s p.base (t.areas p d)
    (ps.map (·.bytes.size)).sum ≤ 4 * p.width * p.height ∧
    ps.length ≤ max 1 (areaCap lim) * p.height ∧
    ∀ q ∈ ps, 0 < q.bytes.size ∧ p.base ≤ q.offset ∧
      q.offset + q.bytes.size ≤ p.base + 4 * p.width * p.height := by
  intro ps
  have ⟨inside,cost,length⟩ := areas_bounded a b d
  rw [← hw,← hh] at inside
  have piece : ∀ q ∈ (t.areas p d).flatMap (Area.pieces s.w), Piece s.w s.h q := by
    intro q hq
    obtain ⟨c,hc,hq⟩ := List.mem_flatMap.mp hq
    exact pieces_ok (inside c hc) hq
  refine ⟨?_,?_,?_⟩
  · have size : ∀ as : List Area, (∀ q ∈ as, Piece s.w s.h q) →
        ((as.map (patch s p.base)).map (·.bytes.size)).sum = 4 * (as.map Area.pixels).sum := by
      intro as h
      induction as with
      | nil => rfl
      | cons q as ih =>
        have hq := h q List.mem_cons_self
        simp only [List.map_cons,List.sum_cons,(patch_spec s p.base q hq.1 hq.2.1).1,
          ih fun q hq => h q (List.mem_cons_of_mem _ hq),Nat.mul_add]
    have sum : ∀ as : List Area, ((as.flatMap (Area.pieces s.w)).map Area.pixels).sum ≤
        (as.map (Area.cost s.w)).sum := by
      intro as
      induction as with
      | nil => exact Nat.le_refl _
      | cons q as ih =>
        simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
        exact Nat.add_le_add (pieces_pixels _ _) ih
    show ((patches s p.base (t.areas p d)).map _).sum ≤ _
    rw [patches,size _ piece,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (sum _) (hw ▸ cost))
  · show (patches s p.base (t.areas p d)).length ≤ _
    rw [patches,List.length_map]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ length)
    generalize t.areas p d = as at inside
    clear piece cost length ps
    induction as with
    | nil => simp
    | cons q as ih =>
      have := pieces_length s.w q
      have ins := inside q List.mem_cons_self
      have := ih fun q hq => inside q (List.mem_cons_of_mem _ hq)
      simp only [Area.Inside] at ins
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      omega
  · intro q hq
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hq
    have pc := piece c hc
    have ⟨size,fit,_⟩ := patch_spec s p.base c pc.1 pc.2.1
    have fit := fit pc.2.2
    have pos : 0 < c.pixels := by
      have ne := pc.2.2
      simp only [Area.isEmpty,Bool.or_eq_false_iff,decide_eq_false_iff_not] at ne
      exact Nat.mul_pos (by omega) (by omega)
    rw [size,← hw,← hh]
    simp only [patch]
    omega

private theorem Lacks.write {p : Pool lim} {m : Missed} {mem : ByteArray} {o s : Surface}
    {base : Nat} {d : IRect} (hw : o.w = s.w) (hh : o.h = s.h) (pw : s.w = p.width)
    (ph : s.h = p.height) (cov : Covers (some o) s d) (old : Lacks mem base o m) :
    Lacks mem base s (absorb lim p.width p.height (.clip p.width p.height d) m) := by
  intro ds eq x y k hx hy hk out
  cases m with
  | none => simp [absorb] at eq
  | some prior =>
    have nd : ¬ d.contains ⟨x,y⟩ := fun h => out <| absorb_has eq <|
      .inl ((Area.clip_has d (pw ▸ hx) (ph ▸ hy)).mpr h)
    have np : ¬ ∃ a ∈ prior, a.Has x y := fun h => out (absorb_has eq (.inr h))
    have before := old prior rfl x y k (hw ▸ hx) (hh ▸ hy) hk np
    rw [hw] at before
    rw [before]
    have e1 := rd_argb o (hw ▸ hx) (hh ▸ hy) hk
    rw [hw] at e1
    rw [e1,rd_argb s hx hy hk]
    have same := cov o rfl hw hh x y hx hy nd
    simp only [Surface.chanAt_of_inB (show o.InB x y from ⟨by omega,by omega,by omega,by omega⟩),
      Surface.chanAt_of_inB (show s.InB x y from ⟨by omega,by omega,by omega,by omega⟩),
      Int.toNat_natCast,hw] at same
    unfold PixelFormat.encode
    split
    · rename_i c hc
      refine same c ?_
      match k,hk,hc with
      | 0,_,h => cases h; decide
      | 1,_,h => cases h; decide
      | 2,_,h => cases h; decide
      | 3,_,h => cases h; decide
    · rfl

-- Outside the areas to write, the reserved slot already shows the new image.
private theorem areas_cover {p : Pool lim} {t : History} {mem : ByteArray}
    {shown : Option Surface} {s : Surface} {d : IRect} (coh : Coherent p t mem shown)
    (hw : s.w = p.width) (hh : s.h = p.height) (cov : Covers shown s d) {x y : Nat}
    (hx : x < s.w) (hy : y < s.h) (out : ¬ ∃ a ∈ t.areas p d, a.Has x y) :
    (∃ o, shown = some o ∧ o.Premul ∧ ∀ k, k < 4 → o.chanAt x y k = s.chanAt x y k) ∧
    ∀ k, k < 4 → Buf.rd mem (p.base + (Surface.off s.w x y + k)) =
      Buf.rd (argb s) (Surface.off s.w x y + k) := by
  have hx' := hw ▸ hx
  have hy' := hh ▸ hy
  unfold History.areas at out
  cases e : absorb lim p.width p.height (.clip p.width p.height d)
      (if p.first.busy then t.second else t.first) with
  | none =>
    rw [e] at out
    exact False.elim (out ⟨_,List.mem_singleton_self _,whole_has hx' hy'⟩)
  | some ds =>
    rw [e,Option.getD_some] at out
    have some : (if p.first.busy then t.second else t.first) ≠ none := by
      intro z; rw [z] at e; simp [absorb] at e
    obtain ⟨o,rfl,ow,oh,op,l1,l2⟩ := coh.known (by
      cases b : p.first.busy <;> simp only [b,Bool.false_eq_true,↓reduceIte] at some
      · exact .inl some
      · exact .inr some)
    have ow := ow.trans hw.symm
    have oh := oh.trans hh.symm
    have old : Lacks mem p.base o (if p.first.busy then t.second else t.first) := by
      unfold Pool.base
      split <;> assumption
    refine ⟨⟨o,rfl,op,cov o rfl ow oh x y hx hy fun h => out ?_⟩,fun k hk =>
      Lacks.write ow oh hw hh cov old ds e x y k hx hy hk out⟩
    cases m : (if p.first.busy then t.second else t.first) with
    | none => exact absurd m some
    | some prior =>
      rw [m] at e
      exact absorb_has e (.inl ((Area.clip_has d hx' hy').mpr h))

private theorem checks_agree {p : Pool lim} {t : History} {mem : ByteArray}
    {shown : Option Surface} {s : Surface} {d : IRect} (coh : Coherent p t mem shown)
    (hw : s.w = p.width) (hh : s.h = p.height) (cov : Covers shown s d) :
    (t.areas p d).all (fun a => premulRows s a.x0 a.y0 a.x1 a.y1) = premul s := by
  have inside := (areas_bounded coh.first coh.second d).1
  rw [Bool.eq_iff_iff,List.all_eq_true,premul_iff]
  constructor
  · intro h
    rw [← premul_iff,premul,rows_iff]
    intro x y _ hx _ hy
    by_cases k : ∃ a ∈ t.areas p d, a.Has x y
    · obtain ⟨a,ha,h1,h2,h3,h4⟩ := k
      exact (rows_iff ..).mp (h a ha) x y h1 h2 h3 h4
    · obtain ⟨⟨o,_,op,same⟩,_⟩ := areas_cover coh hw hh cov hx hy k
      rw [at_iff s hx hy]
      intro c hc
      rw [← same c (by omega),← same 3 (by decide)]
      exact op x y c hc
  · intro h a ha
    have ia := inside a ha
    simp only [Area.Inside] at ia
    rw [rows_iff]
    exact fun x y _ _ _ _ => (at_iff s (by omega) (by omega)).mpr fun c hc => h x y c hc

private theorem half_twice (p : Pool lim) : p.size = 4 * p.width * p.height + 4 * p.width * p.height :=
  Nat.two_mul _

/-- The writes of a refresh have the effect of the reference's full copy. -/
private theorem written_eq {p : Pool lim} {t : History} {mem : ByteArray}
    {shown : Option Surface} {s : Surface} {d : IRect} (coh : Coherent p t mem shown)
    (hw : s.w = p.width) (hh : s.h = p.height) (cov : Covers shown s d) :
    written mem (patches s p.base (t.areas p d)) = written mem [⟨p.base,argb s⟩] := by
  have inside := (areas_bounded coh.first coh.second d).1
  rw [← hw,← hh] at inside
  have piece : ∀ q ∈ (t.areas p d).flatMap (Area.pieces s.w), Piece s.w s.h q := by
    intro q hq
    obtain ⟨c,hc,hq⟩ := List.mem_flatMap.mp hq
    exact pieces_ok (inside c hc) hq
  have fit : p.base + 4 * s.w * s.h ≤ mem.size := by
    rw [coh.size,half_twice,hw,hh]
    unfold Pool.base
    split <;> omega
  have ⟨size,frame,image⟩ := write_all s p.base _ mem piece fit
  have room : p.base + (argb s).size ≤ mem.size := by rw [size_argb]; exact fit
  show written mem (patches s p.base (t.areas p d)) =
    (argb s).copySlice 0 mem p.base (argb s).size
  unfold patches
  apply Buf.ext_rd (by rw [size,Buf.size_copySlice _ _ _ _ _ room])
  intro n _
  rw [Buf.rd_copySlice _ _ _ _ _ (by omega) room,size_argb]
  split
  · rename_i inn
    -- Recover the pixel and channel of this byte.
    have pos : 0 < s.w := by
      apply Nat.pos_of_ne_zero
      intro z
      simp only [z,Nat.mul_zero,Nat.zero_mul] at inn
      omega
    obtain ⟨m,em⟩ : ∃ m, m = (n-p.base)/4 := ⟨_,rfl⟩
    obtain ⟨x,ex⟩ : ∃ x, x = m % s.w := ⟨_,rfl⟩
    obtain ⟨y,ey⟩ : ∃ y, y = m / s.w := ⟨_,rfl⟩
    have hx : x < s.w := ex ▸ Nat.mod_lt _ pos
    have hy : y < s.h := ey ▸ (Nat.div_lt_iff_lt_mul pos).mpr (by
      rw [Nat.mul_assoc,Nat.mul_comm s.w] at inn; omega)
    have hm : y * s.w + x = m := by rw [ex,ey,Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hn : n = p.base + (Surface.off s.w x y + (n-p.base)%4) := by
      rw [Surface.off,hm]; omega
    have hk : (n-p.base)%4 < 4 := Nat.mod_lt _ (by decide)
    have goal := image x y ((n-p.base)%4) hx hy hk (by
      by_cases k : ∃ a ∈ t.areas p d, a.Has x y
      · obtain ⟨a,ha,k⟩ := k
        obtain ⟨b,hb,k⟩ := pieces_has (inside a ha) k
        exact .inr ⟨b,List.mem_flatMap.mpr ⟨a,ha,hb⟩,k⟩
      · exact .inl ((areas_cover coh hw hh cov hx hy k).2 _ hk))
    rw [← hn] at goal
    rw [goal,Nat.zero_add]
    congr 1
    omega
  · rename_i out
    exact frame n (by omega)

/-- What a full copy into the reserved slot leaves in the mapping. -/
theorem copied {p : Pool lim} {mem : ByteArray} {s : Surface} (size : mem.size = p.size)
    (hw : s.w = p.width) (hh : s.h = p.height) :
    let m := written mem [⟨p.base,argb s⟩]
    m.size = mem.size ∧
    (∀ n, n < p.base ∨ p.base + 4 * p.width * p.height ≤ n → Buf.rd m n = Buf.rd mem n) ∧
    ∀ n, n < 4 * p.width * p.height → Buf.rd m (p.base + n) = Buf.rd (argb s) n := by
  have fit : p.base + (argb s).size ≤ mem.size := by
    rw [size,half_twice,size_argb,hw,hh]
    unfold Pool.base
    split <;> omega
  have full : (argb s).size = 4 * p.width * p.height := by rw [size_argb,hw,hh]
  show ((argb s).copySlice 0 mem p.base (argb s).size).size = _ ∧ _
  refine ⟨Buf.size_copySlice _ _ _ _ _ fit,fun n h => ?_,fun n h => ?_⟩ <;>
    show Buf.rd ((argb s).copySlice 0 mem p.base (argb s).size) _ = _ <;>
    rw [Buf.rd_copySlice _ _ _ _ _ (by omega) fit,full]
  · exact Buf.ite_neg (by omega)
  · rw [Buf.ite_pos (by omega),Nat.zero_add,Nat.add_sub_cancel_left]

-- Keep the truth of the history across a submission.
private theorem advance_coherent {p next : Pool lim} {t : History} {mem : ByteArray}
    {shown : Option Surface} {s : Surface} {d : IRect} (coh : Coherent p t mem shown)
    (hw : s.w = p.width) (hh : s.h = p.height) (premul : s.Premul) (cov : Covers shown s d)
    (nw : next.width = p.width) (nh : next.height = p.height) :
    Coherent next (t.advance p d) (written mem [⟨p.base,argb s⟩]) (some s) := by
  have ⟨size,frame,image⟩ := copied coh.size hw hh
  have clip := Area.clip_inside p.width p.height d
  have empty : Bounded lim p.width p.height (some []) := by
    intro ds h; cases h; simp
  have current : Lacks (written mem [⟨p.base,argb s⟩]) p.base s (some []) := by
    intro _ _ x y k hx hy hk _
    have := Surface.off_add_le (w := s.w) (h := s.h) (x := x) (n := 1) hx hy
    exact image _ (by rw [← hw,← hh]; omega)
  have other : ∀ (m : Missed) base,
      (base + 4 * p.width * p.height ≤ p.base ∨ p.base + 4 * p.width * p.height ≤ base) →
      (m ≠ none → ∃ o, shown = some o ∧ o.w = p.width ∧ o.h = p.height ∧ Lacks mem base o m) →
      Lacks (written mem [⟨p.base,argb s⟩]) base s
        (absorb lim p.width p.height (.clip p.width p.height d) m) := by
    intro m base apart old ds eq x y k hx hy hk out
    have := Surface.off_add_le (w := s.w) (h := s.h) (x := x) (n := 1) hx hy
    rw [frame _ (by rw [hw,hh] at this; rw [hw]; omega)]
    obtain ⟨o,rfl,ow,oh,l⟩ := old (by rintro rfl; simp [absorb] at eq)
    exact Lacks.write (ow.trans hw.symm) (oh.trans hh.symm) hw hh cov l ds eq x y k hx hy hk out
  have psize : next.size = p.size := by unfold Pool.size; rw [nw,nh]
  cases b : p.first.busy
  · have zero : p.base = 0 := by simp [Pool.base,b]
    refine ⟨size.trans (coh.size.trans psize.symm),?_,?_,fun _ => ⟨s,rfl,hw.trans nw.symm,
      hh.trans nh.symm,premul,?_,?_⟩⟩ <;>
      simp only [History.advance,b,Bool.false_eq_true,↓reduceIte,nw,nh]
    · exact empty
    · exact absorb_bounded clip coh.second
    · exact zero ▸ current
    · refine other _ _ (.inr (by omega)) fun h => ?_
      obtain ⟨o,a,b,c,_,_,l⟩ := coh.known (.inr h)
      exact ⟨o,a,b,c,l⟩
  · have half : p.base = 4 * p.width * p.height := by simp [Pool.base,b]
    refine ⟨size.trans (coh.size.trans psize.symm),?_,?_,fun _ => ⟨s,rfl,hw.trans nw.symm,
      hh.trans nh.symm,premul,?_,?_⟩⟩ <;>
      simp only [History.advance,b,↓reduceIte,nw,nh]
    · exact absorb_bounded clip coh.first
    · exact empty
    · refine other _ _ (.inl (by omega)) fun h => ?_
      obtain ⟨o,a,b,c,_,l,_⟩ := coh.known (.inl h)
      exact ⟨o,a,b,c,l⟩
    · exact half ▸ current

private theorem damagePacket_ok (lim : Limits) (e : Endian) (surface : Handle "wl_surface")
    (opcode : UInt16) (whole : ByteArray) (a : Area) :
    let b := damagePacket lim e surface opcode whole a
    b.size = whole.size ∧ (b = whole ∨
      Arguments.encode lim e ⟨surface.id,opcode,[.int,.int,.int,.int]⟩
        [.int (signed a.x0),.int (signed a.y0),.int (signed (a.x1-a.x0)),
          .int (signed (a.y1-a.y0))] = .ok b) := by
  unfold damagePacket
  split
  · split
    · rename_i h e
      exact ⟨e,.inr (by assumption)⟩
    · exact ⟨rfl,.inl rfl⟩
  · exact ⟨rfl,.inl rfl⟩

/-- A partial submission matches the reference: the same outcome, the same
reservation, the same attach and commit requests, and the same mapping. Its
damage request has the same length and names either the whole buffer or `sent`. -/
def Agrees (e : Endian) (surface : Handle "wl_surface") (mem : ByteArray) (sent : Area) :
    Result (Pool lim × Upload) → Result (Refresh lim) → Prop
  | .error a,.error b => a = b
  | .ok (next,u),.ok q => q.pool = next ∧
      q.upload = {u with bytes := .empty,damage := q.upload.damage} ∧
      q.upload.damage.size = u.damage.size ∧
      (q.upload.damage = u.damage ∨ ∃ opcode, Arguments.encode lim e
        ⟨surface.id,opcode,[.int,.int,.int,.int]⟩ [.int sent.x0.toUInt32.toInt32,
          .int sent.y0.toUInt32.toInt32,.int (sent.x1-sent.x0).toUInt32.toInt32,
          .int (sent.y1-sent.y0).toUInt32.toInt32] = .ok q.upload.damage) ∧
      written mem q.patches = written mem [⟨u.offset,u.bytes⟩]
  | _,_ => False

/-- P-1. The partial path and the full copy are interchangeable. -/
theorem refresh_agrees {p : Pool lim} {t : History} {mem : ByteArray} {shown : Option Surface}
    {s : Surface} {d : IRect} (coh : Coherent p t mem shown) (cov : Covers shown s d)
    (r : Registry.State lim) (surface : Handle "wl_surface") :
    Agrees r.endian surface mem (t.sent p d) (p.submit r surface s)
      (p.refresh t r surface s d) := by
  unfold Pool.submit Pool.refresh
  cases e : p.reserve r surface s with
  | error => rfl
  | ok v =>
    obtain ⟨next,u,opcode⟩ := v
    obtain ⟨hw,hh,offset,em,_⟩ := reserve_ok e
    simp only [bind,Except.bind,checks_agree coh hw hh cov]
    cases premul s with
    | false => rfl
    | true =>
      have pk := damagePacket_ok lim r.endian surface opcode u.damage (t.sent p d)
      refine ⟨rfl,?_,pk.1,pk.2.imp id fun h => ⟨opcode,h⟩,?_⟩
      · cases u; cases em; rfl
      · show written mem (patches s u.offset _) = written mem [⟨u.offset,argb s⟩]
        rw [offset]
        exact written_eq coh hw hh cov

/-- Facts about an accepted partial submission. The reserved slot was idle. -/
theorem refresh_ok {p : Pool lim} {t : History} {mem : ByteArray} {shown : Option Surface}
    {s : Surface} {d : IRect} (coh : Coherent p t mem shown) (cov : Covers shown s d)
    {r : Registry.State lim} {surface : Handle "wl_surface"} {q : Refresh lim}
    (ok : p.refresh t r surface s d = .ok q) :
    s.w = p.width ∧ s.h = p.height ∧ q.pool.width = p.width ∧ q.pool.height = p.height ∧
    (if p.first.busy then p.second.busy = false ∧
        q.pool = {p with second := {p.second with busy := true}}
      else q.pool = {p with first := {p.first with busy := true}}) ∧
    q.patches = patches s p.base (t.areas p d) ∧
    written mem q.patches = written mem [⟨p.base,argb s⟩] ∧
    Coherent q.pool q.history (written mem q.patches) (some s) := by
  unfold Pool.refresh at ok
  cases e : p.reserve r surface s with
  | error => rw [e] at ok; contradiction
  | ok v =>
    obtain ⟨next,u,opcode⟩ := v
    obtain ⟨hw,hh,offset,_,nw,nh,slot⟩ := reserve_ok e
    rw [e] at ok
    simp only [bind,Except.bind,checks_agree coh hw hh cov] at ok
    cases c : premul s with
    | false => rw [c] at ok; contradiction
    | true =>
      rw [c] at ok
      cases ok
      have same := written_eq coh hw hh cov
      refine ⟨hw,hh,nw,nh,?_,by rw [offset],by rw [offset]; exact same,?_⟩
      · revert slot
        cases p.first.busy
        · exact fun h => h.2
        · exact fun h => ⟨h.1,h.2.2⟩
      · rw [offset,same]
        exact advance_coherent coh hw hh ((premul_iff s).mp c) cov nw nh

/-- Reported damage lies in the buffer and covers all changed pixels. With
an unknown history it is the entire buffer. -/
theorem sent_covers {p : Pool lim} {t : History} {shown : Option Surface}
    {s : Surface} {d : IRect} (cov : Covers shown s d)
    (hw : s.w = p.width) (hh : s.h = p.height) :
    (t.sent p d).Inside p.width p.height ∧ Covers shown s (t.sent p d).rect := by
  constructor
  · unfold History.sent
    split
    · simp [Area.Inside]
    dsimp only
    split <;> exact Area.clip_inside ..
  · intro o eq ow oh x y hx hy out k hk
    have out : ¬ (t.sent p d).Has x y := by
      intro h
      apply out
      simp only [Area.Has] at h
      simp only [Area.rect,GRect.contains]
      omega
    refine cov o eq ow oh x y hx hy (fun h => out ?_) k hk
    have h := (Area.clip_has d (hw ▸ hx) (hh ▸ hy)).mpr h
    unfold History.sent
    split
    · exact whole_has (hw ▸ hx) (hh ▸ hy)
    · dsimp only
      rw [not_empty h]
      exact h

/-- Any accepted release only marks one slot idle. -/
theorem release_ok {p q : Pool lim} {r : Registry.State lim} {f : Frame}
    (ok : p.release r f = .ok q) :
    (p.first.busy = true ∧ q = {p with first := {p.first with busy := false}}) ∨
    (p.second.busy = true ∧ q = {p with second := {p.second with busy := false}}) := by
  unfold Pool.release at ok
  cases c : f.objectId == p.first.handle.id <;>
    simp only [c,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw,
      Bool.false_eq_true,↓reduceIte] at ok <;>
    split at ok <;> try contradiction
  all_goals
    rename_i live
    simp only [Bool.or_eq_true,not_or,Bool.not_eq_true',Bool.not_eq_false] at live
    split at ok <;> try contradiction
    cases ok
  · exact .inr ⟨live.2,rfl⟩
  · exact .inl ⟨live.2,rfl⟩

/-- An accepted partial submission from any history within the bounds, without a word about the pixels. The
pool keeps its size, the remembered damage stays within the bounds, and the writes copy at most one image. -/
theorem refresh_bounded {p : Pool lim} {t : History} {s : Surface} {d : IRect}
    (a : Bounded lim p.width p.height t.first) (b : Bounded lim p.width p.height t.second)
    {r : Registry.State lim} {surface : Handle "wl_surface"} {q : Refresh lim}
    (ok : p.refresh t r surface s d = .ok q) :
    s.w = p.width ∧ s.h = p.height ∧ q.pool.width = p.width ∧ q.pool.height = p.height ∧
    Bounded lim p.width p.height q.history.first ∧ Bounded lim p.width p.height q.history.second ∧
    (q.patches.map (·.bytes.size)).sum ≤ 4 * p.width * p.height ∧
    q.patches.length ≤ max 1 (areaCap lim) * p.height := by
  simp only [Pool.refresh,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i v made
  obtain ⟨hw,hh,offset,_,nw,nh,_⟩ := reserve_ok made
  split at ok <;> try contradiction
  cases ok
  have writes := patches_bounded hw hh a b d
  have clip := Area.clip_inside p.width p.height d
  have empty : Bounded lim p.width p.height (some []) := by intro ds h; cases h; simp
  refine ⟨hw,hh,nw,nh,?_,?_,by rw [offset]; exact writes.1,by rw [offset]; exact writes.2.1⟩
  · unfold History.advance
    dsimp only
    split
    · exact absorb_bounded clip a
    · exact empty
  · unfold History.advance
    dsimp only
    split
    · exact empty
    · exact absorb_bounded clip b

end LeanGtk.Wayland.Shm
