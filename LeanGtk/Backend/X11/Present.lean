import LeanGtk.Backend.X11.Wire.GraphicsRequest
import LeanGtk.App.Frame

/-! # Chunked X11 presentation (Plan.md §4.10 B-8, §4.3 R-10)

Send full bands of rows when possible. If even one scanline will not fit,
cut that scanline into contiguous spans. Both paths consume the same packed
byte stream. Each packet is a ZPixmap request for one 32-bpp tile.
-/

namespace LeanGtk.X11.Present
open Wire

/-- Negotiated wire and image formats, destination and copy GC. -/
structure Target where
  caps : Request.Caps
  drawable : UInt32
  gc : UInt32
  depth : UInt8
  format : PixelFormat

/-- Use the visual and byte order selected at setup, with the current request limits. -/
def Target.ofChoice (c : Setup.Choice) (caps : Request.Caps) (drawable gc : UInt32) : Target :=
  ⟨caps, drawable, gc, c.format.depth, c.pixels⟩

/-- The fixed fields and header cost six words, seven with BIG-REQUESTS.
The local display limit applies to the whole encoded packet. -/
def capacity (lim : Limits) (caps : Request.Caps) : Nat :=
  let words := lim.displayReply / 4
  max (min words caps.standard.toNat - 6) (min words caps.extended - 7)

/-- A single integral rectangular tile and its serialized packet. -/
structure Chunk where
  width : UInt16
  height : UInt16
  x : Int16
  y : Int16
  pixels : ByteArray
  packet : ByteArray

/-- The typed operation for this packet. -/
def Chunk.request (c : Chunk) (t : Target) : GraphicsRequest :=
  .putImage 2 t.drawable t.gc c.width c.height c.x c.y 0 t.depth c.pixels

/-- Number of pixels transferred by this tile. -/
def Chunk.count (c : Chunk) : Nat := c.width.toNat * c.height.toNat

/-- Placement is measured from the next pixel of the native rectangle.
A tile is a single in-row span or a band of complete scanlines. -/
def Chunk.Placed (c : Chunk) (op : PresentOp) (i : Nat) : Prop :=
  let w := op.rect.width.toNat
  let col := i % w
  let row := i / w
  c.x.toInt = op.rect.x0 + col ∧ c.y.toInt = op.rect.y0 + row ∧
  col + c.width.toNat ≤ w ∧ row + c.height.toNat ≤ op.rect.height.toNat ∧
  (c.height.toNat = 1 ∨ (col = 0 ∧ c.width.toNat = w))

private instance (c : Chunk) (op : PresentOp) (i : Nat) : Decidable (c.Placed op i) := by
  unfold Chunk.Placed
  infer_instance

/-- Each packet appends exactly the next rectangular interval of source pixels.
The index counts covered pixels, starting at the native rectangle's top left. -/
inductive Covers (lim : Limits) (t : Target) (op : PresentOp) : Array Chunk → Nat → Prop
  | empty : Covers lim t op #[] 0
  | push {cs : Array Chunk} {i : Nat} {c : Chunk}
      (prev : Covers lim t op cs i)
      (pos : c.Placed op i)
      (progress : 0 < c.count)
      (slice : c.pixels = op.bytes.extract (4*i) (4*(i+c.count)))
      (wire : (c.request t).encode lim t.caps = .ok c.packet) :
      Covers lim t op (cs.push c) (i+c.count)

/-- Pixel count of the native blit. -/
def area (op : PresentOp) : Nat := op.rect.width.toNat * op.rect.height.toNat

private def loop (lim : Limits) (t : Target) (op : PresentOp) (cap i : Nat)
    (cs : Array Chunk) (inv : Covers lim t op cs i) :
    Result { out : Array Chunk // Covers lim t op out (area op) } :=
  if done : i = area op then .ok ⟨cs, done ▸ inv⟩
  else
    let w := op.rect.width.toNat
    let col := i % w
    let row := i / w
    let tw := min 65535 (min cap (w - col))
    let th := if tw = w then min 65535 (min (cap / w) (op.rect.height.toNat - row)) else 1
    let x := op.rect.x0 + col
    let y := op.rect.y0 + row
    let bytes := op.bytes.extract (4*i) (4*(i + tw*th))
    let c : Chunk := ⟨tw.toUInt16, th.toUInt16, x.toInt16, y.toInt16, bytes, {}⟩
    if ok : c.Placed op i ∧ 0 < c.count ∧ c.count = tw*th ∧ i+c.count ≤ area op then
      match enc : (c.request t).encode lim t.caps with
      | .error e => .error e
      | .ok packet =>
        let out := { c with packet }
        have step : Covers lim t op (cs.push out) (i+c.count) := by
          refine Covers.push (c := out) inv ok.1 ok.2.1 ?_ enc
          change bytes = op.bytes.extract (4*i) (4*(i+c.count))
          rw [ok.2.2.1]
        loop lim t op cap (i+c.count) (cs.push out) step
    else .error (.invalidArgument "X11 PutImage tile outside wire range")
termination_by area op - i
decreasing_by
  have hp := ok.2.1
  have hl := ok.2.2.2
  change area op - (i+c.count) < area op - i
  clear ok
  omega

/-- Valid input for packed 32-bit X11 transfers. -/
def Compatible (t : Target) (op : PresentOp) : Prop :=
  op.format = t.format ∧
  ((t.depth = 24 ∧ (t.format = .bgrx ∨ t.format = .xrgb)) ∨
   (t.depth = 32 ∧ (t.format = .bgra ∨ t.format = .argb))) ∧
  op.bytes.size = 4 * area op

private instance (t : Target) (op : PresentOp) : Decidable (Compatible t op) := by
  unfold Compatible
  infer_instance

/-- Encode one native upload in order, rejecting incompatible buffers, impossible
limits and origins outside the signed wire range before returning any packets. -/
def encode (lim : Limits) (t : Target) (op : PresentOp) : Result (Array Chunk) :=
  if Compatible t op then
    match loop lim t op (capacity lim t.caps) 0 #[] .empty with
    | .error e => .error e
    | .ok cs => .ok cs.val
  else .error (.invalidArgument "incompatible X11 native upload")

/-- Convert the current frame's clipped damage into ordered wire chunks. -/
def damage (lim : Limits) (t : Target) (s : Surface) (delta : Damage) : Result (Array Chunk) :=
  let r := Presentation.uploadRect s delta
  if r.IsEmpty then .ok #[] else encode lim t ⟨r,t.format,Surface.rectBytes t.format s r⟩

/-- Encoding establishes complete ordered coverage. -/
theorem encode_covers (lim : Limits) (t : Target) (op : PresentOp) (cs : Array Chunk)
    (h : encode lim t op = .ok cs) : Compatible t op ∧ Covers lim t op cs (area op) := by
  unfold encode at h
  split at h
  · split at h
    · contradiction
    · rename_i out _
      cases h
      exact ⟨by assumption, out.property⟩
  · contradiction

/-- Concatenated unframed payloads, used to state byte conservation. -/
def collect (cs : Array Chunk) : ByteArray := cs.foldl (fun b c => b ++ c.pixels) {}

/-- Every covered prefix reconstructs the corresponding source prefix. -/
theorem Covers.collect_eq {lim : Limits} {t : Target} {op : PresentOp} {cs : Array Chunk}
    {i : Nat} (h : Covers lim t op cs i) : collect cs = op.bytes.extract 0 (4*i) := by
  induction h with
  | empty => simp [collect]
  | @push cs i c prev pos progress slice wire ih =>
    unfold collect at ih ⊢
    rw [Array.foldl_push, ih, slice, ByteArray.extract_append_extract,
      Nat.min_eq_left (Nat.zero_le _), Nat.max_eq_right (by omega)]

/-- Each packet decodes to the expected ZPixmap with its original payload. -/
theorem Covers.decode {lim : Limits} {t : Target} {op : PresentOp} {cs : Array Chunk}
    {i : Nat} (h : Covers lim t op cs i) (c : Chunk) (hc : c ∈ cs) :
    GraphicsRequest.decode lim t.caps c.packet = .ok (c.request t) := by
  induction h with
  | empty => simp at hc
  | push _ _ _ _ wire ih =>
    rcases Array.mem_push.mp hc with h | rfl
    · exact ih h
    · exact GraphicsRequest.decode_encode _ _ _ _ wire

/-- Each transmitted tile starts at the destination offset of its own
source interval, even if a scanline was split between packets. -/
theorem Covers.offset {lim : Limits} {t : Target} {op : PresentOp} {cs : Array Chunk}
    {n : Nat} (h : Covers lim t op cs n) (c : Chunk) (hc : c ∈ cs) :
    ∃ i, i + c.count ≤ n ∧ 0 < c.count ∧ c.Placed op i ∧
      c.pixels = op.bytes.extract (4*i) (4*(i+c.count)) := by
  induction h with
  | empty => simp at hc
  | @push prev i last _ pos progress slice _ ih =>
    rcases Array.mem_push.mp hc with old | rfl
    · obtain ⟨j,le,rest⟩ := ih old
      exact ⟨j,Nat.le_trans le (Nat.le_add_right ..),rest⟩
    · exact ⟨i,Nat.le_refl _,progress,pos,slice⟩

end LeanGtk.X11.Present
