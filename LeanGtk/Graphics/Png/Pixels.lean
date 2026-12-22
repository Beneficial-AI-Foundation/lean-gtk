import LeanGtk.Graphics.Image

/-!
# PNG scanline reconstruction (Plan.md §3.5, §3.7, S-3, S-4, S-7, task 2.12b2)

The input here is already inflated. Both size computation and reconstruction walk the same
pass geometry. Filters operate on bytes before unpacking. A colour key is compared in the
original sample depth, then channels are scaled to eight bits and premultiplied once.
Only the previous and current row of each pass are needed alongside the input and output.
-/

namespace LeanGtk.Png.Pixels

/-- IHDR fields and raw PLTE and tRNS payloads. Empty byte arrays denote absent chunks. -/
structure Format where
  width : Nat
  height : Nat
  colorType : Nat
  bitDepth : Nat
  interlaced : Bool := false
  palette : ByteArray := .empty
  transparency : ByteArray := .empty

private def malformed (offset : Nat) (msg : String) : Error :=
  .malformed "png scanlines" offset msg

private def word (b : ByteArray) (i : Nat) : Nat :=
  (Buf.rd b i).toNat * 256 + (Buf.rd b (i + 1)).toNat

private def validFormat (f : Format) : Bool :=
  let d := f.bitDepth
  let deep := d == 8 || d == 16
  let indexed := d == 1 || d == 2 || d == 4 || d == 8
  let p := f.palette.size
  let t := f.transparency
  let key := fun i => word t i < 2 ^ d
  p % 3 == 0 && p ≤ 768 &&
    match f.colorType with
    | 0 => (indexed || d == 16) && p == 0 &&
        (t.size == 0 || (t.size == 2 && key 0))
    | 2 => deep && (t.size == 0 || (t.size == 6 && key 0 && key 2 && key 4))
    | 3 => indexed && p > 0 && p / 3 ≤ 2 ^ d && t.size ≤ p / 3
    | 4 => deep && p == 0 && t.size == 0
    | 6 => deep && t.size == 0
    | _ => false

private def channels : Nat → Nat
  | 2 => 3
  | 4 => 2
  | 6 => 4
  | _ => 1

private structure Pass where
  x : Nat
  y : Nat
  dx : Nat
  dy : Nat

private def passes (adam7 : Bool) : List Pass :=
  if adam7 then
    [⟨0,0,8,8⟩, ⟨4,0,8,8⟩, ⟨0,4,4,8⟩, ⟨2,0,4,4⟩, ⟨0,2,2,4⟩, ⟨1,0,2,2⟩, ⟨0,1,1,2⟩]
  else [⟨0,0,1,1⟩]

private def Pass.cols (p : Pass) (f : Format) : Nat :=
  (f.width - p.x + (p.dx - 1)) / p.dx

private def Pass.rows (p : Pass) (f : Format) : Nat :=
  if p.cols f == 0 then 0 else (f.height - p.y + (p.dy - 1)) / p.dy

private def Pass.rowBytes (p : Pass) (f : Format) : Nat :=
  (p.cols f * (channels f.colorType * f.bitDepth) + 7) / 8

/-- Exact byte limit for inflation, including one filter byte per nonempty pass row.
Both image and surface limits are checked before any scanline or pixel allocation. -/
def expectedSize (lim : Limits) (f : Format) : Result Nat := do
  if f.width == 0 || f.height == 0 || f.width ≥ 2^31 || f.height ≥ 2^31 then
    throw (malformed 0 "invalid dimensions")
  lim.check .imageSide (max f.width f.height)
  lim.check .side (max f.width f.height)
  if !validFormat f then throw (malformed 0 "invalid colour type, depth, palette or transparency")
  return (passes f.interlaced).foldl (fun n p => n + p.rows f * (1 + p.rowBytes f)) 0

private def paeth (a b c : UInt8) : UInt8 :=
  let da : Int := b.toNat - (c.toNat : Int)
  let db : Int := a.toNat - (c.toNat : Int)
  let dc := (da + db).natAbs
  if da.natAbs ≤ db.natAbs && da.natAbs ≤ dc then a
  else if db.natAbs ≤ dc then b else c

/-- Reconstruct one PNG scanline from its filter byte, encoded data and previous row. -/
def unfilter (data prev : ByteArray) (offset len stride : Nat) : Result ByteArray := do
  let mode := Buf.rd data offset
  if mode > 4 then throw (malformed offset "unknown filter")
  if mode == 0 then return data.extract (offset + 1) (offset + 1 + len)
  return Fold.range 0 len (ByteArray.emptyWithCapacity len) fun row i =>
    let left := if i < stride then 0 else Buf.rd row (i - stride)
    let above := Buf.rd prev i
    let upperLeft := if i < stride then 0 else Buf.rd prev (i - stride)
    let pred := match mode.toNat with
      | 1 => left
      | 2 => above
      | 3 => ((left.toNat + above.toNat) / 2).toUInt8
      | _ => paeth left above upperLeft
    row.push (Buf.rd data (offset + 1 + i) + pred)

end LeanGtk.Png.Pixels

/-!
# Table-driven PNG scanlines (Plan.md §3.7, §4.12 P-1, §8.4)

Select the predictor once per row. Average uses a 511-byte table indexed
by the neighbour sum. Paeth uses a second 1021-byte table for distances
from the prediction, with zero at index 510. Distances above 255 can tie
neither of the first two candidates except at the saturated endpoint,
where PNG already prefers the earlier candidate.

The input contract and errors are those of `Png.Pixels.unfilter`. The
local selector below installs the measured path for reconstruction.
-/

namespace LeanGtk.Png.FastFilters

private def averages : ByteArray :=
  Buf.build 511 fun n => (n / 2).toUInt8

private def distances : ByteArray :=
  Buf.build 1021 fun n => (min 255 (n - 510 + (510 - n))).toUInt8

@[inline] private def average (a b : UInt8) : UInt8 :=
  Buf.rd averages (a.toNat + b.toNat)

@[inline] private def paeth (a b c : UInt8) : UInt8 :=
  let da := Buf.rd distances (510 + b.toNat - c.toNat)
  let db := Buf.rd distances (510 + a.toNat - c.toNat)
  let dc := Buf.rd distances (510 + a.toNat + b.toNat - 2*c.toNat)
  if da ≤ db && da ≤ dc then a else if db ≤ dc then b else c

private theorem average_eq (a b : UInt8) : average a b = ((a.toNat+b.toNat)/2).toUInt8 :=
  (Buf.build_spec 511 _).2 _ (by have := a.toNat_lt; have := b.toNat_lt; omega)

private theorem distance_eq (n : Nat) (h : n ≤ 1020) :
    (Buf.rd distances n).toNat = min 255 (n - 510 + (510 - n)) := by
  unfold distances
  rw [(Buf.build_spec _ _).2 _ (by omega)]
  simp only [Nat.toUInt8, UInt8.toNat_ofNat']
  omega

private def scalar (a b c : UInt8) : UInt8 :=
  let da : Int := b.toNat - (c.toNat : Int)
  let db : Int := a.toNat - (c.toNat : Int)
  let dc := (da + db).natAbs
  if da.natAbs ≤ db.natAbs && da.natAbs ≤ dc then a
  else if db.natAbs ≤ dc then b else c

private theorem paeth_eq (a b c : UInt8) : paeth a b c = scalar a b c := by
  have := a.toNat_lt
  have := b.toNat_lt
  have := c.toNat_lt
  simp only [paeth, scalar, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]
  rw [distance_eq _ (by omega), distance_eq _ (by omega), distance_eq _ (by omega)]
  congr 1
  · apply propext; omega
  · congr 1; apply propext; omega

private abbrev Row := ByteArray → ByteArray → Nat → Nat → Nat → ByteArray

@[inline] private def reconstruct (predict : UInt8 → UInt8 → UInt8 → UInt8)
    (data prev : ByteArray) (offset len stride : Nat) : ByteArray :=
  Fold.range 0 len (ByteArray.emptyWithCapacity len) fun row i =>
    let left := if i < stride then 0 else Buf.rd row (i-stride)
    let above := Buf.rd prev i
    let upperLeft := if i < stride then 0 else Buf.rd prev (i-stride)
    row.push (Buf.rd data (offset+1+i) + predict left above upperLeft)

private def rows : Array Row := #[
  fun data _ offset len _ => data.extract (offset+1) (offset+1+len),
  fun d p o n s => reconstruct (fun a _ _ => a) d p o n s,
  fun d p o n s => reconstruct (fun _ b _ => b) d p o n s,
  fun d p o n s => reconstruct (fun a b _ => average a b) d p o n s,
  fun d p o n s => reconstruct paeth d p o n s]

private def select (mode : UInt8) (data prev : ByteArray) (offset len stride : Nat) :
    Result ByteArray :=
  if h : mode.toNat < rows.size then
    .ok (rows[mode.toNat] data prev offset len stride)
  else .error (.malformed "png scanlines" offset "unknown filter")

/-- Decode a filtered row using one table dispatch and byte lookup predictors. -/
def unfilter (data prev : ByteArray) (offset len stride : Nat) : Result ByteArray :=
  select (Buf.rd data offset) data prev offset len stride

-- Parameterize the reference by its tag to compare a whole row at once.
-- Substituting the actual byte gives the production definition by reduction.
private def reference (mode : UInt8) (data prev : ByteArray) (offset len stride : Nat) :
    Result ByteArray := do
  if mode > 4 then throw (.malformed "png scanlines" offset "unknown filter")
  if mode == 0 then return data.extract (offset+1) (offset+1+len)
  return reconstruct (fun left above upperLeft => match mode.toNat with
    | 1 => left
    | 2 => above
    | 3 => ((left.toNat + above.toNat) / 2).toUInt8
    | _ => scalar left above upperLeft) data prev offset len stride

private theorem select_eq (mode : UInt8) (data prev : ByteArray) (offset len stride : Nat) :
    select mode data prev offset len stride = reference mode data prev offset len stride := by
  by_cases high : mode > 4
  · have h : ¬ mode.toNat < rows.size := by
      have hm : 4 < mode.toNat := UInt8.lt_iff_toNat_lt.mp high
      change ¬ mode.toNat < 5
      omega
    rw [select, dite_eq_right h, reference, ite_eq_left high]
    rfl
  have low : ¬ 4 < mode.toNat := fun h => high (UInt8.lt_iff_toNat_lt.mpr h)
  have tags : mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4 := by
    simp only [← UInt8.toNat_inj, UInt8.reduceToNat]
    omega
  rcases tags with rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · have eq : average = fun a b => ((a.toNat + b.toNat) / 2).toUInt8 :=
      funext fun a => funext (average_eq a)
    change Except.ok (reconstruct (fun a b _ => average a b) data prev offset len stride) = _
    rw [eq]
    rfl
  · have eq : paeth = scalar := funext fun a => funext fun b => funext (paeth_eq a b)
    change Except.ok (reconstruct paeth data prev offset len stride) = _
    rw [eq]
    rfl

/-- All rows agree with the PNG decoder, including short buffers and unknown tags. -/
theorem unfilter_eq : unfilter = Pixels.unfilter := by
  funext data prev offset len stride
  rw [unfilter, select_eq]
  rfl

end LeanGtk.Png.FastFilters

namespace LeanGtk.Png.Pixels
@[local csimp] private theorem fastRows : unfilter = LeanGtk.Png.FastFilters.unfilter := LeanGtk.Png.FastFilters.unfilter_eq.symm

private def sample (row : ByteArray) (depth i : Nat) : Nat :=
  if depth == 16 then word row (2 * i)
  else if depth == 8 then (Buf.rd row i).toNat
  else
    let bit := i * depth
    let shift := 8 - depth - bit % 8
    ((Buf.rd row (bit / 8)).toNat >>> shift) % (2 ^ depth)

private def pixel (f : Format) (row : ByteArray) (offset x : Nat) : Result Rgba := do
  let d := f.bitDepth
  let t := f.transparency
  let get := fun k => sample row d (x * channels f.colorType + k)
  let scale := fun (v : Nat) =>
    if d == 8 then v.toUInt8 else ((v * 255 + (2^d - 1) / 2) / (2^d - 1)).toUInt8
  let color : Straight ← match f.colorType with
    | 0 =>
      let v := scale (get 0)
      pure ⟨v, v, v, if t.size > 0 && get 0 == word t 0 then 0 else 255⟩
    | 2 =>
      let clear := t.size > 0 && get 0 == word t 0 && get 1 == word t 2 && get 2 == word t 4
      pure ⟨scale (get 0), scale (get 1), scale (get 2), if clear then 0 else 255⟩
    | 3 => do
      let idx := get 0
      let i := 3 * idx
      if i ≥ f.palette.size then throw (malformed (offset + x*d/8) "palette index out of range")
      pure ⟨Buf.rd f.palette i, Buf.rd f.palette (i+1), Buf.rd f.palette (i+2),
        if idx < t.size then Buf.rd t idx else 255⟩
    | 4 =>
      let v := scale (get 0)
      pure ⟨v, v, v, scale (get 1)⟩
    | _ => pure ⟨scale (get 0), scale (get 1), scale (get 2), scale (get 3)⟩
  return Rgba.ofStraight color

private def reconstruct (lim : Limits) (f : Format) (data : ByteArray) : Result Surface := do
  let mut s ← Surface.new lim f.width f.height
  let mut offset := 0
  let stride := (channels f.colorType * f.bitDepth + 7) / 8
  for p in passes f.interlaced do
    let mut prev := ByteArray.empty
    let len := p.rowBytes f
    for y in [:p.rows f] do
      let row ← unfilter data prev offset len stride
      for x in [:p.cols f] do
        let c ← pixel f row (offset + 1) x
        s := s.set (p.x + x * p.dx : Nat) (p.y + y * p.dy : Nat) c
      prev := row
      offset := offset + 1 + len
  return s

/-- Test for the encoder's row format. The caller checks the exact byte length first. -/
def plainRows (w h : Nat) (data : ByteArray) : Bool :=
  Fold.range 0 h true fun ok y => ok && Buf.rd data (y * (1 + 4*w)) == 0

/-- A straight RGBA8 pixel in an unfiltered, noninterlaced PNG, converted to surface colour. -/
def plainPixel (w : Nat) (data : ByteArray) (x y : Nat) : Rgba :=
  let channel := fun k => Buf.rd data (y * (1 + 4*w) + (1 + 4*x + k))
  Rgba.ofStraight ⟨channel 0, channel 1, channel 2, channel 3⟩

/-- Decode an exact inflated PNG stream into a bounded premultiplied RGBA8 surface.
The unfiltered RGBA8 case reads straight from the stream without intermediate rows. -/
def decode (lim : Limits) (f : Format) (data : ByteArray) : Result Surface := do
  let n ← expectedSize lim f
  if data.size != n then throw (malformed (min n data.size) "incorrect scanline length")
  if f.colorType == 6 && f.bitDepth == 8 && !f.interlaced && plainRows f.width f.height data then
    return Image.ofFn f.width f.height (plainPixel f.width data)
  reconstruct lim f data

/-- The format emitted by the PNG encoder. -/
def rgba8 (w h : Nat) : Format :=
  { width := w, height := h, colorType := 6, bitDepth := 8 }

/-- Exact inflation bound in the encoder's format. -/
theorem expectedSize_rgba8 (lim : Limits) (w h : Nat)
    (hw : 0 < w) (hh : 0 < h) (hw' : w < 2^31) (hh' : h < 2^31)
    (hi : max w h ≤ lim.imageSide) (hs : max w h ≤ lim.side) :
    expectedSize lim (rgba8 w h) = .ok (h * (1 + 4 * w)) := by
  have hf : validFormat (rgba8 w h) = true := rfl
  have hc : Pass.cols ⟨0,0,1,1⟩ (rgba8 w h) = w := by simp [Pass.cols, rgba8]
  have hr : Pass.rows ⟨0,0,1,1⟩ (rgba8 w h) = h := by
    simp [Pass.rows, Nat.ne_of_gt hw, rgba8, Pass.cols]
  have hb : Pass.rowBytes ⟨0,0,1,1⟩ (rgba8 w h) = 4*w := by
    rw [Pass.rowBytes, hc]
    change (w * 32 + 7) / 8 = _
    omega
  have hp : passes (rgba8 w h).interlaced = [⟨0,0,1,1⟩] := rfl
  have hwi : (rgba8 w h).width = w := rfl
  have hhi : (rgba8 w h).height = h := rfl
  simp [expectedSize, hwi, hhi, Nat.ne_of_gt hw, Nat.ne_of_gt hh, Nat.not_le.mpr hw',
    Nat.not_le.mpr hh', (Limits.check_eq_ok_iff _ .side _).mpr hs,
    (Limits.check_eq_ok_iff _ .imageSide _).mpr hi, hf, hp, hr, hb]
  rfl

/-- When every row begins with filter zero, reconstruction reads the RGBA8 pixels directly. -/
theorem decode_plain (lim : Limits) (w h : Nat) (data : ByteArray)
    (hs : expectedSize lim (rgba8 w h) = .ok data.size)
    (hz : ∀ y, y < h → Buf.rd data (y * (1 + 4*w)) = 0) :
    decode lim (rgba8 w h) data = .ok (Image.ofFn w h (plainPixel w data)) := by
  have hp : plainRows w h data = true := by
    exact Fold.range_induction (β := Bool) (fun _ ok => ok = true) (Nat.zero_le h) true
      (fun ok y => ok && Buf.rd data (y * (1 + 4*w)) == 0) rfl
      (by intro i acc _ hi ha; simp [ha, hz i hi])
  unfold decode
  rw [hs]
  simp [rgba8, hp, Bind.bind, Except.bind, pure, Except.pure]

end LeanGtk.Png.Pixels
