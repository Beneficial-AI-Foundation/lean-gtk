import LeanGtk.Graphics.Png.Chunks
import LeanGtk.Core.Bytes.Lemmas

/-!
# PNG framing round trips (Plan.md §3.4, §7 phase 2, §9)

Reading a chunk between arbitrary byte strings checks its length, type and checksum
and recovers the exact payload. The same byte cursor lemmas recover the RGBA8 header.
-/

namespace LeanGtk.Png.Chunks

open Bytes

private def cursor (pre post : ByteArray) : Reader :=
  ⟨pre ++ post, pre.size, (pre ++ post).size, "png", by simp, Nat.le_refl _⟩

private theorem start (pre post : ByteArray) :
    Reader.ofBytesAt (pre ++ post) pre.size "png" = cursor pre post := by
  simp [Reader.ofBytesAt, cursor]

private theorem beginFile (post : ByteArray) :
    Reader.ofBytes post "png" = cursor .empty post := by
  simp [Reader.ofBytes, cursor]

private theorem readBlock (pre data post : ByteArray) (n : Nat) (hn : n = data.size) :
    (cursor pre (data ++ post)).bytesN n = .ok (data, cursor (pre ++ data) post) := by
  subst n
  have hs : (cursor pre (data ++ post)).pos + data.size ≤ (cursor pre (data ++ post)).stop := by
    simp [cursor]
  rw [Reader.bytesN, Reader.take_pos _ _ _ hs]
  have hex : (pre ++ (data ++ post)).extract pre.size (pre.size + data.size) = data := by
    simpa only [Nat.add_zero] using ((ByteArray.extract_append_size_add (a := pre) (b := data ++ post) (i := 0) (j := data.size)).trans (ByteArray.extract_append_eq_left rfl))
  simp only [Reader.advance, cursor, ByteArray.append_assoc, hex, ByteArray.size_append]

private theorem append_push (a b : ByteArray) (v : UInt8) :
    a ++ b.push v = (a ++ b).push v := by
  apply ByteArray.ext
  simp only [ByteArray.data_append, ByteArray.data_push, Array.append_push]

private theorem append_be32 (a : ByteArray) (v : UInt32) :
    a ++ be32 v = Checksum.pushBE32 a v := by
  simp [be32, Checksum.pushBE32, append_push]

private theorem extends_append (w : Writer) (post : ByteArray) :
    w.Extends (w.bytes ++ post) := by
  unfold Writer.Extends Writer.size
  refine ⟨by simp, fun i hi => ?_⟩
  simp [hi, show i < w.bytes.size + post.size by omega, ByteArray.getElem_append_left]

private theorem readWord (pre post : ByteArray) (v : UInt32) :
    (cursor pre (be32 v ++ post)).u32be = .ok (v, cursor (pre ++ be32 v) post) := by
  have he : ((Writer.mk pre).u32be v).Extends (cursor pre (be32 v ++ post)).bytes := by
    change Writer.Extends _ (pre ++ (be32 v ++ post))
    rw [← ByteArray.append_assoc, append_be32]
    exact extends_append _ _
  rw [Reader.u32be_write (w := ⟨pre⟩) (x := v) rfl (by simp [Writer.size, cursor, be32_size]) he]
  simp only [Reader.advance, cursor, ByteArray.append_assoc, ByteArray.size_append, be32_size]


private theorem exactWord (n : Nat) (hn : n < 2147483648) : n.toUInt32.toNat = n := by
  simp only [Nat.toUInt32, UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

/-- Reading an encoded chunk at its starting offset succeeds regardless of surrounding
bytes. The length must fit the PNG limit (including for an otherwise valid type). -/
theorem readChunk_chunk (pre tag data post : ByteArray) (ht : validType tag = true)
    (hn : data.size < 2147483648) :
    readChunk (pre ++ chunk tag data ++ post) pre.size = .ok (tag, data) := by
  have ht4 : tag.size = 4 := by simp [validType] at ht; exact ht.1.1
  have he := exactWord _ hn
  have hnot : ¬ data.size ≥ 2147483648 := by omega
  simp only [readChunk, chunk, ByteArray.append_assoc, start, readWord, Bind.bind, Except.bind,
    he, hnot, ↓reduceIte, pure, Except.pure, readBlock _ tag _ 4 ht4.symm, ht,
    Bool.not_true, Bool.false_eq_true, readBlock _ data _ _ rfl,
    readBlock _ (be32 _) _ 4 (be32_size _).symm]
  simp

/-- The signature read succeeds with any suffix and the reader advances by eight bytes. -/
theorem read_signature (post : ByteArray) :
    (Reader.ofBytes (signature ++ post) "png").bytesN 8 =
      .ok (signature, Reader.ofBytesAt (signature ++ post) 8 "png") := by
  have hs : signature.size = 8 := rfl
  rw [beginFile, readBlock _ signature _ _ hs.symm, ByteArray.empty_append, ← start, hs]

/-- Metadata of the encoder's RGBA8, filter-zero, noninterlaced image before IDAT. -/
def rgbaHeader (w h : Nat) : Chunks := { w, h, depth := 8, colorType := 6, interlace := 0 }

/-- A valid RGBA8 header recovers both dimensions exactly and passes the image-side
checks when they lie within the supplied limits. -/
theorem header_ihdrData (lim : Limits) (w h : Nat) (hw : sideOk w) (hh : sideOk h)
    (hwlim : w ≤ lim.imageSide) (hhlim : h ≤ lim.imageSide) :
    header lim (ihdrData w h) = .ok (rgbaHeader w h) := by
  have ew := exactWord w (by simp [sideOk] at hw; exact hw.2)
  have eh := exactWord h (by simp [sideOk] at hh; exact hh.2)
  have cw := (Limits.check_eq_ok_iff lim .imageSide w).mpr hwlim
  have ch := (Limits.check_eq_ok_iff lim .imageSide h).mpr hhlim
  have bytes : ihdrData w h = be32 w.toUInt32 ++ (be32 h.toUInt32 ++ ⟨#[8,6,0,0,0]⟩) := by
    rw [← ByteArray.append_assoc, append_be32]
    rfl
  simp only [header, ihdrData_size, show ((13 : Nat) != 13) = false by decide, Bool.false_eq_true,
    ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
  rw [bytes, beginFile]
  simp only [readWord, ByteArray.empty_append, ew, eh, cw, ch, hw, hh, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl


/-- On the encoder's signature and IHDR, parsing reduces to the remaining chunk run. -/
theorem parseChunks_ihdr (lim : Limits) (w h : Nat) (post : ByteArray)
    (hw : sideOk w) (hh : sideOk h) (hwlim : w ≤ lim.imageSide) (hhlim : h ≤ lim.imageSide) :
    parseChunks lim (signature ++ chunk tIHDR (ihdrData w h) ++ post) =
    readRest (signature ++ chunk tIHDR (ihdrData w h) ++ post) 33
      (rgbaHeader w h) .beforeData false := by
  have hc := readChunk_chunk signature tIHDR (ihdrData w h) post (by decide +kernel)
    (by rw [ihdrData_size]; decide)
  rw [show signature.size = 8 from rfl] at hc
  rw [ByteArray.append_assoc] at hc ⊢
  simp [parseChunks, read_signature, hc, header_ihdrData lim w h hw hh hwlim hhlim,
    Bind.bind, Except.bind]

/-- The encoder's final chunk terminates a nonempty run of data chunks. -/
theorem readRest_iend (pre : ByteArray) (s : Chunks) :
    readRest (pre ++ chunk tIEND .empty) pre.size s .inData false = .ok s := by
  have hc := readChunk_chunk pre tIEND .empty .empty (by decide +kernel) (by decide)
  rw [ByteArray.append_empty] at hc
  have hs : (pre ++ chunk tIEND .empty).size = pre.size + 12 := by
    rw [ByteArray.size_append, chunk_size _ _ rfl, ByteArray.size_empty]
  rw [readRest, ite_eq_left (by omega), hc]
  simp only [show (tIEND == tIDAT) = false by decide, Bool.false_eq_true, ↓reduceIte,
    hs, ByteArray.size_empty, Nat.add_zero]
  simp [show Stage.inData ≠ Stage.beforeData by decide]

/-- Reading one encoder-sized IDAT extends the compressed stream and advances the
cursor past the framing. Applies equally to the first chunk and subsequent chunks. -/
theorem readRest_idat (pre data post : ByteArray) (s : Chunks) (stage : Stage)
    (hstage : stage ≠ .afterData) (hs : s.colorType = 6) (hn : data.size ≤ idatMax) :
    readRest (pre ++ chunk tIDAT data ++ post) pre.size s stage false =
    readRest (pre ++ chunk tIDAT data ++ post) (pre ++ chunk tIDAT data).size
      { s with idat := s.idat ++ data } .inData false := by
  have hc := readChunk_chunk pre tIDAT data post (by decide +kernel)
    (by unfold idatMax at hn; omega)
  have hsize : (pre ++ chunk tIDAT data).size = pre.size + 12 + data.size := by
    rw [ByteArray.size_append, chunk_size _ _ rfl]
    omega
  have hp : pre.size < (pre ++ chunk tIDAT data ++ post).size := by
    rw [ByteArray.size_append]; omega
  rw [readRest, ite_eq_left hp, hc]
  simp [hs, hstage, hsize]

end LeanGtk.Png.Chunks
