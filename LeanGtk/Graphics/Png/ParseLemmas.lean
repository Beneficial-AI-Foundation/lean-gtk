import LeanGtk.Graphics.Png.ChunkLemmas

/-!
# Parsing an arbitrary run of encoded IDAT chunks (Plan.md §7 phase 2, §9)

The encoder grows a file accumulator, while the decoder reads an immutable file by
offset. Factor out the prefix before applying the single-chunk decoder equations.
The payload can be any compressed stream, including the empty byte string.
-/

namespace LeanGtk.Png

open Chunks

/-- Each encoder step appends bytes independently of the existing file prefix. -/
theorem idatGo_prefix (z : ByteArray) (start : Nat) (pre acc : ByteArray) :
    idatGo z start (pre ++ acc) = pre ++ idatGo z start acc := by
  rw [idatGo, idatGo.eq_1 z start acc]
  split
  · rw [ByteArray.append_assoc]
  · rw [ByteArray.append_assoc, idatGo_prefix z (start + idatMax) pre]
termination_by z.size - start
decreasing_by unfold idatMax at *; omega

/-- Reading from any encoder chunk boundary appends the remaining compressed bytes
in order and consumes the final IEND. The induction also covers an empty final chunk. -/
theorem readRest_idatGo (z : ByteArray) (start : Nat) (pre : ByteArray) (s : Chunks)
    (stage : Stage) (hs : s.colorType = 6) (hst : stage ≠ .afterData) :
    readRest (idatGo z start pre ++ chunk tIEND .empty) pre.size s stage false =
      .ok { s with idat := s.idat ++ z.extract start z.size } := by
  rw [idatGo]
  split
  · rename_i h
    rw [readRest_idat _ _ _ _ _ hst hs (by simp; omega), readRest_iend]
  · rename_i h
    let stop := start + idatMax
    let data := z.extract start stop
    let acc := pre ++ chunk tIDAT data
    let post := idatGo z stop ByteArray.empty ++ chunk tIEND .empty
    have shape : idatGo z stop acc ++ chunk tIEND .empty = acc ++ post := by
      unfold post
      rw [← ByteArray.append_assoc, ← idatGo_prefix, ByteArray.append_empty]
    have hn : data.size ≤ idatMax := by simp [data, stop]; omega
    rw [shape, readRest_idat pre data post s stage hst hs hn, ← shape,
      readRest_idatGo z stop acc { s with idat := s.idat ++ data } .inData hs (by decide)]
    simp only [data, ByteArray.append_assoc, ByteArray.extract_append_extract]
    rw [Nat.min_eq_left (by unfold stop; omega), Nat.max_eq_right (by unfold stop; omega)]
termination_by z.size - start
decreasing_by unfold stop idatMax at *; omega

/-- Both compression modes round-trip through PNG framing, for any number of IDAT
chunks. The recovered data is the exact zlib stream chosen by the encoder. -/
theorem parseChunks_encodeWith (lim : Limits) (mode : Compression) (w h : Nat)
    (raw : ByteArray) (hw : sideOk w) (hh : sideOk h) (hwlim : w ≤ lim.imageSide)
    (hhlim : h ≤ lim.imageSide) :
    parseChunks lim (encodeWith mode w h raw) =
      .ok { rgbaHeader w h with idat := compress mode raw } := by
  let pre := signature ++ chunk tIHDR (ihdrData w h)
  let z := compress mode raw
  let post := idatGo z 0 .empty ++ chunk tIEND .empty
  have shape : encodeWith mode w h raw = pre ++ post := by
    unfold post
    rw [← ByteArray.append_assoc, ← idatGo_prefix, ByteArray.append_empty]
    rfl
  have hpre : pre.size = 33 := by
    unfold pre
    rw [ByteArray.size_append, chunk_size _ _ rfl, ihdrData_size]
    rfl
  rw [shape, parseChunks_ihdr lim w h post hw hh hwlim hhlim, ← shape, ← hpre]
  unfold encodeWith
  rw [readRest_idatGo _ _ pre _ _ rfl (by decide), ByteArray.extract_zero_size]
  simp [rgbaHeader]

end LeanGtk.Png
