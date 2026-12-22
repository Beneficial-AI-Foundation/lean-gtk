import LeanGtk.Spec.Stability.Inflate

/-!
# Proofs of `LeanGtk.Spec.Stability.Inflate` (S-6, S-7)

Each theorem restates lemmas proved next to the code in `Graphics/Inflate.lean` (ported from
safe-pdf `SafePdf/Core/Filter/Flate.lean`, `SafePdf/Spec/FlateWork.lean` and
`SafePdf/Core/Filter/Deflate.lean`).
-/

namespace LeanGtk.Proofs

open LeanGtk LeanGtk.Inflate

/-- Restates `Inflate.zlibDecode_size_le` and `Inflate.inflate_size_le` (by construction:
the output is carried as `Out limit`). -/
theorem inflate_output_bounded : LeanGtk.Spec.inflate_output_bounded :=
  fun _ _ _ _ _ => ⟨zlibDecode_size_le, inflate_size_le⟩

/-- Restates `Inflate.zlibDecodeW_fst`, `Inflate.zlibDecodeW_steps_le`, `Inflate.inflateW_fst`
and `Inflate.inflateW_steps_le` (from the potential argument `blocksW_bound`). -/
theorem inflate_work_bounded : LeanGtk.Spec.inflate_work_bounded :=
  fun kind limit input =>
    ⟨zlibDecodeW_fst kind limit input, zlibDecodeW_steps_le kind limit input,
      inflateW_fst kind limit input, inflateW_steps_le kind limit input⟩

/-- Restates `Inflate.inflate_deflateStored` and `Inflate.zlibDecode_zlibStored` (from
`blocks_deflateStoredFrom`). -/
theorem inflate_stored_round_trip : LeanGtk.Spec.inflate_stored_round_trip :=
  fun kind limit bs h =>
    ⟨inflate_deflateStored kind limit bs h, zlibDecode_zlibStored kind limit bs h⟩

end LeanGtk.Proofs
