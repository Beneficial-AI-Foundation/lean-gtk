import LeanGtk.Spec.Stability.Png

/-! # Public PNG codec proofs (Plan.md §4.1 S-7, §7 phase 2) -/

namespace LeanGtk.Proofs

/-- Combine exact framing, stored zlib inversion and exact premultiplied pixel recovery. -/
theorem png_stored_round_trip : Spec.png_stored_round_trip := Png.decode_encode_stored

/-- The complete IDAT run is consumed in order up to the terminal IEND chunk. -/
theorem png_framing_round_trip : Spec.png_framing_round_trip := Png.parseChunks_encodeWith

/-- Isolate the unproved fixed-Huffman inverse as an explicit hypothesis. -/
theorem png_default_of_zlib : Spec.png_default_of_zlib := Png.decode_encode_fixed_of_zlib

end LeanGtk.Proofs
