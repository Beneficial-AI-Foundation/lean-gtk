import LeanGtk.Spec.Stability.FontTables
import LeanGtk.Spec.Stability.Inflate
import LeanGtk.Spec.Stability.Wav

namespace LeanGtk.Proofs

/-- If the toolkit accepts the tables of a font file, whoever made it, then the file is not larger
than the limit (64 MiB by default), every table that it lists lies inside the file, and every
character map that the toolkit uses and every name lies inside its table. The font has at least one
and fewer than 65,536 glyphs, and its scale is not zero. The shapes of the letters are read later,
by other code that is not part of this claim. -/
theorem font_tables_bounds : LeanGtk.Spec.font_tables_bounds := sorry

/-- Unpacking compressed data, as in a PNG image, ends after a limited amount of work, also for data
that was made to cause trouble. If the data has n bytes and the caller allows a result of m bytes,
it takes at most 3,360 × n + 3 × m + 12,163 steps, whether it succeeds or fails. The steps are
counted in a copy of the decoder that is proved to give the same results: one for each bit or field
read, each round of a loop and each byte written, and a fixed number for each table it builds. The
time of a step and the use of memory are not part of this claim. -/
theorem inflate_work_bounded : LeanGtk.Spec.inflate_work_bounded := sorry

/-- A sound file in WAV format that is larger than the limit (64 MiB by default) is refused, with an
error that names the limit. If a file is accepted, its sound is at least 20 bytes shorter than the
file and consists of complete samples for all channels, and its rate lies between 8,000 per second
and the limit (192,000 by default). -/
theorem wav_decode_bounded : LeanGtk.Spec.wav_decode_bounded := sorry

end LeanGtk.Proofs
