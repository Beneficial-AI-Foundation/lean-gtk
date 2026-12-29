import LeanGtk.Graphics.Inflate

/-!
# Inflate: bounded size, bounded work, stored round trip (Plan.md §4.1 S-6, S-7; §3.4)

Statements about the DEFLATE/zlib decoder of `Graphics/Inflate.lean` (ported from safe-pdf
`SafePdf/Core/Filter/Flate.lean`). `Inflate.zlibDecode kind limit input` decodes a zlib stream
(RFC 1950, Adler-32 checked), `Inflate.inflate kind limit input` raw DEFLATE (RFC 1951); both
refuse to produce more than `limit` bytes, reporting `Error.limitExceeded kind …`. Their
counted twins `zlibDecodeW` and `inflateW` count one step per Huffman bit, per bit-field read,
per loop iteration and per output byte, plus fixed costs for building decoding tables.
The encoders `Deflate.deflateStored` and `Deflate.zlibStored` are task 1.8's.

Totality (S-1) needs no statement: every function is a plain `def` (environment scan).
-/

namespace LeanGtk.Spec

open LeanGtk LeanGtk.Inflate

/-- PRIMARY SPEC
Decompression has a size bound chosen by the caller: whatever bytes it is given, a successful
zlib or raw DEFLATE decode returns at most `limit` bytes (S-7). That a stream which would expand
further (a decompression bomb) gives a limit error is not part of this statement; the suite
`Graphics.Inflate` tests it. -/
def inflate_output_bounded : Prop :=
  ∀ (kind : LimitKind) (limit cap : Nat) (input out : ByteArray),
    (zlibDecode kind limit input cap = .ok out → out.size ≤ limit) ∧
      (inflate kind limit input = .ok out → out.size ≤ limit)

/-- PRIMARY SPEC
Decompression does bounded work, linear in the input and the output limit: the step-counted
twins compute exactly the zlib and raw DEFLATE decoders, and in every outcome (success,
malformed or truncated input, limit exceeded) a zlib decode counts at most
`3360 · input bytes + 3 · limit + 12163` steps and a raw decode at most
`3360 · input bytes + 2 · limit + 12162` (S-6). -/
def inflate_work_bounded : Prop :=
  ∀ (kind : LimitKind) (limit : Nat) (input : ByteArray),
    (zlibDecodeW kind limit input).1 = zlibDecode kind limit input ∧
      (zlibDecodeW kind limit input).2 ≤ 3360 * input.size + 3 * limit + 12163 ∧
      (inflateW kind limit input).1 = inflate kind limit input ∧
      (inflateW kind limit input).2 ≤ 3360 * input.size + 2 * limit + 12162

/-- SECONDARY SPEC
Decoding undoes the stored encoder: for every byte string `bs` that fits the output limit,
raw inflate of `Deflate.deflateStored bs` (any number of 65535-byte stored blocks) gives back
`bs`, and so does the zlib decoder, Adler-32 check included, on `Deflate.zlibStored bs`.
No property of Plan.md §4 states an image-codec round trip; this is the lemma the Phase 2 exit
criterion "PNG decode∘encode is the identity" (task 2.12b) builds on, in the sense of B-2's
`decode (encode r) = r` for protocol codecs. -/
def inflate_stored_round_trip : Prop :=
  ∀ (kind : LimitKind) (limit : Nat) (bs : ByteArray), bs.size ≤ limit →
    inflate kind limit (Deflate.deflateStored bs) = .ok bs ∧
      zlibDecode kind limit (Deflate.zlibStored bs) = .ok bs

end LeanGtk.Spec
