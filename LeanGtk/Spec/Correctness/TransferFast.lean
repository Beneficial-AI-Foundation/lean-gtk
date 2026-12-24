import LeanGtk.Graphics.Fast.Transfer

/-! # In-place conversion to server pixel formats (Plan.md §4.3 R-10, §4.12 P-1, §8.4) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
Fast conversion sends the reference bytes. For every server format, every surface and every
rectangle, also an empty one or one that reaches outside the surface, the upload equals the
reference upload. For every buffer of any length, converting the whole buffer equals the
reference conversion. Sizes outside the machine range are included (P-1, R-10). -/
def transfer_fast : Prop :=
  (∀ (fmt : PixelFormat) (s : Surface) (r : IRect),
    Transfer.rectBytes fmt s r = Surface.rectBytes fmt s r) ∧
  ∀ (fmt : PixelFormat) (row : ByteArray),
    PixelFormat.Fast.toServerRow fmt row = fmt.toServerRow row

/-- SECONDARY SPEC
Copying a run of `n` pixels and exchanging its channels in place appends the same bytes as
pushing the `4·n` server bytes one after another. The bytes that were already in the output
stay. This holds for every start and length, also for a run that ends outside the source,
where missing bytes read as zero (P-1, R-10). -/
def transfer_fast_row : Prop :=
  ∀ (fmt : PixelFormat) (src : ByteArray) (base n : Nat) (dst : ByteArray),
    PixelFormat.Fast.appendRow fmt src base n dst =
      Fold.range 0 (4*n) dst fun out i =>
        out.push (fmt.encode (fun c => Buf.rd src (base + 4*(i/4) + c)) (i%4))

end LeanGtk.Spec
