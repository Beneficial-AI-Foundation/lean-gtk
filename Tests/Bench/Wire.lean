import LeanGtk.App.Frame

/-! # Benchmark scenes in the window's own pixel format (Plan.md §4.3 R-10, §8.1–3)

A scene name ending in `.bgrx` runs the same workload as the name without the suffix, but
presents in the format of a depth-24 X11 window. Its frame time therefore includes the
conversion of every damaged pixel. The plain names keep presenting in `.rgba`.

The upload check runs outside the clock. It reads one pixel in 61, so that it disturbs the
caches between two samples as little as possible; the complete comparison with the reference
is the test suite `graphics.pixelFormat`.
-/

namespace Tests.Bench.Wire
open LeanGtk

/-- The workload and the pixel format that a scene name selects. -/
def parse (scene : String) : String × PixelFormat :=
  match scene with
  | "S1.bgrx" => ("S1",.bgrx)
  | "S1.4k.bgrx" => ("S1.4k",.bgrx)
  | "S3.bgrx" => ("S3",.bgrx)
  | "S4.bgrx" => ("S4",.bgrx)
  | "S6.bgrx" => ("S6",.bgrx)
  | plain => (plain,.rgba)

private def matchesPixel (fmt : PixelFormat) (s : Surface) (op : PresentOp) (n : Nat) : Bool :=
  let w := (op.rect.x1-op.rect.x0).toNat
  let x := op.rect.x0.toNat + n%w
  let y := op.rect.y0.toNat + n/w
  let src := 4*(y*s.w+x)
  let at' (k : Nat) := Buf.rd op.bytes (4*n+k)
  let ch (k : Nat) := Buf.rd s.bytes (src+k)
  match fmt with
  | .bgrx => at' 0 == ch 2 && at' 1 == ch 1 && at' 2 == ch 0 && at' 3 == 255
  | _ => at' 0 == ch 0 && at' 1 == ch 1 && at' 2 == ch 2 && at' 3 == ch 3

/-- Every upload has the wanted format and size, and its sampled pixels are those of the
surface. For `.rgba` only the format is checked, which leaves the older scenes as they were. -/
def sent (fmt : PixelFormat) (s : Surface) (ops : Array PresentOp) : Bool :=
  ops.all fun op => op.format == fmt && (fmt == .rgba ||
    let count := (op.rect.x1-op.rect.x0).toNat * (op.rect.y1-op.rect.y0).toNat
    op.bytes.size == 4*count &&
      Fold.range 0 ((count+60)/61) true fun ok i => ok && matchesPixel fmt s op (61*i))

end Tests.Bench.Wire
