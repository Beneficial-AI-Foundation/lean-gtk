import LeanGtk.Core.FastInt
import Tests.Kit.Suite

/-! # Machine arithmetic at and beyond the default limits (Plan.md §8.4, G-4, P-1) -/

namespace Tests.Core.FastInt
open LeanGtk LeanGtk.FastInt

private def rows : Bool :=
  offset .default 16384 16383 16383 == 1073741820 &&
  span .default 16384 16383 0 16384 == (1073676288,65536) &&
  span .default 16384 16383 16384 16384 == (1073741824,0) &&
  span .default 32 0 31 7 == (124,0)

private def sampling : Bool :=
  sample .default 16383 16384 16384 == 4194176 &&
  sample .default 12 9 13 == 2215 &&
  sample .default 0 16384 0 == 0

private def signed : Bool :=
  let n : Int := 1073741824
  delta .default n (-n) == n+n && delta .default (-n) n == -n-n

@[noinline] private def wide : Nat := 2^65

-- Generate wide values from a parameter so no oversized runtime numeral is needed.
private def fallback (n : Nat) : Bool :=
  let lim := {Limits.default with side := n,imageSide := n,coordLimit := n}
  let x := Int.ofNat n
  !decide (Fits lim) && offset lim n 0 1 == 4*n &&
    span lim n 1 1 n == (4*(n+1),4*(n-1)) &&
    sample lim (n-1) n n == (2*n-1)*128 &&
    delta lim x (-x) == x+x &&
    offset .default n n n == offsetRef .default n n n &&
    sample .default n n n == sampleRef .default n n n &&
    delta .default x (-x) == x+x

/-- Boundary arithmetic on small inputs without allocating large images. -/
def suite : Suite where
  name := "core.fastInt"
  run := do
    let a ← expect "RGBA row and exclusive endpoint" rows
    let b ← expect "wide bilinear numerator and zero division fallback" sampling
    let c ← expect "signed displacement across both coordinate extremes" signed
    let d ← expect "oversized limits and out-of-range coordinates" (fallback wide)
    return a+b+c+d

end Tests.Core.FastInt
