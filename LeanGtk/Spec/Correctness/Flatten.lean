import LeanGtk.Graphics.Flatten

/-!
# Bézier flattening (Plan.md §4.2 G-5)

Statements about the flattener of `Graphics/Flatten.lean` (ported from safe-pdf
`SafePdf/Core/Raster/Fill.lean`). Device coordinates are `Int` subpixels (1/256 device pixel);
one coordinate of a cubic with control values `p0 … p3` at parameter `t` is `Raster.bez`, its
deviation from the chord of step `k` of `n` is `Raster.chordDev`, and the flatness `M` of a
cubic is the largest absolute second difference of its control polygon (`Raster.flatness`).
The flattener uses `n = segCount segCap M tol` chords for a cubic.
-/

namespace LeanGtk.Spec

open LeanGtk LeanGtk.Raster

/-- PRIMARY SPEC
A flattened Bézier curve stays within the tolerance of the curve: for every device cubic for
which the chord cap is fine enough (`3M ≤ 4·tol·cap²`), cut into the number of chords `n` the
flattener chooses for it, every point of the curve on step `k` lies within `3M/(4n²)` of the
chord point at the same parameter, in both coordinates, and `3M/(4n²)` is at most the tolerance
`tol` (subpixel units). For larger curves see `flatten_within_cap` (G-5). -/
def flatten_within_tol : Prop :=
  ∀ (cfg : Config) (p0 p1 p2 p3 : FPt),
    let M := flatness p0 p1 p2 p3
    let n := segCount cfg.segCap M cfg.tol
    3 * M ≤ 4 * cfg.tol * (cfg.segCap * cfg.segCap) →
    ∀ (k : Nat), k < n → ∀ (t : Rat), (k : Rat) / n ≤ t → t ≤ ((k : Rat) + 1) / n →
      let e := 3 * (M : Rat) / (4 * ((n : Rat) * n))
      (-e ≤ chordDev p0.x p1.x p2.x p3.x n k t ∧ chordDev p0.x p1.x p2.x p3.x n k t ≤ e) ∧
        (-e ≤ chordDev p0.y p1.y p2.y p3.y n k t ∧ chordDev p0.y p1.y p2.y p3.y n k t ≤ e) ∧
        e ≤ (cfg.tol : Rat)

/-- PRIMARY SPEC
A curve that is too large for the tolerance is still followed as closely as the chord cap
allows: for every device cubic with `3M > 4·tol·cap²` the flattener uses exactly `cap` chords,
and every point of the curve on step `k` lies within `3M/(4·cap²)` of the chord point at the same
parameter, in both coordinates. This bound is larger than the tolerance (G-5). -/
def flatten_within_cap : Prop :=
  ∀ (cfg : Config) (p0 p1 p2 p3 : FPt),
    let M := flatness p0 p1 p2 p3
    let cap := cfg.segCap
    4 * cfg.tol * (cap * cap) < 3 * M →
    segCount cap M cfg.tol = cap ∧
    (cfg.tol : Rat) < 3 * (M : Rat) / (4 * ((cap : Rat) * cap)) ∧
    ∀ (k : Nat), k < cap → ∀ (t : Rat), (k : Rat) / cap ≤ t → t ≤ ((k : Rat) + 1) / cap →
      let e := 3 * (M : Rat) / (4 * ((cap : Rat) * cap))
      (-e ≤ chordDev p0.x p1.x p2.x p3.x cap k t ∧ chordDev p0.x p1.x p2.x p3.x cap k t ≤ e) ∧
        (-e ≤ chordDev p0.y p1.y p2.y p3.y cap k t ∧ chordDev p0.y p1.y p2.y p3.y cap k t ≤ e)

/-- PRIMARY SPEC
Flattening has a size bound fixed in advance: a path of `s` commands, under any transform and
clip window, flattens to at most `segCap · s + 1` polygon edges, where `segCap` is the chord cap
per curve (G-5). -/
def flatten_size_bound : Prop :=
  ∀ (cfg : Config) (clip : IRect) (t : Aff) (p : Path),
    (flattenPath cfg clip t p).size ≤ cfg.segCap * p.cmds.size + 1

/-- SECONDARY SPEC
The number of chords chosen for a cubic is between 1 and the cap, and either meets the
flattening bound `3M ≤ 4·tol·n²` or equals the cap (G-5). -/
def flatten_seg_count : Prop :=
  ∀ (cap M tol : Nat), 1 ≤ cap →
    1 ≤ segCount cap M tol ∧ segCount cap M tol ≤ cap ∧
      (3 * M ≤ 4 * tol * (segCount cap M tol * segCount cap M tol) ∨ segCount cap M tol = cap)

/-- SECONDARY SPEC
The vertices of a flattened cubic are the exact curve points rounded to the nearest subpixel:
the `k`-th of `n` subdivision points is within half a subpixel unit of the curve point at
`k/n` in each coordinate, so the drawn polyline is within `tol + ½` subpixel units of the curve
(G-5). -/
def flatten_vertex_rounding : Prop :=
  ∀ (n k : Nat) (p0 p1 p2 p3 : FPt), 0 < n →
    (-(1 / 2 : Rat) < ((bezAt n k p0 p1 p2 p3).x : Rat) - bez p0.x p1.x p2.x p3.x ((k : Rat) / n) ∧
      ((bezAt n k p0 p1 p2 p3).x : Rat) - bez p0.x p1.x p2.x p3.x ((k : Rat) / n) ≤ 1 / 2) ∧
    (-(1 / 2 : Rat) < ((bezAt n k p0 p1 p2 p3).y : Rat) - bez p0.y p1.y p2.y p3.y ((k : Rat) / n) ∧
      ((bezAt n k p0 p1 p2 p3).y : Rat) - bez p0.y p1.y p2.y p3.y ((k : Rat) / n) ≤ 1 / 2)

/-- SECONDARY SPEC
A quadratic curve is flattened as a cubic with exactly the same points: degree elevation
(controls `p0 + 2/3(c − p0)` and `p2 + 2/3(c − p2)`) changes no point of the curve (G-5). -/
def quad_elevation_exact : Prop :=
  ∀ (p0 c p2 t : Rat), bez p0 (elevate1 p0 c) (elevate1 p2 c) p2 t = quadBez p0 c p2 t

end LeanGtk.Spec
