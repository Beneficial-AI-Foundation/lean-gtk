import LeanGtk.Graphics.Fast.PathIntRect

/-! # Paths to device paths in integers (Plan.md §4.2 G-5, §4.12 P-1; task 19.12) -/

namespace LeanGtk.Spec
namespace PathInt
open Raster

/-- PRIMARY SPEC (P-1, G-5): turning a path into subpixel segments in 64-bit integers gives exactly
the segments of the rational reference, for every coordinate limit, every affine map and every
path. The rounding of halves, the clamp and the start at the device origin of a path without a
first move are included. -/
def ofPath_exact : Prop := ∀ (lim : Int) (t : Aff) (p : Path),
  Raster.PathInt.ofPath lim t p = DPath.ofPath lim t p

/-- PRIMARY SPEC (P-1, G-5): the polygon edges computed from the integer conversion are the edges
of the reference flattener, in the same order and with the same winding. -/
def flattenPath_exact : Prop := ∀ (cfg : Config) (clip : IRect) (t : Aff) (p : Path),
  Raster.PathInt.flattenPath cfg clip t p = Raster.flattenPath cfg clip t p

/-- SECONDARY SPEC (G-5): rounding a coordinate to subpixels does not depend on how the fraction
is written. Any numerator and positive denominator with the same value give the same subpixel. -/
def rounding_representation : Prop := ∀ (q : Rat) (a d : Int), 0 < d →
  q * (d : Rat) = (a : Rat) → toSub q = roundDivI (a * 256) d

/-- PRIMARY SPEC (P-1): the shortcut for rounded rectangles builds the reference path, command for
command and coordinate for coordinate, for every rectangle and radius, empty and inverted ones
included. -/
def ofRoundedRect_exact : Prop := ∀ (r : Rect) (radius : Len),
  Raster.PathInt.ofRoundedRect r radius = Path.ofRoundedRect r radius

/-- SECONDARY SPEC (P-1, G-2): the product of affine maps with a shortcut for the identity is the
exact product. -/
def mulId_exact : Prop := ∀ m n : Aff, Raster.PathInt.mulId m n = m * n

end PathInt
end LeanGtk.Spec
