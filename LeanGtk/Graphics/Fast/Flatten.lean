import LeanGtk.Graphics.Flatten

/-!
# Integer cubic flattening (Plan.md §4.2 G-5, §4.12 P-1, §8.4)

The production `Raster.cubicFDW` already advances cubic numerators by forward differences.
This candidate counts down only the interior samples. The endpoint needs neither another
counter nor a final update of the differences. A one-chord curve skips initialization.
The initial coefficients and guard follow `Raster.cubicFDW` (see Graphics/Flatten.lean
for the safe-pdf provenance). The selector theorems are inactive pending measurement.
-/

namespace LeanGtk.Raster.FastFlatten

private def interior (last : FPt) (d : Int64) :
    Nat → FPt → (x dx ddx dddx y dy ddy dddy : Int64) → Array Edge → Array Edge
  | 0, prev, _, _, _, _, _, _, _, _, es => pushLine es prev last
  | left + 1, prev, x, dx, ddx, dddx, y, dy, ddy, dddy, es =>
    let x := x + dx
    let y := y + dy
    let q : FPt := ⟨(roundDivW x d).toInt, (roundDivW y d).toInt⟩
    interior last d left q x (dx + ddx) (ddx + dddx) dddx y (dy + ddy) (ddy + dddy) dddy
      (pushLine es prev q)

private theorem interior_eq (last : FPt) (d : Int64) (n left k : Nat) (prev : FPt)
    (x dx ddx dddx y dy ddy dddy : Int64) (es : Array Edge) (h : k + left = n) :
    interior last d left prev x dx ddx dddx y dy ddy dddy es =
      cubicLoopFDW n last d (left + 1) k prev x dx ddx dddx y dy ddy dddy es := by
  induction left generalizing k prev x dx ddx y dy ddy es with
  | zero =>
    simp only [Nat.add_zero] at h
    simp only [interior, cubicLoopFDW, ite_eq_left h]
  | succ left ih =>
    rw [interior, cubicLoopFDW, ite_eq_right (show k ≠ n by omega)]
    apply ih
    omega

/-- Signed 64-bit differences for bounded curves. Outside the proven range, use the
exact arbitrary-precision recurrence. Zero steps preserve the accumulator. -/
def cubic (n : Nat) (p0 p1 p2 p3 : FPt) (es : Array Edge) : Array Edge :=
  match n with
  | 0 => es
  | 1 => pushLine es p0 p3
  | left + 2 =>
    if bezOk (left + 2) p0 p1 p2 p3 then
      let m := ((left + 2 : Nat) : Int).toInt64
      let d := m * m * m
      let x := p0.x.toInt64
      let y := p0.y.toInt64
      let ax := x - 2 * p1.x.toInt64 + p2.x.toInt64
      let ay := y - 2 * p1.y.toInt64 + p2.y.toInt64
      let cx := p3.x.toInt64 - x + 3 * (p1.x.toInt64 - p2.x.toInt64)
      let cy := p3.y.toInt64 - y + 3 * (p1.y.toInt64 - p2.y.toInt64)
      let a := 3 * (m * m)
      let b := 3 * m
      let c := 6 * m
      interior p3 d (left + 1) p0
        (d * x) (a * (p1.x.toInt64 - x) + b * ax + cx) (c * ax + 6 * cx) (6 * cx)
        (d * y) (a * (p1.y.toInt64 - y) + b * ay + cy) (c * ay + 6 * cy) (6 * cy) es
    else cubicFD (left + 2) p0 p1 p2 p3 es

/-- Exact edge order and winding for every count, including the unbounded fallback. -/
theorem cubic_eq (n : Nat) (p0 p1 p2 p3 : FPt) (es : Array Edge) :
    cubic n p0 p1 p2 p3 es = cubicFD n p0 p1 p2 p3 es := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | left + 2 =>
    conv => rhs; rw [cubicFD_eq_cubicFDW, cubicFDW]
    rw [cubic]
    split
    · apply interior_eq
      omega
    · rfl

/-- Same culling, tolerance and segment limit as the production cubic. -/
def flattenCubic (cfg : Config) (clip : IRect) (es : Array Edge) (p0 p1 p2 p3 : FPt) :
    Array Edge :=
  if hullOutside (clip.x0 * subUnit) (clip.y0 * subUnit) (clip.x1 * subUnit)
      (clip.y1 * subUnit) p0 p1 p2 p3 then
    pushLine es p0 p3
  else
    cubic (segCount cfg.segCap (flatness p0 p1 p2 p3) cfg.tol) p0 p1 p2 p3 es

/-- Compiler selector for direct cubic calls. -/
theorem flattenCubic_eq : Raster.flattenCubic = flattenCubic := by
  funext cfg clip es p0 p1 p2 p3
  simp only [Raster.flattenCubic, flattenCubic, cubic_eq]

private def step (cfg : Config) (clip : IRect) (st : FState) : DSeg → FState
  | .curveTo a b p => { st with edges := flattenCubic cfg clip st.edges st.cur a b p, cur := p }
  | s => flattenSeg cfg clip st s

private theorem step_eq (cfg : Config) (clip : IRect) : step cfg clip = flattenSeg cfg clip := by
  funext st s
  cases s <;> simp only [step, flattenSeg, flattenCubic_eq]

/-- Device path entry point for callers that have already transformed their path. -/
def flatten (cfg : Config) (clip : IRect) (p : DPath) : Array Edge :=
  let st := p.foldl (step cfg clip) {}
  pushLine st.edges st.cur st.start

/-- Compiler selector for whole device paths, including subpath closure. -/
theorem flatten_eq : Raster.flatten = flatten := by
  funext cfg clip p
  simp only [Raster.flatten, flatten, step_eq]

/-- Retain the exact affine transform, quadratic elevation and subpixel rounding. -/
def flattenPath (cfg : Config) (clip : IRect) (t : Aff) (p : Path) : Array Edge :=
  flatten cfg clip (DPath.ofPath cfg.coordLimit t p)

/-- Compiler selector for logical paths. -/
theorem flattenPath_eq : Raster.flattenPath = flattenPath := by
  funext cfg clip t p
  simp only [Raster.flattenPath, flattenPath, flatten_eq]

end LeanGtk.Raster.FastFlatten
