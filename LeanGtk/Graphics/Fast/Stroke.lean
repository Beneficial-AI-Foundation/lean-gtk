import LeanGtk.Graphics.Stroke

/-!
# Integer subdivision for stroking (Plan.md §4.2 G-5, §4.12 P-1, §8.4)

A fill can discard a horizontal edge. A stroke needs *every* centre-line sample, including
repeated points and the smooth flag used for joins. Advance both Bézier numerators by
addition, then round once per interior sample. The guard, coefficients and difference
identities come from Graphics/Flatten.lean. Outside the guard use the exact point sampler.
The pen, chord geometry and dash arithmetic remain the reference implementations from
Graphics/Stroke.lean (see that module for safe-pdf provenance). Selectors are inactive.
-/

namespace LeanGtk.Raster.FastStroke
open Stroke

private def samples (last : FPt) (den : Int64) :
    Nat → (x dx ddx dddx y dy ddy dddy : Int64) → Array (FPt × Bool) → Array (FPt × Bool)
  | 0, _, _, _, _, _, _, _, _, acc => acc.push (last, false)
  | left + 1, x, dx, ddx, dddx, y, dy, ddy, dddy, acc =>
    let x := x + dx
    let y := y + dy
    let pt : FPt := ⟨(roundDivW x den).toInt, (roundDivW y den).toInt⟩
    samples last den left x (dx + ddx) (ddx + dddx) dddx y (dy + ddy) (ddy + dddy) dddy
      (acc.push (pt, true))

-- The invariant stores each exact difference modulo 2⁶⁴. Only the numerator used in
-- division needs a magnitude bound, supplied by roundDivW_bez.
private def val (n m : Nat) (a b c d : Int) := Int64.ofInt (bezNum n m a b c d)

private def diff (n m : Nat) (a b c d : Int) :=
  Int64.ofInt (bezNum n (m + 1) a b c d - bezNum n m a b c d)

private def second (n m : Nat) (a b c d : Int) :=
  Int64.ofInt (bezNum n (m + 2) a b c d - 2 * bezNum n (m + 1) a b c d + bezNum n m a b c d)

private def third (a b c d : Int) := Int64.ofInt (6 * (d - a + 3 * (b - c)))

private theorem advance (n m : Nat) (a b c d : Int) :
    val n m a b c d + diff n m a b c d = val n (m + 1) a b c d ∧
    diff n m a b c d + second n m a b c d = diff n (m + 1) a b c d ∧
    second n m a b c d + third a b c d = second n (m + 1) a b c d := by
  have := bezNum_d3 n m a b c d
  unfold val diff second third
  refine ⟨ofInt_add_eq ?_, ofInt_add_eq ?_, ofInt_add_eq ?_⟩ <;>
    (try simp only [Nat.add_assoc, Nat.reduceAdd]) <;> omega

private theorem samples_eq (n : Nat) (a b c d : FPt) (ok : bezOk n a b c d = true)
    (left m : Nat) (acc : Array (FPt × Bool)) (h : m + left + 1 = n) :
    samples d (Int64.ofInt ((n : Int) * n * n)) left
      (val n m a.x b.x c.x d.x) (diff n m a.x b.x c.x d.x)
      (second n m a.x b.x c.x d.x) (third a.x b.x c.x d.x)
      (val n m a.y b.y c.y d.y) (diff n m a.y b.y c.y d.y)
      (second n m a.y b.y c.y d.y) (third a.y b.y c.y d.y) acc =
    Stroke.cubicPts n a b c d (left + 1) (m + 1) acc := by
  induction left generalizing m acc with
  | zero =>
    simp only [Nat.add_zero] at h
    simp only [samples, Stroke.cubicPts, ite_eq_left h]
  | succ left ih =>
    obtain ⟨hx, hdx, hddx⟩ := advance n m a.x b.x c.x d.x
    obtain ⟨hy, hdy, hddy⟩ := advance n m a.y b.y c.y d.y
    rw [samples, hx, hdx, hddx, hy, hdy, hddy, ih (m + 1) _ (by omega)]
    conv => rhs; rw [Stroke.cubicPts, ite_eq_right (show m + 1 ≠ n by omega)]
    obtain ⟨hn, hn', ax, bx, cx, dx, ay, by', cy, dy⟩ := bezOk_iff.mp ok
    unfold val
    rw [roundDivW_bez n (m + 1) hn hn' (by omega) _ _ _ _ ax bx cx dx,
      roundDivW_bez n (m + 1) hn hn' (by omega) _ _ _ _ ay by' cy dy]
    rfl

/-- Append a complete cubic centre line, preserving the existing subpath prefix. -/
def cubicPts (n : Nat) (a b c d : FPt) (acc : Array (FPt × Bool)) : Array (FPt × Bool) :=
  match n with
  | 0 => acc
  | 1 => acc.push (d, false)
  | left + 2 =>
    if bezOk (left + 2) a b c d then
      let m := ((left + 2 : Nat) : Int).toInt64
      let den := m * m * m
      let x := a.x.toInt64
      let y := a.y.toInt64
      let ax := x - 2 * b.x.toInt64 + c.x.toInt64
      let ay := y - 2 * b.y.toInt64 + c.y.toInt64
      let cx := d.x.toInt64 - x + 3 * (b.x.toInt64 - c.x.toInt64)
      let cy := d.y.toInt64 - y + 3 * (b.y.toInt64 - c.y.toInt64)
      let u := 3 * (m * m)
      let v := 3 * m
      let w := 6 * m
      samples d den (left + 1)
        (den * x) (u * (b.x.toInt64 - x) + v * ax + cx) (w * ax + 6 * cx) (6 * cx)
        (den * y) (u * (b.y.toInt64 - y) + v * ay + cy) (w * ay + 6 * cy) (6 * cy) acc
    else Stroke.cubicPts (left + 2) a b c d (left + 2) 1 acc

/-- Every sample and join flag agrees with direct evaluation. -/
theorem cubicPts_eq (n : Nat) (a b c d : FPt) (acc : Array (FPt × Bool)) :
    cubicPts n a b c d acc = Stroke.cubicPts n a b c d n 1 acc := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | left + 2 =>
    rw [cubicPts]
    split
    · next ok =>
      have h := samples_eq (left + 2) a b c d ok (left + 1) 0 acc (by omega)
      obtain ⟨x, dx, ddx⟩ := bezNum_fd0 (left + 2) a.x b.x c.x d.x
      obtain ⟨y, dy, ddy⟩ := bezNum_fd0 (left + 2) a.y b.y c.y d.y
      unfold val diff second third at h
      rw [dx, dy, ddx, ddy, x, y] at h
      simp only [Int64.ofInt_add, Int64.ofInt_mul, Int64.ofInt_sub] at h
      exact h
    · rfl

private def step (cfg : Config) (st : SubState) : DSeg → SubState
  | .curveTo b c d =>
    let n := segCount cfg.segCap (flatness st.last b c d) cfg.tol
    ⟨st.done, ⟨cubicPts n st.last b c d st.cur.pts, st.cur.closed, true⟩, st.start, d⟩
  | s => pSeg cfg st s

private theorem step_eq (cfg : Config) : step cfg = pSeg cfg := by
  funext st s
  cases s <;> simp only [step, pSeg, cubicPts_eq]

/-- Stroke subpaths with integer cubic subdivision. -/
def subpaths (cfg : Config) (p : DPath) : Array Sub :=
  let st := p.foldl (step cfg) {}
  st.done.push st.cur

/-- Selector for callers consuming centre lines directly. -/
theorem subpaths_eq : Stroke.subpaths = subpaths := by
  funext cfg p
  simp only [Stroke.subpaths, subpaths, step_eq]

/-- Device stroke with the production dash estimate and solid fallback. -/
def strokeDPath (cfg : Config) (geo : Geo) (style : StrokeStyle) (p : DPath) : Array Edge :=
  let sg := (subpaths cfg p).toList.map fun s => (mkSegs geo.pen geo.metric s.pts, s)
  let dm := dminOf (miterOf style)
  let solid := fun _ : Unit =>
    strokeSubs style dm geo.pen none (sg.map fun x => (x.1, x.2, 0)) #[]
  match dashOf geo style with
  | none => solid ()
  | some dp =>
    let ests := sg.map fun x => (x.1, x.2, dashEstimate dp.1 dp.2.1 x.1)
    if (ests.map (·.2.2)).sum ≤ cfg.maxDashSteps then
      strokeSubs style dm geo.pen (some dp) ests #[]
    else solid ()

/-- Device path compiler selector, for any geometry, style and configuration. -/
theorem strokeDPath_eq : Stroke.strokeDPath = strokeDPath := by
  funext cfg geo style p
  unfold Stroke.strokeDPath strokeDPath
  rw [subpaths_eq]
  rfl

/-- Logical path entry point for the candidate stroke kernel. -/
def strokePath (cfg : Config) (t : Aff) (style : StrokeStyle) (p : Path) : Array Edge :=
  strokeDPath cfg (Geo.make (userToSub t) style.width cfg) style
    (DPath.ofPath cfg.coordLimit t p)

/-- Compiler selector preserving every emitted outline edge, including winding. -/
theorem strokePath_eq : Stroke.strokePath = strokePath := by
  funext cfg t style p
  simp only [Stroke.strokePath, strokePath, strokeDPath_eq]

end LeanGtk.Raster.FastStroke
