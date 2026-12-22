import LeanGtk.Graphics.Stroke

/-!
# Stroking: proofs (Plan.md §4.1 S-6, S-7; task 2.4)

The theorems about `Graphics/Stroke.lean`, **ported** with it from safe-pdf
`SafePdf/Core/Raster/Stroke.lean` at commit `c5e694d63eff613103037b9c273ecb072ad8a8ba`
(sections 1, 2, 3 and 9 there; proofs unchanged apart from names: `LineStyle` → `StrokeStyle`,
`PState` → `SubState`), and the counted twin of the stroker (lean-gtk, task 2.4).

## What is proven

* **Square root** (`sqrtQ_spec`): for `q ≥ 0`, `s = sqrtQ q` satisfies `0 ≤ s`, `s² ≤ q` and
  `q < (s + 1/D)²` with `D = q.den · 2²⁰`; and (`sqrtQ_rel`) for `q > 0`, `1/D ≤ s / 2²⁰`, so
  `s ≤ √q < s·(1 + 2⁻²⁰)`. **Grid rounding** (`gridQ_err`): within `½` of `q · 2¹⁶`.
  **Pen chord count** (`arcCount_eq`): the integer search is the `Rat` search.
* **Size bound (S-7)** (`strokeDPath_size_le`, `subpaths_bound`, `strokePath_size_le`): the
  stroke of a path of `n` commands has at most
  `3·polyCap·(max 2 segCap·n + maxDashSteps + n + 1)` edges, whatever the style, map or dash
  pattern. Every emitted polygon has at most `polyCap = 4·arcCap` vertices.
* **Work bound (S-6)** (`strokePathC_fst`, `strokePathC_steps_le`): the counted twin
  `strokePathC` computes the same edges and counts one step per path command, per flattened
  point, per chord, per iteration of the solid and dash loops and per subpath end; the count is
  at most `n + 3·max 2 segCap·n + maxDashSteps + n + 1`. Each step emits at most `3·polyCap`
  edges (the per-step lemmas `emit_size` … `dashLoop_size`).
* **Totality** by construction (folds, structural recursion, fuel with proven bounds).
-/

namespace LeanGtk.Raster.Stroke

open LeanGtk
open LeanGtk.Raster

/-! ## Square roots, grid rounding, chord count of the pen -/

/-- `sqrtQ` with the scale `4^sqrtBits` written out. -/
theorem sqrtQ_eq (q : Rat) :
    sqrtQ q = ((q.num.toNat * q.den * 4 ^ sqrtBits).sqrt : Rat) / (sqrtDen q : Rat) := rfl

private theorem rat_eq_div (q : Rat) (hq : 0 ≤ q) : q = (q.num.toNat : Rat) / (q.den : Rat) := by
  have h1 : (q.num.toNat : Int) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  have h2 : ((q.num.toNat : Nat) : Rat) = ((q.num : Int) : Rat) := by
    rw [← h1]; rfl
  have h3 := Rat.num_divInt_den q
  rw [Rat.divInt_eq_div] at h3
  rw [h2]; exact h3.symm

/-- For `D > 0`: `(r/D)² ≤ N/D²` iff `r² ≤ N` — the cast step of `sqrtQ_spec`. -/
private theorem sq_div_le {r N D : Nat} (hD : 0 < D) (h : r * r ≤ N) :
    (r : Rat) / D * ((r : Rat) / D) ≤ (N : Rat) / ((D : Rat) * D) := by
  have hD' : (0 : Rat) < D := Rat.natCast_lt_natCast.mpr hD
  have hDD : (0 : Rat) < (D : Rat) * D := Rat.mul_pos hD' hD'
  have hc : ((r * r : Nat) : Rat) ≤ (N : Rat) := Rat.natCast_le_natCast.mpr h
  have e : (r : Rat) / D * ((r : Rat) / D) = ((r * r : Nat) : Rat) / ((D : Rat) * D) := by
    rw [Rat.natCast_mul]; have : (D : Rat) ≠ 0 := Rat.ne_of_gt hD'; grind
  rw [e]
  exact Rat.mul_le_mul_of_nonneg_right hc (Rat.le_of_lt (Rat.inv_pos.mpr hDD))

/-- For `D > 0`: `N < (r+1)²` gives `N/D² < ((r+1)/D)²`. -/
private theorem lt_sq_div {r N D : Nat} (hD : 0 < D) (h : N < (r + 1) * (r + 1)) :
    (N : Rat) / ((D : Rat) * D) < ((r : Rat) / D + 1 / D) * ((r : Rat) / D + 1 / D) := by
  have hD' : (0 : Rat) < D := Rat.natCast_lt_natCast.mpr hD
  have hDD : (0 : Rat) < (D : Rat) * D := Rat.mul_pos hD' hD'
  have hc : (N : Rat) < (((r + 1) * (r + 1) : Nat) : Rat) := Rat.natCast_lt_natCast.mpr h
  have e : ((r : Rat) / D + 1 / D) * ((r : Rat) / D + 1 / D) =
      (((r + 1) * (r + 1) : Nat) : Rat) / ((D : Rat) * D) := by
    rw [Rat.natCast_mul, Rat.natCast_add]; have : (D : Rat) ≠ 0 := Rat.ne_of_gt hD'
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [h1]; grind
  rw [e]
  exact Rat.mul_lt_mul_of_pos_right hc (Rat.inv_pos.mpr hDD)

/-- `num · den · 4^K / (den · 2^K)² = num / den`. -/
private theorem sqrt_scale (n d : Nat) (hd : 0 < d) :
    ((n * d * 4 ^ sqrtBits : Nat) : Rat) / (((d * 2 ^ sqrtBits : Nat) : Rat) *
      ((d * 2 ^ sqrtBits : Nat) : Rat)) = (n : Rat) / (d : Rat) := by
  have h4 : (4 : Nat) ^ sqrtBits = 2 ^ sqrtBits * 2 ^ sqrtBits := by
    rw [show (4 : Nat) = 2 * 2 from rfl, Nat.mul_pow]
  rw [h4]
  have hd' : (d : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_lt_natCast.mpr hd)
  have hp : ((2 ^ sqrtBits : Nat) : Rat) ≠ 0 :=
    Rat.ne_of_gt (Rat.natCast_lt_natCast.mpr (Nat.two_pow_pos _))
  simp only [Rat.natCast_mul]
  grind

/-- **Square-root bound.** For `q ≥ 0`, `s = sqrtQ q` satisfies `0 ≤ s`, `s² ≤ q < (s + 1/D)²`
with `D = sqrtDen q = q.den · 2^20`. -/
theorem sqrtQ_spec (q : Rat) (hq : 0 ≤ q) :
    0 ≤ sqrtQ q ∧ sqrtQ q * sqrtQ q ≤ q ∧
      q < (sqrtQ q + 1 / (sqrtDen q : Rat)) * (sqrtQ q + 1 / (sqrtDen q : Rat)) := by
  have hD : 0 < sqrtDen q := Nat.mul_pos q.den_pos (Nat.two_pow_pos _)
  have hD' : (0 : Rat) < (sqrtDen q : Rat) := Rat.natCast_lt_natCast.mpr hD
  have e := sqrt_scale q.num.toNat q.den q.den_pos
  rw [← rat_eq_div q hq] at e
  have hs1 := Nat.sqrt_le (q.num.toNat * q.den * 4 ^ sqrtBits)
  have hs2 := Nat.lt_succ_sqrt (q.num.toNat * q.den * 4 ^ sqrtBits)
  refine ⟨?_, ?_, ?_⟩
  · simp only [sqrtQ_eq]
    exact Rat.mul_nonneg (Rat.natCast_nonneg) (Rat.le_of_lt (Rat.inv_pos.mpr hD'))
  · have h := sq_div_le hD hs1
    have e' : ((q.num.toNat * q.den * 4 ^ sqrtBits : Nat) : Rat) /
        ((sqrtDen q : Rat) * (sqrtDen q : Rat)) = q := e
    rw [e'] at h; exact h
  · have h := lt_sq_div (r := (q.num.toNat * q.den * 4 ^ sqrtBits).sqrt) hD hs2
    have e' : ((q.num.toNat * q.den * 4 ^ sqrtBits : Nat) : Rat) /
        ((sqrtDen q : Rat) * (sqrtDen q : Rat)) = q := e
    rw [e'] at h; exact h

/-- **Relative precision.** For `q > 0` the absolute error bound `1/D` of `sqrtQ_spec` is at
most `s / 2^20`: `s ≤ √q < s·(1 + 2⁻²⁰)`. -/
theorem sqrtQ_rel (q : Rat) (hq : 0 < q) :
    1 / (sqrtDen q : Rat) ≤ sqrtQ q / ((2 ^ sqrtBits : Nat) : Rat) := by
  have hn : 1 ≤ q.num.toNat := by
    have h0 : 0 ≤ q.num := Rat.num_nonneg.mpr (Rat.le_of_lt hq)
    have h1 : q.num ≠ 0 := fun h => Rat.ne_of_gt hq (Rat.num_eq_zero.mp h)
    omega
  -- `N ≥ 4^K`, so `⌊√N⌋ ≥ 2^K`.
  have hN : 4 ^ sqrtBits ≤ q.num.toNat * q.den * 4 ^ sqrtBits :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos hn q.den_pos)
  have hr : 2 ^ sqrtBits ≤ (q.num.toNat * q.den * 4 ^ sqrtBits).sqrt := by
    have h2 := Nat.lt_succ_sqrt (q.num.toNat * q.den * 4 ^ sqrtBits)
    generalize q.num.toNat * q.den * 4 ^ sqrtBits = N at hN h2
    generalize N.sqrt = r at h2
    have h4 : (4 : Nat) ^ sqrtBits = 2 ^ sqrtBits * 2 ^ sqrtBits := by
      rw [show (4 : Nat) = 2 * 2 from rfl, Nat.mul_pow]
    rw [h4] at hN
    generalize 2 ^ sqrtBits = t at hN ⊢
    refine Nat.le_of_not_lt fun hlt => ?_
    have := Nat.mul_le_mul (Nat.succ_le_of_lt hlt) (Nat.succ_le_of_lt hlt)
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 (Nat.le_trans this hN))
  have hD : 0 < sqrtDen q := Nat.mul_pos q.den_pos (Nat.two_pow_pos _)
  have hD' : (0 : Rat) < (sqrtDen q : Rat) := Rat.natCast_lt_natCast.mpr hD
  have hP' : (0 : Rat) < ((2 ^ sqrtBits : Nat) : Rat) :=
    Rat.natCast_lt_natCast.mpr (Nat.two_pow_pos _)
  have hr' : ((2 ^ sqrtBits : Nat) : Rat) ≤ ((q.num.toNat * q.den * 4 ^ sqrtBits).sqrt : Rat) :=
    Rat.natCast_le_natCast.mpr hr
  simp only [sqrtQ_eq]
  generalize ((q.num.toNat * q.den * 4 ^ sqrtBits).sqrt : Rat) = R at hr'
  generalize ((2 ^ sqrtBits : Nat) : Rat) = P at hP' hr'
  generalize (sqrtDen q : Rat) = D at hD'
  have : 1 / D * P ≤ R / D := by
    have := Rat.mul_le_mul_of_nonneg_right hr' (Rat.le_of_lt (Rat.inv_pos.mpr hD'))
    simp only [Rat.div_def] at this ⊢; grind
  have hPinv : 0 < P⁻¹ := Rat.inv_pos.mpr hP'
  have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt hPinv)
  have hP0 : P ≠ 0 := Rat.ne_of_gt hP'
  simp only [Rat.div_def] at this ⊢; grind

/-- **Grid rounding error.** `gridQ q` is within `½` of `q · 2¹⁶`:
`−den < 2·(gridQ q · den − num · 2¹⁶) ≤ den`. -/
theorem gridQ_err (q : Rat) :
    -(q.den : Int) < 2 * (gridQ q * q.den - q.num * fone) ∧
      2 * (gridQ q * q.den - q.num * fone) ≤ q.den :=
  roundDivI_err _ _ (by have := q.den_pos; omega)

/-- The integer test is the `Rat` test. -/
theorem arcCountGoI_eq (r2 : Rat) (tol : Nat) :
    ∀ m fuel, arcCountGoI r2.num r2.den tol m fuel = arcCountGo r2 tol m fuel := by
  intro m fuel
  induction fuel generalizing m with
  | zero => rfl
  | succ fuel ih =>
    simp only [arcCountGoI, arcCountGo, ih]
    have hk : (4 * (tol : Rat) * tol * ((m : Rat) * m * m * m)) =
        ((4 * tol * tol * (m * m * m * m) : Nat) : Rat) := by
      simp only [Rat.natCast_mul]; rfl
    have hle : (r2 ≤ ((4 * tol * tol * (m * m * m * m) : Nat) : Rat)) ↔
        r2.num ≤ ((4 * tol * tol * (m * m * m * m) * r2.den : Nat) : Int) := by
      rw [Rat.le_iff]
      simp only [Rat.num_natCast, Rat.den_natCast, Int.natCast_mul]
      simp
    rw [hk]
    by_cases h : r2 ≤ ((4 * tol * tol * (m * m * m * m) : Nat) : Rat)
    · simp only [h, hle.mp h, ↓reduceIte]
    · have h' : ¬ r2.num ≤ ((4 * tol * tol * (m * m * m * m) * r2.den : Nat) : Int) :=
        fun h' => h (hle.mpr h')
      simp only [h, h', ↓reduceIte]

/-- `arcCount` is the least-`m` search over `Rat` (`arcCountGo`). -/
theorem arcCount_eq (cap : Nat) (r2 : Rat) (tol : Nat) :
    arcCount cap r2 tol = min cap (arcCountGo r2 tol 1 (cap - 1)) := by
  rw [arcCount, arcCountGoI_eq]


/-! ## Edge counts (safe-pdf section 9, "Work bound (S3)"; lean-gtk S-7) -/

private theorem pushPoly_fold (pts : List FPt) : ∀ (es : Array Edge) (l : FPt),
    (pts.foldl (fun (acc : Array Edge × FPt) q => (pushLine acc.1 acc.2 q, q)) (es, l)).1.size ≤
      es.size + pts.length := by
  induction pts with
  | nil => intro es l; simp
  | cons q rest ih =>
    intro es l
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (pushLine es l q) q
    have h2 := pushLine_size es l q
    omega

/-- A polygon of `n` vertices adds at most `n` edges. -/
theorem pushPoly_size (es : Array Edge) (pts : Array FPt) :
    (pushPoly es pts).size ≤ es.size + pts.size := by
  unfold pushPoly
  split
  · omega
  · next l _ =>
    rw [← Array.foldl_toList]
    have := pushPoly_fold pts.toList es l
    simp only [Array.length_toList] at this
    exact this

/-- Every emitted polygon adds at most `pen.polyCap` edges. -/
theorem emit_size (pen : Pen) (es : Array Edge) (pts : Array FPt) :
    (emit pen es pts).size ≤ es.size + pen.polyCap := by
  unfold emit
  split
  · rename_i h
    have := pushPoly_size es (if areaNeg pts = true then pts.reverse else pts)
    have hs : (if areaNeg pts = true then pts.reverse else pts).size = pts.size := by
      split <;> simp
    omega
  · omega

/-- A start cap adds at most `pen.polyCap` edges. -/
theorem capStart_size (cap : LineCap) (pen : Pen) (es : Array Edge) (g : SegG) (c : Ctr) :
    (capStart cap pen es g c).size ≤ es.size + pen.polyCap := by
  unfold capStart; split
  · omega
  · exact emit_size _ _ _
  · exact emit_size _ _ _

/-- An end cap adds at most `pen.polyCap` edges. -/
theorem capEnd_size (cap : LineCap) (pen : Pen) (es : Array Edge) (g : SegG) (c : Ctr) :
    (capEnd cap pen es g c).size ≤ es.size + pen.polyCap := by
  unfold capEnd; split
  · omega
  · exact emit_size _ _ _
  · exact emit_size _ _ _

/-- A dot adds at most `pen.polyCap` edges. -/
theorem dot_size (cap : LineCap) (pen : Pen) (es : Array Edge) (g : SegG) (c : Ctr) :
    (dot cap pen es g c).size ≤ es.size + pen.polyCap := by
  unfold dot; split
  · omega
  · exact emit_size _ _ _
  · exact emit_size _ _ _

/-- A join adds at most `pen.polyCap` edges. -/
theorem join_size (jn : LineJoin) (dm : Int) (pen : Pen) (es : Array Edge) (g1 g2 : SegG) :
    (join jn dm pen es g1 g2).size ≤ es.size + pen.polyCap := by
  unfold join
  dsimp only
  repeat' split
  all_goals first | exact emit_size _ _ _ | omega

/-- The end of a dash adds at most `3·pen.polyCap` edges. -/
theorem dashEnd_size (line : StrokeStyle) (pen : Pen) (es : Array Edge) (g : SegG) (d : DashSt) :
    (dashEnd line pen es g d).size ≤ es.size + 3 * pen.polyCap := by
  unfold dashEnd
  split
  · have := dot_size line.cap pen es g (.ofPt (along g d.s)); omega
  · dsimp only
    have h1 : (if d.fresh = true then capStart line.cap pen es g (.ofPt (along g d.s)) else es).size ≤
        es.size + pen.polyCap := by
      split
      · exact capStart_size _ _ _ _ _
      · omega
    have h2 := emit_size pen (if d.fresh = true then capStart line.cap pen es g (.ofPt (along g d.s)) else es)
      (quadPts g (.ofPt (along g d.s)) (.ofPt (along g (d.s + d.rem))))
    have h3 := capEnd_size line.cap pen
      (emit pen (if d.fresh = true then capStart line.cap pen es g (.ofPt (along g d.s)) else es)
        (quadPts g (.ofPt (along g d.s)) (.ofPt (along g (d.s + d.rem))))) g (.ofPt (along g (d.s + d.rem)))
    omega

/-- A dash running through a vertex adds at most `3·pen.polyCap` edges. -/
theorem dashThrough_size (line : StrokeStyle) (dm : Int) (pen : Pen) (segs : Array SegG)
    (es : Array Edge) (g : SegG) (d : DashSt) :
    (dashThrough line dm pen segs es g d).size ≤ es.size + 3 * pen.polyCap := by
  unfold dashThrough
  dsimp only
  generalize hE1 : (if d.fresh = true then capStart line.cap pen es g (.ofPt (along g d.s)) else es) = e1
  have h1 : e1.size ≤ es.size + pen.polyCap := by
    rw [← hE1]; split
    · exact capStart_size _ _ _ _ _
    · omega
  generalize hE2 : emit pen e1 (quadPts g (.ofPt (along g d.s)) (.ofFPt g.q)) = e2
  have h2 : e2.size ≤ e1.size + pen.polyCap := by rw [← hE2]; exact emit_size _ _ _
  split
  · have := join_size line.join dm pen e2 g (by assumption); omega
  · have := capEnd_size line.cap pen e2 g (.ofFPt g.q); omega

/-- **Dash walk bound.** Each fuel step adds at most `3·pen.polyCap` edges. -/
theorem dashLoop_size (line : StrokeStyle) (dm : Int) (pen : Pen) (segs : Array SegG)
    (arr : Array Rat) : ∀ (fuel : Nat) (d : DashSt) (es : Array Edge),
    (dashLoop line dm pen segs arr fuel d es).size ≤ es.size + 3 * pen.polyCap * fuel
  | 0, _, es => by simp [dashLoop]
  | fuel + 1, d, es => by
    simp only [dashLoop]
    split
    · omega
    · rename_i g _
      split
      · generalize hE : (if d.idx % 2 = 0 then dashEnd line pen es g d else es) = e1
        have h1 : e1.size ≤ es.size + 3 * pen.polyCap := by
          rw [← hE]; split
          · exact dashEnd_size _ _ _ _ _
          · omega
        refine Nat.le_trans (dashLoop_size line dm pen segs arr fuel _ e1) ?_
        rw [Nat.mul_succ]; omega
      · split
        · refine Nat.le_trans (dashLoop_size line dm pen segs arr fuel _ es) ?_
          rw [Nat.mul_succ]; omega
        · generalize hE : (if d.idx % 2 = 0 then dashThrough line dm pen segs es g d else es) = e1
          have h1 : e1.size ≤ es.size + 3 * pen.polyCap := by
            rw [← hE]; split
            · exact dashThrough_size _ _ _ _ _ _ _
            · omega
          refine Nat.le_trans (dashLoop_size line dm pen segs arr fuel _ e1) ?_
          rw [Nat.mul_succ]; omega

private theorem solidStep_size (jn : LineJoin) (dm : Int) (pen : Pen)
    (acc : Array Edge × Option SegG) (g : SegG) :
    (solidStep jn dm pen acc g).1.size ≤ acc.1.size + 2 * pen.polyCap := by
  unfold solidStep
  split
  · have := emit_size pen acc.1 (quadPts g (.ofFPt g.p) (.ofFPt g.q)); dsimp only; omega
  · rename_i g0 _
    have h1 := join_size jn dm pen acc.1 g0 g
    have h2 := emit_size pen (join jn dm pen acc.1 g0 g) (quadPts g (.ofFPt g.p) (.ofFPt g.q))
    dsimp only; omega

private theorem solid_fold (jn : LineJoin) (dm : Int) (pen : Pen) : ∀ (l : List SegG)
    (acc : Array Edge × Option SegG),
    (l.foldl (solidStep jn dm pen) acc).1.size ≤ acc.1.size + 2 * pen.polyCap * l.length
  | [], acc => by simp
  | g :: rest, acc => by
    simp only [List.foldl_cons, List.length_cons]
    have h1 := solidStep_size jn dm pen acc g
    have h3 := solid_fold jn dm pen rest (solidStep jn dm pen acc g)
    rw [Nat.mul_succ]; omega

/-- A solid subpath of `k` chords adds at most `pen.polyCap·(2k + 2)` edges. -/
theorem solidSub_size (line : StrokeStyle) (dm : Int) (pen : Pen) (segs : Array SegG)
    (closed : Bool) (es : Array Edge) :
    (solidSub line dm pen segs closed es).size ≤ es.size + pen.polyCap * (2 * segs.size + 2) := by
  unfold solidSub
  dsimp only
  have h0 := solid_fold line.join dm pen segs.toList (es, none)
  rw [Array.foldl_toList, Array.length_toList] at h0
  simp only at h0
  generalize segs.foldl _ (es, none) = r at h0
  have e : pen.polyCap * (2 * segs.size + 2) = 2 * pen.polyCap * segs.size + 2 * pen.polyCap := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm pen.polyCap 2]
  split
  · next g0 gl _ _ =>
    split
    · have := join_size line.join dm pen r.1 gl g0; omega
    · have h1 := capStart_size line.cap pen r.1 g0 (.ofFPt g0.p)
      have h2 := capEnd_size line.cap pen (capStart line.cap pen r.1 g0 (.ofFPt g0.p)) gl (.ofFPt gl.q)
      omega
  · omega

/-- One subpath adds at most `3·pen.polyCap·(k + est + 1)` edges (`k` chords, dash budget
`est`). -/
theorem strokeSub_size (line : StrokeStyle) (dm : Int) (pen : Pen)
    (dash : Option (Array Rat × Rat × Rat)) (segs : Array SegG) (sub : Sub) (est : Nat)
    (es : Array Edge) :
    (strokeSub line dm pen dash segs sub est es).size ≤
      es.size + 3 * pen.polyCap * (segs.size + est + 1) := by
  unfold strokeSub
  have hp : pen.polyCap ≤ 3 * pen.polyCap * (segs.size + est + 1) := by
    have : 3 * pen.polyCap * 1 ≤ 3 * pen.polyCap * (segs.size + est + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  split
  · split
    · split
      · exact Nat.le_trans (dot_size _ _ _ _ _) (by omega)
      · omega
    · omega
  · split
    · have := solidSub_size line dm pen segs sub.closed es
      have : pen.polyCap * (2 * segs.size + 2) ≤ 3 * pen.polyCap * (segs.size + est + 1) := by
        rw [Nat.mul_comm 3 pen.polyCap, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
      omega
    · exact dashLoop_size line dm pen segs _ _ _ _

/-- The cost measure of a list of planned subpaths: `Σ (k + est + 1)`. -/
def planCost (l : List (Array SegG × Sub × Nat)) : Nat :=
  (l.map fun x => x.1.size + x.2.2 + 1).sum

/-- All subpaths: at most `3·pen.polyCap·planCost` edges. -/
theorem strokeSubs_size (line : StrokeStyle) (dm : Int) (pen : Pen)
    (dash : Option (Array Rat × Rat × Rat)) :
    ∀ (l : List (Array SegG × Sub × Nat)) (es : Array Edge),
    (strokeSubs line dm pen dash l es).size ≤ es.size + 3 * pen.polyCap * planCost l
  | [], es => by simp [strokeSubs, planCost]
  | (segs, sub, est) :: rest, es => by
    simp only [strokeSubs, planCost, List.map_cons, List.sum_cons]
    have h1 := strokeSub_size line dm pen dash segs sub est es
    have h2 := strokeSubs_size line dm pen dash rest (strokeSub line dm pen dash segs sub est es)
    simp only [planCost] at h2
    rw [Nat.mul_add]; omega

private theorem mkSegs_fold (pen : Pen) (metric : Metric) : ∀ (l : List (FPt × Bool))
    (acc : Array SegG × FPt × Bool),
    (l.foldl (fun (acc : Array SegG × FPt × Bool) (q : FPt × Bool) =>
      if q.1 = acc.2.1 then acc else (acc.1.push (mkSeg pen metric acc.2.1 q.1 acc.2.2), q))
      acc).1.size ≤ acc.1.size + l.length
  | [], acc => by simp
  | q :: rest, acc => by
    simp only [List.foldl_cons, List.length_cons]
    split
    · have := mkSegs_fold pen metric rest acc; omega
    · have := mkSegs_fold pen metric rest (acc.1.push (mkSeg pen metric acc.2.1 q.1 acc.2.2), q)
      simp only [Array.size_push] at this; omega

/-- A subpath of `n` points has at most `n` chords. -/
theorem mkSegs_size (pen : Pen) (metric : Metric) (pts : Array (FPt × Bool)) :
    (mkSegs pen metric pts).size ≤ pts.size := by
  unfold mkSegs
  split
  · simp
  · next p0 s0 _ =>
    rw [← Array.foldl_toList]
    have := mkSegs_fold pen metric pts.toList (#[], p0, s0)
    simp only [Array.length_toList, List.size_toArray, List.length_nil] at this
    simpa using this

/-- Total number of flattened points of a list of subpaths. -/
def ptCount (l : List Sub) : Nat := (l.map fun s => s.pts.size).sum

private theorem planCost_le (pen : Pen) (metric : Metric) (f : Array SegG × Sub → Nat) :
    ∀ l : List Sub,
    planCost ((l.map fun s => (mkSegs pen metric s.pts, s)).map fun x => (x.1, x.2, f x)) ≤
      ptCount l + (l.map fun s => f (mkSegs pen metric s.pts, s)).sum + l.length
  | [] => by simp [planCost, ptCount]
  | s :: rest => by
    have ih := planCost_le pen metric f rest
    have h := mkSegs_size pen metric s.pts
    simp only [planCost, ptCount, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

private theorem sum_ests (pen : Pen) (metric : Metric) (f : Array SegG × Sub → Nat)
    (l : List Sub) :
    (((l.map fun s => (mkSegs pen metric s.pts, s)).map
      fun x => (x.1, x.2, f x)).map (·.2.2)).sum =
      (l.map fun s => f (mkSegs pen metric s.pts, s)).sum := by
  induction l with
  | nil => simp
  | cons s rest ih => simp only [List.map_cons, List.sum_cons]; rw [ih]

/-- **Size bound for stroking (flattened form; safe-pdf's S3 work bound).** For the subpaths `subs` of a device
path, the stroke has at most `3·pen.polyCap·(P + cfg.maxDashSteps + S)` edges, with `P` the
number of flattened points and `S` the number of subpaths. -/
theorem strokeDPath_size_le (cfg : Config) (geo : Geo) (line : StrokeStyle) (p : DPath) :
    (strokeDPath cfg geo line p).size ≤
      3 * geo.pen.polyCap * (ptCount (subpaths cfg p).toList + cfg.maxDashSteps +
        (subpaths cfg p).toList.length) := by
  unfold strokeDPath
  dsimp only
  generalize (subpaths cfg p).toList = subs
  have hz : (subs.map fun (_ : Sub) => (0 : Nat)).sum = 0 := by
    induction subs with
    | nil => rfl
    | cons s rest ih => simp only [List.map_cons, List.sum_cons]; rw [ih]
  have hsolid := planCost_le geo.pen geo.metric (fun _ => 0) subs
  rw [hz] at hsolid
  have hmono : ∀ c, c ≤ ptCount subs + subs.length →
      3 * geo.pen.polyCap * c ≤
        3 * geo.pen.polyCap * (ptCount subs + cfg.maxDashSteps + subs.length) :=
    fun c hc => Nat.mul_le_mul_left _ (by omega)
  split
  · have := strokeSubs_size line (dminOf (miterOf line)) geo.pen none
      ((subs.map fun s => (mkSegs geo.pen geo.metric s.pts, s)).map fun x => (x.1, x.2, 0)) #[]
    have := hmono _ (by omega)
    simp only [List.size_toArray, List.length_nil] at *
    omega
  · rename_i dp _
    split
    · rename_i hb
      have hd := planCost_le geo.pen geo.metric (fun x => dashEstimate dp.1 dp.2.1 x.1) subs
      have hs := sum_ests geo.pen geo.metric (fun x => dashEstimate dp.1 dp.2.1 x.1) subs
      rw [hs] at hb
      have := strokeSubs_size line (dminOf (miterOf line)) geo.pen (some dp)
        ((subs.map fun s => (mkSegs geo.pen geo.metric s.pts, s)).map
          fun x => (x.1, x.2, dashEstimate dp.1 dp.2.1 x.1)) #[]
      have := Nat.mul_le_mul_left (3 * geo.pen.polyCap)
        (show planCost ((subs.map fun s => (mkSegs geo.pen geo.metric s.pts, s)).map
          fun x => (x.1, x.2, dashEstimate dp.1 dp.2.1 x.1)) ≤
            ptCount subs + cfg.maxDashSteps + subs.length by omega)
      simp only [List.size_toArray, List.length_nil] at *
      omega
    · have := strokeSubs_size line (dminOf (miterOf line)) geo.pen none
        ((subs.map fun s => (mkSegs geo.pen geo.metric s.pts, s)).map fun x => (x.1, x.2, 0)) #[]
      have := hmono _ (by omega)
      simp only [List.size_toArray, List.length_nil] at *
      omega

private theorem cubicPts_size (n : Nat) (p0 p1 p2 p3 : FPt) : ∀ (fuel k : Nat)
    (acc : Array (FPt × Bool)), (cubicPts n p0 p1 p2 p3 fuel k acc).size ≤ acc.size + fuel
  | 0, _, _ => by simp [cubicPts]
  | fuel + 1, k, acc => by
    simp only [cubicPts]
    have := cubicPts_size n p0 p1 p2 p3 fuel (k + 1)
      (acc.push (if k = n then (p3, false) else (bezAt n k p0 p1 p2 p3, true)))
    simp only [Array.size_push] at this
    omega

private theorem ptCount_push (a : Array Sub) (x : Sub) :
    ptCount (a.push x).toList = ptCount a.toList + x.pts.size := by
  simp [ptCount, Array.toList_push, List.map_append, List.sum_append]

/-- The size measure of a subpath construction state: all points so far. -/
private def pMeasure (st : SubState) : Nat := ptCount st.done.toList + st.cur.pts.size

private theorem pSeg_measure (cfg : Config) (st : SubState) (sg : DSeg) :
    pMeasure (pSeg cfg st sg) ≤ pMeasure st + max 2 cfg.segCap ∧
      (pSeg cfg st sg).done.size ≤ st.done.size + 1 := by
  have hc : 2 ≤ max 2 cfg.segCap := Nat.le_max_left _ _
  have hc' : cfg.segCap ≤ max 2 cfg.segCap := Nat.le_max_right _ _
  cases sg with
  | moveTo p =>
    simp only [pSeg, pMeasure, ptCount_push, Array.size_push]
    simp; omega
  | lineTo p => simp only [pSeg, pMeasure, Array.size_push]; omega
  | curveTo c1 c2 q =>
    simp only [pSeg, pMeasure]
    have h1 := cubicPts_size (segCount cfg.segCap (flatness st.last c1 c2 q) cfg.tol) st.last
      c1 c2 q (segCount cfg.segCap (flatness st.last c1 c2 q) cfg.tol) 1 st.cur.pts
    have h2 := (segCount_spec cfg.segCap (flatness st.last c1 c2 q) cfg.tol
      cfg.one_le_segCap).2.1
    omega
  | closePath =>
    simp only [pSeg, pMeasure, ptCount_push, Array.size_push]
    simp; omega

private theorem pFold_measure (cfg : Config) : ∀ (l : List DSeg) (st : SubState),
    pMeasure (l.foldl (pSeg cfg) st) ≤ pMeasure st + max 2 cfg.segCap * l.length ∧
      (l.foldl (pSeg cfg) st).done.size ≤ st.done.size + l.length
  | [], st => by simp
  | sg :: rest, st => by
    simp only [List.foldl_cons, List.length_cons]
    have h1 := pFold_measure cfg rest (pSeg cfg st sg)
    have h2 := pSeg_measure cfg st sg
    rw [Nat.mul_succ]; omega

/-- **Flattened size.** A device path of `n` segments flattens to at most
`max 2 cfg.segCap · n` points in at most `n + 1` subpaths (`cfg.segCap` chords per curve; a
`closePath` adds 2 points). -/
theorem subpaths_bound (cfg : Config) (p : DPath) :
    ptCount (subpaths cfg p).toList ≤ max 2 cfg.segCap * p.size ∧
      (subpaths cfg p).toList.length ≤ p.size + 1 := by
  simp only [subpaths]
  rw [← Array.foldl_toList]
  have h := pFold_measure cfg p.toList {}
  have h0 : pMeasure ({} : SubState) = 0 := by simp [pMeasure, ptCount]
  simp only [Array.length_toList] at h
  constructor
  · rw [ptCount_push]
    simp only [pMeasure] at h h0
    omega
  · simp only [Array.length_toList, Array.size_push]
    have h3 := h.2
    simp only [List.size_toArray, List.length_nil] at h3
    omega

/-- The pen of `Geo.make` has the configuration's polygon cap. -/
theorem Geo.make_polyCap (L : Aff) (w : Rat) (cfg : Config) :
    (Geo.make L w cfg).pen.polyCap = cfg.polyCap := by
  unfold Geo.make; dsimp only
  repeat' split
  all_goals rfl



/-! ## Size bound of a path (S-7) -/

/-- **Size bound (S-7).** The stroke of a path of `n` commands has at most
`3·polyCap·(max 2 segCap·n + maxDashSteps + n + 1)` edges (all caps from `cfg`), whatever the
style, map or dash pattern. -/
theorem strokePath_size_le (cfg : Config) (t : Aff) (style : StrokeStyle) (p : Path) :
    (strokePath cfg t style p).size ≤
      3 * cfg.polyCap * (max 2 cfg.segCap * p.cmds.size + cfg.maxDashSteps +
        p.cmds.size + 1) := by
  unfold strokePath
  have h1 := strokeDPath_size_le cfg (Geo.make (userToSub t) style.width cfg) style
    (DPath.ofPath cfg.coordLimit t p)
  rw [Geo.make_polyCap] at h1
  have h2 := subpaths_bound cfg (DPath.ofPath cfg.coordLimit t p)
  rw [DPath.ofPath_size] at h2
  refine Nat.le_trans h1 (Nat.mul_le_mul_left _ ?_)
  omega

/-! ## The counted twin (S-6)

`strokeDPathC` is `strokeDPath` with a step counter: one step per device segment, two per
flattened point (making it, then its chord), one per iteration of a solid subpath's chord fold
and one for its end, one per iteration of the dash walk, one for a degenerate subpath. Every
step emits at most `3·polyCap` edges (`emit_size` … `dashLoop_size`). -/

/-- Counted twin of `dashLoop`: the same walk, also counting its iterations. -/
def dashLoopC (style : StrokeStyle) (dm : Int) (pen : Pen) (segs : Array SegG)
    (arr : Array Rat) : Nat → DashSt → Array Edge × Nat → Array Edge × Nat
  | 0, _, acc => acc
  | fuel + 1, d, (es, n) =>
    match segs[d.i]? with
    | none => (es, n + 1)
    | some g =>
      let left := g.len - d.s
      if d.rem ≤ left then
        let es' := if d.idx % 2 = 0 then dashEnd style pen es g d else es
        let idx' := if d.idx + 1 < arr.size then d.idx + 1 else 0
        dashLoopC style dm pen segs arr fuel
          { d with s := d.s + d.rem, idx := idx', rem := arr[idx']?.getD 0, fresh := true }
          (es', n + 1)
      else if left ≤ 0 then
        dashLoopC style dm pen segs arr fuel { d with i := d.i + 1, s := 0 } (es, n + 1)
      else
        let es' := if d.idx % 2 = 0 then dashThrough style dm pen segs es g d else es
        dashLoopC style dm pen segs arr fuel
          { d with i := d.i + 1, s := 0, rem := d.rem - left, fresh := false } (es', n + 1)

/-- The counted dash walk computes `dashLoop`'s edges in at most `fuel` steps. -/
theorem dashLoopC_spec (style : StrokeStyle) (dm : Int) (pen : Pen) (segs : Array SegG)
    (arr : Array Rat) : ∀ (fuel : Nat) (d : DashSt) (es : Array Edge) (n : Nat),
    (dashLoopC style dm pen segs arr fuel d (es, n)).1 = dashLoop style dm pen segs arr fuel d es ∧
      (dashLoopC style dm pen segs arr fuel d (es, n)).2 ≤ n + fuel
  | 0, _, es, n => by simp [dashLoopC, dashLoop]
  | fuel + 1, d, es, n => by
    simp only [dashLoopC, dashLoop]
    cases hg : segs[d.i]? with
    | none => simp
    | some g =>
      simp only
      by_cases h1 : d.rem ≤ g.len - d.s
      · simp only [h1, ↓reduceIte]
        have := dashLoopC_spec style dm pen segs arr fuel
          { d with s := d.s + d.rem, idx := if d.idx + 1 < arr.size then d.idx + 1 else 0,
                   rem := arr[if d.idx + 1 < arr.size then d.idx + 1 else 0]?.getD 0,
                   fresh := true }
          (if d.idx % 2 = 0 then dashEnd style pen es g d else es) (n + 1)
        exact ⟨this.1, by omega⟩
      · simp only [h1, ↓reduceIte]
        by_cases h2 : g.len - d.s ≤ 0
        · simp only [h2, ↓reduceIte]
          have := dashLoopC_spec style dm pen segs arr fuel { d with i := d.i + 1, s := 0 } es
            (n + 1)
          exact ⟨this.1, by omega⟩
        · simp only [h2, ↓reduceIte]
          have := dashLoopC_spec style dm pen segs arr fuel
            { d with i := d.i + 1, s := 0, rem := d.rem - (g.len - d.s), fresh := false }
            (if d.idx % 2 = 0 then dashThrough style dm pen segs es g d else es) (n + 1)
          exact ⟨this.1, by omega⟩

/-- Counted twin of `strokeSub`: the edges and the steps spent on the subpath. -/
def strokeSubC (style : StrokeStyle) (dm : Int) (pen : Pen)
    (dash : Option (Array Rat × Rat × Rat)) (segs : Array SegG) (sub : Sub) (est : Nat)
    (es : Array Edge) : Array Edge × Nat :=
  if segs.size = 0 then (strokeSub style dm pen dash segs sub est es, 1)
  else
    match dash with
    | none => (solidSub style dm pen segs sub.closed es, segs.size + 1)
    | some (arr, _, ph) =>
      let st := dashStartGo arr ph arr.size 0 0
      dashLoopC style dm pen segs arr (segs.size + est + 1) { idx := st.1, rem := st.2 } (es, 0)

/-- `strokeSubC` computes `strokeSub`'s edges in at most `k + est + 1` steps. -/
theorem strokeSubC_spec (style : StrokeStyle) (dm : Int) (pen : Pen)
    (dash : Option (Array Rat × Rat × Rat)) (segs : Array SegG) (sub : Sub) (est : Nat)
    (es : Array Edge) :
    (strokeSubC style dm pen dash segs sub est es).1 = strokeSub style dm pen dash segs sub est es ∧
      (strokeSubC style dm pen dash segs sub est es).2 ≤ segs.size + est + 1 := by
  unfold strokeSubC
  split
  · simp
  · rename_i h
    split
    · simp [strokeSub, h]
    · rename_i arr per ph
      have := dashLoopC_spec style dm pen segs arr (segs.size + est + 1)
        { idx := (dashStartGo arr ph arr.size 0 0).1, rem := (dashStartGo arr ph arr.size 0 0).2 }
        es 0
      simp only [strokeSub, h, ↓reduceIte]
      exact ⟨this.1, by omega⟩

/-- Counted twin of `strokeSubs`. -/
def strokeSubsC (style : StrokeStyle) (dm : Int) (pen : Pen)
    (dash : Option (Array Rat × Rat × Rat)) :
    List (Array SegG × Sub × Nat) → Array Edge × Nat → Array Edge × Nat
  | [], acc => acc
  | (segs, sub, est) :: rest, (es, n) =>
    let r := strokeSubC style dm pen dash segs sub est es
    strokeSubsC style dm pen dash rest (r.1, n + r.2)

/-- `strokeSubsC` computes `strokeSubs`' edges in at most `planCost` steps. -/
theorem strokeSubsC_spec (style : StrokeStyle) (dm : Int) (pen : Pen)
    (dash : Option (Array Rat × Rat × Rat)) :
    ∀ (l : List (Array SegG × Sub × Nat)) (es : Array Edge) (n : Nat),
    (strokeSubsC style dm pen dash l (es, n)).1 = strokeSubs style dm pen dash l es ∧
      (strokeSubsC style dm pen dash l (es, n)).2 ≤ n + planCost l
  | [], es, n => by simp [strokeSubsC, strokeSubs, planCost]
  | (segs, sub, est) :: rest, es, n => by
    simp only [strokeSubsC, strokeSubs, planCost, List.map_cons, List.sum_cons]
    have h1 := strokeSubC_spec style dm pen dash segs sub est es
    generalize strokeSubC style dm pen dash segs sub est es = r at h1 ⊢
    obtain ⟨e', k⟩ := r
    simp only at h1 ⊢
    rw [← h1.1]
    have h2 := strokeSubsC_spec style dm pen dash rest e' (n + k)
    simp only [planCost] at h2
    exact ⟨h2.1, by omega⟩

/-- **Counted twin of the stroker** (`strokeDPath` with a step counter; see the section doc). -/
def strokeDPathC (cfg : Config) (geo : Geo) (style : StrokeStyle) (p : DPath) :
    Array Edge × Nat :=
  let subs := (subpaths cfg p).toList
  let pre := p.size + 2 * ptCount subs
  let sg := subs.map fun s => (mkSegs geo.pen geo.metric s.pts, s)
  let dm := dminOf (miterOf style)
  let dash := dashOf geo style
  match dash with
  | none => strokeSubsC style dm geo.pen none (sg.map fun x => (x.1, x.2, 0)) (#[], pre)
  | some dp =>
    let ests := sg.map fun x => (x.1, x.2, dashEstimate dp.1 dp.2.1 x.1)
    if (ests.map (·.2.2)).sum ≤ cfg.maxDashSteps then
      strokeSubsC style dm geo.pen (some dp) ests (#[], pre)
    else strokeSubsC style dm geo.pen none (sg.map fun x => (x.1, x.2, 0)) (#[], pre)

/-- `strokeDPathC` computes `strokeDPath`'s edges in at most
`#segments + 3·P + maxDashSteps + S` steps (`P` flattened points, `S` subpaths). -/
theorem strokeDPathC_spec (cfg : Config) (geo : Geo) (style : StrokeStyle) (p : DPath) :
    (strokeDPathC cfg geo style p).1 = strokeDPath cfg geo style p ∧
      (strokeDPathC cfg geo style p).2 ≤
        p.size + 3 * ptCount (subpaths cfg p).toList + cfg.maxDashSteps +
          (subpaths cfg p).toList.length := by
  unfold strokeDPathC strokeDPath
  dsimp only
  generalize (subpaths cfg p).toList = subs
  have hz : (subs.map fun (_ : Sub) => (0 : Nat)).sum = 0 := by
    induction subs with
    | nil => rfl
    | cons s rest ih => simp only [List.map_cons, List.sum_cons]; rw [ih]
  have hsolid := planCost_le geo.pen geo.metric (fun _ => 0) subs
  rw [hz] at hsolid
  generalize dashOf geo style = dash
  cases dash with
  | none =>
    dsimp only
    have := strokeSubsC_spec style (dminOf (miterOf style)) geo.pen none
      ((subs.map fun s => (mkSegs geo.pen geo.metric s.pts, s)).map fun x => (x.1, x.2, 0)) #[]
      (p.size + 2 * ptCount subs)
    exact ⟨this.1, by omega⟩
  | some dp =>
    dsimp only
    by_cases hb : ((((subs.map fun s => (mkSegs geo.pen geo.metric s.pts, s)).map
        fun x => (x.1, x.2, dashEstimate dp.1 dp.2.1 x.1)).map (·.2.2)).sum ≤ cfg.maxDashSteps)
    · simp only [hb, ↓reduceIte]
      have hd := planCost_le geo.pen geo.metric (fun x => dashEstimate dp.1 dp.2.1 x.1) subs
      have hs := sum_ests geo.pen geo.metric (fun x => dashEstimate dp.1 dp.2.1 x.1) subs
      rw [hs] at hb
      have := strokeSubsC_spec style (dminOf (miterOf style)) geo.pen (some dp)
        ((subs.map fun s => (mkSegs geo.pen geo.metric s.pts, s)).map
          fun x => (x.1, x.2, dashEstimate dp.1 dp.2.1 x.1)) #[] (p.size + 2 * ptCount subs)
      exact ⟨this.1, by omega⟩
    · simp only [hb, ↓reduceIte]
      have := strokeSubsC_spec style (dminOf (miterOf style)) geo.pen none
        ((subs.map fun s => (mkSegs geo.pen geo.metric s.pts, s)).map fun x => (x.1, x.2, 0)) #[]
        (p.size + 2 * ptCount subs)
      exact ⟨this.1, by omega⟩

/-- Counted twin of `strokePath`. -/
def strokePathC (cfg : Config) (t : Aff) (style : StrokeStyle) (p : Path) : Array Edge × Nat :=
  strokeDPathC cfg (Geo.make (userToSub t) style.width cfg) style
    (DPath.ofPath cfg.coordLimit t p)

/-- The counted twin computes exactly `strokePath`'s edges. -/
theorem strokePathC_fst (cfg : Config) (t : Aff) (style : StrokeStyle) (p : Path) :
    (strokePathC cfg t style p).1 = strokePath cfg t style p :=
  (strokeDPathC_spec cfg _ style _).1

/-- **Work bound (S-6).** Stroking a path of `n` commands takes at most
`n + 3·max 2 segCap·n + maxDashSteps + n + 1` counted steps, whatever the style, map or dash
pattern. -/
theorem strokePathC_steps_le (cfg : Config) (t : Aff) (style : StrokeStyle) (p : Path) :
    (strokePathC cfg t style p).2 ≤
      p.cmds.size + 3 * (max 2 cfg.segCap * p.cmds.size) + cfg.maxDashSteps +
        p.cmds.size + 1 := by
  unfold strokePathC
  have h1 := (strokeDPathC_spec cfg (Geo.make (userToSub t) style.width cfg) style
    (DPath.ofPath cfg.coordLimit t p)).2
  have h2 := subpaths_bound cfg (DPath.ofPath cfg.coordLimit t p)
  rw [DPath.ofPath_size] at h1 h2
  omega

end LeanGtk.Raster.Stroke
