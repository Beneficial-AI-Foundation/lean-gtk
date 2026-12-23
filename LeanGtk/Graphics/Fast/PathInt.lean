import LeanGtk.Graphics.Flatten

/-!
# Paths to device paths without `Rat` normalisation (Plan.md §3.5, §4.2 G-5, §4.12 P-1, §8.4)

`DPath.ofPath` maps every point of a path through an exact affine map and rounds the result to
subpixels. The reference does this in `Rat`, where every product and every sum is brought to
lowest terms: eight operations and more than a dozen greatest common divisors per point.
Rounding does not depend on the representation of a fraction (`toSub_of_eq`), so none of them is
needed.

* `Row.make` writes one row of the map over a common denominator, once per path.
* `Row.eval` evaluates and rounds one coordinate in 64 bits. The row carries the largest
  numerator and denominator for which nothing can overflow (`Row.lim`); any other input takes
  the exact `Rat` expression.
* Degree elevation of a quadratic adds the source points first: `t(p) + 2/3 (t(c) − t(p))` is
  `t` at `(p + 2c)/3`.
* The state holds *source* points, so a line or a cubic never evaluates a point twice.

`DPath.ofPath_eq_fast` and `flattenPath_eq_fast` hold for all inputs and are `@[csimp]`: compiled
code that imports this file runs the fast versions. The definitions in `Graphics/Flatten.lean`
remain the specification.
-/

namespace LeanGtk.Raster.PathInt

open LeanGtk

/-- A rational times its denominator is its numerator. -/
private theorem mul_den' (q : Rat) : q * (q.den : Rat) = (q.num : Rat) := by
  have h : (q.num : Rat) / (q.den : Rat) = q := by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  have hne : (q.den : Rat) ≠ 0 := by
    have := Rat.natCast_lt_natCast.mpr q.den_pos; simp at this; grind
  generalize (q.den : Rat) = d at *
  rw [← h]; grind

/-- **Rounding ignores the representation**: `toSub q` can be computed from any fraction `a / d`
equal to `q`, reduced or not. -/
theorem toSub_of_eq {q : Rat} {a d : Int} (hd : 0 < d) (h : q * (d : Rat) = (a : Rat)) :
    toSub q = roundDivI (a * 256) d := by
  have hp : (0 : Int) < (q.den : Int) := by have := q.den_pos; omega
  have hq : q * (q.den : Rat) = (q.num : Rat) := mul_den' q
  have hc : q.num * d = a * (q.den : Int) := by
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul, Rat.intCast_natCast]
    rw [← hq, ← h]; grind
  unfold toSub roundDivI subUnit
  have e1 : d * (2 * (q.num * 256) + (q.den : Int)) = (q.den : Int) * (2 * (a * 256) + d) := by
    grind
  have e2 : d * (2 * (q.den : Int)) = (q.den : Int) * (2 * d) := by grind
  rw [← Int.mul_ediv_mul_of_pos _ _ hd, e1, e2, Int.mul_ediv_mul_of_pos _ _ hp]

/-- The range budget of a row, `2⁵⁰`: three products below it, times 256, stay below `2⁶⁰`. -/
@[noinline] def budget : Nat := 2 ^ 50

/-- One row of an affine map, `u ↦ (a·u + c·v + e) / d` for the main coordinate `u` and the cross
coordinate `v`, in 64 bits. -/
structure Row where
  /-- Factor of the main coordinate. -/
  a : Int64
  /-- Factor of the cross coordinate, 0 for an upright map. -/
  c : Int64
  /-- Translation. -/
  e : Int64
  /-- The common denominator. -/
  d : Int64
  /-- Bound on numerators and denominators for exact 64-bit evaluation. 0 switches it off. -/
  lim : Nat
  deriving Inhabited

/-- The row `a·u + c·v + e` over the product of the three denominators. -/
def Row.make (a c e : Rat) : Row :=
  let ce := c.den * e.den
  let d := a.den * ce
  let a' := a.num * (ce : Int)
  let c' := c.num * ((a.den * e.den : Nat) : Int)
  let e' := e.num * ((a.den * c.den : Nat) : Int)
  let m := max (max a'.natAbs c'.natAbs) (max e'.natAbs d)
  ⟨a'.toInt64, c'.toInt64, e'.toInt64, (d : Int).toInt64, budget / m⟩

/-- Evaluate a row at `(n/m, k/m)` and round to subpixels, in 64 bits. -/
@[inline] def Row.core (r : Row) (n k m : Int64) : Int :=
  (roundDivW ((r.a * n + r.c * k + r.e * m) * 256) (r.d * m)).toInt

/-- Within the row's limit the 64-bit evaluation is the exact rounding of any `q` that equals
the row at `(n/m, k/m)`. -/
private theorem core_eq (a c e : Rat) (n k : Int) (m : Nat) (hm : 0 < m)
    (hn : n.natAbs ≤ (Row.make a c e).lim) (hk : k.natAbs ≤ (Row.make a c e).lim)
    (hl : m ≤ (Row.make a c e).lim) (q : Rat)
    (hq : q * (m : Rat) = a * (n : Rat) + c * (k : Rat) + e * (m : Rat)) :
    (Row.make a c e).core n.toInt64 k.toInt64 (m : Int).toInt64 = toSub q := by
  have ha := mul_den' a
  have hc := mul_den' c
  have he := mul_den' e
  have pa := a.den_pos
  have pc := c.den_pos
  have pe := e.den_pos
  unfold Row.core
  simp only [Row.make] at hn hk hl ⊢
  generalize hA : a.num * ((c.den * e.den : Nat) : Int) = A at *
  generalize hC : c.num * ((a.den * e.den : Nat) : Int) = C at *
  generalize hE : e.num * ((a.den * c.den : Nat) : Int) = E at *
  have hD0 : 0 < a.den * (c.den * e.den) := Nat.mul_pos pa (Nat.mul_pos pc pe)
  have qa : a * ((a.den * (c.den * e.den) : Nat) : Rat) = (A : Rat) := by
    rw [← hA]; simp only [Rat.intCast_mul, Rat.natCast_mul, Rat.intCast_natCast, ← ha]; grind
  have qc : c * ((a.den * (c.den * e.den) : Nat) : Rat) = (C : Rat) := by
    rw [← hC]; simp only [Rat.intCast_mul, Rat.natCast_mul, Rat.intCast_natCast, ← hc]; grind
  have qe : e * ((a.den * (c.den * e.den) : Nat) : Rat) = (E : Rat) := by
    rw [← hE]; simp only [Rat.intCast_mul, Rat.natCast_mul, Rat.intCast_natCast, ← he]; grind
  generalize a.den * (c.den * e.den) = D at *
  generalize hM : max (max A.natAbs C.natAbs) (max E.natAbs D) = M at *
  generalize hL : budget / M = L at *
  have hML : M * L ≤ 2 ^ 50 := by rw [← hL]; exact Nat.mul_div_le _ _
  have bound (u v : Int) (hu : u.natAbs ≤ M) (hv : v.natAbs ≤ L) : (u * v).natAbs ≤ 2 ^ 50 := by
    rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul hu hv) hML
  have b1 := bound A n (by omega) hn
  have b2 := bound C k (by omega) hk
  have b3 := bound E m (by omega) (by omega)
  have b4 := bound D m (by omega) (by omega)
  have p4 : (0 : Int) < (D : Int) * (m : Int) := Int.mul_pos (by omega) (by omega)
  have e1 : (A.toInt64 * n.toInt64 + C.toInt64 * k.toInt64 + E.toInt64 * (m : Int).toInt64) * 256
      = ((A * n + C * k + E * m) * 256).toInt64 := by
    show (Int64.ofInt A * Int64.ofInt n + Int64.ofInt C * Int64.ofInt k +
      Int64.ofInt E * Int64.ofInt m) * 256 = Int64.ofInt ((A * n + C * k + E * m) * 256)
    simp only [Int64.ofInt_add, Int64.ofInt_mul]; rfl
  have e2 : (D : Int).toInt64 * (m : Int).toInt64 = ((D : Int) * (m : Int)).toInt64 :=
    (Int64.ofInt_mul _ _).symm
  rw [e1, e2]
  have t1 := toInt64_toInt (v := (A * n + C * k + E * m) * 256) (by omega) (by omega)
  have t2 := toInt64_toInt (v := (D : Int) * (m : Int)) (by omega) (by omega)
  rw [roundDivW_toInt _ _ (by rw [t1]; omega) (by rw [t2]; omega) (by rw [t2]; omega), t1, t2]
  symm
  apply toSub_of_eq p4
  simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast, ← qa, ← qc, ← qe]
  calc q * ((D : Rat) * m) = (q * m) * D := by grind
    _ = _ := by rw [hq]; grind

/-- One mapped and rounded coordinate: `toSub (a·u + c·v + e)` for the row `r` of `(a, c, e)`.
An upright row ignores `v`. -/
@[inline] def Row.eval (r : Row) (a c e u v : Rat) : Int :=
  if u.num.natAbs ≤ r.lim && u.den ≤ r.lim then
    if c.num == 0 then r.core u.num.toInt64 0 (u.den : Int).toInt64
    else if v.den == u.den && v.num.natAbs ≤ r.lim then
      r.core u.num.toInt64 v.num.toInt64 (u.den : Int).toInt64
    else toSub (a * u + c * v + e)
  else toSub (a * u + c * v + e)

/-- Exact for every map and every point. -/
theorem Row.eval_eq (a c e u v : Rat) :
    (Row.make a c e).eval a c e u v = toSub (a * u + c * v + e) := by
  have hu := mul_den' u
  have hv := mul_den' v
  unfold Row.eval
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    split
    · rename_i hc
      have c0 : c = 0 := Rat.num_eq_zero.mp (eq_of_beq hc)
      refine core_eq a c e u.num 0 u.den u.den_pos h.1 (by simp) h.2 _ ?_
      rw [← hu, c0]; grind
    split
    · rename_i hw
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
      refine core_eq a c e u.num v.num u.den u.den_pos h.1 hw.2 h.2 _ ?_
      rw [← hu, ← hv, hw.1]; grind
    · rfl
  · rfl

/-- The elevated control point of a quadratic, from source coordinates: the row at
`((u₀ + 2u₁)/3, (v₀ + 2v₁)/3)`. The two points may have different denominators, because an
outline mixes whole font units with implied midpoints. -/
@[inline] def Row.mid (r : Row) (a c e u0 v0 u1 v1 : Rat) : Int :=
  let n := u0.num * (u1.den : Int) + 2 * (u1.num * (u0.den : Int))
  let m := 3 * (u0.den * u1.den)
  if n.natAbs ≤ r.lim && m ≤ r.lim then
    if c.num == 0 then r.core n.toInt64 0 (m : Int).toInt64
    else
      let k := v0.num * (u1.den : Int) + 2 * (v1.num * (u0.den : Int))
      if v0.den == u0.den && v1.den == u1.den && k.natAbs ≤ r.lim then
        r.core n.toInt64 k.toInt64 (m : Int).toInt64
      else toSub (elevate1 (a * u0 + c * v0 + e) (a * u1 + c * v1 + e))
  else toSub (elevate1 (a * u0 + c * v0 + e) (a * u1 + c * v1 + e))

/-- Exact for every map and every pair of points. -/
theorem Row.mid_eq (a c e u0 v0 u1 v1 : Rat) :
    (Row.make a c e).mid a c e u0 v0 u1 v1 =
      toSub (elevate1 (a * u0 + c * v0 + e) (a * u1 + c * v1 + e)) := by
  have hu0 := mul_den' u0
  have hu1 := mul_den' u1
  have hv0 := mul_den' v0
  have hv1 := mul_den' v1
  have p : 0 < u0.den * u1.den := Nat.mul_pos u0.den_pos u1.den_pos
  unfold Row.mid
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    split
    · rename_i hc
      have c0 : c = 0 := Rat.num_eq_zero.mp (eq_of_beq hc)
      refine core_eq a c e _ 0 _ (by omega) h.1 (by simp) h.2 _ ?_
      simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_ofNat, Rat.natCast_mul,
        Rat.intCast_natCast, Rat.natCast_ofNat, ← hu0, ← hu1, c0, elevate1]
      grind
    split
    · rename_i hw
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
      refine core_eq a c e _ _ _ (by omega) h.1 hw.2 h.2 _ ?_
      rw [hw.1.1] at hv0
      rw [hw.1.2] at hv1
      simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_ofNat, Rat.natCast_mul,
        Rat.intCast_natCast, Rat.natCast_ofNat, ← hu0, ← hu1, ← hv0, ← hv1, elevate1]
      grind
    · rfl
  · rfl

/-- Both rows of an affine map. -/
structure Rows where
  /-- Horizontal: main coordinate `x`, cross coordinate `y`. -/
  x : Row
  /-- Vertical: main coordinate `y`, cross coordinate `x`. -/
  y : Row
  deriving Inhabited

/-- The rows of `t`. -/
def Rows.make (t : Aff) : Rows := ⟨.make t.a t.c t.e, .make t.d t.b t.f⟩

/-- Map and round one point. -/
def Rows.pt (m : Rows) (lim : Int) (t : Aff) (p : Pt) : FPt :=
  ⟨clampCoord (m.x.eval t.a t.c t.e p.x p.y) lim, clampCoord (m.y.eval t.d t.b t.f p.y p.x) lim⟩

/-- Map and round the elevated control point next to `p` of a quadratic with control `c`. -/
def Rows.mid (m : Rows) (lim : Int) (t : Aff) (p c : Pt) : FPt :=
  ⟨clampCoord (m.x.mid t.a t.c t.e p.x p.y c.x c.y) lim,
    clampCoord (m.y.mid t.d t.b t.f p.y p.x c.y c.x) lim⟩

private theorem pt_eq (lim : Int) (t : Aff) (p : Pt) :
    (Rows.make t).pt lim t p = devPt lim (t.apply p) := by
  simp only [Rows.pt, Rows.make, Row.eval_eq, devPt, FPt.ofPt, Aff.apply,
    Rat.add_comm (t.d * p.y)]

private theorem mid_eq (lim : Int) (t : Aff) (p c : Pt) :
    (Rows.make t).mid lim t p c =
      devPt lim ⟨elevate1 (t.apply p).x (t.apply c).x, elevate1 (t.apply p).y (t.apply c).y⟩ := by
  simp only [Rows.mid, Rows.make, Row.mid_eq, devPt, FPt.ofPt, Aff.apply,
    Rat.add_comm (t.d * p.y), Rat.add_comm (t.d * c.y)]

/-- State of the fast conversion. The points are source points, before the map. -/
structure State where
  /-- Start of the current subpath. -/
  start : Pt
  /-- Current point. -/
  cur : Pt
  /-- Device segments emitted so far. -/
  segs : DPath
  deriving Inhabited

/-- One path command as one device segment. -/
def State.step (lim : Int) (t : Aff) (m : Rows) (st : State) : PathCmd → State
  | .moveTo p => ⟨p, p, st.segs.push (.moveTo (m.pt lim t p))⟩
  | .lineTo p => ⟨st.start, p, st.segs.push (.lineTo (m.pt lim t p))⟩
  | .quadTo c p =>
    ⟨st.start, p, st.segs.push (.curveTo (m.mid lim t st.cur c) (m.mid lim t p c) (m.pt lim t p))⟩
  | .cubicTo c1 c2 p =>
    ⟨st.start, p, st.segs.push (.curveTo (m.pt lim t c1) (m.pt lim t c2) (m.pt lim t p))⟩
  | .close => ⟨st.start, st.start, st.segs.push .closePath⟩

private def State.toRef (t : Aff) (st : State) : PState :=
  ⟨t.apply st.start, t.apply st.cur, st.segs⟩

private theorem step_eq (lim : Int) (t : Aff) (st : State) (c : PathCmd) :
    (st.step lim t (.make t) c).toRef t = (st.toRef t).step lim t c := by
  cases c <;> simp only [State.step, State.toRef, PState.step, pt_eq, mid_eq, elevate]

private theorem foldl_eq (lim : Int) (t : Aff) (l : List PathCmd) (st : State) :
    (l.foldl (State.step lim t (.make t)) st).toRef t = l.foldl (PState.step lim t) (st.toRef t) := by
  induction l generalizing st with
  | nil => rfl
  | cons c l ih => rw [List.foldl_cons, List.foldl_cons, ih, step_eq]

/-- `DPath.ofPath` in 64 bits. A path that draws before its first `moveTo` starts at the
*device* origin, which need not be the image of a source point: it takes the reference. -/
def ofPath (lim : Int) (t : Aff) (p : Path) : DPath :=
  match p.cmds[0]? with
  | some (PathCmd.moveTo q) =>
    let m := Rows.make t
    (p.cmds.foldl (State.step lim t m) ⟨q, q, .emptyWithCapacity p.cmds.size⟩).segs
  | _ => DPath.ofPath lim t p

/-- **The integer conversion is the reference** for every clamp, map and path (P-1, G-5). -/
@[csimp] theorem ofPath_eq_fast : @DPath.ofPath = @ofPath := by
  funext lim t p
  unfold ofPath
  split
  · rename_i q h
    dsimp only
    unfold DPath.ofPath
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    rw [← Array.getElem?_toList] at h
    generalize p.cmds.toList = l at h
    match l, h with
    | c :: l, h =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      have e := congrArg PState.segs (foldl_eq lim t (.moveTo q :: l) ⟨q, q, #[]⟩)
      simp only [List.foldl_cons] at e ⊢
      exact e.symm
  · rfl

/-- `flattenPath` on the integer conversion. -/
def flattenPath (cfg : Config) (clip : IRect) (t : Aff) (p : Path) : Array Edge :=
  flatten cfg clip (ofPath cfg.coordLimit t p)

/-- **Same edges, in the same order**, for every configuration, clip, map and path. -/
@[csimp] theorem flattenPath_eq_fast : @Raster.flattenPath = @flattenPath := by
  funext cfg clip t p
  rw [Raster.flattenPath, flattenPath, ofPath_eq_fast]

/-- Affine product that skips the twelve multiplications when the second map is the identity.
Every glyph is placed by such a product. -/
def mulId (m n : Aff) : Aff :=
  if n = Aff.id then m else
  ⟨m.a * n.a + m.b * n.c, m.a * n.b + m.b * n.d, m.c * n.a + m.d * n.c, m.c * n.b + m.d * n.d,
    m.e * n.a + m.f * n.c + n.e, m.e * n.b + m.f * n.d + n.f⟩

/-- The shortcut returns the exact product. -/
@[csimp] theorem mul_eq_mulId : @Aff.mul = @mulId := by
  funext m n
  unfold mulId
  split
  · rename_i h; subst h; exact Aff.mul_id m
  · rfl

/-- `mulId` as a product. It is no instance, so terms keep elaborating to the reference. -/
@[reducible] def mulInst : Mul Aff := ⟨mulId⟩

/-- `m * n` reaches the product through the instance, which `mul_eq_mulId` alone does not
replace in compiled code. -/
@[csimp] theorem instMul_eq_mulInst : @Aff.instMul = @mulInst :=
  congrArg Mul.mk mul_eq_mulId

end LeanGtk.Raster.PathInt
