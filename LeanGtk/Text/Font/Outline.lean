import LeanGtk.Text.Font.Glyf
import LeanGtk.Graphics.Path

/-!
# TrueType outlines (Plan.md §4.4 T-5)

Ported from SafePdf/Core/Font/TrueType.lean at
`c5e694d63eff613103037b9c273ecb072ad8a8ba`. Visit counts and decoded bytes accumulate
across siblings, including repeated and empty glyphs. Only ancestors are visited for cycle
detection. The depth counts component edges. Points are counted before inserting implicit
quadratic midpoints. The output uses font units with positive y up.
-/

namespace LeanGtk.Sfnt.Glyf

/-- Maximum number of visited records, including the root and empty records. -/
def maxOutlineCalls : Nat := 4096

private def roundDiv (p d : Int) : Int := (p + d / 2) / d

/-- Apply a component transform and offset to a point. -/
def Component.apply (cm : Component) (dx dy : Int) (p : Point) : Point :=
  { x := roundDiv (cm.a * p.x + cm.c * p.y) 16384 + dx,
    y := roundDiv (cm.b * p.x + cm.d * p.y) 16384 + dy, onCurve := p.onCurve }

/-- The offset of a component (`ARGS_ARE_XY_VALUES`, optionally scaled), or by point
matching parent point `arg1` against transformed child point `arg2`. -/
def Component.offset (cm : Component) (parent child : Array Point) : Option (Int × Int) :=
  if cm.flags &&& 2 != 0 then
    if cm.flags &&& 0x800 != 0 then
      let q := cm.apply 0 0 ⟨cm.arg1, cm.arg2, true⟩
      some (q.x, q.y)
    else some (cm.arg1, cm.arg2)
  else do
    let pp ← parent[cm.arg1.toNat]?
    let cp ← child[cm.arg2.toNat]?
    let q := cm.apply 0 0 cp
    some (pp.x - q.x, pp.y - q.y)

/-- Convert font units to exact path coordinates. -/
def Point.toPt (p : Point) : Pt := ⟨p.x, p.y⟩

/-- An implied on-curve point, preserving half units exactly. -/
def midPt (p q : Pt) : Pt := ⟨(p.x + q.x)/2, (p.y + q.y)/2⟩

/-- The segments of one closed quadratic contour (TrueType rules: two consecutive off-curve
points imply the on-curve point midway between them; a contour without on-curve points
starts at the midpoint of its first two points). At most `c.size + 2` segments. -/
def contourSegs (c : Contour) : Array PathCmd :=
  match c[0]? with
  | none => #[]
  | some p0 =>
    -- the start point and the index after it where the walk begins
    let start : Pt × Nat :=
      match c.findIdx? (·.onCurve) with
      | some i => ((c.getD i p0).toPt, i + 1)
      | none => (midPt p0.toPt (c.getD 1 p0).toPt, 1)
    let n := c.size
    -- walk `n` points cyclically from `start.2`, then close back to the start
    let st := (List.range n).foldl (fun (acc : Array PathCmd × Option Pt) k =>
      let p := c.getD ((start.2 + k) % n) p0
      if p.onCurve && k + 1 == n && start.1 == p.toPt then acc
      else
        match p.onCurve, acc.2 with
        | true, none => (acc.1.push (.lineTo p.toPt), none)
        | true, some q => (acc.1.push (.quadTo q p.toPt), none)
        | false, none => (acc.1, some p.toPt)
        | false, some q =>
          let m := midPt q p.toPt
          (acc.1.push (.quadTo q m), some p.toPt)) (#[PathCmd.moveTo start.1], none)
    let segs := match st.2 with
      | some q => st.1.push (.quadTo q start.1)
      | none => st.1
    segs.push .close

/-! ### The same segments in integers (Plan.md §3.5, §4.12 P-1; task 19.15)

The points of a contour are integers, so an implied point is half of an integer sum. Its lowest
terms follow from the parity of the sum, without a greatest common divisor. This section is in
the reference's module because `Font.outline` below is compiled here, and `@[csimp]` only reaches
code compiled after it. `contourSegs` remains the specification. -/

namespace OutlineInt

/-- An odd integer has no factor in common with two. -/
private theorem coprime_two {n : Int} (h : ¬ n % 2 = 0) : n.natAbs.Coprime 2 := by
  rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
  rw [show n.natAbs % 2 = 1 by omega]
  rfl

/-- Half of an integer in lowest terms: over 1 if it is even, over 2 if it is odd. -/
def half (n : Int) : Rat :=
  if h : n % 2 = 0 then ⟨n / 2, 1, by decide, Nat.coprime_one_right _⟩
  else ⟨n, 2, by decide, coprime_two h⟩

/-- The parity test gives the rational quotient, normal form included. -/
theorem half_eq (n : Int) : half n = (n : Rat) / 2 := by
  unfold half
  split
  · rename_i h
    show ((n / 2 : Int) : Rat) = _
    have e : ((2 * (n / 2) : Int) : Rat) = (n : Rat) := by congr 1; omega
    rw [Rat.intCast_mul, Rat.intCast_ofNat] at e
    grind
  · rename_i h
    rw [← Rat.mkRat_self ⟨n, 2, by decide, coprime_two h⟩, Rat.mkRat_eq_div]
    rfl

/-- The implied on-curve point between two outline points. -/
def mid (p q : Point) : Pt := ⟨half (p.x + q.x), half (p.y + q.y)⟩

/-- The integer midpoint is `midPt`, for every pair of points. -/
theorem mid_eq (p q : Point) : mid p q = midPt p.toPt q.toPt := by
  simp only [mid, midPt, half_eq, Point.toPt, Rat.intCast_add]

/-- Walk `left` points cyclically from index `i`. `ctl` is the control point still waiting for
its end, as an integer point. The last step returns to the start and draws nothing if it is
already there. -/
def walk (c : Contour) (p0 : Point) (start : Pt) :
    Nat → Nat → Option Point → Array PathCmd → Array PathCmd
  | 0, _, ctl, out =>
    match ctl with
    | some q => out.push (.quadTo q.toPt start)
    | none => out
  | left + 1, i, ctl, out =>
    let p := c.getD i p0
    let next := if i + 1 < c.size then i + 1 else 0
    if p.onCurve then
      if left == 0 && start == p.toPt then walk c p0 start left next ctl out
      else match ctl with
        | none => walk c p0 start left next none (out.push (.lineTo p.toPt))
        | some q => walk c p0 start left next none (out.push (.quadTo q.toPt p.toPt))
    else match ctl with
      | none => walk c p0 start left next (some p) out
      | some q => walk c p0 start left next (some p) (out.push (.quadTo q.toPt (mid q p)))

/-- `Sfnt.Glyf.contourSegs` with integer midpoints and one array of the final capacity. -/
def contourSegs (c : Contour) : Array PathCmd :=
  match c[0]? with
  | none => #[]
  | some p0 =>
    let out := Array.emptyWithCapacity (c.size + 3)
    match c.findIdx? (·.onCurve) with
    | some i =>
      let start := (c.getD i p0).toPt
      (walk c p0 start c.size (if i + 1 < c.size then i + 1 else 0) none
        (out.push (.moveTo start))).push .close
    | none =>
      let start := mid p0 (c.getD 1 p0)
      (walk c p0 start c.size (if 1 < c.size then 1 else 0) none
        (out.push (.moveTo start))).push .close

/-- The reference's step, by name. -/
private def refStep (c : Contour) (p0 : Point) (start : Pt × Nat)
    (acc : Array PathCmd × Option Pt) (k : Nat) : Array PathCmd × Option Pt :=
  let p := c.getD ((start.2 + k) % c.size) p0
  if p.onCurve && k + 1 == c.size && start.1 == p.toPt then acc
  else
    match p.onCurve, acc.2 with
    | true, none => (acc.1.push (.lineTo p.toPt), none)
    | true, some q => (acc.1.push (.quadTo q p.toPt), none)
    | false, none => (acc.1, some p.toPt)
    | false, some q =>
      let m := midPt q p.toPt
      (acc.1.push (.quadTo q m), some p.toPt)

/-- The reference's last step. -/
private def refEnd (start : Pt) (st : Array PathCmd × Option Pt) : Array PathCmd :=
  match st.2 with
  | some q => st.1.push (.quadTo q start)
  | none => st.1

private theorem next_eq {s k n : Nat} (hn : 0 < n) :
    (if (s + k) % n + 1 < n then (s + k) % n + 1 else 0) = (s + (k + 1)) % n := by
  have h := Nat.mod_lt (s + k) hn
  rw [← Nat.add_assoc, Nat.add_mod (s + k) 1 n]
  by_cases h1 : n = 1
  · subst h1; simp [Nat.mod_one]
  rw [Nat.mod_eq_of_lt (show 1 < n by omega)]
  split
  · rename_i hl; rw [Nat.mod_eq_of_lt hl]
  · rw [show (s + k) % n + 1 = n by omega, Nat.mod_self]

private theorem walk_eq (c : Contour) (p0 : Point) (start : Pt × Nat) (hn : 0 < c.size) :
    ∀ (left k : Nat) (ctl : Option Point) (out : Array PathCmd), k + left = c.size →
      walk c p0 start.1 left ((start.2 + k) % c.size) ctl out =
        refEnd start.1 ((List.range' k left).foldl (refStep c p0 start)
          (out, ctl.map Point.toPt)) := by
  intro left
  induction left with
  | zero => intro k ctl out _; cases ctl <;> rfl
  | succ left ih =>
    intro k ctl out hk
    have hl : (left == 0) = (k + 1 == c.size) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega
    rw [List.range'_succ, List.foldl_cons, walk.eq_def]
    simp only [next_eq hn, hl, ih (k + 1) _ _ (by omega), mid_eq, refStep]
    cases (c.getD ((start.2 + k) % c.size) p0).onCurve <;>
      cases ctl <;> simp <;> split <;> simp_all

/-- **The integer walk is the reference** for every contour (P-1, T-5). -/
@[csimp] theorem contourSegs_eq_fast : @Glyf.contourSegs = @contourSegs := by
  funext c
  unfold Glyf.contourSegs contourSegs
  split
  · rfl
  · rename_i p0 h0
    have hn : 0 < c.size := (Array.getElem?_eq_some_iff.mp h0).1
    have first (s : Nat) (hs : s ≤ c.size) :
        (if s < c.size then s else 0) = (s + 0) % c.size := by
      split
      · rename_i h; rw [Nat.add_zero, Nat.mod_eq_of_lt h]
      · rw [show s + 0 = c.size by omega, Nat.mod_self]
    cases hf : c.findIdx? (·.onCurve) with
    | some i =>
      have hi : i < c.size := (Array.findIdx?_eq_some_iff_getElem.mp hf).1
      dsimp only
      rw [first (i + 1) hi, walk_eq c p0 ((c.getD i p0).toPt, i + 1) hn _ 0 none _ (by omega),
        List.range_eq_range']
      rfl
    | none =>
      dsimp only
      rw [first 1 hn, mid_eq, walk_eq c p0 (midPt p0.toPt (c.getD 1 p0).toPt, 1) hn _ 0 none _
        (by omega), List.range_eq_range']
      rfl

end OutlineInt

/-- Shared expenditure, threaded left-to-right through the entire composite tree. -/
structure Work where
  calls : Nat := 0
  bytes : Nat := 0
  points : Nat := 0
  deriving Inhabited, Repr

/-- The flat index supports constant-time point attachment without rescanning siblings. -/
structure Expansion where
  contours : Array Contour
  flat : Array Point
  work : Work

private def attach (acc child : Expansion) (cm : Component) : Result Expansion := do
  let some (dx,dy) := cm.offset acc.flat child.flat
    | throw (.malformed "glyf" 0 "invalid point attachment")
  let placed := child.contours.map (·.map (cm.apply dx dy))
  return ⟨acc.contours ++ placed, placed.foldl (· ++ ·) acc.flat, child.work⟩

variable {lim : Limits} {n : Nat}

/-- Preflight component counts before allocating a component array. Each record has a
four-byte header, two or four argument bytes, and at most eight transform bytes. -/
def componentsFit (d : ByteArray) (stop : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | k + 1, pos =>
    if pos + 6 > stop then false else
    match u16At d pos with
    | none => false
    | some flags =>
      if flags &&& 0x20 == 0 then true else
      let args := if flags &&& 1 != 0 then 4 else 2
      let matrix := if flags &&& 8 != 0 then 2 else if flags &&& 0x40 != 0 then 4
        else if flags &&& 0x80 != 0 then 8 else 0
      componentsFit d stop k (pos + 4 + args + matrix)

/-- Expand one record. Check the budget before copying or decoding a glyph slice. -/
def outlineAux (f : Font lim n) : Nat → List Nat → Work → Nat → Result Expansion
  | 0, _, _, _ => .error (.limitExceeded .glyphDepth (lim.glyphDepth+1) lim.glyphDepth)
  | depth + 1, visited, spent, gid =>
    if gid ∈ visited then .error (.malformed "glyf" 0 "cyclic component") else
    if spent.calls ≥ maxOutlineCalls then .error (.malformed "glyf" 0 "visit budget exhausted")
    else do
      let some r := f.spans[gid]? | throw (.invalidArgument "glyph id out of range")
      let next := { spent with calls := spent.calls + 1, bytes := spent.bytes + (r.stop - r.start) }
      lim.check .fontBytes next.bytes
      if r.start + 2 ≤ r.stop && (i16At f.data r.start).getD 0 < 0 then
        if !componentsFit f.data r.stop (maxOutlineCalls - next.calls) (r.start + 10) then
          throw (.malformed "glyf" r.start "truncated components or visit budget exhausted")
      let g ← f.glyph gid
      match g.shape with
      | .empty => return ⟨#[], #[], next⟩
      | .simple cs =>
        let total := next.points + numPoints cs
        lim.check .glyphPoints total
        return ⟨cs, cs.flatMap id, {next with points := total}⟩
      | .composite comps =>
        comps.foldlM (init := (⟨#[], #[], next⟩ : Expansion)) fun acc cm => do
          let child ← outlineAux f depth (gid :: visited) acc.work cm.glyph
          attach acc child cm

/-- Depth exhaustion yields no outline. -/
theorem outlineAux_zero (f : Font lim n) (v : List Nat) (b : Work) (g : Nat) :
    outlineAux f 0 v b g = .error (.limitExceeded .glyphDepth (lim.glyphDepth+1) lim.glyphDepth) :=
  rfl

/-- A glyph already on the current composite path yields no outline. -/
theorem outlineAux_visited (f : Font lim n) (depth : Nat) (b : Work) (g : Nat)
    (v : List Nat) (h : g ∈ v) : (outlineAux f depth v b g).isOk = false := by
  cases depth with
  | zero => rfl
  | succ depth => simp only [outlineAux, h, ↓reduceIte]; rfl

/-- Exhausted visit budgets reject even empty glyphs. -/
theorem outlineAux_exhausted (f : Font lim n) (d : Nat) (v : List Nat) (b : Work)
    (g : Nat) (h : maxOutlineCalls ≤ b.calls) : (outlineAux f d v b g).isOk = false := by
  cases d with
  | zero => rfl
  | succ d => by_cases hv : g ∈ v <;> simp only [outlineAux, hv, h, ↓reduceIte] <;> rfl

/-! ### Levels that a chain of components can have (Plan.md §4.1 S-4, review/PLAN.md §7c) -/

private theorem attach_calls {acc child e : Expansion} {cm : Component}
    (h : attach acc child cm = .ok e) : e.work = child.work := by
  unfold attach at h
  cases o : cm.offset acc.flat child.flat with
  | none => rw [o] at h; cases h
  | some p => rw [o] at h; cases h; rfl

/-- The loop over the components of one record. -/
private noncomputable abbrev parts (rec : Work → Nat → Result Expansion) (cs : List Component)
    (acc : Expansion) : Result Expansion :=
  cs.foldlM (fun acc cm => do attach acc (← rec acc.work cm.glyph) cm) acc

private theorem parts_calls {rec : Work → Nat → Result Expansion}
    (step : ∀ w g e, rec w g = .ok e → w.calls ≤ e.work.calls) (cs : List Component) (acc e : Expansion)
    (h : parts rec cs acc = .ok e) : acc.work.calls ≤ e.work.calls := by
  induction cs generalizing acc with
  | nil => cases h; exact Nat.le_refl _
  | cons c cs ih =>
    rw [parts,List.foldlM_cons] at h
    cases r : rec acc.work c.glyph with
    | error x => simp only [r] at h; cases h
    | ok child =>
      cases a : attach acc child c with
      | error x => simp only [r,bind,Except.bind,a] at h; cases h
      | ok next =>
        simp only [r,bind,Except.bind,a] at h
        have := ih next h
        rw [attach_calls a] at this
        exact Nat.le_trans (step _ _ _ r) this

private theorem parts_congr {f g : Work → Nat → Result Expansion} (least : Nat)
    (same : ∀ w i, least ≤ w.calls → f w i = g w i)
    (step : ∀ w i e, f w i = .ok e → w.calls ≤ e.work.calls) (cs : List Component) (acc : Expansion)
    (h : least ≤ acc.work.calls) : parts f cs acc = parts g cs acc := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    rw [parts,parts,List.foldlM_cons,List.foldlM_cons,← same _ _ h]
    cases r : f acc.work c.glyph with
    | error x => rfl
    | ok child =>
      cases a : attach acc child c with
      | error x => simp only [bind,Except.bind,a]
      | ok next =>
        simp only [bind,Except.bind,a]
        refine ih next ?_
        rw [attach_calls a]
        exact Nat.le_trans h (step _ _ _ r)

private theorem parts_mono {f g : Work → Nat → Result Expansion}
    (same : ∀ w i e, f w i = .ok e → g w i = .ok e) (cs : List Component) (acc e : Expansion)
    (h : parts f cs acc = .ok e) : parts g cs acc = .ok e := by
  induction cs generalizing acc with
  | nil => exact h
  | cons c cs ih =>
    rw [parts,List.foldlM_cons] at h ⊢
    cases r : f acc.work c.glyph with
    | error x => simp only [r] at h; cases h
    | ok child =>
      rw [same _ _ _ r]
      cases a : attach acc child c with
      | error x => simp only [r,bind,Except.bind,a] at h; cases h
      | ok next =>
        simp only [r,bind,Except.bind,a] at h ⊢
        exact ih next h

/-- What follows after a record was read. -/
private noncomputable def after (lim : Limits) (next : Work) (g : Glyph)
    (rec : Work → Nat → Result Expansion) : Result Expansion :=
  match g.shape with
  | .empty => return ⟨#[], #[], next⟩
  | .simple cs => do
    let total := next.points + numPoints cs
    lim.check .glyphPoints total
    return ⟨cs, cs.flatMap id, {next with points := total}⟩
  | .composite comps => parts rec comps.toList ⟨#[], #[], next⟩

/-- A level fails for a reason of its own, ends without components, or runs the loop over them. -/
private def Split (w : Work) (run : (Work → Nat → Result Expansion) → Result Expansion) : Prop :=
  (∃ x, ∀ rec, run rec = .error x) ∨ (∃ e, w.calls ≤ e.work.calls ∧ ∀ rec, run rec = .ok e) ∨
    (w.calls < maxOutlineCalls ∧ ∃ cs acc, acc.work.calls = w.calls + 1 ∧ ∀ rec, run rec = parts rec cs acc)

private theorem after_split (lim : Limits) (w next : Work) (g : Glyph) (free : w.calls < maxOutlineCalls)
    (h : next.calls = w.calls + 1) : Split w (after lim next g) := by
  unfold after
  cases g.shape with
  | empty => exact .inr (.inl ⟨_,by simp [h],fun _ => rfl⟩)
  | simple cs =>
    cases c : lim.check .glyphPoints (next.points + numPoints cs) with
    | error x => exact .inl ⟨x,fun _ => by simp only [c]; rfl⟩
    | ok u =>
      exact .inr (.inl ⟨⟨cs,cs.flatMap id,{next with points := next.points + numPoints cs}⟩,
        by simp [h],fun _ => by simp only [c]; rfl⟩)
  | composite comps => exact .inr (.inr ⟨free,comps.toList,_,h,fun _ => rfl⟩)

private theorem outlineAux_split (f : Font lim n) (v : List Nat) (w : Work) (gid : Nat) :
    ∃ run, Split w run ∧ ∀ d, outlineAux f (d+1) v w gid = run (outlineAux f d (gid :: v)) := by
  by_cases seen : gid ∈ v
  · exact ⟨fun _ => _,.inl ⟨_,fun _ => rfl⟩,fun d => by rw [outlineAux,ite_eq_left seen]⟩
  by_cases full : w.calls ≥ maxOutlineCalls
  · exact ⟨fun _ => _,.inl ⟨_,fun _ => rfl⟩,fun d => by rw [outlineAux,ite_eq_right seen,ite_eq_left full]⟩
  cases s : f.spans[gid]? with
  | none => exact ⟨fun _ => _,.inl ⟨_,fun _ => rfl⟩,fun d => by
      rw [outlineAux,ite_eq_right seen,ite_eq_right full,s]; rfl⟩
  | some r =>
  cases c : lim.check .fontBytes (w.bytes + (r.stop - r.start)) with
  | error x => exact ⟨fun _ => .error x,.inl ⟨_,fun _ => rfl⟩,fun d => by
      rw [outlineAux,ite_eq_right seen,ite_eq_right full,s]; simp only [c]; rfl⟩
  | ok u =>
  by_cases bad : (r.start + 2 ≤ r.stop && decide ((i16At f.data r.start).getD 0 < 0)) = true ∧
      (!componentsFit f.data r.stop (maxOutlineCalls - (w.calls + 1)) (r.start + 10)) = true
  · exact ⟨fun _ => _,.inl ⟨_,fun _ => rfl⟩,fun d => by
      rw [outlineAux,ite_eq_right seen,ite_eq_right full,s]
      simp only [c]
      rw [ite_eq_left bad.1,ite_eq_left bad.2]; rfl⟩
  cases g : f.glyph gid with
  | error x => exact ⟨fun _ => .error x,.inl ⟨_,fun _ => rfl⟩,fun d => by
      rw [outlineAux,ite_eq_right seen,ite_eq_right full,s]
      simp only [c,g]
      split
      · rename_i one
        rw [ite_eq_right fun two => bad ⟨one,two⟩]; rfl
      · rfl⟩
  | ok g' => exact ⟨_,after_split lim w _ g' (Nat.lt_of_not_ge full) rfl,fun d => by
      rw [outlineAux,ite_eq_right seen,ite_eq_right full,s]
      simp only [c,g]
      split
      · rename_i one
        rw [ite_eq_right fun two => bad ⟨one,two⟩]
        simp only [bind,Except.bind,after,parts,Array.foldlM_toList]; rfl
      · simp only [bind,Except.bind,after,parts,Array.foldlM_toList]⟩

/-- A visit never gives back visits. -/
theorem outlineAux_calls (f : Font lim n) (d : Nat) : ∀ (v : List Nat) (w : Work) (gid : Nat) (e : Expansion),
    outlineAux f d v w gid = .ok e → w.calls ≤ e.work.calls := by
  induction d with
  | zero => intro v w gid e h; cases h
  | succ d ih =>
    intro v w gid e h
    obtain ⟨run,(⟨x,all⟩ | ⟨e',le,all⟩ | ⟨_,cs,acc,eq,all⟩),same⟩ := outlineAux_split f v w gid <;>
      rw [same,all] at h
    · cases h
    · cases h; exact le
    · have := parts_calls (fun w g e => ih _ w g e) cs acc e h
      omega

/-- The budget for visits ends the recursion by itself. More levels than visits change nothing, not even the
error. -/
theorem outlineAux_levels (f : Font lim n) (d : Nat) : ∀ (v : List Nat) (w : Work) (gid : Nat),
    0 < d → maxOutlineCalls < w.calls + d → outlineAux f (d+1) v w gid = outlineAux f d v w gid := by
  induction d with
  | zero => intro v w gid h; cases h
  | succ d ih =>
    intro v w gid _ h
    obtain ⟨run,(⟨x,all⟩ | ⟨e',_,all⟩ | ⟨free,cs,acc,eq,all⟩),same⟩ := outlineAux_split f v w gid <;>
      rw [same,same,all,all]
    exact parts_congr (w.calls + 1) (fun w' i le => ih _ w' i (by omega) (by omega))
      (fun w' i e => outlineAux_calls f _ _ w' i e) cs acc (by omega)

/-- A higher limit for the levels changes no outline that was accepted before. -/
theorem outlineAux_mono (f : Font lim n) (d : Nat) : ∀ (v : List Nat) (w : Work) (gid : Nat) (e : Expansion),
    outlineAux f d v w gid = .ok e → outlineAux f (d+1) v w gid = .ok e := by
  induction d with
  | zero => intro v w gid e h; cases h
  | succ d ih =>
    intro v w gid e h
    obtain ⟨run,(⟨x,all⟩ | ⟨e',_,all⟩ | ⟨_,cs,acc,_,all⟩),same⟩ := outlineAux_split f v w gid <;>
      rw [same,all] at h ⊢
    · exact h
    · exact h
    · exact parts_mono (fun w' i e' => ih _ w' i e') cs acc e h

/-- Validated, flattened contours and their closed quadratic path. -/
structure Outline (lim : Limits) (n gid : Nat) where
  contours : Array Contour
  work : Work
  path : Path
  validId : gid < n
  points : numPoints contours = work.points
  bounded : work.points ≤ lim.glyphPoints
  calls : 0 < work.calls ∧ work.calls ≤ maxOutlineCalls
  bytes : work.bytes ≤ lim.fontBytes
  exactPath : path.cmds = contours.flatMap contourSegs
  segments : path.cmds.size ≤ 3 * work.points

/-- Flatten one checked glyph into font units. Validate the output counts independently
of the recursive work checks and validate path size after adding implied points. -/
def Font.outline (f : Font lim n) (gid : Nat) : Result (Outline lim n gid) := do
  let e ← outlineAux f (lim.glyphDepth + 1) [] {} gid
  let w := e.work
  if h : gid < n ∧ numPoints e.contours = w.points ∧ w.points ≤ lim.glyphPoints ∧
      (0 < w.calls ∧ w.calls ≤ maxOutlineCalls) ∧ w.bytes ≤ lim.fontBytes then
    let path : Path := ⟨e.contours.flatMap contourSegs⟩
    if hs : path.cmds.size ≤ 3 * w.points then
      return ⟨e.contours, w, path, h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,rfl,hs⟩
    else throw (.malformed "glyf" 0 "segment count mismatch")
  else throw (.malformed "glyf" 0 "outline count mismatch")

/-- Resolve a glyph directly to a quadratic path in font units. -/
def Font.glyphOutline (f : Font lim n) (gid : Nat) : Result Path := do
  return (← f.outline gid).path

end LeanGtk.Sfnt.Glyf
