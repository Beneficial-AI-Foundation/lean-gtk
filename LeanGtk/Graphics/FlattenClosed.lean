import LeanGtk.Graphics.Coverage
import LeanGtk.Graphics.Stroke

/-! # Outlines made from paths are closed (Plan.md §4.3 R-7)

The flattener closes every subpath. So on each horizontal line the windings of the edges of a
flattened path that cross it sum to 0, which the additivity of coverage needs (`DisjointOn`).

The proof follows the flattener with one number for each point: 1 if it lies below the line,
else 0. An edge from `a` to `b` adds the number of `b` minus that of `a`. A stroke is a list of
closed polygons, each of which adds 0.
-/

namespace LeanGtk.Raster
open Coverage

/-- 1 for a point strictly below the line `ys`, else 0. -/
private def below (ys : Int) (p : FPt) : Int := if ys < p.y then 1 else 0

private theorem lineWinding_push (es : Array Edge) (e : Edge) (ys : Int) :
    lineWinding (es.push e) ys =
      lineWinding es ys + if crosses e ys = true then e.wind else 0 := by
  simp [lineWinding,List.sum_append]

private theorem lineWinding_pushLine (es : Array Edge) (a b : FPt) (ys : Int) :
    lineWinding (pushLine es a b) ys = lineWinding es ys + (below ys b - below ys a) := by
  unfold pushLine
  split
  · rw [lineWinding_push]
    simp only [crosses,below,Bool.and_eq_true,decide_eq_true_eq]
    grind
  · split
    · rw [lineWinding_push]
      simp only [crosses,below,Bool.and_eq_true,decide_eq_true_eq]
      grind
    · simp only [below]
      grind

private theorem lineWinding_cubicLoop (n : Nat) (p0 p1 p2 p3 : FPt) (ys : Int) :
    ∀ fuel k prev es, 0 < fuel → k + fuel = n + 1 →
      lineWinding (cubicLoop n p0 p1 p2 p3 fuel k prev es) ys =
        lineWinding es ys + (below ys p3 - below ys prev)
  | 0, _, _, _, h, _ => absurd h (Nat.lt_irrefl 0)
  | fuel + 1, k, prev, es, _, h => by
    simp only [cubicLoop]
    cases fuel with
    | zero =>
      have last : k = n := by omega
      simp only [cubicLoop,last,↓reduceIte,lineWinding_pushLine]
    | succ fuel =>
      rw [lineWinding_cubicLoop n p0 p1 p2 p3 ys (fuel + 1) (k + 1) _ _ (by omega) (by omega),
        lineWinding_pushLine]
      omega

private theorem lineWinding_flattenCubic (cfg : Config) (clip : IRect) (es : Array Edge)
    (p0 p1 p2 p3 : FPt) (ys : Int) :
    lineWinding (flattenCubic cfg clip es p0 p1 p2 p3) ys =
      lineWinding es ys + (below ys p3 - below ys p0) := by
  unfold flattenCubic
  split
  · exact lineWinding_pushLine ..
  · dsimp only
    rw [cubicFD_eq]
    have pos := (segCount_spec cfg.segCap (flatness p0 p1 p2 p3) cfg.tol cfg.one_le_segCap).1
    exact lineWinding_cubicLoop _ p0 p1 p2 p3 ys _ 1 p0 es pos (by omega)

private theorem lineWinding_segs (cfg : Config) (clip : IRect) (ys : Int) :
    ∀ (l : List DSeg) (st : FState),
      lineWinding st.edges ys = below ys st.cur - below ys st.start →
      let out := l.foldl (flattenSeg cfg clip) st
      lineWinding out.edges ys = below ys out.cur - below ys out.start
  | [], _, h => h
  | s :: l, st, h => by
    refine lineWinding_segs cfg clip ys l (flattenSeg cfg clip st s) ?_
    cases s <;>
      simp only [flattenSeg,lineWinding_pushLine,lineWinding_flattenCubic,h] <;> omega

/-- The windings of a flattened device path cancel on every line. -/
theorem lineWinding_flatten (cfg : Config) (clip : IRect) (p : DPath) (ys : Int) :
    lineWinding (flatten cfg clip p) ys = 0 := by
  have h := lineWinding_segs cfg clip ys p.toList {} (by simp [lineWinding])
  simp only [flatten,← Array.foldl_toList,lineWinding_pushLine]
  dsimp only at h
  omega

/-- The outline that filling makes from any path, under any transform and clip, is closed. -/
theorem lineWinding_flattenPath (cfg : Config) (clip : IRect) (t : Aff) (p : Path) (ys : Int) :
    lineWinding (flattenPath cfg clip t p) ys = 0 := lineWinding_flatten ..

namespace Stroke

private theorem closed_pushPoly (es : Array Edge) (pts : Array FPt) (ys : Int) :
    lineWinding (pushPoly es pts) ys = lineWinding es ys := by
  have walk : ∀ (l : List FPt) (acc : Array Edge × FPt),
      let out := l.foldl (fun (acc : Array Edge × FPt) q => (pushLine acc.1 acc.2 q,q)) acc
      lineWinding out.1 ys = lineWinding acc.1 ys + (below ys out.2 - below ys acc.2) ∧
        out.2 = l.getLast?.getD acc.2 := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨by simp only [List.foldl_nil]; omega,rfl⟩
    | cons q l ih =>
      intro acc
      obtain ⟨sum,last⟩ := ih (pushLine acc.1 acc.2 q,q)
      refine ⟨?_,?_⟩
      · simp only [List.foldl_cons,sum,lineWinding_pushLine]
        omega
      · simp only [List.foldl_cons,last,List.getLast?_cons,Option.getD_some]
  unfold pushPoly
  split
  · rfl
  · rename_i l found
    obtain ⟨sum,last⟩ := walk pts.toList (es,l)
    rw [← Array.foldl_toList,sum,last]
    rw [← Array.getLast?_toList] at found
    simp only [found,Option.getD_some]
    omega

private theorem closed_emit (pen : Pen) (es : Array Edge) (pts : Array FPt) (ys : Int) :
    lineWinding (emit pen es pts) ys = lineWinding es ys := by
  unfold emit
  split
  · exact closed_pushPoly ..
  · rfl

private theorem closed_capStart (cap : LineCap) (pen : Pen) (es : Array Edge) (g : SegG)
    (c : Ctr) (ys : Int) : lineWinding (capStart cap pen es g c) ys = lineWinding es ys := by
  cases cap <;> simp only [capStart,closed_emit]

private theorem closed_capEnd (cap : LineCap) (pen : Pen) (es : Array Edge) (g : SegG)
    (c : Ctr) (ys : Int) : lineWinding (capEnd cap pen es g c) ys = lineWinding es ys := by
  cases cap <;> simp only [capEnd,closed_emit]

private theorem closed_dot (cap : LineCap) (pen : Pen) (es : Array Edge) (g : SegG)
    (c : Ctr) (ys : Int) : lineWinding (dot cap pen es g c) ys = lineWinding es ys := by
  cases cap <;> simp only [dot,closed_emit]

private theorem closed_join (jn : LineJoin) (dm : Int) (pen : Pen) (es : Array Edge)
    (g1 g2 : SegG) (ys : Int) :
    lineWinding (join jn dm pen es g1 g2) ys = lineWinding es ys := by
  unfold join
  dsimp only
  repeat' split
  all_goals first | rfl | exact closed_emit ..

private theorem closed_solidSub (style : StrokeStyle) (dm : Int) (pen : Pen)
    (segs : Array SegG) (closed : Bool) (es : Array Edge) (ys : Int) :
    lineWinding (solidSub style dm pen segs closed es) ys = lineWinding es ys := by
  have walk : ∀ (l : List SegG) (acc : Array Edge × Option SegG),
      lineWinding (l.foldl (solidStep style.join dm pen) acc).1 ys = lineWinding acc.1 ys := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons g l ih =>
      intro acc
      rw [List.foldl_cons,ih]
      simp only [solidStep,closed_emit]
      split <;> simp only [closed_join]
  unfold solidSub
  simp only [← Array.foldl_toList]
  repeat' split
  all_goals simp only [closed_join,closed_capEnd,closed_capStart,walk]

private theorem closed_dashLoop (style : StrokeStyle) (dm : Int) (pen : Pen)
    (segs : Array SegG) (arr : Array Rat) (ys : Int) : ∀ fuel d es,
    lineWinding (dashLoop style dm pen segs arr fuel d es) ys = lineWinding es ys
  | 0, _, _ => rfl
  | fuel + 1, d, es => by
    have ends (g : SegG) : lineWinding (dashEnd style pen es g d) ys = lineWinding es ys := by
      unfold dashEnd
      dsimp only
      repeat' split
      all_goals simp only [closed_dot,closed_capEnd,closed_capStart,closed_emit]
    have through (g : SegG) :
        lineWinding (dashThrough style dm pen segs es g d) ys = lineWinding es ys := by
      unfold dashThrough
      dsimp only
      repeat' split
      all_goals simp only [closed_join,closed_capEnd,closed_capStart,closed_emit]
    unfold dashLoop
    dsimp only
    repeat' split
    all_goals first
      | rfl
      | exact (closed_dashLoop ..).trans (ends _)
      | exact (closed_dashLoop ..).trans (through _)
      | exact closed_dashLoop ..

private theorem closed_strokeSubs (style : StrokeStyle) (dm : Int) (pen : Pen)
    (dash : Option (Array Rat × Rat × Rat)) (ys : Int) : ∀ l es,
    lineWinding (strokeSubs style dm pen dash l es) ys = lineWinding es ys
  | [], _ => rfl
  | (segs,sub,est) :: rest, es => by
    rw [strokeSubs,closed_strokeSubs]
    unfold strokeSub
    dsimp only
    repeat' split
    all_goals first
      | rfl
      | exact closed_dot ..
      | exact closed_solidSub ..
      | exact closed_dashLoop ..

/-- The outline of a stroke is closed, for every path, transform and style. -/
theorem lineWinding_strokePath (cfg : Config) (t : Aff) (style : StrokeStyle) (p : Path)
    (ys : Int) : lineWinding (strokePath cfg t style p) ys = 0 := by
  unfold strokePath strokeDPath
  dsimp only
  repeat' split
  all_goals rw [closed_strokeSubs]; rfl

end Stroke
end LeanGtk.Raster
