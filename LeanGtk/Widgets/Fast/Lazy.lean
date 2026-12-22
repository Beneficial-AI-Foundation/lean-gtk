import LeanGtk.Widgets.Lazy

/-! # One-column virtual row generation (Plan.md §4.7 V-11, §8.4 S2)

Specialize the virtual grid to the single column used by LazyVStack.
Keep the exact row and cell clips. One painter call per scheduled index
excludes work inside the app's painter. Work counts vertical intersections
even for a zero-width frame, as in the installed callback.
-/

namespace LeanGtk.LazyRows.Fast

/-- The snapped geometry of the installed LazyVStack callback. -/
def layout (count : Nat) (height offset : Len) (frame : IRect) (scale : Scale) : Layout :=
  {frame, count, pitch := (scale.edge height).toNat, offset := (scale.edge offset).toNat}

/-- A single painter call with both levels of clipping. The right edge
of an inverted frame collapses to its left edge. -/
def single (l : Layout) (paint : Painter) (i : Nat) : DisplayList :=
  let r := l.band i
  let cell := { r with x1 := l.frame.x0 + (l.frame.x1-l.frame.x0).toNat }
  .clip (.rect r) (.container [.clip (.rect cell) (paint i cell)])

/-- The range starts directly at the first intersecting row. -/
def draw (l : Layout) (paint : Painter) : DisplayList :=
  .clip (.rect l.frame) (.container (l.visible.map (single l paint)))

/-- Exact vertical intersection for each scheduled index. -/
theorem visible_iff (l : Layout) (i : Nat) :
    i ∈ l.visible ↔ i < l.rows ∧ l.frame.y0 < l.frame.y1 ∧
      l.top i < l.frame.y1 ∧ l.frame.y0 < l.top (i+1) := by
  have pos : 0 < l.stride := by unfold Layout.stride; omega
  have lower := Nat.div_lt_iff_lt_mul (x := l.scroll) (y := i+1) pos
  have upper := Nat.le_div_iff_mul_le (x := i)
    (y := l.scroll + (l.frame.y1-l.frame.y0).toNat - 1) pos
  simp only [Layout.visible, List.mem_range', Nat.one_mul, Layout.stop, Layout.first,
    Layout.top, beq_iff_eq]
  generalize h : (l.frame.y1-l.frame.y0).toNat = n at *
  split
  · omega
  · have e : l.scroll + n - 1 + 1 = l.scroll + n := by omega
    constructor
    · rintro ⟨j,hj,eq⟩; omega
    · intro hi
      exact ⟨i - min l.rows (l.scroll / l.stride), by omega, by omega⟩

private theorem one_row (l : Layout) (paint : Painter) (i : Nat) (one : l.cols = 1)
    (inside : i < l.count) : single l paint i = l.row paint i := by
  have cell : min 1 (l.count-i) = 1 := by omega
  simp only [Layout.row, one, Nat.mul_one, cell, show List.range 1 = [0] by rfl,
    List.map_cons, List.map_nil, Nat.add_zero, single]
  let edge := fun j : Nat => l.frame.x0 + ((l.frame.x1-l.frame.x0).toNat*j / l.cols : Nat)
  let rect : IRect := ⟨edge 0, l.top i, edge 1, l.top (i+1)⟩
  change _ = DisplayList.clip (.rect (l.band i)) (.container [.clip (.rect rect) (paint i rect)])
  simp [rect, edge, one, Layout.band]

/-- The specialization reproduces the complete display list, including
the painter's input rectangle for partially visible rows. -/
theorem draw_eq (l : Layout) (paint : Painter) (one : l.cols = 1) :
    draw l paint = l.draw paint := by
  have rows : l.rows = l.count := by simp [Layout.rows, one]
  unfold draw Layout.draw
  congr 2
  exact List.map_congr_left fun i hi =>
    one_row l paint i one (rows ▸ ((visible_iff l i).mp hi).1)

/-- Bound the scheduled rows by the viewport rounded up plus a possible
partial row at the top, independently of the total row count and offset. -/
theorem visible_bound (l : Layout) :
    l.visible.length ≤ ((l.frame.y1-l.frame.y0).toNat + l.stride - 1) / l.stride + 1 := by
  let n := (l.frame.y1-l.frame.y0).toNat
  have pos : 0 < l.stride := by unfold Layout.stride; omega
  have upper (a : Nat) := (Nat.div_lt_iff_lt_mul (x := a) pos).mp
    (Nat.lt_succ_self (a / l.stride))
  have a := upper l.scroll
  have b := upper (n+l.stride-1)
  rw [Nat.succ_mul] at a b
  have h : (l.scroll+n-1)/l.stride <
      l.scroll/l.stride + (n+l.stride-1)/l.stride + 1 := by
    rw [Nat.div_lt_iff_lt_mul pos, Nat.succ_mul, Nat.add_mul]
    omega
  simp only [Layout.visible, List.length_range', Layout.stop, Layout.first]
  change _ ≤ (n+l.stride-1)/l.stride + 1
  clear a b upper
  unfold n at *
  generalize ((l.frame.y1-l.frame.y0).toNat + l.stride - 1) / l.stride = k at *
  split <;> omega

/-- Each generated row carries one painter result and two
clips. The cost model counts scheduled indices, callback invocations, and
clip constructors. It excludes the user-supplied display lists. -/
structure Work where
  indices : Nat
  calls : Nat
  clips : Nat
  deriving DecidableEq

/-- Count only work done by the list generator. -/
def work (l : Layout) : Work :=
  let n := l.stop - l.first
  ⟨n,n,2*n+1⟩

/-- Snapping preserves the one-column specialization even at zero width. -/
theorem cols_one (count : Nat) (height offset : Len) (frame : IRect) (scale : Scale) :
    (layout count height offset frame scale).cols = 1 := by
  unfold Layout.cols layout
  dsimp only
  omega

/-- Count the row traversal together with the generated rows. Each step
issues one painter call and constructs its two enclosing clips. -/
def measured (l : Layout) (paint : Painter) : DisplayList × Work :=
  let rows := l.visible
  let batch := rows.foldl (fun (acc : List DisplayList × Work) i =>
    let w := acc.2
    (single l paint i :: acc.1, ⟨w.indices+1,w.calls+1,w.clips+2⟩)) ([],⟨0,0,1⟩)
  (.clip (.rect l.frame) (.container batch.1.reverse), batch.2)

/-- The arithmetic count is exact for the measured traversal. -/
theorem measured_eq (l : Layout) (paint : Painter) :
    measured l paint = (draw l paint,work l) := by
  have fold (is : List Nat) (xs : List DisplayList) (w : Work) :
      is.foldl (fun (acc : List DisplayList × Work) i =>
        let a := acc.2
        (single l paint i :: acc.1, ⟨a.indices+1,a.calls+1,a.clips+2⟩)) (xs,w) =
        ((is.map (single l paint)).reverse ++ xs,
          ⟨w.indices+is.length,w.calls+is.length,w.clips+2*is.length⟩) := by
    induction is generalizing xs w with
    | nil => simp
    | cons i is ih =>
      rw [List.foldl_cons, ih]
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.length_cons, Prod.mk.injEq, Work.mk.injEq]
      refine ⟨True.intro, ?_, ?_, ?_⟩ <;> omega
  simp only [measured, fold, List.append_nil, List.reverse_reverse, draw, work]
  simp [Layout.visible,Nat.add_comm]

end LeanGtk.LazyRows.Fast
