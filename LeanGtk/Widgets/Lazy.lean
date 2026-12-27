import LeanGtk.Graphics.Render
import LeanGtk.View.Basic

/-! # Fixed-height virtual lists and grids (Plan.md §4.7 V-11, §5.8, R-PDF-4)

The app owns the scroll displacement. A cell painter receives a zero-based
item index and its absolute device rectangle. Each row and cell has a hard
clip so oversized content cannot bleed into adjacent items. The eager
reference uses exactly the same layout but constructs every row.
-/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk.LazyRows
open DisplayList

/-- Device geometry for a single paint. A zero pitch is treated as one pixel. -/
structure Layout where
  frame : IRect
  count : Nat
  pitch : Nat
  offset : Nat := 0
  columns : Nat := 1

/-- A thumbnail or other item drawn in device space. -/
abbrev Painter := Nat → IRect → DisplayList

namespace Layout

/-- Number of columns, reflowing narrow grids to at most one cell per pixel. -/
def cols (l : Layout) := max 1 (min l.columns (l.frame.x1-l.frame.x0).toNat)

/-- Include a final partial row. -/
def rows (l : Layout) := (l.count + l.cols - 1) / l.cols

/-- Vertical stride of the snapped rows. -/
def stride (l : Layout) := max 1 l.pitch

/-- Clamp to the last complete viewport, leaving short lists at the top. -/
def scroll (l : Layout) := min l.offset (l.rows*l.stride - (l.frame.y1-l.frame.y0).toNat)

/-- First row intersecting the viewport, or the end of the list. -/
def first (l : Layout) := min l.rows (l.scroll / l.stride)

/-- Exclusive end of the visible range. Include the last partially visible row. -/
def stop (l : Layout) :=
  let height := (l.frame.y1-l.frame.y0).toNat
  if height == 0 then l.first else
    min l.rows (max l.first ((l.scroll + height - 1) / l.stride + 1))

/-- Direct indexing avoids traversal of omitted items. -/
def visible (l : Layout) := List.range' l.first (l.stop - l.first)

/-- Absolute vertical edge of a row. -/
def top (l : Layout) (i : Nat) : Int := l.frame.y0 - l.scroll + (i*l.stride : Nat)

/-- Row clipping applies even if the painter issues unbounded commands. -/
def band (l : Layout) (i : Nat) : IRect :=
  ⟨l.frame.x0,l.top i,l.frame.x1,l.top (i+1)⟩

private def edge (l : Layout) (j : Nat) :=
  l.frame.x0 + ((l.frame.x1-l.frame.x0).toNat*j / l.cols : Nat)

/-- Build the cells of one row in reading order. -/
def row (l : Layout) (paint : Painter) (i : Nat) : DisplayList :=
  let base := i*l.cols
  let cells := (List.range (min l.cols (l.count-base))).map fun j =>
    let rect : IRect := ⟨l.edge j,l.top i,l.edge (j+1),l.top (i+1)⟩
    DisplayList.clip (.rect rect) (paint (base+j) rect)
  .clip (.rect (l.band i)) (.container cells)

/-- Paint just the rows that can reach a viewport pixel. -/
def draw (l : Layout) (paint : Painter) : DisplayList :=
  .clip (.rect l.frame) (.container (l.visible.map (l.row paint)))

/-- Reference composition without virtualization. -/
def eager (l : Layout) (paint : Painter) : DisplayList :=
  .clip (.rect l.frame) (.container ((List.range' 0 l.rows).map (l.row paint)))

private theorem omitted (l : Layout) (paint : Painter) (p : Px) (is : List Nat)
    (outside : ∀ i ∈ is, ¬ (l.band i).contains ⟨p.1,p.2⟩) (c : Rgba) :
    ⟦container (is.map (l.row paint))⟧ p c = c := by
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.map_cons,denote_cons,row,denote_clip_rect,Buf.ite_neg (outside i (by simp))]
    exact ih (fun j h => outside j (by simp [h]))

/-- V-11 at the compositing boundary, for arbitrary row artwork and backdrop. -/
theorem draw_eq (l : Layout) (paint : Painter) (p : Px) (c : Rgba) :
    ⟦l.draw paint⟧ p c = ⟦l.eager paint⟧ p c := by
  rw [draw,eager,denote_clip_rect,denote_clip_rect]
  split
  · rename_i inside
    simp only [GRect.contains] at inside
    have pos : 0 < l.stride := by unfold stride; omega
    have height : (l.frame.y1-l.frame.y0).toNat ≠ 0 := by omega
    have start : l.first ≤ l.rows := Nat.min_le_left _ _
    have bounds : l.first ≤ l.stop ∧ l.stop ≤ l.rows := by
      simp [stop,height]
      omega
    have before : ∀ i ∈ List.range' 0 l.first, ¬ (l.band i).contains ⟨p.1,p.2⟩ := by
      intro i hi
      simp only [List.mem_range',Nat.one_mul,Nat.zero_add] at hi
      have le : i+1 ≤ l.scroll / l.stride := by unfold first at hi; omega
      have bound := (Nat.le_div_iff_mul_le pos).mp le
      simp only [GRect.contains,band,top]
      omega
    have after : ∀ i ∈ List.range' l.stop (l.rows-l.stop),
        ¬ (l.band i).contains ⟨p.1,p.2⟩ := by
      intro i hi
      simp only [List.mem_range',Nat.one_mul] at hi
      have lt : (l.scroll + (l.frame.y1-l.frame.y0).toNat - 1) / l.stride < i := by
        simp [stop,height] at hi
        omega
      have bound := (Nat.div_lt_iff_lt_mul pos).mp lt
      simp only [GRect.contains,band,top]
      omega
    have splitRows : List.range' 0 l.rows =
        List.range' 0 l.first ++ l.visible ++ List.range' l.stop (l.rows-l.stop) := by
      have join (a b : Nat) (h : a ≤ b) :
          List.range' 0 a ++ List.range' a (b-a) = List.range' 0 b := by
        simpa only [Nat.zero_add,Nat.add_sub_of_le h] using
          (List.range'_append_1 (s := 0) (m := a) (n := b-a))
      rw [visible,join _ _ bounds.1,join _ _ bounds.2]
    rw [splitRows,List.map_append,List.map_append,denote_append,denote_append,
        omitted l paint p _ before,omitted l paint p _ after]
  · rfl

end Layout
end LeanGtk.LazyRows

namespace LeanGtk

/-- Controlled grid of fixed-height painted cells. Width is shared equally
with device edges rounded down. Supply the scroll position in logical units.
The optional adjustment handler receives wheel deltas and local coordinates. -/
def LazyGrid {μ : Type} (count columns : Nat) (rowHeight : Len) (size : Size)
    (paint : LazyRows.Painter) (offset : Len := 0)
    (onAdjust : Option (Adjustment → Option μ) := none) (label : String := "Grid") : View μ :=
  .emit {kind := .custom "LazyGrid"
         props := {
           minimum := size, clipped := true
           accessibilityLabel := some label, accessibilityRole := some .list
           draw := some fun frame scale _ =>
             let l : LazyRows.Layout := {
               frame,count,columns,pitch := (scale.edge rowHeight).toNat
               offset := (scale.edge offset).toNat}
             l.draw paint}
         handlers := {onAdjust}}

/-- One-column virtual list with the same device-pixel clipping as LazyGrid. -/
def LazyVStack {μ : Type} (count : Nat) (rowHeight : Len) (size : Size)
    (paint : LazyRows.Painter) (offset : Len := 0)
    (onAdjust : Option (Adjustment → Option μ) := none) (label : String := "List") : View μ :=
  LazyGrid count 1 rowHeight size paint offset onAdjust label

end LeanGtk
