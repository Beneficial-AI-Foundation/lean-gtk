import LeanGtk.Text.Render

/-! # Shared editor ink clips (Plan.md §4.4 T-7)

The reference renderer visits a whole run at each pixel. Skip distant
runs in the editor demos without changing overlap or compositing order.
-/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace Tests.Scenes.EditorInk
open LeanGtk

private def groups (ink : Paint) (gs : List OutlineGlyph) (rev : List DisplayList) :
    List DisplayList :=
  match gs with
  | [] => rev.reverse
  | g :: tail =>
    let run : TextPaint := ⟨(g :: tail.take 11).toArray,ink⟩
    groups ink (tail.drop 11) (.clip (.rect run.inkBounds) run.displayList :: rev)
termination_by gs.length
decreasing_by simp; omega

private def chunk (op : DisplayList) : DisplayList :=
  match op with
  | .glyphRun gs ink => .container (groups ink gs.toList [])
  | _ => op

/-- Clip each group of twelve editor glyphs to its exact ink bounds, falling
back to the original command if the validated display budget would be exceeded. -/
def shortRuns (d : DisplayList) : DisplayList :=
  match d with
  | .clip (.rect r) (.container ops) =>
    let split := DisplayList.clip (.rect r) (.container (ops.map chunk))
    if (split.validate .default).isOk then split else d
  | _ => d

open DisplayList

private theorem clip_ink (t : TextPaint) (p : Px) (bg : Rgba) :
    ⟦clip (.rect t.inkBounds) t.displayList⟧ p bg = ⟦t.displayList⟧ p bg := by
  rw [denote_clip_rect]
  split
  · rfl
  · next h => exact (t.outside p bg h).symm

private theorem groups_eq (ink : Paint) (gs : List OutlineGlyph) (rev : List DisplayList)
    (p : Px) (bg : Rgba) :
    ⟦container (groups ink gs rev)⟧ p bg =
      ⟦glyphRun gs.toArray ink⟧ p (⟦container rev.reverse⟧ p bg) := by
  cases gs with
  | nil => rw [groups]; simp [denote,eval]
  | cons g tail =>
    rw [groups,groups_eq,List.reverse_cons,denote_append,denote_cons,denote_empty,clip_ink]
    simp only [TextPaint.displayList,denote,eval,← Array.foldl_toList,
      ← List.foldl_append,List.cons_append,List.take_append_drop]
termination_by gs.length
decreasing_by simp; omega

private theorem chunk_eq (op : DisplayList) (p : Px) (bg : Rgba) :
    ⟦chunk op⟧ p bg = ⟦op⟧ p bg := by
  unfold chunk
  split
  · rw [groups_eq]
    simp
  · rfl

private theorem ops_eq (ops : List DisplayList) (p : Px) (bg : Rgba) :
    ⟦container (ops.map chunk)⟧ p bg = ⟦container ops⟧ p bg := by
  induction ops generalizing bg with
  | nil => rfl
  | cons d ds ih => rw [List.map_cons,denote_cons,denote_cons d,chunk_eq,ih]

/-- Every pixel of the manuscript retains its exact color, including
overlapping glyphs, selections, IME marks, the caret and empty runs. -/
theorem shortRuns_eq (d : DisplayList) (p : Px) (bg : Rgba) :
    ⟦shortRuns d⟧ p bg = ⟦d⟧ p bg := by
  unfold shortRuns
  split
  · dsimp only
    split
    · rw [denote_clip_rect,denote_clip_rect,ops_eq]
    · rfl
  · rfl

end Tests.Scenes.EditorInk
