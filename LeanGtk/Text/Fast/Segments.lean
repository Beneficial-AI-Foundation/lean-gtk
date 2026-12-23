import LeanGtk.Text.Fast.Boundaries
import LeanGtk.Text.Break

/-! # Fuse contextual marking with segment packing (Plan.md §4.4 T-4, §8.4 P-1)

Build the full paragraph with a single append fold and compute scalar
break flags once. Consume the flags directly at item starts, preserving
all shaped data without retaining a Marked record per input item.
-/

namespace LeanGtk.LineBreak

attribute [local csimp] LeanGtk.Unicode.LineBreak.boundaries_eq_fast

variable {α : Type}

@[specialize] private def collect (text : α → String) (flags : Array Bool)
    (i : Nat) (done : List (List α)) (rev : List α) (last : α) :
    List α → List (List α)
  | [] => ((last :: rev).reverse :: done).reverse
  | x :: xs =>
    let next := i + (text x).length
    if flags[i]?.getD false then
      collect text flags next ((last :: rev).reverse :: done) [] x xs
    else collect text flags next done (last :: rev) x xs

/-- Split on permitted scalar boundaries between items. The first flag
is immaterial since there is no preceding segment to close. -/
@[inline] def segmentsFast (text : α → String) (xs : List α) : List (List α) :=
  let source := xs.foldl (fun s x => s ++ text x) ""
  let flags := Unicode.LineBreak.boundaries source
  match xs with
  | [] => []
  | x :: rest => collect text flags (text x).length [] [] x rest

private theorem mark_acc (text : α → String) (flags : Array Bool) (xs : List α)
    (i : Nat) (rev : List (Marked α)) :
    markAux text flags i rev xs = rev.reverse ++ markAux text flags i [] xs := by
  induction xs generalizing i rev with
  | nil => simp [markAux]
  | cons x xs ih =>
    simp only [markAux]
    rw [ih, ih _ [_]]
    simp

private theorem mark_step (text : α → String) (flags : Array Bool) (i : Nat) (x : α)
    (xs : List α) :
    markAux text flags i [] (x :: xs) =
      ⟨x,flags[i]?.getD false⟩ :: markAux text flags (i + (text x).length) [] xs := by
  rw [markAux, mark_acc]
  rfl

private theorem collect_eq (text : α → String) (flags : Array Bool) (xs : List α)
    (i : Nat) (done : List (List (Marked α))) (rev : List (Marked α)) (last : Marked α) :
    (packAux permitted (fun _ => 0) 0 done rev last 0 (markAux text flags i [] xs)).map
        (List.map Marked.item) =
      collect text flags i (done.map (List.map Marked.item)) (rev.map Marked.item) last.item xs := by
  induction xs generalizing i done rev last with
  | nil => simp [markAux, packAux, collect]
  | cons x xs ih =>
    rw [mark_step, packAux, collect]
    simp only [permitted, Nat.zero_add, Nat.lt_irrefl, decide_false, Bool.or_false]
    split <;> rw [ih] <;> simp

/-- Inactive compiler selector. Equality holds for every item projection,
including empty or multi-scalar text, with all original items intact. -/
theorem segmentsBy_eq_fast : @segmentsBy = @segmentsFast := by
  funext α text xs
  simp only [segmentsBy, marked, String.join_eq_foldl, List.foldl_map, segmentsFast]
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [mark_step, pack, collect_eq]
    simp

end LeanGtk.LineBreak
