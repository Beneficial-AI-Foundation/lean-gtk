import LeanGtk.Tree.Fast.Reconcile
import LeanGtk.Tree.Fast.Moves
import LeanGtk.Tree.Fast.PaintFrame

/-!
# A retained update session (Plan.md §4.7 V-3/V-6, §8.4 P-1/P-3)

Fix the checked declaration builder and the layout and paint function for the
session. The latter can return extra artifacts such as a layout in `α`. Dirty
edits supply the actual live tree. A clean repeat skips every stage. Changes
also produce a batch for a consumer maintaining the root's sibling order.
-/

namespace LeanGtk.UpdateSession

open IncrementalReconcile
variable {κ μ α : Type} {make : κ → Result (Node μ)}
  {draw : Retained μ → Result (α × PaintedTree)}

/-- Observable result, including all handlers and the complete display list. -/
structure Frame (μ α : Type) where
  tree : Retained μ
  extra : α
  painted : PaintedTree
  commands : DisplayList
  exactList : commands = painted.displayList

/-- Cache certificates tie both stages to their complete inputs. -/
structure Cache (make : κ → Result (Node μ)) (draw : Retained μ → Result (α × PaintedTree)) where
  view : Entry keyed make
  extra : α
  painted : PaintedTree
  paint : IncrementalPaint.Snapshot
  valid : draw view.tree = .ok (extra, painted)
  exactList : paint.val.entry.commands = painted.displayList

/-- Read the frame without running the builder, layout, paint or compilation. -/
def Cache.frame (c : Cache make draw) : Frame μ α :=
  ⟨c.view.tree, c.extra, c.painted, c.paint.val.entry.commands, c.exactList⟩

/-- A reset can keep a live tree. An edit can replace it or remove it entirely. -/
inductive Prior (make : κ → Result (Node μ)) (draw : Retained μ → Result (α × PaintedTree)) where
  | cold (live : Option (Retained μ))
  | clean (cache : Cache make draw)
  | dirty (cache : Cache make draw) (live : Option (Retained μ))

/-- Source of the declaration and current live state. -/
def Prior.view : Prior make draw → IncrementalReconcile.Prior keyed make
  | .cold live => .cold live
  | .clean c => .clean c.view
  | .dirty c live => .dirty c.view live

private def Prior.paint : Prior make draw → Option IncrementalPaint.Snapshot
  | .cold _ => none
  | .clean c | .dirty c _ => some c.paint

/-- Unchanged preserves every field. A planned update carries the minimal root
sibling batch, or none when either block has missing or duplicate keys. -/
inductive Change (old : Option (Retained μ)) (tree : Retained μ) where
  | unchanged (same : old = some tree)
  | planned (batch : Option KeyedMoves.Plan)
      (correct : batch = KeyedMoves.forChildren? (Retained.previous old) tree.shape.children)

/-- One successful update and its order change, relative to this live tree. -/
structure Updated (make : κ → Result (Node μ)) (draw : Retained μ → Result (α × PaintedTree))
    (old : Option (Retained μ)) where
  cache : Cache make draw
  change : Change old cache.view.tree

/-- Observable projection for comparison with the uncached pipeline. -/
def Updated.frame {old} (u : Updated make draw old) := u.cache.frame

private theorem shape_eq (e : Entry keyed make) : e.tree.shape = e.node := by
  exact (congrArg Retained.shape e.stable.symm).trans (Reconcile.atPath_shape ..)

private def finish (prior : Prior make draw) (e : Entry keyed make) :
    Result (Updated make draw prior.view.current) :=
  match h : draw e.tree with
  | .error err => .error err
  | .ok (a, t) =>
    let cache : Cache make draw :=
      ⟨e,a,t,IncrementalPaint.refresh prior.paint t,h,IncrementalPaint.refresh_eq ..⟩
    let batch := KeyedMoves.forChildren? (Retained.previous prior.view.current) e.node.children
    .ok ⟨cache,.planned batch (by
      change batch = KeyedMoves.forChildren? _ e.tree.shape.children
      rw [shape_eq])⟩

/-- Compile commands directly from a freshly painted tree. -/
def fresh (draw : Retained μ → Result (α × PaintedTree)) (tree : Retained μ) :
    Result (Frame μ α) :=
  (draw tree).map fun (a,t) => ⟨tree,a,t,t.displayList,rfl⟩

/-- Full builder, keyed reconciliation and fresh compilation. -/
def reference (make : κ → Result (Node μ)) (draw : Retained μ → Result (α × PaintedTree))
    (key : κ) (old : Option (Retained μ)) : Result (Frame μ α) :=
  ((make key).map (Reconcile.withResolver Keyed.resolve old)).bind (fresh draw)

variable [BEq κ] [LawfulBEq κ]

private def refresh (key : κ) (prior : Prior make draw) :=
  (IncrementalReconcile.step keyed make key prior.view).bind (finish prior)

/-- Use the complete declared key. A cold start or a dirty or changed frame
refreshes the paint slots. A clean hit returns the previous cache directly. -/
def step (key : κ) (prior : Prior make draw) : Result (Updated make draw prior.view.current) :=
  match prior with
  | .clean c => if c.view.key == key then .ok ⟨c,.unchanged rfl⟩ else refresh key (.clean c)
  | .cold old => refresh key (.cold old)
  | .dirty c live => refresh key (.dirty c live)

omit [BEq κ] [LawfulBEq κ] in
private theorem finish_eq (prior : Prior make draw) (e : Entry keyed make) :
    (finish prior e).map Updated.frame = fresh draw e.tree := by
  unfold finish fresh
  split
  · rename_i h; rw [h]; rfl
  · rename_i a t h
    conv => rhs; rw [h]
    simp [Except.map, Updated.frame, Cache.frame, IncrementalPaint.refresh_eq]

private theorem refresh_eq (key : κ) (prior : Prior make draw) :
    (refresh key prior).map Updated.frame = reference make draw key prior.view.current := by
  unfold refresh reference
  change _ = ((make key).map (Reconcile.withResolver keyed.resolve prior.view.current)).bind _
  rw [← step_eq keyed make key prior.view]
  cases IncrementalReconcile.step keyed make key prior.view with
  | error => rfl
  | ok e => exact finish_eq prior e

/-- Exact agreement for any prior state, including both sources of errors. -/
theorem step_eq_reference (key : κ) (prior : Prior make draw) :
    (step key prior).map Updated.frame = reference make draw key prior.view.current := by
  cases prior with
  | cold | dirty => exact refresh_eq ..
  | clean c =>
    simp only [step]
    split
    · rename_i h
      rw [← eq_of_beq h, reference, c.view.valid]
      change Except.ok c.frame = fresh draw (Reconcile.withResolver keyed.resolve
        (some c.view.tree) c.view.node)
      rw [c.view.stable, fresh, c.valid]
      simp [Cache.frame, Except.map, c.exactList]
    · exact refresh_eq ..

end LeanGtk.UpdateSession
