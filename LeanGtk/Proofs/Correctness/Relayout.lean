import LeanGtk.Spec.Correctness.Relayout
import LeanGtk.Proofs.Correctness.LayoutCache

/-! # Replaying child diagnostics preserves full layout (Plan.md §4.5 L-5, §8.4 P-3) -/

namespace LeanGtk.Proofs
open Relayout

private theorem record_append (b : Box) (ds tail : List LayoutOverflow) :
    b.recordOverflows (ds ++ tail) = b.recordOverflows ds ++ tail := by
  unfold Box.recordOverflows
  apply List.foldl_hom (fun xs : List LayoutOverflow => xs ++ tail)
  intros
  split <;> rfl

private def replay (p : LayoutPass) (tail : List LayoutOverflow) :=
  { p with diagnostics := p.diagnostics ++ tail }

private def extend (tail : List LayoutOverflow) (b : LayoutBatch) :=
  { b with diagnostics := b.diagnostics ++ tail }

private theorem run_append (node : LayoutNode) (env : LayoutEnv) :
    ∀ c ds tail, (node.prepare env).run c (ds ++ tail) =
      replay ((node.prepare env).run c ds) tail := by
  induction node using LayoutNode.prepare.induct with
  | case1 rule cs ih =>
    intro c ds tail
    have fold (ps : Array Constraints) (b : LayoutBatch) :
        (cs.attach.map fun i => i.val.prepare env).foldl (LayoutBatch.step ps) (extend tail b) =
        extend tail ((cs.attach.map fun i => i.val.prepare env).foldl (LayoutBatch.step ps) b) := by
      rw [List.foldl_map, List.foldl_map]
      apply List.foldl_hom
      intro acc i
      simp only [LayoutBatch.step, extend, ih i, replay]
    rw [LayoutNode.prepare.eq_def]
    simp only [LayoutRule.prepare, replay]
    rw [show LayoutBatch.mk #[] 0 (ds ++ tail) = extend tail { diagnostics := ds } from rfl,
      fold]
    simp only [extend, record_append]

variable {env : LayoutEnv} {capacity : Nat}

private def fresh (child : Child env capacity) := child.node.prepare env

private theorem batch_eq (cs : Array Constraints) (children : List (Child env capacity))
    (acc : Batch env capacity) :
    (children.foldl (step cs) acc).batch =
      (children.map fresh).foldl (LayoutBatch.step cs) acc.batch := by
  rw [List.foldl_map]
  symm
  apply List.foldl_hom
  intro a child
  let c := cs[a.batch.boxes.size]?.getD .unbounded
  have h := (layoutCache_access child.cache c).2.1
  have eq := run_append child.node env c [] a.batch.diagnostics
  rw [List.nil_append] at eq
  unfold c at h eq
  simp only [step, LayoutBatch.step, fresh, h, eq, replay, layoutPass]

private theorem nodes_eq (cs : Array Constraints) (children : List (Child env capacity))
    (acc : Batch env capacity) :
    (children.foldl (step cs) acc).children.toList.map Child.node =
      acc.children.toList.map Child.node ++ children.map Child.node := by
  induction children generalizing acc with
  | nil => simp
  | cons child rest ih => rw [List.foldl_cons, ih]; simp [step]

/-- The parent receives identical summaries and finishes the same ordered batch. -/
theorem relayout_full : Spec.relayout_full := by
  intro env capacity rule children c
  have summaries : children.map Child.summary = (children.map fresh).map PreparedLayout.summary := by
    rw [List.map_map]
    exact List.map_congr_left fun child _ => child.summary_eq
  have queries : children.foldl (fun n child => n + child.queries) 2 =
      (children.map fresh).foldl (fun n p => n + p.queries) 2 := by
    simp only [List.foldl_map, Child.queries_eq, fresh]
  constructor
  · unfold layoutPass
    rw [LayoutNode.prepare.eq_def]
    simp only [run, LayoutRule.prepare, batch_eq, summaries, queries]
    rw [List.attach_map_val (f := fun n : LayoutNode => n.prepare env)]
    simp only [List.map_map]
    rfl
  · simp [run, nodes_eq]

/-- The proposal used at this position controls both the hit flag and the retained state. -/
theorem relayout_invalidation : Spec.relayout_invalidation := by
  intro env capacity cs acc child
  dsimp only [step]
  refine ⟨?_, rfl⟩
  simp [LayoutCache.Bounded.access, LayoutCache.Bounded.lookup]
  split <;> rename_i h
  · have matched := List.find?_some h
    exact iff_of_true rfl ⟨_, List.mem_of_find?_eq_some h, of_decide_eq_true matched⟩
  · simp [List.find?_eq_none] at h
    simpa [← Array.toList_inj] using h

end LeanGtk.Proofs
