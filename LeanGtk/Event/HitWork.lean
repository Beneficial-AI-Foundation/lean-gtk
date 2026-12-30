import LeanGtk.Event.HitTest

/-! # The work of one hit test (Plan.md §4.1 S-4, S-6, review/PLAN.md §7c)

`HitTarget.counted` walks as `hitTest` does and counts. The runtime uses `hitTest`. The two have the same
answer, so the counts are statements about the algorithm: first every node is put into a list, then the list is
tried from the front. A node passes only if it and each of its ancestors let the pointer through, and the
ancestors are asked again for every node. So the work is linear in the nodes with the number of levels as a
factor, and an accepted tree has at most `treeDepth` levels.
-/

namespace LeanGtk

variable {μ : Type} {lim : Limits}

/-- What one hit test did. -/
structure HitWork where
  /-- Nodes that were put into the list. -/
  visited : Nat
  /-- Nodes that were tried. This is also the number of calls of the acceptance policy. -/
  tried : Nat
  /-- How often a node was asked if it lets the pointer through. -/
  asked : Nat

/-- All steps together. -/
def HitWork.total (w : HitWork) : Nat := w.visited + w.tried + w.asked

namespace HitTarget

instance (t : LaidOut μ lim) (p : Point) : Decidable (Allows t p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

private def chain (p : Point) : List (LaidOut μ lim) → Bool × Nat
  | [] => (true,0)
  | a :: as => if Allows a p then ((chain p as).1,(chain p as).2+1) else (false,1)

private def attempt (accept : Retained μ → Bool) (p : Point) (n : HitTarget μ lim) : Bool × Nat :=
  if accept n.node.source && decide (n.node.frame.contains p) then chain p (n.node :: n.ancestors)
  else (false,0)

private def search (accept : Retained μ → Bool) (p : Point) :
    List (HitTarget μ lim) → Option (HitTarget μ lim) × Nat × Nat
  | [] => (none,0,0)
  | n :: ns =>
    let one := attempt accept p n
    if one.1 then (some n,1,one.2) else
      let rest := search accept p ns
      (rest.1,rest.2.1+1,rest.2.2+one.2)

private def gather (t : LaidOut μ lim) (ancestors : List (LaidOut μ lim))
    (acc : List (HitTarget μ lim) × Nat) : List (HitTarget μ lim) × Nat :=
  t.children.attach.toList.foldl
    (fun xs c => gather c.val (t :: ancestors) xs) (⟨t,ancestors⟩ :: acc.1,acc.2+1)
termination_by sizeOf t
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases t
  simp at h ⊢
  omega

/-- The hit test with its counts. -/
def counted (t : LaidOut μ lim) (p : Point) (accept : Retained μ → Bool := defaultAccept) :
    Option (HitTarget μ lim) × HitWork :=
  let list := gather t [] ([],0)
  let found := search accept p list.1
  (found.1,⟨list.2,found.2.1,found.2.2⟩)

private theorem chain_eq (p : Point) (as : List (LaidOut μ lim)) :
    ((chain p as).1 = true ↔ ∀ a ∈ as, Allows a p) ∧ (chain p as).2 ≤ as.length := by
  induction as with
  | nil => simp [chain]
  | cons a as ih =>
    rw [chain]
    split
    · rename_i h
      refine ⟨?_,Nat.succ_le_succ ih.2⟩
      simp only [ih.1,List.forall_mem_cons,h,true_and]
    · rename_i h
      simp [h]

private theorem attempt_eq (accept : Retained μ → Bool) (p : Point) (n : HitTarget μ lim) :
    (attempt accept p n).1 = accepts accept p n ∧ (attempt accept p n).2 ≤ n.ancestors.length+1 := by
  have h := chain_eq p (n.node :: n.ancestors)
  constructor
  · rw [Bool.eq_iff_iff,accepts_iff]
    unfold attempt Eligible
    split
    · rename_i open'
      simp only [Bool.and_eq_true,decide_eq_true_eq] at open'
      rw [h.1]
      simp [open']
    · rename_i shut
      simp only [Bool.and_eq_true,decide_eq_true_eq] at shut
      simp only [Bool.false_eq_true,false_iff]
      exact fun h => shut ⟨h.1,h.2.1⟩
  · unfold attempt
    split
    · exact h.2
    · exact Nat.zero_le _

private theorem search_eq (accept : Retained μ → Bool) (p : Point) (ns : List (HitTarget μ lim)) (d : Nat)
    (short : ∀ n ∈ ns, n.ancestors.length + 1 ≤ d) :
    (search accept p ns).1 = ns.find? (accepts accept p) ∧ (search accept p ns).2.1 ≤ ns.length ∧
      (search accept p ns).2.2 ≤ (search accept p ns).2.1 * d ∧
      ((search accept p ns).1 = none → (search accept p ns).2.1 = ns.length) := by
  induction ns with
  | nil => simp [search]
  | cons n ns ih =>
    obtain ⟨same,cost⟩ := attempt_eq accept p n
    have here := short n (.head _)
    obtain ⟨found,tried,asked,miss⟩ := ih fun n mem => short n (.tail _ mem)
    rw [search,List.find?_cons,← same]
    cases (attempt accept p n).1 with
    | true =>
      simp only [ite_true]
      exact ⟨trivial,by simp,by omega,nofun⟩
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      refine ⟨found,Nat.succ_le_succ tried,?_,fun none => by rw [miss none]; rfl⟩
      rw [Nat.succ_mul]
      omega

private theorem gather_eq (t : LaidOut μ lim) (as : List (LaidOut μ lim))
    (acc : List (HitTarget μ lim) × Nat) :
    gather t as acc = ((paintOrder t as).reverse ++ acc.1,acc.2 + Nested.nodes t) := by
  induction t using Nested.induct generalizing as acc with | step t ih =>
  rw [gather,paintOrder,Nested.nodes_eq]
  have fold (cs : List {c // c ∈ t.children}) (acc : List (HitTarget μ lim) × Nat) :
      cs.foldl (fun xs c => gather c.val (t :: as) xs) acc =
        ((cs.flatMap fun c => paintOrder c.val (t :: as)).reverse ++ acc.1,
          acc.2 + (cs.map fun c => Nested.nodes c.val).sum) := by
    induction cs generalizing acc with
    | nil => simp
    | cons c cs more =>
      rw [List.foldl_cons,more,ih c.val (Array.mem_toList_iff.mpr c.property)]
      simp [Nat.add_assoc]
  rw [fold]
  have plain : (t.children.attach.toList.map fun c => Nested.nodes c.val) =
      (Nested.kids t).map Nested.nodes := by simp [Nested.kids]
  rw [plain]
  simp [Nat.add_assoc]

/-- The counted walk has the answer of the real one. -/
theorem counted_eq (t : LaidOut μ lim) (p : Point) (accept : Retained μ → Bool) :
    (counted t p accept).1 = hitTest t p accept := by
  unfold counted
  dsimp only
  rw [gather_eq,(search_eq accept p _ (Nested.depth t) ?_).1,hitTest,frontToBack_eq,List.append_nil]
  intro n mem
  rw [List.append_nil,List.mem_reverse] at mem
  have := (paintOrder_depth t []).2 n mem
  have := Nested.depth_pos n.node
  simp only [List.length_nil] at *
  omega

/-- The counts of a hit and of a miss. A miss tries every node. -/
theorem counted_bound (t : LaidOut μ lim) (p : Point) (accept : Retained μ → Bool) :
    let w := (counted t p accept).2
    w.visited = Nested.nodes t ∧ w.tried ≤ Nested.nodes t ∧ w.asked ≤ w.tried * Nested.depth t ∧
      (hitTest t p accept = none → w.tried = Nested.nodes t) := by
  have h := search_eq accept p (gather t [] ([],0)).1 (Nested.depth t) (by
    intro n mem
    rw [gather_eq,List.append_nil,List.mem_reverse] at mem
    have := (paintOrder_depth t []).2 n mem
    have := Nested.depth_pos n.node
    simp only [List.length_nil] at *
    omega)
  have size : (gather t [] ([],0)).1.length = Nested.nodes t := by
    rw [gather_eq,List.append_nil,List.length_reverse,(paintOrder_depth t []).1]
  intro w
  refine ⟨?_,size ▸ h.2.1,h.2.2.1,fun miss => ?_⟩
  · change (gather t [] ([],0)).2 = _
    rw [gather_eq,Nat.zero_add]
  · rw [← counted_eq] at miss
    exact (h.2.2.2 miss).trans size

end HitTarget
end LeanGtk
