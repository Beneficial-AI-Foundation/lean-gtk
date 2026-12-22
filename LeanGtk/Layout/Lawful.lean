import LeanGtk.Layout.Protocol

/-! # Global layout laws (Plan.md §4.5 L-1, L-2, L-5, L-6, L-14)

The induction tracks the proposals actually consumed by the driver and all diagnostics
already recorded. Overflow in a descendant survives every enclosing placement.
-/

namespace LeanGtk

/-- A recursive certificate for a measured tree. Each child has its own proposal and
the complete diagnostic log. The local bounds test includes clipped boxes. -/
inductive LayoutValid : Constraints → List LayoutOverflow → Box → Prop where
  | intro {c : Constraints} {ds : List LayoutOverflow} {b : Box}
    (size : c.Fits b.size)
    (inside : ∀ p ∈ b.children, p.Fits b.bounds ∨
      (b.overflow = true ∧ LayoutOverflow.mk b.bounds p.frame ∈ ds))
    {cs : Array Constraints}
    (arity : cs.size = b.children.size)
    (children : ∀ i, ∀ h : i < b.children.size,
        LayoutValid (cs[i]?.getD .unbounded) ds b.children[i].box) : LayoutValid c ds b

private theorem weaken {c : Constraints} {ds more : List LayoutOverflow} {b : Box}
    (valid : LayoutValid c ds b) (sub : ds ⊆ more) : LayoutValid c more b := by
  induction valid with
  | intro size inside arity _ ih =>
    exact .intro size (fun p hp => (inside p hp).imp_right fun h => ⟨h.1, sub h.2⟩)
      arity (fun i h => ih i h sub)

/-- The cache always returns an entry identical to a fresh computation. -/
theorem layoutCached_eq (node : LayoutNode) (e : LayoutEnv) (c : Constraints)
    (cache : Option (LayoutCache node e)) :
    layoutCached node e c cache = ⟨c, layoutPass node e c, rfl⟩ := by
  cases cache with
  | none => rfl
  | some hit =>
    rcases hit with ⟨k, p, rfl⟩
    by_cases h : k = c <;> simp [layoutCached, h]

private theorem log_spec (b : Box) (ds : List LayoutOverflow) :
    ds ⊆ b.recordOverflows ds ∧ ∀ p ∈ b.children, ¬p.Fits b.bounds →
      LayoutOverflow.mk b.bounds p.frame ∈ b.recordOverflows ds := by
  simp only [Box.recordOverflows, ← Array.mem_toList_iff]
  generalize b.children.toList = xs
  induction xs generalizing ds with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.mem_cons]
    split
    · exact ⟨(ih ds).1, fun q h hn => (ih ds).2 q (h.resolve_left (by rintro rfl; contradiction)) hn⟩
    · have h := ih (⟨b.bounds, p.frame⟩ :: ds)
      refine ⟨List.Subset.trans (List.subset_cons_self _ _) h.1, fun q hq hn => ?_⟩
      rcases hq with rfl | hm
      · exact h.1 (by simp)
      · exact h.2 q hm hn

private def GoodBatch (cs : Array Constraints) (acc : LayoutBatch) : Prop :=
  ∀ i, ∀ h : i < acc.boxes.size,
    LayoutValid (cs[i]?.getD .unbounded) acc.diagnostics acc.boxes[i]

private def Correct (node : LayoutNode) (e : LayoutEnv) : Prop :=
  let p := node.prepare e
  p.queries = 2 * node.count ∧ ∀ c ds,
    let pass := p.run c ds
    pass.calls = node.count ∧ pass.intrinsicQueries = p.queries ∧
    ds ⊆ pass.diagnostics ∧ LayoutValid c pass.diagnostics pass.box

private theorem step_valid {cs : Array Constraints} {acc : LayoutBatch}
    (good : GoodBatch cs acc) {node : LayoutNode} {e : LayoutEnv} (ih : Correct node e) :
    GoodBatch cs (LayoutBatch.step cs acc (node.prepare e)) := by
  let c := cs[acc.boxes.size]?.getD .unbounded
  have h := (ih.2 c acc.diagnostics).2.2
  intro i hi
  simp only [LayoutBatch.step, Array.size_push] at hi
  by_cases lt : i < acc.boxes.size
  · have valid := weaken (good i lt) h.1
    simpa only [LayoutBatch.step, Array.getElem_push_lt lt] using valid
  · have eq : i = acc.boxes.size := by omega
    subst i
    simpa only [LayoutBatch.step, Array.getElem_push_eq] using h.2

private theorem visit {e : LayoutEnv} (nodes : List LayoutNode)
    (ih : ∀ node ∈ nodes, Correct node e) (cs : Array Constraints)
    (acc : LayoutBatch) (good : GoodBatch cs acc) (n : Nat) :
    let ps := nodes.map fun t => t.prepare e
    let out := ps.foldl (LayoutBatch.step cs) acc
    let count := nodes.foldl (fun m t => m + t.count) n
    GoodBatch cs out ∧ out.boxes.size = acc.boxes.size + nodes.length ∧
    acc.diagnostics ⊆ out.diagnostics ∧ out.calls + n = count + acc.calls ∧
    ps.foldl (fun m t => m + t.queries) (2 * n) = 2 * count := by
  induction nodes generalizing acc n with
  | nil => simp [good, Nat.add_comm]
  | cons t ts tail =>
    have ht := ih t (by simp)
    have next := tail (fun u hu => ih u (by simp [hu])) _
      (step_valid good ht) (n + t.count)
    have run := ht.2 (cs[acc.boxes.size]?.getD .unbounded) acc.diagnostics
    simp only [List.map_cons, List.foldl_cons, List.length_cons]
    refine ⟨next.1, ?_, List.Subset.trans run.2.2.1 next.2.2.1, ?_, ?_⟩
    · rw [next.2.1]
      simp only [LayoutBatch.step, Array.size_push]; omega
    · have hh := next.2.2.2.1
      simp only [LayoutBatch.step, run.1] at hh ⊢
      omega
    · rw [ht.1, ← Nat.mul_add]
      exact next.2.2.2.2

private theorem finish_valid {xs : Array Intrinsics} {c : Constraints} {plan : LayoutPlan}
    {acc : LayoutBatch} (h : plan.Sound xs c) (good : GoodBatch plan.proposals acc)
    (arity : acc.boxes.size = xs.size) :
    let b := plan.finish acc.boxes
    LayoutValid c (b.recordOverflows acc.diagnostics) b := by
  have log := log_spec (plan.finish acc.boxes) acc.diagnostics
  have eq := h.each_child_once.2 acc.boxes
  have sz := congrArg Array.size eq
  simp only [Array.size_map] at sz
  refine .intro (h.size_within _) ?_ (h.each_child_once.1.trans (arity.symm.trans sz.symm)) ?_
  · intro p hp
    by_cases fit : p.Fits (plan.finish acc.boxes).bounds
    · exact .inl fit
    · exact .inr ⟨(h.children_inside _ p hp).resolve_left fit, log.2 p hp fit⟩
  · intro i hi
    have hi' : i < acc.boxes.size := sz ▸ hi
    have valid := weaken (good i hi') log.1
    have he := congrArg (fun a : Array Box => a[i]?) eq
    simp only [Array.getElem?_map, Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hi', Option.map_some, Option.some.injEq] at he
    rw [he]
    exact valid

private theorem correct (node : LayoutNode) (e : LayoutEnv) : Correct node e := by
  match node with
  | .mk rule nodes =>
    have ih : ∀ t ∈ nodes, Correct t e := fun t _ => correct t e
    have run := fun (ds : List LayoutOverflow) (cs : Array Constraints) =>
      visit nodes ih cs { diagnostics := ds } (by intro i h; simp at h) 1
    unfold Correct
    rw [LayoutNode.prepare, LayoutNode.count]
    simp only [List.attach_map_val (f := fun t : LayoutNode => t.prepare e),
      List.foldl_attach (f := fun n (t : LayoutNode) => n + t.count)]
    constructor
    · exact (run [] #[]).2.2.2.2
    intro c ds
    let xs := ((nodes.map fun t => t.prepare e).map PreparedLayout.summary).toArray
    let plan := rule.plan e xs c
    have res := run ds plan.proposals
    refine ⟨res.2.2.2.1.trans (Nat.add_zero _), rfl,
      List.Subset.trans res.2.2.1 (log_spec _ _).1,
      finish_valid (rule.sound e xs c) res.1 ?_⟩
    simpa [xs, plan] using res.2.1
termination_by sizeOf node
decreasing_by have h := List.sizeOf_lt_of_mem (a := t) (as := nodes) (by assumption); simp; omega

/-- The driver preserves all local size and containment laws throughout the tree. -/
theorem layout_valid (node : LayoutNode) (e : LayoutEnv) (c : Constraints) :
    LayoutValid c (layoutPass node e c).diagnostics (layout node e c) :=
  ((correct node e).2 c []).2.2.2

/-- Each policy executes once and each summary bundles exactly two values per axis. -/
theorem layout_counts (node : LayoutNode) (e : LayoutEnv) (c : Constraints) :
    (layoutPass node e c).calls = node.count ∧
    (layoutPass node e c).intrinsicQueries = 2 * node.count := by
  have h := correct node e
  exact ⟨(h.2 c []).1, (h.2 c []).2.1.trans h.1⟩

end LeanGtk
