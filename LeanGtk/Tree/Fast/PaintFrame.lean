import LeanGtk.Tree.Fast.Paint

/-!
# Bottom-up retained paint (Plan.md §4.12 P-1/P-3, §8.4)

Pair children by position, checking identity and paint inputs at each node.
A hit means that this node and every descendant reused their command lists.
Only rebuild groups on paths to changed inputs. The cache follows the new
tree's shape, so deleted branches drop out on the same frame.
-/

namespace LeanGtk.IncrementalPaint

/-- One slot per live node. The hit bit belongs to this refresh only. -/
structure Branch where
  entry : Entry
  children : Array Branch
  hit : Bool

/-- Commands in sibling paint order. -/
def outputs (cs : Array Branch) : List DisplayList :=
  cs.toList.map fun c => c.entry.commands

/-- Every entry holds the commands of its actual child slots in order. -/
inductive Branch.Valid : Branch → Prop where
  | node {e cs hit} (linked : e.children = outputs cs)
      (below : ∀ i (hi : i < cs.size), cs[i].Valid) :
      Branch.Valid ⟨e, cs, hit⟩

/-- Only coherent snapshots cross the frame boundary. -/
abbrev Snapshot := { b : Branch // b.Valid }

private def previous (old : Option Branch) (i : Nat) : Option Branch :=
  old.bind fun b => b.children[i]?

private def rebuild (k : Local) (cs : Array Branch) : Branch :=
  ⟨update none k (outputs cs), cs, false⟩

private def assemble (old : Option Branch) (k : Local) (cs : Array Branch) : Branch :=
  match old with
  | none => rebuild k cs
  | some b =>
    if b.children.size == cs.size && cs.all Branch.hit then
      if b.entry.key.same k then ⟨b.entry, cs, true⟩
      else ⟨update none k b.entry.children, cs, false⟩
    else rebuild k cs

private theorem hit_eq (old : Option Branch) (k : Local) (cs : Array Branch)
    (hit : (assemble old k cs).hit) :
    ∃ b, old = some b ∧ (assemble old k cs).entry = b.entry := by
  unfold assemble at *
  split <;> simp_all [rebuild]
  split at hit <;> simp_all
  split at hit <;> simp_all

private theorem assemble_eq (old : Option Branch) (k : Local) (cs : Array Branch)
    (valid : ∀ b, old = some b → b.Valid)
    (reuse : ∀ i (hi : i < cs.size), cs[i].hit →
      ∃ b, previous old i = some b ∧ cs[i].entry = b.entry) :
    assemble old k cs =
      ⟨update none k (outputs cs), cs, (assemble old k cs).hit⟩ := by
  unfold assemble
  split
  · rfl
  · rename_i b
    split
    · rename_i clean
      obtain ⟨size, allHit⟩ := Bool.and_eq_true_iff.mp clean
      have sizeEq := eq_of_beq size
      have aligned : b.entry.children = outputs b.children := by
        cases valid b rfl with
        | node link _ => exact link
      have same : b.entry.children = outputs cs := by
        rw [aligned, outputs, outputs, ← Array.toList_map, ← Array.toList_map,
          Array.toList_inj]
        apply Array.ext (by simp [sizeEq])
        intro i hi hj
        have h : i < cs.size := by simpa using hj
        obtain ⟨prior, atIndex, eq⟩ := reuse i h (Array.all_eq_true.mp allHit i h)
        simp [previous, show i < b.children.size by omega] at atIndex
        simp [eq, atIndex]
      simp only [update_eq]
      split
      · rename_i localHit
        have sameEntry := b.entry.updateLocal_eq k _ same
        simp only [Entry.updateLocal, localHit, ↓reduceIte, update_eq] at sameEntry
        rw [sameEntry]
      · rw [same]
    · rfl

private def visit (old : Option Branch) (n : PaintNode) (ancestor : Option IRect) : Branch :=
  let k := localOf ⟨n, ancestor⟩
  let cs := n.children.attach.mapIdx fun i c =>
    visit (previous old i) c.val (some k.bounds)
  assemble old k cs
termination_by sizeOf n
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases n
  simp at h ⊢
  omega

private theorem visit_hit (old : Option Branch) (n : PaintNode) (ancestor : Option IRect)
    (hit : (visit old n ancestor).hit) :
    ∃ b, old = some b ∧ (visit old n ancestor).entry = b.entry := by
  rw [visit] at hit ⊢
  exact hit_eq _ _ _ hit

private theorem previous_valid {old : Option Branch} (valid : ∀ b, old = some b → b.Valid)
    (i : Nat) : ∀ c, previous old i = some c → c.Valid := by
  intro c found
  obtain ⟨b, hb, hc⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hc
  cases valid b hb with
  | node _ below => exact below i hi

private theorem visit_eq (old : Option Branch) (n : PaintNode) (ancestor : Option IRect)
    (valid : ∀ b, old = some b → b.Valid) :
    (visit old n ancestor).Valid ∧
    (visit old n ancestor).entry.commands = (PaintedTree.mk n ancestor).displayList := by
  let t := PaintedTree.mk n ancestor
  let cs := n.children.attach.mapIdx fun i c =>
    visit (previous old i) c.val (some t.visualBounds)
  have child (i : Nat) (hi : i < cs.size) :
      cs[i].Valid ∧ cs[i].entry.commands =
        (PaintedTree.mk (n.children[i]'(by simpa [cs] using hi)) (some t.visualBounds)).displayList := by
    simp only [cs, Array.getElem_mapIdx, Array.getElem_attach]
    exact visit_eq _ _ _ (previous_valid valid i)
  have reused (i : Nat) (hi : i < cs.size) : cs[i].hit →
      ∃ b, previous old i = some b ∧ cs[i].entry = b.entry := by
    simp only [cs, Array.getElem_mapIdx]
    exact visit_hit _ _ _
  have correct : outputs cs = childLists t := by
    rw [outputs, childLists, ← Array.toList_map, ← Array.toList_map, Array.toList_inj]
    apply Array.ext (by simp [cs, t])
    intro i hi _
    rw [Array.getElem_map, Array.getElem_map]
    exact (child i (by simpa using hi)).2
  rw [visit]
  change (assemble old (localOf t) cs).Valid ∧
    (assemble old (localOf t) cs).entry.commands = t.displayList
  rw [assemble_eq old _ _ valid reused]
  exact ⟨.node (by rw [update_eq]) (fun i hi => (child i hi).1),
    update_displayList _ _ _ correct⟩
termination_by sizeOf n
decreasing_by
  have h := Array.sizeOf_lt_of_mem (Array.getElem_mem (xs := n.children) (i := i)
    (by simpa [cs] using hi))
  apply Nat.lt_trans h
  cases n
  simp
  omega

private theorem priorValid (old : Option Snapshot) :
    ∀ b, old.map Subtype.val = some b → b.Valid := by
  intro b found
  obtain ⟨s, _, rfl⟩ := Option.map_eq_some_iff.mp found
  exact s.property

/-- Refresh a retained tree after arbitrary edits. Use none for the cold frame. -/
def refresh (old : Option Snapshot) (t : PaintedTree) : Snapshot :=
  ⟨visit (old.map Subtype.val) t.root t.ancestor, (visit_eq _ _ _ (priorValid old)).1⟩

/-- The refreshed root emits the complete reference display list. -/
theorem refresh_eq (old : Option Snapshot) (t : PaintedTree) :
    (refresh old t).val.entry.commands = t.displayList :=
  (visit_eq _ _ _ (priorValid old)).2

/-- A reported hit certifies reuse of the previous entry, including all descendants. -/
theorem refresh_hit (old : Option Snapshot) (t : PaintedTree)
    (hit : (refresh old t).val.hit) :
    ∃ prev, old = some prev ∧ (refresh old t).val.entry = prev.val.entry := by
  obtain ⟨b, found, eq⟩ := visit_hit (old.map Subtype.val) t.root t.ancestor hit
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp found
  exact ⟨s, hs, eq⟩

/-- Render the current scene over any clipped destination and return its
retained commands for the next frame or damage comparison. -/
def render (old : Option Snapshot) (t : PaintedTree) (clip : IRegion) (s : Surface) :
    Surface × Snapshot :=
  let next := refresh old t
  (LeanGtk.render next.val.entry.commands clip s, next)

/-- Exact reference surface, including untouched bytes outside the clip. -/
theorem render_eq (old : Option Snapshot) (t : PaintedTree) (clip : IRegion) (s : Surface) :
    (render old t clip s).1 = t.render clip s := by
  simp only [render, refresh_eq, PaintedTree.render_eq]

private theorem visit_shape (old : Option Branch) (n : PaintNode) (a : Option IRect) :
    (visit old n a).entry.key = localOf ⟨n, a⟩ ∧
    (visit old n a).children = n.children.attach.mapIdx fun i c =>
      visit (previous old i) c.val (some (localOf ⟨n, a⟩).bounds) := by
  rw [visit]
  simp only [assemble, rebuild, update_eq]
  split
  · exact ⟨rfl, rfl⟩
  · split
    · split
      · exact ⟨(Local.same_iff _ _).mp (by assumption), rfl⟩
      · simp_all
    · exact ⟨rfl, rfl⟩

private theorem visit_again (old : Option Branch) (n : PaintNode) (a : Option IRect) :
    (visit (some (visit old n a)) n a).hit = true := by
  have ⟨key, children⟩ := visit_shape old n a
  let prev := visit old n a
  let k := localOf ⟨n,a⟩
  let cs := n.children.attach.mapIdx fun i c =>
    visit (previous (some prev) i) c.val (some k.bounds)
  have sameSize : prev.children.size = cs.size := by simp [prev, children, cs]
  have allHit : cs.all Branch.hit = true := by
    apply Array.all_eq_true.mpr
    intro i hi
    have bound : i < prev.children.size := by omega
    have prior : previous (some prev) i = some (prev.children[i]) := by simp [previous, bound]
    simp only [cs, Array.getElem_mapIdx, prior, prev, children, Array.getElem_attach]
    exact visit_again _ _ _
  rw [visit]
  change (assemble (some prev) k cs).hit = true
  have sameKey : prev.entry.key.same k := (Local.same_iff _ _).mpr key
  simp [assemble, sameSize, allHit, sameKey]
termination_by sizeOf n
decreasing_by
  apply Nat.lt_trans (Array.sizeOf_lt_of_mem (Array.getElem_mem (xs := n.children) (i := i)
    (by simpa [cs] using hi)))
  cases n
  simp
  omega

/-- Repeating the same painted tree is always a hit, including the empty group. -/
theorem refresh_again (old : Option Snapshot) (t : PaintedTree) :
    (refresh (some (refresh old t)) t).val.hit = true :=
  visit_again (old.map Subtype.val) t.root t.ancestor

end LeanGtk.IncrementalPaint
