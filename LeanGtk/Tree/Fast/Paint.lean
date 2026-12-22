import LeanGtk.Tree.Paint
import LeanGtk.Graphics.Damage

/-!
# Per-node display list retention (Plan.md §4.12 P-3, §8.4)

The cache boundary is PaintedTree.displayList_eq. The device clip already
includes inherited clipping and the effects of frame, extent and visibility.
The node's own commands include the results of custom drawing, control
samples and text layout. No callback identity or digest stands in for those
commands. Child outputs enter in paint order.

Keep one entry per live node. A bottom-up traversal can reuse a parent's
child list by proof when all child outputs are unchanged.
-/

namespace LeanGtk.IncrementalPaint

-- Damage.same is private. Use the same structural comparison here but
-- establish both directions, so an unchanged command always hits.
mutual
private def sameDraw (a b : DisplayList) : Bool :=
  match a, b with
  | .fill p r t, .fill q s u => decide (p = q ∧ r = s ∧ t = u)
  | .stroke p r t, .stroke q s u => decide (p = q ∧ r = s ∧ t = u)
  | .roundedRect p r t, .roundedRect q s u => decide (p = q ∧ r = s ∧ t = u)
  | .border p r v t, .border q s w u => decide (p = q ∧ r = s ∧ v = w ∧ t = u)
  | .shadow p r, .shadow q s => decide (p = q ∧ r = s)
  | .image p r, .image q s => decide (p = q ∧ r = s)
  | .glyphRun p r, .glyphRun q s => decide (p = q ∧ r = s)
  | .clip r d, .clip s e => decide (r = s) && sameDraw d e
  | .transform r d, .transform s e => decide (r = s) && sameDraw d e
  | .opacityGroup r d, .opacityGroup s e => decide (r = s) && sameDraw d e
  | .container ds, .container es => sameList ds es
  | _, _ => false
termination_by structural a

private def sameList (as bs : List DisplayList) : Bool :=
  match as, bs with
  | [], [] => true
  | d :: ds, e :: es => sameDraw d e && sameList ds es
  | _, _ => false
termination_by structural as
end

private theorem sameDraw_iff (a b : DisplayList) : sameDraw a b = true ↔ a = b := by
  induction a using DisplayList.rec (motive_2 := fun ds =>
    ∀ es, sameList ds es = true ↔ ds = es) generalizing b with
  | fill | stroke | roundedRect | border | shadow | image | glyphRun =>
    cases b <;> simp [sameDraw]
  | clip _ _ ih | transform _ _ ih | opacityGroup _ _ ih | container _ ih =>
    cases b <;> simp [sameDraw, ih]
  | nil => rename_i es; cases es <;> simp [sameList]
  | cons _ _ ih ihs => rename_i es; cases es <;> simp [sameList, ih, ihs]

private theorem sameList_iff (as bs : List DisplayList) : sameList as bs = true ↔ as = bs := by
  simpa [sameDraw] using sameDraw_iff (.container as) (.container bs)

/-- Local paint inputs after layout, decoration and clip resolution. -/
structure Local where
  id : NodeId
  bounds : IRect
  opacity : UInt8
  own : List DisplayList

/-- Extract exactly the node identity, effective device clip, opacity and local draws. -/
def localOf (t : PaintedTree) : Local :=
  ⟨t.root.id, t.visualBounds, t.root.opacity, t.root.own⟩

/-- Emit the group once, including the inherited clip and ordered child commands. -/
def Local.compile (k : Local) (children : List DisplayList) : DisplayList :=
  .clip (.rect k.bounds) (PaintedTree.group k.opacity (k.own ++ children))

/-- The reference child outputs use this node's effective clip. -/
def childLists (t : PaintedTree) : List DisplayList :=
  t.root.children.toList.map fun c => PaintedTree.displayList ⟨c, some t.visualBounds⟩

/-- One cache slot, with the child outputs retained separately for reuse. -/
structure Entry where
  key : Local
  children : List DisplayList
  commands : DisplayList
  coherent : commands = key.compile children

/-- Compare scalar inputs before walking the local command payloads. -/
def Local.same (a b : Local) : Bool :=
  decide (a.id = b.id ∧ a.bounds = b.bounds ∧ a.opacity = b.opacity) &&
    sameList a.own b.own

/-- Device clip, opacity, identity and all local command payloads must agree. -/
theorem Local.same_iff (a b : Local) : a.same b = true ↔ a = b := by
  cases a; cases b
  simp [same, sameList_iff, and_assoc]

/-- A slot hits only when both local inputs and ordered child outputs match. -/
def lookup (old : Option Entry) (k : Local) (children : List DisplayList) : Option Entry :=
  old.filter fun e => e.key.same k && sameList e.children children

/-- Exact invalidation in both directions. -/
theorem lookup_iff (old : Option Entry) (k : Local) (children : List DisplayList) (e : Entry) :
    lookup old k children = some e ↔ old = some e ∧ e.key = k ∧ e.children = children := by
  simp [lookup, Option.filter_eq_some_iff, Local.same_iff, sameList_iff]

/-- Build a new entry only on a miss. -/
def update (old : Option Entry) (k : Local) (children : List DisplayList) : Entry :=
  match lookup old k children with
  | some e => e
  | none => ⟨k, children, k.compile children, rfl⟩

/-- Refresh just the local group when the traversal already knows the
ordered child outputs have not changed. No descendant comparison runs. -/
def Entry.updateLocal (old : Entry) (k : Local) : Entry :=
  if old.key.same k then old else ⟨k, old.children, k.compile old.children, rfl⟩

/-- Reuse of a known child list gives the same entry as a complete lookup. -/
theorem Entry.updateLocal_eq (old : Entry) (k : Local) (children : List DisplayList)
    (same : old.children = children) :
    old.updateLocal k = update (some old) k children := by
  subst children
  have self := (sameList_iff old.children old.children).mpr rfl
  simp [updateLocal, update, lookup, Option.filter, self]
  split <;> rfl

/-- On either path the entry retains the new inputs and the exact compiled group. -/
theorem update_eq (old : Option Entry) (k : Local) (children : List DisplayList) :
    update old k children = ⟨k, children, k.compile children, rfl⟩ := by
  unfold update
  split
  · rename_i e hit
    obtain ⟨_, rfl, rfl⟩ := (lookup_iff _ _ _ _).mp hit
    cases e with
    | mk key ds cmd eq => subst cmd; rfl
  · rfl

/-- Compose the node proof with the traversal's child correctness result. -/
theorem update_displayList (old : Option Entry) (t : PaintedTree)
    (children : List DisplayList) (correct : children = childLists t) :
    (update old (localOf t) children).commands = t.displayList := by
  rw [update_eq, correct, t.displayList_eq]
  rfl

end LeanGtk.IncrementalPaint
