import LeanGtk.A11y.Tree

/-! # Incremental accessible presentations (Plan.md §4.9 X-1, §8.4 P-1, P-3)

A focus-only update can reuse all node descriptions for a fixed layout and
policy. General updates emit a single splice of the ordered bridge table.
Compare complete descriptions, including child links and action availability.
No uniqueness assumption on retained IDs is needed.
-/

namespace LeanGtk.A11y.Diff

variable {μ : Type} {lim : Limits}

/-- A presentation certified for the installed layout and policy, including
the policy's focus and protection callbacks. -/
structure Snapshot (root : LaidOut μ lim) (policy : Policy μ) where
  focus : Option NodeId
  tree : Tree
  correct : tree = derive root focus policy

/-- Record a new layout or policy. -/
def snapshot (root : LaidOut μ lim) (focus : Option NodeId) (policy : Policy μ) :
    Snapshot root policy :=
  ⟨focus, derive root focus policy, rfl⟩

private def mark (focus : Option NodeId) (e : Entry) : Entry :=
  let active := focus == some e.id
  if active = e.focused then e else { e with focused := active }

private theorem mark_describe (focus old : Option NodeId) (policy : Policy μ)
    (t : LaidOut μ lim) :
    mark focus (describe old policy t) = describe focus policy t := by
  by_cases h : (focus == some t.id) = (old == some t.id)
  · simp only [mark, describe, h, ite_true]
  · simp only [mark, describe, h, ite_false]

/-- Reuse the entire tree on repeated focus, otherwise update focus flags
without visiting the layout, classifying controls or evaluating handlers. -/
def refocus {root : LaidOut μ lim} {policy : Policy μ} (s : Snapshot root policy)
    (focus : Option NodeId) : Snapshot root policy :=
  if same : focus = s.focus then s else
    ⟨focus, { s.tree with entries := s.tree.entries.map (mark focus) }, by
      rw [s.correct]
      simp only [derive, List.map_map, Function.comp_def, mark_describe]⟩

/-- Replace a consecutive range of preorder entries. The root is carried
separately because it too can change. -/
structure Patch where
  root : NodeId
  keep : Nat
  erase : Nat
  insert : List Entry

/-- Apply a splice to the prior bridge table. A no-op reuses the full list. -/
def Patch.apply (p : Patch) (old : Tree) : Tree :=
  ⟨p.root, if p.erase = 0 ∧ p.insert = [] then old.entries else
    old.entries.take p.keep ++ p.insert ++ (old.entries.drop p.keep).drop p.erase⟩

private def trim (n : Nat) : List Entry → List Entry → Nat × List Entry × List Entry
  | x :: xs, y :: ys =>
    if x = y then trim (n+1) xs ys else (n,x :: xs,y :: ys)
  | xs, ys => (n,xs,ys)

/-- Send only the middle left after removing the common prefix and suffix. -/
def between (old next : Tree) : Patch :=
  let (keep,left,right) := trim 0 old.entries next.entries
  let (_,removed,added) := trim 0 left.reverse right.reverse
  ⟨next.root,keep,removed.length,added.reverse⟩

private theorem trim_eq (n : Nat) (xs ys : List Entry) :
    let (m,left,right) := trim n xs ys
    ∃ common, xs = common ++ left ∧ ys = common ++ right ∧ m = n + common.length := by
  induction xs generalizing ys n with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨[],rfl,rfl,rfl⟩
    | cons y ys =>
      simp only [trim]
      split
      · subst y
        obtain ⟨p,hx,hy,hm⟩ := ih (n+1) ys
        exact ⟨x :: p, congrArg (x :: ·) hx, congrArg (x :: ·) hy, by rw [hm,List.length_cons]; omega⟩
      · exact ⟨[],rfl,rfl,rfl⟩

/-- Applying the changed range reconstructs the complete next tree. -/
theorem apply_between (old next : Tree) : (between old next).apply old = next := by
  have h := trim_eq 0 old.entries next.entries
  generalize eq : trim 0 old.entries next.entries = parts at h
  rcases parts with ⟨k,l,r⟩
  obtain ⟨head,hl,hr,hk⟩ := h
  have t := trim_eq 0 l.reverse r.reverse
  generalize eq' : trim 0 l.reverse r.reverse = parts at t
  rcases parts with ⟨n,xs,ys⟩
  obtain ⟨tail,hx,hy,_⟩ := t
  have left := congrArg List.reverse hx
  have right := congrArg List.reverse hy
  simp only [List.reverse_reverse, List.reverse_append] at left right
  simp only [between, eq, eq', Patch.apply]
  suffices (if xs.length = 0 ∧ ys.reverse = [] then old.entries else
    old.entries.take k ++ ys.reverse ++ (old.entries.drop k).drop xs.length) = next.entries by
    rw [this]
  rw [hl,hr,hk,left,right]
  split
  · rename_i empty
    simp [List.length_eq_zero_iff.mp empty.1, empty.2]
  · simp [List.append_assoc]

/-- Reusing a snapshot honors the requested focus, including when it is cleared. -/
theorem refocus_eq {root : LaidOut μ lim} {policy : Policy μ} (s : Snapshot root policy)
    (focus : Option NodeId) : (refocus s focus).tree = derive root focus policy := by
  rw [(refocus s focus).correct]
  unfold refocus
  split
  · rename_i h
    rw [h]
  · rfl

/-- A child with its own cached descriptions, possibly from a different focus. -/
abbrev Child (μ : Type) (lim : Limits) (policy : Policy μ) :=
  Σ child : LaidOut μ lim, Snapshot child policy

/-- Re-describe a parent and concatenate retained and newly built subtrees.
The children must match the current layout exactly, in order. -/
def assemble (root : LaidOut μ lim) (focus : Option NodeId) (policy : Policy μ)
    (children : List (Child μ lim policy))
    (current : children.map Sigma.fst = root.children.toList) : Snapshot root policy :=
  let rows := children.flatMap fun child => (refocus child.snd focus).tree.entries
  ⟨focus, ⟨root.id,describe focus policy root :: rows⟩, by
    have subtrees : root.children.attach.toList.flatMap (fun child => preorder child.val) =
        children.flatMap (fun child => preorder child.fst) := by
      rw [← List.flatMap_map Sigma.fst preorder, current, Array.toList_attach]
      simp only [List.flatMap_def, List.attachWith_map_val (f := preorder)]
    simp only [rows, refocus_eq, derive, nodes_eq]
    rw [preorder, subtrees, List.map_cons, List.map_flatMap]⟩

end LeanGtk.A11y.Diff
