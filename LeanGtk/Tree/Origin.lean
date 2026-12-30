import LeanGtk.Tree.Cover
import LeanGtk.Tree.ToLayout

/-! # Where the handlers of a kept view come from (Plan.md §4.7 V-1, review/PLAN.md §4b.inv)

A window keeps views from one turn to the next: the retained tree, the layout, the lifetimes. `Every P` says that
each view in such a tree has handlers with the property `P`. If the views of the program have it, then so have the
trees that are made from them: identities, state, places, clips and animation change no handler. `Handlers.Gives Q`
is the property that matters most: every message that the handlers can give is in `Q`.

No running code uses this module.
-/

namespace LeanGtk

/-! ## A claim about every node -/

namespace Nested
variable {α : Type} [Nested α]

/-- Every node of the tree has the property. -/
def Every (P : α → Prop) (t : α) : Prop := ∀ u, Part t u → P u

variable {P Q : α → Prop} {t : α}

/-- What a tree contains is itself or in one of its children. -/
theorem Part.cases {u : α} (h : Part t u) : u = t ∨ ∃ c ∈ kids t, Part c u := by
  induction h with
  | self => exact .inl rfl
  | kid _ mem ih =>
    rcases ih with rfl | ⟨c,inside,part⟩
    · exact .inr ⟨_,mem,.self⟩
    · exact .inr ⟨c,inside,.kid part mem⟩

/-- The claim for a node and for the trees below it is the claim for the whole tree. -/
theorem Every.node (own : P t) (below : ∀ c ∈ kids t, Every P c) : Every P t := by
  intro u part
  rcases part.cases with rfl | ⟨c,mem,part⟩
  · exact own
  · exact below c mem u part

theorem Every.own (h : Every P t) : P t := h t .self

theorem Every.kid (h : Every P t) {c : α} (mem : c ∈ kids t) : Every P c := fun u part => h u (part.up mem)

theorem Every.mono (sub : ∀ t, P t → Q t) (h : Every P t) : Every Q t := fun u part => sub u (h u part)

end Nested

variable {μ : Type} {lim : Limits}

/-! ## What handlers can say -/

/-- Every message that these handlers can give satisfies `Q`. -/
structure Handlers.Gives (Q : μ → Prop) (h : Handlers μ) : Prop where
  onTap : ∀ m, h.onTap = some m → Q m
  drag : ∀ g, h.drag = some g → (∀ p, Q (g.changed p)) ∧ ∀ f p, g.ended = some f → Q (f p)
  onDrop : ∀ f d, h.onDrop = some f → Q (f d)
  onFileDrop : ∀ f d, h.onFileDrop = some f → Q (f d)
  onHover : ∀ f on, h.onHover = some f → Q (f on)
  onMagnify : ∀ f e, h.onMagnify = some f → Q (f e)
  onAdjust : ∀ f a m, h.onAdjust = some f → f a = some m → Q m
  onChange : ∀ f text, h.onChange = some f → Q (f text)
  onAppear : ∀ m, h.onAppear = some m → Q m
  onDisappear : ∀ m, h.onDisappear = some m → Q m
  onResolve : ∀ f id v, h.onResolve = some f → Q (f id v)

/-- A view without handlers says nothing. -/
theorem Handlers.Gives.silent (Q : μ → Prop) : Handlers.Gives Q {} := by
  constructor <;> intros <;> contradiction

theorem Handlers.Gives.mono {Q R : μ → Prop} {h : Handlers μ} (sub : ∀ m, Q m → R m) (g : h.Gives Q) : h.Gives R where
  onTap m eq := sub _ (g.onTap m eq)
  drag d eq := ⟨fun p => sub _ ((g.drag d eq).1 p),fun f p e => sub _ ((g.drag d eq).2 f p e)⟩
  onDrop f d eq := sub _ (g.onDrop f d eq)
  onFileDrop f d eq := sub _ (g.onFileDrop f d eq)
  onHover f d eq := sub _ (g.onHover f d eq)
  onMagnify f d eq := sub _ (g.onMagnify f d eq)
  onAdjust f a m eq e := sub _ (g.onAdjust f a m eq e)
  onChange f d eq := sub _ (g.onChange f d eq)
  onAppear m eq := sub _ (g.onAppear m eq)
  onDisappear m eq := sub _ (g.onDisappear m eq)
  onResolve f i v eq := sub _ (g.onResolve f i v eq)

/-! ## Trees -/

variable {P : Handlers μ → Prop}

/-- What a view says about itself that nothing changes on the way to the screen: its kind, its text of several lines, its
role and its handlers. Colours and the opacity may move, and a scroll position is no part of the declaration. -/
structure Nature (μ : Type) where
  /-- The kind of the view. -/
  kind : NodeKind
  /-- The text of several lines that it edits. -/
  editor : Option EditorControl := none
  /-- The role for assistive tools, if it is not that of the kind. -/
  role : Option A11y.Role := none
  /-- The handlers. -/
  handlers : Handlers μ := {}

/-- The nature of a declared view. -/
def Node.nature (n : Node μ) : Nature μ := ⟨n.kind,n.props.editor,n.props.accessibilityRole,n.handlers⟩

/-- The nature of a view with its identity. -/
def Retained.nature (r : Retained μ) : Nature μ := ⟨r.kind,r.props.editor,r.props.accessibilityRole,r.handlers⟩

section
variable {R : Nature μ → Prop}

/-- Every declared view has a nature with this property. -/
def Node.Each (R : Nature μ → Prop) (n : Node μ) : Prop := Nested.Every (fun u => R u.nature) n

/-- The same for the views with their identities. -/
def Retained.Each (R : Nature μ → Prop) (r : Retained μ) : Prop := Nested.Every (fun u => R u.nature) r

/-- The same for the measured views, with the tree in each of them. -/
def MeasuredTree.Each (R : Nature μ → Prop) (t : MeasuredTree μ lim) : Prop :=
  Nested.Every (fun u => u.source.Each R) t

/-- The same for the views with their places, with the tree in each of them. -/
def LaidOut.Each (R : Nature μ → Prop) (t : LaidOut μ lim) : Prop :=
  Nested.Every (fun u => u.source.Each R) t

/-- A composition changes the nature of no view. -/
theorem LaidOut.Each.drawn {t : LaidOut μ lim} (h : t.Each R) (c : Option Composition) :
    ({t with composition := c} : LaidOut μ lim).Each R :=
  .node (P := fun u : LaidOut μ lim => u.source.Each R) h.own fun _ mem => h.kid mem

/-- Another state and other colours at the root change the nature of no view. -/
theorem Retained.Each.root {r s : Retained μ} (h : r.Each R) (same : s.nature = r.nature)
    (children : s.children = r.children) : s.Each R :=
  .node (P := fun u : Retained μ => R u.nature) (same ▸ h.own) fun c mem => h.kid (t := r) (by
    change c ∈ r.children.toList
    rw [← children]
    exact mem)

/-- Identities and states change the nature of no view. -/
theorem Reconcile.atPath_each (resolve : Resolver μ) (old : Option (Retained μ)) {n : Node μ} (path : IdPath)
    (h : n.Each R) : (atPath resolve old n path).Each R := by
  induction n using Nested.induct generalizing old path with | step n ih =>
  refine .node (P := fun u : Retained μ => R u.nature) ?_ fun c mem => ?_
  · rw [atPath]
    exact h.own
  · obtain ⟨i,at'⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp mem)
    rw [atPath_child] at at'
    obtain ⟨v,found,rfl⟩ := Option.map_eq_some_iff.mp at'
    have mem := Node.mem_kids.mpr (Array.mem_of_getElem? found)
    exact ih v mem _ _ (h.kid mem)

namespace MeasuredTree

/-- Measuring changes the nature of no view. -/
theorem prepare_each {fonts : LayoutFonts lim} {r : Retained μ} {parent : Env} {inherited : TreeStyle}
    {level used total : Nat} {t : MeasuredTree μ lim} (from_ : r.Each R)
    (h : prepare fonts r parent inherited level used = .ok (t,total)) : t.Each R := by
  induction r using Nested.induct generalizing parent inherited level used total t with | step r ih =>
  rw [prepare] at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals first | contradiction | skip
  all_goals
    rename_i text shaped _ _ loop _ _ _
    cases h
    rw [← Array.forIn_toList] at loop
    have kids := Nested.loop_ok (fun _ (a : Nat × Array (MeasuredTree μ lim)) => ∀ c ∈ a.2.toList, c.Each R)
      (by simp) (by
        intro front c a s _ h step
        split at step <;> cases step
        rename_i one
        refine ⟨_,rfl,fun n mem => ?_⟩
        rw [Array.toList_push] at mem
        rcases List.mem_append.mp mem with mem | mem
        · exact h n mem
        · cases List.mem_singleton.mp mem
          have mem : c.val ∈ Nested.kids r := Array.mem_toList_iff.mpr c.property
          exact ih c.val mem (from_.kid mem) one) loop
    exact .node (P := fun u : MeasuredTree μ lim => u.source.Each R) from_ kids

/-- Giving places changes the nature of no view. -/
theorem attach_each {t : MeasuredTree μ lim} {box : Box} {origin : Point} {ancestor : Option Rect}
    {out : LaidOut μ lim} (from_ : t.Each R) (h : t.attach box origin ancestor = .ok out) : out.Each R := by
  induction t using Nested.induct generalizing box origin ancestor out with | step t ih =>
  rw [attach] at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i loop
  cases h
  rw [← Array.forIn_toList] at loop
  obtain ⟨_,_,_,kids⟩ := Nested.loop_front (fun _ (a : Array (LaidOut μ lim) × Subarray (Placed Box)) =>
      ∀ c ∈ a.1.toList, c.Each R) (by simp) (by
      intro front c a s _ h step
      split at step
      · cases step; exact .inl rfl
      split at step <;> cases step
      rename_i one
      have mem : c.val ∈ Nested.kids t := Array.mem_toList_iff.mpr c.property
      refine .inr ⟨_,rfl,fun n inside => ?_⟩
      rw [Array.toList_push] at inside
      rcases List.mem_append.mp inside with inside | inside
      · exact h n inside
      · cases List.mem_singleton.mp inside
        exact ih c.val mem (from_.kid mem) one) loop
  exact .node (P := fun u : LaidOut μ lim => u.source.Each R) from_.own kids

end MeasuredTree

/-- The layout of a tree keeps the natures of the tree. -/
theorem Retained.toLayout_each {r : Retained μ} {fonts : LayoutFonts lim} {env : Env} {m : MeasuredTree μ lim}
    {c : Constraints} {origin : Point} {clip : Option Rect} {out : LayoutResult μ lim} (from_ : r.Each R)
    (measured : r.toLayout fonts env = .ok m) (placed : m.place c origin clip = .ok out) : out.root.Each R := by
  simp only [toLayout,bind,Except.bind,pure,Except.pure] at measured
  split at measured <;> try contradiction
  rename_i done
  cases measured
  simp only [MeasuredTree.place,bind,Except.bind,pure,Except.pure] at placed
  split at placed <;> try contradiction
  rename_i put
  split at placed <;> cases placed
  exact MeasuredTree.attach_each (MeasuredTree.prepare_each from_ done) put

end

/-- Every declared view has handlers with this property. -/
def Node.Every (P : Handlers μ → Prop) (n : Node μ) : Prop := Nested.Every (fun u => P u.handlers) n

/-- The same for the views with their identities. -/
def Retained.Every (P : Handlers μ → Prop) (r : Retained μ) : Prop := Nested.Every (fun u => P u.handlers) r

/-- The same for the views with their places. The tree in each of them counts too, because the lifetimes are taken
from it. -/
def LaidOut.Every (P : Handlers μ → Prop) (t : LaidOut μ lim) : Prop :=
  Nested.Every (fun u => u.source.Every P) t

/-- A weaker property. -/
theorem LaidOut.Every.mono {Q : Handlers μ → Prop} (sub : ∀ h, P h → Q h) {t : LaidOut μ lim} (h : t.Every P) :
    t.Every Q := Nested.Every.mono (fun _ => Nested.Every.mono fun _ => sub _) h

/-- Other properties and another state at the root change no handler. -/
theorem Retained.Every.root {r s : Retained μ} (h : r.Every P) (handlers : s.handlers = r.handlers)
    (children : s.children = r.children) : s.Every P :=
  .node (P := fun u : Retained μ => P u.handlers) (handlers ▸ h.own) fun c mem => h.kid (t := r) (by
    change c ∈ r.children.toList
    rw [← children]
    exact mem)

/-- Identities and states change no handler. -/
theorem Reconcile.atPath_every (resolve : Resolver μ) (old : Option (Retained μ)) {n : Node μ} (path : IdPath)
    (h : n.Every P) : (atPath resolve old n path).Every P := atPath_each (R := fun f => P f.handlers) resolve old path h

/-- The layout of a tree has the handlers of the tree. -/
theorem Retained.toLayout_every {r : Retained μ} {fonts : LayoutFonts lim} {env : Env} {m : MeasuredTree μ lim}
    {c : Constraints} {origin : Point} {clip : Option Rect} {out : LayoutResult μ lim} (from_ : r.Every P)
    (measured : r.toLayout fonts env = .ok m) (placed : m.place c origin clip = .ok out) : out.root.Every P :=
  toLayout_each (R := fun f => P f.handlers) from_ measured placed

/-! ## Lifetimes -/

namespace Lifecycle

/-- Every view that is alive has handlers with this property. -/
def Session.Every (P : Handlers μ → Prop) (s : Session μ) : Prop :=
  ∀ (i : NodeId) h, s.current.callbacks[i]? = some h → P h

private theorem gather_every {r : Retained μ} (h : r.Every P) {acc : Array (NodeId × Handlers μ)}
    (before : ∀ x ∈ acc, P x.2) : ∀ x ∈ gather r acc, P x.2 := by
  induction r using Nested.induct generalizing acc with | step r ih =>
  rw [gather,← Array.foldl_toList]
  have start : ∀ x ∈ acc.push (r.id,r.handlers), P x.2 := by
    intro x mem
    rcases Array.mem_push.mp mem with mem | rfl
    · exact before x mem
    · exact h.own
  generalize acc.push (r.id,r.handlers) = b at start
  generalize r.children.attach.toList = cs
  induction cs generalizing b with
  | nil => exact start
  | cons c cs more =>
    have mem : c.val ∈ Nested.kids r := Array.mem_toList_iff.mpr c.property
    exact more _ (ih c.val mem (h.kid mem) start)

-- For every hash function, because the one in use is private to its module.
private theorem table_every {κ β : Type} [BEq κ] [LawfulBEq κ] {_ : Hashable κ} {R : β → Prop} (rows : List (κ × β))
    (all : ∀ y ∈ rows, R y.2) (i : κ) (x : β) (found : (Std.HashMap.ofList rows)[i]? = some x) : R x := by
  have go (rows : List (κ × β)) (m : Std.HashMap κ β) (all : ∀ y ∈ rows, R y.2)
      (old : ∀ (i : κ) x, m[i]? = some x → R x) : ∀ (i : κ) x, (m.insertMany rows)[i]? = some x → R x := by
    induction rows generalizing m with
    | nil => simpa using old
    | cons y ys ih =>
      rw [Std.HashMap.insertMany_cons]
      refine ih _ (fun z mem => all z (.tail _ mem)) fun i x found => ?_
      rw [Std.HashMap.getElem?_insert] at found
      split at found
      · cases found; exact all y (.head _)
      · exact old i x found
  rw [Std.HashMap.ofList_eq_insertMany_empty] at found
  exact go rows ∅ all (by simp) i x found

private theorem roster_every {tree : Option (Retained μ)} (h : ∀ r, tree = some r → r.Every P) :
    ∀ (i : NodeId) x, (roster tree).callbacks[i]? = some x → P x := by
  intro i x found
  cases tree with
  | none => simp [roster] at found
  | some r =>
    exact table_every _ (fun y mem => gather_every (h r rfl) (by simp) y (Array.mem_toList_iff.mp mem)) i x found

/-- Nobody is alive before the first view. -/
theorem empty_every : (empty : Session μ).Every P := by
  intro i h found
  simp [empty,roster] at found

/-- After a new view the living are those of the new tree. The messages of those that come and go are messages of
their handlers. Nothing is asked of the other handlers. -/
theorem step_says {Q : μ → Prop} (appear : ∀ h, P h → ∀ m, h.onAppear = some m → Q m)
    (disappear : ∀ h, P h → ∀ m, h.onDisappear = some m → Q m) {s : Session μ} (old : s.Every P)
    {tree : Option (Retained μ)} (new : ∀ r, tree = some r → r.Every P) :
    (step s tree).1.Every P ∧ ∀ m ∈ (step s tree).2.filterMap (·.message), Q m := by
  refine ⟨roster_every new,fun m mem => ?_⟩
  obtain ⟨e,mem,said⟩ := List.mem_filterMap.mp mem
  simp only [step,events,List.mem_append,List.mem_map] at mem
  rcases mem with ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩ <;>
    (obtain ⟨h,found,said⟩ := Option.bind_eq_some_iff.mp said; dsimp only at said)
  · exact disappear h (old i h found) m said
  · exact appear h (roster_every new i h found) m said

/-- The same for views whose messages all have `Q`. -/
theorem step_every {Q : μ → Prop} (gives : ∀ h, P h → h.Gives Q) {s : Session μ} (old : s.Every P)
    {tree : Option (Retained μ)} (new : ∀ r, tree = some r → r.Every P) :
    (step s tree).1.Every P ∧ ∀ m ∈ (step s tree).2.filterMap (·.message), Q m :=
  step_says (fun h own => (gives h own).onAppear) (fun h own => (gives h own).onDisappear) old new

end Lifecycle
end LeanGtk
