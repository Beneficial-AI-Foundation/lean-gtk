import LeanGtk.Tree.Keyed
import LeanGtk.Tree.Lifecycle

/-! # Views with another private text (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b)

`cover g` changes the private text of a view (`Handlers.secretInput`) by `g` and nothing else. If a function
gives the same for a view and for the covered view, whatever `g` is, then it does not depend on the private text.
The modules that place, paint, compare and describe views prove this for their functions: `..._cover`.

No running code uses `cover`.
-/

namespace LeanGtk

variable {μ : Type}

/-- The handlers with the private text changed by `g`. -/
def Handlers.cover (g : String → String) (h : Handlers μ) : Handlers μ :=
  {h with secretInput := h.secretInput.map fun text _ => g (text ())}

/-- A view with the private texts in it changed by `g`. -/
def Node.cover (g : String → String) (n : Node μ) : Node μ :=
  {n with handlers := n.handlers.cover g,children := n.children.attach.map fun c => Node.cover g c.val}
termination_by sizeOf n
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases n
  simp at h ⊢
  omega

/-- The same for a view with its identity. -/
def Retained.cover (g : String → String) (r : Retained μ) : Retained μ :=
  {r with handlers := r.handlers.cover g,children := r.children.attach.map fun c => Retained.cover g c.val}
termination_by sizeOf r
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases r
  simp at h ⊢
  omega

theorem Node.cover_eq (g : String → String) (n : Node μ) :
    n.cover g = {n with handlers := n.handlers.cover g,children := n.children.map (Node.cover g)} := by
  rw [Node.cover]; simp

theorem Retained.cover_eq (g : String → String) (r : Retained μ) :
    r.cover g = {r with handlers := r.handlers.cover g,children := r.children.map (Retained.cover g)} := by
  rw [Retained.cover]; simp

section
variable (g : String → String) (r : Retained μ) (n : Node μ)
@[simp] theorem Retained.cover_id : (r.cover g).id = r.id := by rw [Retained.cover_eq]
@[simp] theorem Retained.cover_kind : (r.cover g).kind = r.kind := by rw [Retained.cover_eq]; rfl
@[simp] theorem Retained.cover_props : (r.cover g).props = r.props := by rw [Retained.cover_eq]
@[simp] theorem Retained.cover_key : (r.cover g).key = r.key := by rw [Retained.cover_eq]
@[simp] theorem Retained.cover_state : (r.cover g).state = r.state := by rw [Retained.cover_eq]
@[simp] theorem Retained.cover_handlers : (r.cover g).handlers = r.handlers.cover g := by rw [Retained.cover_eq]
@[simp] theorem Retained.cover_children : (r.cover g).children = r.children.map (Retained.cover g) := by
  rw [Retained.cover_eq]
@[simp] theorem Node.cover_key : (n.cover g).key = n.key := by rw [Node.cover_eq]
end

section
variable (g : String → String) (h : Handlers μ)
@[simp] theorem Handlers.cover_onTap : (h.cover g).onTap = h.onTap := rfl
@[simp] theorem Handlers.cover_drag : (h.cover g).drag = h.drag := rfl
@[simp] theorem Handlers.cover_onDrop : (h.cover g).onDrop = h.onDrop := rfl
@[simp] theorem Handlers.cover_onFileDrop : (h.cover g).onFileDrop = h.onFileDrop := rfl
@[simp] theorem Handlers.cover_onHover : (h.cover g).onHover = h.onHover := rfl
@[simp] theorem Handlers.cover_onMagnify : (h.cover g).onMagnify = h.onMagnify := rfl
@[simp] theorem Handlers.cover_onAdjust : (h.cover g).onAdjust = h.onAdjust := rfl
@[simp] theorem Handlers.cover_onChange : (h.cover g).onChange = h.onChange := rfl
@[simp] theorem Handlers.cover_onAppear : (h.cover g).onAppear = h.onAppear := rfl
@[simp] theorem Handlers.cover_onDisappear : (h.cover g).onDisappear = h.onDisappear := rfl
@[simp] theorem Handlers.cover_onResolve : (h.cover g).onResolve = h.onResolve := rfl
/-- That there is a private text is no secret. -/
@[simp] theorem Handlers.cover_isSome : (h.cover g).secretInput.isSome = h.secretInput.isSome := Option.isSome_map
@[simp] theorem Handlers.cover_isNone : (h.cover g).secretInput.isNone = h.secretInput.isNone := Option.isNone_map
end

/-! ## Two results -/

/-- Two calls end alike: with results that `r` relates, or with the same error. -/
inductive Both {ε α β : Type} (r : α → β → Prop) : Except ε α → Except ε β → Prop where
  | ok {a : α} {b : β} (same : r a b) : Both r (.ok a) (.ok b)
  | error (e : ε) : Both r (.error e) (.error e)

/-- Two calls that end alike, each followed by one that ends alike for alike results. -/
theorem Both.bind {ε α β γ δ : Type} {r : α → β → Prop} {q : γ → δ → Prop} {x : Except ε α} {y : Except ε β}
    {k : α → Except ε γ} {l : β → Except ε δ} (h : Both r x y) (next : ∀ a b, r a b → Both q (k a) (l b)) :
    Both q (x >>= k) (y >>= l) := by
  cases h with
  | ok same => exact next _ _ same
  | error e => exact .error e

/-- What is known of each call alone holds for their results too. -/
theorem Both.known {ε α β : Type} {r : α → β → Prop} {x : Except ε α} {y : Except ε β} {A : α → Prop} {B : β → Prop}
    (h : Both r x y) (left : ∀ a, x = .ok a → A a) (right : ∀ b, y = .ok b → B b) :
    Both (fun a b => r a b ∧ A a ∧ B b) x y := by
  cases h with
  | ok same => exact .ok ⟨same,left _ rfl,right _ rfl⟩
  | error e => exact .error e

/-- One call in both places. -/
theorem Both.same {ε α : Type} {x y : Except ε α} (h : x = y) : Both Eq x y := by
  subst h
  cases x with
  | ok => exact .ok rfl
  | error => exact .error _

/-- Results that are equal once `f` has hidden something. -/
theorem Both.of_map {ε α β : Type} {f : α → β} {x y : Except ε α} (h : x.map f = y.map f) :
    Both (fun a b => f a = f b) x y := by
  cases x <;> cases y <;> simp only [Except.map,Except.error.injEq,Except.ok.injEq,reduceCtorEq] at h
  · subst h; exact .error _
  · exact .ok h

/-! ## Loops -/

/-- A step of a loop with another state. -/
def ForInStep.over {δ δ' : Type} (φ : δ → δ') : ForInStep δ → ForInStep δ'
  | .done a => .done (φ a)
  | .yield a => .yield (φ a)

/-- A loop over changed children does what the loop over the children does, if each step does. -/
theorem loop_cover {ε γ γ' δ δ' : Type} (c : γ → γ') (φ : δ → δ') (xs : Array γ)
    {f : {x // x ∈ xs} → δ → Except ε (ForInStep δ)} {f' : {x // x ∈ xs.map c} → δ' → Except ε (ForInStep δ')}
    (step : ∀ x m m' a, f' ⟨c x,m'⟩ (φ a) = (f ⟨x,m⟩ a).map (ForInStep.over φ)) (a : δ) :
    forIn (xs.map c).attach (φ a) f' = (forIn xs.attach a f).map φ := by
  have go (ys : List {x // x ∈ xs}) (a : δ) :
      forIn (ys.map fun y => (⟨c y.val,Array.mem_map_of_mem y.property⟩ : {x // x ∈ xs.map c})) (φ a) f' =
        (forIn ys a f).map φ := by
    induction ys generalizing a with
    | nil => rfl
    | cons y ys ih =>
      rw [List.map_cons,List.forIn_cons,List.forIn_cons,step y.val y.property]
      cases f y a with
      | error => rfl
      | ok s =>
        cases s with
        | done => rfl
        | yield b => exact ih b
  have eq : (xs.map c).attach.toList =
      xs.attach.toList.map fun y => (⟨c y.val,Array.mem_map_of_mem y.property⟩ : {x // x ∈ xs.map c}) := by
    apply List.ext_getElem <;> simp
  rw [← Array.forIn_toList,← Array.forIn_toList,eq,go]

/-- The same, if the changed children are given by an equation. -/
theorem loop_cover_of {ε γ γ' δ δ' : Type} {c : γ → γ'} {φ : δ → δ'} {xs : Array γ} {ys : Array γ'}
    (eq : ys = xs.map c)
    {f : {x // x ∈ xs} → δ → Except ε (ForInStep δ)} {f' : {x // x ∈ ys} → δ' → Except ε (ForInStep δ')}
    {a : δ} {b : δ'} (start : b = φ a)
    (step : ∀ x m m' a, f' ⟨c x,m'⟩ (φ a) = (f ⟨x,m⟩ a).map (ForInStep.over φ)) :
    forIn ys.attach b f' = (forIn xs.attach a f).map φ := by
  subst eq start
  exact loop_cover c φ xs step a

/-- What follows an equal step. -/
theorem bind_same {ε α β γ : Type} {x : Except ε α} {k : α → Except ε β} {k' : α → Except ε γ} {φ : β → γ}
    (h : ∀ a, k' a = (k a).map φ) : (x >>= k') = (x >>= k).map φ := by
  cases x with
  | error => rfl
  | ok a => exact h a

/-- What follows a step with a covered result. -/
theorem bind_cover {ε α α' β γ : Type} {x : Except ε α} {x' : Except ε α'} {k : α → Except ε β}
    {k' : α' → Except ε γ} {φ : β → γ} (ψ : α → α') (first : x' = x.map ψ) (h : ∀ a, k' (ψ a) = (k a).map φ) :
    (x' >>= k') = (x >>= k).map φ := by
  subst first
  cases x with
  | error => rfl
  | ok a => exact h a

/-- The same for a loop whose state holds no view, in every monad. -/
theorem loop_same {m : Type → Type} [Monad m] {γ γ' δ : Type} {c : γ → γ'} {xs : Array γ} {ys : Array γ'}
    (eq : ys = xs.map c) {f : {x // x ∈ xs} → δ → m (ForInStep δ)} {f' : {x // x ∈ ys} → δ → m (ForInStep δ)}
    {a : δ} (step : ∀ x m m' a, f' ⟨c x,m'⟩ a = f ⟨x,m⟩ a) :
    forIn ys.attach a f' = forIn xs.attach a f := by
  subst eq
  have go (ys : List {x // x ∈ xs}) (a : δ) :
      forIn (ys.map fun y => (⟨c y.val,Array.mem_map_of_mem y.property⟩ : {x // x ∈ xs.map c})) a f' =
        forIn ys a f := by
    induction ys generalizing a with
    | nil => rfl
    | cons y ys ih =>
      rw [List.map_cons,List.forIn_cons,List.forIn_cons,step y.val y.property]
      exact congrArg _ (funext fun s => by cases s with | done => rfl | yield => exact ih _)
  have eq : (xs.map c).attach.toList =
      xs.attach.toList.map fun y => (⟨c y.val,Array.mem_map_of_mem y.property⟩ : {x // x ∈ xs.map c}) := by
    apply List.ext_getElem <;> simp
  rw [← Array.forIn_toList,← Array.forIn_toList,eq,go]

/-- A loop whose state alone is another one. -/
theorem loop_state {γ δ δ' : Type} (φ : δ → δ') (xs : Array γ) {f : γ → δ → Id (ForInStep δ)}
    {f' : γ → δ' → Id (ForInStep δ')} (step : ∀ x a, f' x (φ a) = ForInStep.over φ (f x a)) (a : δ) :
    forIn (m := Id) xs (φ a) f' = φ (forIn (m := Id) xs a f) := by
  rw [← Array.forIn_toList,← Array.forIn_toList]
  induction xs.toList generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons,List.forIn_cons,step]
    generalize f x a = s
    cases (s : ForInStep δ) with
    | done => rfl
    | yield b => exact ih b

/-- The rest of an array that a loop walks beside another one, with changed entries. -/
def streamCover {α β : Type} (c : α → β) (s : Subarray α) : Subarray β :=
  ⟨{array := s.array.map c,start := s.start,stop := s.stop,start_le_stop := s.start_le_stop
    stop_le_array_size := by rw [Array.size_map]; exact s.stop_le_array_size}⟩

theorem next_cover {α β : Type} (c : α → β) (s : Subarray α) :
    Std.Stream.next? (streamCover c s) = (Std.Stream.next? s).map fun x => (c x.1,streamCover c x.2) := by
  show (if h : s.start < s.stop then _ else _) = Option.map _ (if h : s.start < s.stop then _ else _)
  split
  · simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq]
    exact ⟨Array.getElem_map ..,rfl⟩
  · rfl

theorem toStream_cover {α β : Type} (c : α → β) (xs : Array α) :
    (Std.toStream (xs.map c) : Subarray β) = streamCover c (Std.toStream xs) := by
  simp only [Std.toStream,streamCover]
  simp [Std.Rii.Sliceable.mkSlice,Array.toSubarray,Subarray.array,Subarray.start,Subarray.stop]

/-! ## Tables -/

-- For every hash function, because the ones in use are private to their modules.
private theorem index_cover {κ β γ : Type} [BEq κ] [LawfulBEq κ] {_ : Hashable κ} (c : β → γ)
    (rows : List (κ × β)) (k : κ) :
    (Std.HashMap.ofList (rows.map fun x => (x.1,c x.2)))[k]? = (Std.HashMap.ofList rows)[k]?.map c := by
  have go (rows : List (κ × β)) (m : Std.HashMap κ γ) (n : Std.HashMap κ β)
      (same : ∀ k : κ, m[k]? = n[k]?.map c) :
      (m.insertMany (rows.map fun x => (x.1,c x.2)))[k]? = (n.insertMany rows)[k]?.map c := by
    induction rows generalizing m n with
    | nil => simpa using same k
    | cons x xs ih =>
      rw [List.map_cons,Std.HashMap.insertMany_cons,Std.HashMap.insertMany_cons]
      refine ih _ _ fun k => ?_
      rw [Std.HashMap.getElem?_insert,Std.HashMap.getElem?_insert]
      split
      · rfl
      · exact same k
  rw [Std.HashMap.ofList_eq_insertMany_empty,Std.HashMap.ofList_eq_insertMany_empty]
  exact go rows ∅ ∅ (by simp)

/-! ## Accepting a view and giving identities -/

/-- The check of a new view does not depend on the private text. -/
theorem Node.validate_cover (g : String → String) (lim : Limits) (n : Node μ) :
    (n.cover g).validate lim = n.validate lim :=
  Node.validate_map (Node.cover g) (fun n => by rw [Node.cover_eq]; exact ⟨rfl,rfl⟩) lim n

namespace Keyed

private theorem keys_cover (g : String → String) (xs : Array (Node μ)) :
    keys (xs.map (Node.cover g)) = keys xs := by
  simp only [keys,Array.toList_map,List.filterMap_map]
  exact congrArg (List.filterMap · _) (funext fun n => n.cover_key g)

/-- The candidate for a covered child is the covered candidate, under the same key. -/
theorem resolve_cover (g : String → String) (old : Array (Retained μ)) (xs : Array (Node μ)) (i : Nat)
    (v : Node μ) : resolve (old.map (Retained.cover g)) (xs.map (Node.cover g)) i (v.cover g) =
      ⟨(resolve old xs i v).old.map (Retained.cover g),(resolve old xs i v).key⟩ := by
  have same : duplicate? (xs.map (Node.cover g)) = duplicate? xs := by
    simp only [duplicate?,keys_cover]
  have rows : entries (old.map (Retained.cover g)) = (entries old).map fun x => (x.1,x.2.cover g) := by
    simp only [entries,Array.toList_map,List.filterMap_map,List.map_filterMap]
    refine congrArg (List.filterMap · _) (funext fun r => ?_)
    simp only [Function.comp_apply,Retained.cover_key]
    cases r.key <;> rfl
  unfold resolve
  rw [same,rows]
  cases duplicate? xs with
  | some => simp
  | none =>
    simp only [Node.cover_key]
    cases v.key with
    | some k => simp only [index_cover]
    | none => simp

private theorem collect_cover (g : String → String) (r : Retained μ) (acc : Array Duplicate) :
    collect (r.cover g) acc = collect r acc := by
  induction r using Nested.induct generalizing acc with | step r ih =>
  have conflict : conflict? (r.cover g) = conflict? r := by
    simp only [conflict?,Retained.cover_children,Retained.cover_id,Array.toList_map,List.filterMap_map]
    congr 3
    exact funext fun c => c.cover_key g
  have walk (r : Retained μ) (acc : Array Duplicate) : collect r acc =
      r.children.toList.foldl (fun out c => collect c out)
        (match conflict? r with | none => acc | some d => acc.push d) := by
    rw [collect,← Array.foldl_toList,← List.foldl_map (f := Subtype.val) (g := fun out c => collect c out)]
    congr 1
    simp
  rw [walk,walk r,conflict,Retained.cover_children,Array.toList_map,List.foldl_map]
  generalize (match conflict? r with | none => acc | some d => acc.push d) = start
  have kids : ∀ c ∈ r.children.toList, ∀ acc, collect (c.cover g) acc = collect c acc := fun c m => ih c m
  revert kids start
  generalize r.children.toList = cs
  intro start kids
  induction cs generalizing start with
  | nil => rfl
  | cons c cs rest =>
    rw [List.foldl_cons,List.foldl_cons,kids c (.head _)]
    exact rest _ fun c m => kids c (.tail _ m)

/-- The warnings about repeated keys do not depend on the private text. -/
theorem diagnostics_cover (g : String → String) (r : Retained μ) : diagnostics (r.cover g) = diagnostics r :=
  collect_cover g r _

end Keyed

namespace Reconcile

/-- The covered new view gets the identities and the states of the new view. The private text of the old one
is not read either. -/
theorem atPath_cover (g : String → String) (old : Option (Retained μ)) (n : Node μ) (path : IdPath) :
    atPath Keyed.resolve (old.map (Retained.cover g)) (n.cover g) path =
      (atPath Keyed.resolve old n path).cover g := by
  induction n using Nested.induct generalizing old path with | step n ih =>
  have kids : (atPath Keyed.resolve (old.map (Retained.cover g)) (n.cover g) path).children =
      ((atPath Keyed.resolve old n path).cover g).children := by
    apply Array.ext_getElem?
    intro i
    rw [Retained.cover_children,Array.getElem?_map,atPath_child,atPath_child]
    have before : Retained.previous (old.map (Retained.cover g)) = (Retained.previous old).map (Retained.cover g) := by
      cases old with
      | none => simp [Retained.previous]
      | some r => exact r.cover_children g
    have below : (n.cover g).children = n.children.map (Node.cover g) := by rw [Node.cover_eq]
    rw [before,below,Array.getElem?_map]
    cases found : n.children[i]? with
    | none => rfl
    | some c =>
      simp only [Option.map_some,Keyed.resolve_cover]
      exact congrArg some (ih c (Node.mem_kids.mpr (Array.mem_of_getElem? found)) _ _)
  have same : nextState (old.map (Retained.cover g)) (n.idAt path) n.initialState =
      nextState old (n.idAt path) n.initialState := by
    cases old with
    | none => rfl
    | some r => simp only [nextState,Option.map_some,Retained.cover_id,Retained.cover_state]
  rw [Retained.cover_eq] at kids ⊢
  rw [atPath] at kids ⊢
  simp only [Retained.ofNode] at kids ⊢
  rw [kids,atPath,Node.cover_eq]
  simp only [Retained.ofNode]
  refine congrArg (Retained.mk _ _ _ _ _ · _) ?_
  exact same

end Reconcile

/-! ## Lifetimes -/

namespace Lifecycle

private theorem gather_cover (g : String → String) (r : Retained μ) (acc : Array (NodeId × Handlers μ)) :
    gather (r.cover g) (acc.map fun x => (x.1,x.2.cover g)) = (gather r acc).map fun x => (x.1,x.2.cover g) := by
  induction r using Nested.induct generalizing acc with | step r ih =>
  have walk (r : Retained μ) (acc : Array (NodeId × Handlers μ)) : gather r acc =
      r.children.toList.foldl (fun out c => gather c out) (acc.push (r.id,r.handlers)) := by
    rw [gather,← Array.foldl_toList,← List.foldl_map (f := Subtype.val) (g := fun out c => gather c out)]
    congr 1
    simp
  rw [walk,walk r,Retained.cover_children,Array.toList_map,List.foldl_map,Retained.cover_id,Retained.cover_handlers]
  have start : (acc.map fun x : NodeId × Handlers μ => (x.1,x.2.cover g)).push (r.id,r.handlers.cover g) =
      (acc.push (r.id,r.handlers)).map fun x => (x.1,x.2.cover g) := by simp
  rw [start]
  generalize acc.push (r.id,r.handlers) = start
  have kids : ∀ c ∈ r.children.toList, ∀ acc : Array (NodeId × Handlers μ),
      gather (c.cover g) (acc.map fun x => (x.1,x.2.cover g)) = (gather c acc).map fun x => (x.1,x.2.cover g) :=
    fun c m => ih c m
  revert kids start
  generalize r.children.toList = cs
  intro start kids
  induction cs generalizing start with
  | nil => rfl
  | cons c cs rest =>
    rw [List.foldl_cons,List.foldl_cons,kids c (.head _)]
    exact rest _ fun c m => kids c (.tail _ m)

/-- The covered view has the same identities in the same order, and the covered handlers. -/
theorem roster_cover (g : String → String) (tree : Option (Retained μ)) :
    (roster (tree.map (Retained.cover g))).ids = (roster tree).ids ∧
      ∀ i : NodeId, (roster (tree.map (Retained.cover g))).callbacks[i]? =
        (roster tree).callbacks[i]?.map (Handlers.cover g) := by
  cases tree with
  | none => exact ⟨rfl,fun i => by simp [roster]⟩
  | some r =>
    have rows : (gather (r.cover g) #[]).toList = (gather r #[]).toList.map fun x => (x.1,x.2.cover g) := by
      have := gather_cover g r #[]
      rw [Array.map_empty] at this
      rw [this,Array.toList_map]
    constructor
    · simp only [roster,Option.map_some,rows,List.map_map]
      rfl
    · intro i
      simp only [roster,Option.map_some,rows]
      exact index_cover ..

/-- Two rosters that list the same owners, whatever their handlers are. -/
theorem alive_same {a b : Roster μ} (ids : a.ids = b.ids) (i : NodeId) : alive a i = alive b i := by
  rw [Bool.eq_iff_iff,alive_iff,alive_iff,ids]

/-- Two sessions with the same owners and births. The handlers may differ. -/
structure Session.Same (a b : Session μ) : Prop where
  ids : a.current.ids = b.current.ids
  frame : a.frame = b.frame
  births : a.births = b.births

theorem Session.Same.owner {a b : Session μ} (h : a.Same b) (i : NodeId) : owner? a i = owner? b i := by
  simp only [owner?,alive_same h.ids,birth,h.frame,h.births]

/-- They stay so when views with the same identities arrive. -/
theorem Session.Same.advance {a b : Session μ} (h : a.Same b) {r s : Roster μ} (ids : r.ids = s.ids) :
    (Lifecycle.advance a r).Same (Lifecycle.advance b s) := by
  refine ⟨ids,congrArg (· + 1) h.frame,?_⟩
  simp only [Lifecycle.advance,ids,alive_same h.ids,birth,h.frame,h.births]

end Lifecycle
end LeanGtk
