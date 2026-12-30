import LeanGtk.Anim.Transaction
import LeanGtk.Core.Fold
import LeanGtk.Tree.ControlState
import LeanGtk.Tree.ToLayout
import LeanGtk.Tree.Lifecycle

/-!
# Transactions on consecutive presentations (Plan.md §4.8 A-6, §5.6)

Supply the layouts of the old and new model targets, each with its corresponding
session and control input. A match needs every retained identity and birth
through the entire ancestry. Slots compare innermost first, walking outward
to the root. The nearest changed implicit key overrides the explicit action.
Insertions and removals are separate transitions (A-8).
-/

namespace LeanGtk.Transactions

variable {μ : Type} {lim : Limits}

/-- One modifier stack on a live owner. -/
structure Scope where
  owner : Lifecycle.Owner
  triggers : Array AnimationTrigger
  deriving DecidableEq, Repr

/-- A presentation target without any message handlers or stale layout nodes. -/
structure Entry where
  scope : Scope
  parents : List Scope
  values : Anim.Attributes
  reduceMotion : Bool
  deriving DecidableEq, Repr

/-- Current node first. The path, node kind, state tag and birth all matter. -/
def Entry.lineage (e : Entry) : List Lifecycle.Owner :=
  e.scope.owner :: e.parents.map Scope.owner

/-- Compare matching slots only, ignoring insertions and removals of scopes.
Each node's modifier array is stored innermost first. -/
def slots (x y : Entry) : List (AnimationTrigger × AnimationTrigger) :=
  ((x.scope :: x.parents).zip (y.scope :: y.parents)).flatMap fun pair =>
    pair.1.triggers.toList.zip pair.2.triggers.toList

/-- The first changed key supplies the new descriptor. A change to just the
descriptor cannot fire a trigger. -/
def implicitRequest (x y : Entry) : Option Animation :=
  ((slots x y).find? (fun p => p.1.value != p.2.value)).map fun p => p.2.animation

/-- Explicit requests reach the whole matched tree, except where an implicit
request overrides the descriptor within its own subtree. -/
def transaction (explicit : Option Animation) (x y : Entry) : Anim.Transaction :=
  ⟨x.values,y.values,implicitRequest x y <|> explicit,y.reduceMotion⟩

/-- Resolve the same theme, control defaults, inherited tokens and explicit
overrides as the painter. Missing fill is transparent. Positions are absolute,
so parent movement also changes its descendants' frames and text origins. -/
def attributes (input : ControlInput) (t : LaidOut μ lim) : Result Anim.Attributes := do
  let dark := (← t.env.read .colorScheme) == .dark
  let strong := (← t.env.read .contrast) == .increased
  let theme := Theme.select dark strong
  let button := t.source.kind == .button
  let field := t.source.kind == .textField
  let colors := (input.resolve t.id t.style.disabled).colors theme t.style.buttonStyle t.style.tint
  let dim := t.style.disabled || (field && t.source.props.text.isEmpty)
  let ink := if button then colors.foreground else theme.color (if dim then .secondary else .primary)
  let foreground := (t.style.foreground <|> t.style.foregroundToken.map theme.color).getD ink
  let defaultFill := if button then colors.background else if field then theme.color .field else .transparent
  let fill := t.source.props.background <|> t.source.props.backgroundToken.map theme.color
  return ⟨t.frame,t.textOrigin,t.source.props.opacity,foreground,fill.getD defaultFill⟩

private def hashPart : IdPart → UInt64
  | .position i => hash i
  | .key (.int n) => mixHash 1 (hash n)
  | .key (.string s) => mixHash 2 (hash s)
  | .key v => hash v.toText

local instance : Hashable NodeId :=
  ⟨fun id => id.path.reversed.foldl (fun h k => mixHash h (hashPart k)) (hash id.stateTag)⟩

/-- Ordered entries with a certified lookup table. The index is never iterated. -/
structure Snapshot where
  reversed : List Entry
  index : Std.HashMap NodeId Entry
  exactIndex : ∀ id e, index[id]? = some e ↔ e ∈ reversed ∧ e.scope.owner.id = id

/-- Read in presentation order. -/
def Snapshot.entries (s : Snapshot) : List Entry := s.reversed.reverse

/-- Match by resolved identity, including keyed reorderings. -/
def Snapshot.lookup (s : Snapshot) (id : NodeId) : Option Entry := s.index[id]?

/-- The index is exact on the ordered snapshot. -/
theorem Snapshot.lookup_iff (s : Snapshot) (id : NodeId) (e : Entry) :
    s.lookup id = some e ↔ e ∈ s.entries ∧ e.scope.owner.id = id := by
  simp [lookup,s.exactIndex,entries]

private def empty : Snapshot := ⟨[],∅,by simp⟩

private def push (s : Snapshot) (x : Entry) : Result Snapshot :=
  let key := x.scope.owner.id
  if h : s.index[key]? = none then
    .ok ⟨x :: s.reversed,s.index.insert key x,by
      intro id e
      simp only [Std.HashMap.getElem?_insert,List.mem_cons,beq_iff_eq]
      by_cases he : key = id
      · subst id
        have fresh : e ∈ s.reversed → e.scope.owner.id ≠ key := by
          intro hm eq
          have := (s.exactIndex key e).mpr ⟨hm,eq⟩
          simp_all
        simp only [ite_true,Option.some.injEq]
        grind
      · simp [he,s.exactIndex]
        grind⟩
  else .error (.invalidArgument "duplicate animation identity")

/-- Projection of a single laid-out node, including its actual modifier slots. -/
def read (session : Lifecycle.Session μ) (input : ControlInput)
    (t : LaidOut μ lim) (parents : List Scope) : Result Entry := do
  let some owner := Lifecycle.owner? session t.id
    | throw (.invalidArgument "missing animation owner")
  return ⟨⟨owner,t.source.props.animations⟩,parents,← attributes input t,← t.env.read .reduceMotion⟩

/-- An entry occurs either at this presentation node or at a descendant,
carrying the actual chain of inherited animation scopes. -/
inductive Occurs {μ : Type} {lim : Limits} (session : Lifecycle.Session μ) (input : ControlInput) (e : Entry) :
    LaidOut μ lim → List Scope → Prop where
  | here {t : LaidOut μ lim} {ps} : read session input t ps = .ok e → Occurs session input e t ps
  | descend {t child : LaidOut μ lim} {ps x} : read session input t ps = .ok x → child ∈ t.children →
      Occurs session input e child (x.scope :: ps) → Occurs session input e t ps

private def collect (session : Lifecycle.Session μ) (input : ControlInput)
    (t : LaidOut μ lim) (parents : List Scope) (s : Snapshot) : Result Snapshot := do
  let x ← read session input t parents
  let s ← push s x
  t.children.attach.toList.foldlM (fun acc child =>
    collect session input child.val (x.scope :: parents) acc) s
termination_by sizeOf t
decreasing_by
  have h := Array.sizeOf_lt_of_mem child.property
  cases t
  simp at h ⊢
  omega

private theorem fold_entries {α : Type} (f : Snapshot → α → Result Snapshot)
    (e : Entry) (P : α → Prop)
    (ih : ∀ a b i, f a i = .ok b → (e ∈ b.reversed ↔ e ∈ a.reversed ∨ P i))
    (xs : List α) (a b : Snapshot) (h : xs.foldlM f a = .ok b) :
    e ∈ b.reversed ↔ e ∈ a.reversed ∨ ∃ i ∈ xs, P i := by
  induction xs generalizing a with
  | nil =>
    have he : a = b := Except.ok.inj h
    simp [he]
  | cons i xs rec =>
    rw [List.foldlM_cons] at h
    cases hi : f a i with
    | error err => rw [hi] at h; contradiction
    | ok next =>
      rw [hi] at h
      rw [rec next h, ih a next i hi]
      simp only [List.mem_cons]
      grind

private theorem collect_entries (session : Lifecycle.Session μ) (input : ControlInput)
    (t : LaidOut μ lim) (ps : List Scope) (a b : Snapshot) (e : Entry)
    (h : collect session input t ps a = .ok b) :
    e ∈ b.reversed ↔ e ∈ a.reversed ∨ Occurs session input e t ps := by
  rw [collect] at h
  cases hx : read session input t ps with
  | error err => rw [hx] at h; contradiction
  | ok x =>
    rw [hx] at h
    cases hp : push a x with
    | error err => simp [hp,bind,Except.bind] at h
    | ok next =>
      have hn : next.reversed = x :: a.reversed := by
        unfold push at hp
        dsimp only at hp
        split at hp
        · cases hp; rfl
        · contradiction
      let f := fun (s : Snapshot) (child : { y // y ∈ t.children }) =>
        collect session input child.val (x.scope :: ps) s
      have hf : t.children.attach.toList.foldlM f next = .ok b := by
        simpa only [bind,Except.bind,hp,f] using h
      rw [fold_entries f e (fun child => Occurs session input e child.val (x.scope :: ps))
        (fun s u child => collect_entries session input child.val _ s u e)
        _ _ _ hf, hn,List.mem_cons]
      constructor
      · rintro ((rfl|mem)|⟨child,_,hc⟩)
        · exact .inr (.here hx)
        · exact .inl mem
        · exact .inr (.descend hx child.property hc)
      · rintro (mem|occ)
        · exact .inl (.inr mem)
        cases occ with
        | here hy => exact .inl (.inl (Except.ok.inj (hy.symm.trans hx)))
        | descend hy hm hc =>
          cases Except.ok.inj (hy.symm.trans hx)
          exact .inr ⟨⟨_,hm⟩,by simpa using hm,hc⟩
termination_by sizeOf t
decreasing_by
  have hlt := Array.sizeOf_lt_of_mem child.property
  cases t
  simp at hlt ⊢
  omega

/-- Capture a full laid-out model target, rejecting stale or duplicate identities
and reporting malformed environment values. -/
def snapshot (session : Lifecycle.Session μ) (root : LaidOut μ lim) (input : ControlInput := {}) :
    Result Snapshot :=
  collect session input root [] empty

/-- An accepted snapshot indexes exactly the nodes of the supplied laid-out tree. -/
theorem snapshot_entries (session : Lifecycle.Session μ) (input : ControlInput)
    (root : LaidOut μ lim) (s : Snapshot) (h : snapshot session root input = .ok s)
    (e : Entry) : e ∈ s.entries ↔ Occurs session input e root [] := by
  simpa [Snapshot.entries,empty] using collect_entries session input root [] empty s e h

/-- The nodes of a presentation, each before its children. -/
def presented (t : LaidOut μ lim) : List (LaidOut μ lim) :=
  t :: t.children.attach.toList.flatMap fun child => presented child.val
termination_by sizeOf t
decreasing_by
  have h := Array.sizeOf_lt_of_mem child.property
  cases t
  simp at h ⊢
  omega

/-- A node with a registered lifetime and readable settings has an entry, whatever stands above it. -/
theorem read_succeeds {session : Lifecycle.Session μ} {t : LaidOut μ lim}
    (live : Lifecycle.alive session.current t.id = true) {scheme contrast reduce}
    (h₁ : t.env.read .colorScheme = .ok scheme) (h₂ : t.env.read .contrast = .ok contrast)
    (h₃ : t.env.read .reduceMotion = .ok reduce) (input : ControlInput) (parents : List Scope) :
    ∃ e, read session input t parents = .ok e ∧ e.scope.owner.id = t.id := by
  simp only [read,attributes,Lifecycle.owner?,live,ite_true,h₁,h₂,h₃,bind,Except.bind,pure,Except.pure]
  exact ⟨_,rfl,rfl⟩

private theorem push_succeeds (s : Snapshot) (x : Entry)
    (fresh : ∀ e ∈ s.reversed, e.scope.owner.id ≠ x.scope.owner.id) :
    ∃ next, push s x = .ok next ∧ next.reversed = x :: s.reversed := by
  have none : s.index[x.scope.owner.id]? = none := by
    cases h : s.index[x.scope.owner.id]? with
    | none => rfl
    | some e =>
      have := (s.exactIndex _ e).mp h
      exact absurd this.2 (fresh e this.1)
  unfold push
  simp only [none,dite_true]
  exact ⟨_,rfl,rfl⟩

private theorem fold_succeeds {α : Type} (f : Snapshot → α → Result Snapshot) (ids : α → List NodeId)
    (step : ∀ i s, (ids i).Nodup → (∀ e ∈ s.reversed, e.scope.owner.id ∉ ids i) →
      ∃ next, f s i = .ok next ∧
        ∀ e ∈ next.reversed, e ∈ s.reversed ∨ e.scope.owner.id ∈ ids i)
    (xs : List α) (s : Snapshot) (distinct : (xs.flatMap ids).Nodup)
    (fresh : ∀ e ∈ s.reversed, e.scope.owner.id ∉ xs.flatMap ids) :
    ∃ out, xs.foldlM f s = .ok out ∧
      ∀ e ∈ out.reversed, e ∈ s.reversed ∨ e.scope.owner.id ∈ xs.flatMap ids := by
  induction xs generalizing s with
  | nil => exact ⟨s,rfl,fun _ mem => .inl mem⟩
  | cons x xs ih =>
    rw [List.flatMap_cons,List.nodup_append] at distinct
    simp only [List.flatMap_cons,List.mem_append,not_or] at fresh ⊢
    obtain ⟨next,did,mem⟩ := step x s distinct.1 fun e h => (fresh e h).1
    obtain ⟨out,rest,all⟩ := ih next distinct.2.1 fun e h => by
      rcases mem e h with old | here
      · exact (fresh e old).2
      · exact fun other => distinct.2.2 _ here _ other rfl
    refine ⟨out,by rw [List.foldlM_cons,did]; exact rest,fun e h => ?_⟩
    rcases all e h with h | h
    · exact (mem e h).imp_right .inl
    · exact .inr (.inr h)

private theorem collect_succeeds (session : Lifecycle.Session μ) (input : ControlInput)
    (t : LaidOut μ lim) (parents : List Scope) (s : Snapshot)
    (ready : ∀ u ∈ presented t, ∀ ps, ∃ e, read session input u ps = .ok e ∧ e.scope.owner.id = u.id)
    (distinct : ((presented t).map LaidOut.id).Nodup)
    (fresh : ∀ e ∈ s.reversed, e.scope.owner.id ∉ (presented t).map LaidOut.id) :
    ∃ out, collect session input t parents s = .ok out ∧
      ∀ e ∈ out.reversed, e ∈ s.reversed ∨ e.scope.owner.id ∈ (presented t).map LaidOut.id := by
  rw [presented] at ready distinct fresh ⊢
  simp only [List.map_cons,List.map_flatMap,List.nodup_cons,List.mem_cons,not_or] at distinct fresh ⊢
  obtain ⟨x,got,own⟩ := ready t (.head _) parents
  obtain ⟨next,put,rows⟩ := push_succeeds s x fun e h => own ▸ (fresh e h).1
  obtain ⟨out,rest,all⟩ := fold_succeeds
    (fun acc (child : {y // y ∈ t.children}) => collect session input child.val (x.scope :: parents) acc)
    (fun child => (presented child.val).map LaidOut.id)
    (fun child s one away => collect_succeeds session input child.val _ s
      (fun u mem => ready u (.tail _ (List.mem_flatMap.mpr ⟨child,by simp [child.property],mem⟩))) one away)
    t.children.attach.toList next distinct.2 (by
      intro e mem
      rw [rows,List.mem_cons] at mem
      rcases mem with rfl | mem
      · rw [own]; exact distinct.1
      · exact (fresh e mem).2)
  refine ⟨out,?_,fun e mem => ?_⟩
  · rw [collect]
    simp only [got,put,bind,Except.bind]
    exact rest
  · rcases all e mem with h | h
    · rw [rows,List.mem_cons] at h
      rcases h with rfl | h
      · exact .inr (.inl own)
      · exact .inl h
    · exact .inr (.inr h)
termination_by sizeOf t
decreasing_by
  have h := Array.sizeOf_lt_of_mem child.property
  cases t
  simp at h ⊢
  omega

/-- A presentation is accepted if its identities are distinct, each has a registered lifetime, and each
node can read the settings that its attributes depend on. The kernel cannot evaluate the lookup table,
so a proof that some view is published starts here. -/
theorem snapshot_succeeds {session : Lifecycle.Session μ} {root : LaidOut μ lim}
    (distinct : ((presented root).map LaidOut.id).Nodup)
    (live : ∀ t ∈ presented root, Lifecycle.alive session.current t.id = true)
    (settings : ∀ t ∈ presented root, (∃ x, t.env.read .colorScheme = .ok x) ∧
      (∃ x, t.env.read .contrast = .ok x) ∧ ∃ x, t.env.read .reduceMotion = .ok x)
    (input : ControlInput) : ∃ s, snapshot session root input = .ok s := by
  obtain ⟨s,ok,_⟩ := collect_succeeds session input root [] empty (fun t mem ps => by
    obtain ⟨⟨_,h₁⟩,⟨_,h₂⟩,_,h₃⟩ := settings t mem
    exact read_succeeds (live t mem) h₁ h₂ h₃ input ps) distinct (by simp [empty])
  exact ⟨s,ok⟩

/-- One matched owner. A missing owner has no entry. An entry with no changed
channels still identifies live tracks eligible to continue. -/
abbrev Match := Lifecycle.Owner × Anim.Transaction

private def matchEntry (old : Snapshot) (explicit : Option Animation) (y : Entry) : Option Match :=
  match old.lookup y.scope.owner.id with
  | none => none
  | some x =>
    if x.lineage = y.lineage then some (y.scope.owner,transaction explicit x y) else none

/-- Stable preorder. Pass the accepted message's animation, or `Anim.Transaction.latest`
for the last explicit action when only one before/after pair is available. -/
def compute (old current : Snapshot) (explicit : Option Animation) : List Match :=
  current.entries.filterMap (matchEntry old explicit)

/-- The matched list contains exactly the before/after pairs with the same
complete line of retained identities and births. -/
theorem mem_compute (old current : Snapshot) (explicit : Option Animation)
    (owner : Lifecycle.Owner) (tx : Anim.Transaction) :
    (owner,tx) ∈ compute old current explicit ↔
      ∃ x ∈ old.entries, ∃ y ∈ current.entries, x.lineage = y.lineage ∧
        y.scope.owner = owner ∧ transaction explicit x y = tx := by
  rw [compute,List.mem_filterMap]
  constructor
  · rintro ⟨y,hy,h⟩
    unfold matchEntry at h
    split at h
    · contradiction
    next x hx =>
      rw [old.lookup_iff] at hx
      simp at h
      exact ⟨x,hx.1,y,hy,h.1,h.2.1,h.2.2⟩
  · rintro ⟨x,hx,y,hy,hl,rfl,rfl⟩
    refine ⟨y,hy,?_⟩
    have he : x.scope.owner = y.scope.owner := (List.cons.inj hl).1
    have lookup := (old.lookup_iff y.scope.owner.id x).mpr ⟨hx,congrArg Lifecycle.Owner.id he⟩
    simp [matchEntry,lookup,hl]

/-- A matching implicit key is selected exactly when at least one paired
modifier has a different stored value. -/
theorem requested (explicit : Option Animation) (x y : Entry) :
    (transaction explicit x y).request.isSome = true ↔
      explicit.isSome = true ∨ ∃ p ∈ slots x y, p.1.value ≠ p.2.value := by
  simp [transaction,implicitRequest,List.isSome_find?,List.any_eq_true]
  grind

/-- The nearest changed modifier wins, skipping unchanged inner modifiers. -/
theorem implicit_iff (x y : Entry) (a : Animation) :
    implicitRequest x y = some a ↔
      ∃ p pre post, slots x y = pre ++ p :: post ∧ p.1.value ≠ p.2.value ∧
        (∀ q ∈ pre, q.1.value = q.2.value) ∧ p.2.animation = a := by
  simp only [implicitRequest,Option.map_eq_some_iff,List.find?_eq_some_iff_append]
  simp
  grind

/-! ## The size of a snapshot (Plan.md §4.1 S-6, review/PLAN.md §7c) -/

private theorem collect_size (session : Lifecycle.Session μ) (input : ControlInput) (t : LaidOut μ lim)
    (ps : List Scope) (a b : Snapshot) (h : collect session input t ps a = .ok b) :
    b.reversed.length = a.reversed.length + Nested.nodes t := by
  induction t using Nested.induct generalizing ps a b with | step t ih =>
  rw [collect] at h
  simp only [bind,Except.bind] at h
  split at h <;> try contradiction
  rename_i x _
  split at h <;> try contradiction
  rename_i next pushed
  have one : next.reversed.length = a.reversed.length + 1 := by
    unfold push at pushed
    dsimp only at pushed
    split at pushed <;> cases pushed
    rfl
  have all (cs : List {c // c ∈ t.children}) (acc : Snapshot)
      (ok : cs.foldlM (fun acc child => collect session input child.val (x.scope :: ps) acc) acc = .ok b) :
      b.reversed.length = acc.reversed.length + (cs.map fun c => Nested.nodes c.val).sum := by
    induction cs generalizing acc with
    | nil => cases ok; rfl
    | cons c cs more =>
      rw [List.foldlM_cons] at ok
      simp only [bind,Except.bind] at ok
      split at ok <;> try contradiction
      rename_i mid step
      have := ih c.val (Array.mem_toList_iff.mpr c.property) _ _ _ step
      have := more mid ok
      rw [List.map_cons,List.sum_cons]
      omega
  have rest := all _ _ h
  have kids : (t.children.attach.toList.map fun c => Nested.nodes c.val) =
      (Nested.kids t).map Nested.nodes := by simp [Nested.kids]
  rw [kids] at rest
  rw [Nested.nodes_eq]
  omega

/-- A snapshot has one entry for each view of the layout. -/
theorem snapshot_size {session : Lifecycle.Session μ} {input : ControlInput} {root : LaidOut μ lim}
    {s : Snapshot} (h : snapshot session root input = .ok s) : s.entries.length = Nested.nodes root := by
  rw [Snapshot.entries,List.length_reverse,collect_size _ _ _ _ _ _ h]
  exact Nat.zero_add _

/-- At most one transaction for each view of the current layout. -/
theorem compute_size (old current : Snapshot) (explicit : Option Animation) :
    (compute old current explicit).length ≤ current.entries.length := List.length_filterMap_le ..

private theorem collect_cover (g : String → String) {a b : Lifecycle.Session μ} (same : a.Same b)
    (input : ControlInput) (t : LaidOut μ lim) (parents : List Scope) (s : Snapshot) :
    collect a input (t.cover g) parents s = collect b input t parents s := by
  induction t using Nested.induct generalizing parents s with | step t ih =>
  have here : read a input (t.cover g) parents = read b input t parents := by
    simp only [read,attributes,LaidOut.cover_source,LaidOut.cover_id,LaidOut.cover_style,LaidOut.cover_env,
      LaidOut.cover_frame,LaidOut.cover_textOrigin,Retained.cover_kind,Retained.cover_props,same.owner]
  have walk (session : Lifecycle.Session μ) (t : LaidOut μ lim) (parents : List Scope) (s : Snapshot) :
      collect session input t parents s = (do
        let x ← read session input t parents
        let s ← push s x
        t.children.toList.foldlM (fun acc child => collect session input child (x.scope :: parents) acc) s) := by
    rw [collect]
    have plain : t.children.toList = t.children.attach.toList.map Subtype.val := by simp
    simp only [plain,List.foldlM_map]
  rw [walk,walk b,here]
  refine congrArg _ (funext fun x => congrArg _ (funext fun s => ?_))
  rw [LaidOut.cover_children,Array.toList_map,List.foldlM_map]
  have kids : ∀ c ∈ t.children.toList, ∀ s, collect a input (c.cover g) (x.scope :: parents) s =
      collect b input c (x.scope :: parents) s := fun c m s => ih c m _ s
  revert kids s
  generalize t.children.toList = cs
  intro s kids
  induction cs generalizing s with
  | nil => rfl
  | cons c cs rest =>
    rw [List.foldlM_cons,List.foldlM_cons,kids c (.head _)]
    exact congrArg _ (funext fun s => rest s fun c m => kids c (.tail _ m))

/-- The record with which the next picture is compared does not depend on a private text. -/
theorem snapshot_cover (g : String → String) {a b : Lifecycle.Session μ} (same : a.Same b)
    (root : LaidOut μ lim) (input : ControlInput) :
    snapshot a (root.cover g) input = snapshot b root input := collect_cover g same input root [] empty

end LeanGtk.Transactions
