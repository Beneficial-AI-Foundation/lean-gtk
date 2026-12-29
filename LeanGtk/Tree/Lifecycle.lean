import LeanGtk.Tree.Retained
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

/-!
# Window lifetimes (Plan.md §4.7 V-2, §5.3, §5.7)

Advance one window session with every committed retained tree, including
`none` on close. Deliver departures before arrivals, in declaration order
within each group. A task holds the identity and birth frame of its owner,
so a later appearance at the same address cannot accept the old response.
-/

namespace LeanGtk.Lifecycle

variable {μ : Type}

private def partHash : IdPart → UInt64
  | .position i => hash i
  | .key (.int n) => mixHash 1 (hash n)
  | .key (.string s) => mixHash 2 (hash s)
  | .key v => hash v.toText

local instance : Hashable NodeId :=
  ⟨fun id => id.path.reversed.foldl (fun h k => mixHash h (partHash k)) (hash id.stateTag)⟩

private def unique (seen : Std.HashSet NodeId) (acc : List NodeId) :
    List NodeId → List NodeId
  | [] => acc.reverse
  | i :: rest =>
    if i ∈ seen then unique seen acc rest else unique (seen.insert i) (i :: acc) rest

private theorem unique_spec (xs acc : List NodeId) (s : Std.HashSet NodeId)
    (hn : acc.Nodup) (hs : ∀ i, i ∈ s ↔ i ∈ acc) :
    (unique s acc xs).Nodup ∧ ∀ i, i ∈ unique s acc xs ↔ i ∈ acc ∨ i ∈ xs := by
  induction xs generalizing acc s with
  | nil => simp [unique]; exact (List.reverse_perm acc).nodup_iff.mpr hn
  | cons i xs ih =>
    rw [unique]
    split
    · have h := ih acc s hn hs
      simp only [List.mem_cons]
      grind
    · have h := ih (i :: acc) (s.insert i) (by simp_all) (by simp [hs]; grind)
      simp only [List.mem_cons] at *
      grind

/-- Stable iteration order and a lookup table for handler dispatch. -/
structure Roster (μ : Type) where
  ids : List NodeId
  callbacks : Std.HashMap NodeId (Handlers μ)
  distinct : ids.Nodup
  indexed : ∀ i, i ∈ callbacks ↔ i ∈ ids

/-- Preorder collection, including identities with no lifecycle handler. -/
def gather (r : Retained μ) (a : Array (NodeId × Handlers μ)) :
    Array (NodeId × Handlers μ) :=
  r.children.attach.foldl (fun out c => gather c.val out) (a.push (r.id,r.handlers))
termination_by sizeOf r
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases r
  simp at h ⊢
  omega

/-- Collapse even malformed duplicate identities to one lifetime per identity.
First occurrence determines order, last occurrence supplies handlers. -/
def roster (tree : Option (Retained μ)) : Roster μ :=
  let rows := match tree with
    | none => []
    | some t => (gather t #[]).toList
  let ids := rows.map Prod.fst
  have h := unique_spec ids [] ∅ (by simp) (by simp)
  ⟨unique ∅ [] ids,Std.HashMap.ofList rows,h.1,by
    intro i
    rw [Std.HashMap.mem_ofList,h.2]
    simp [ids]⟩

private theorem gather_grows (r : Retained μ) (a : Array (NodeId × Handlers μ)) (x)
    (h : x ∈ a) : x ∈ gather r a := by
  rw [gather,← Array.foldl_toList]
  have start : x ∈ a.push (r.id,r.handlers) := by simp [h]
  revert start
  generalize a.push (r.id,r.handlers) = b
  generalize r.children.attach.toList = cs
  intro start
  induction cs generalizing b with
  | nil => exact start
  | cons c cs ih => exact ih _ (gather_grows c.val b x start)
termination_by sizeOf r
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases r
  simp at h ⊢
  omega

/-- The root of a tree is registered. -/
theorem root_registered (t : Retained μ) : t.id ∈ (roster (some t)).ids := by
  have grows (r : Retained μ) (a : Array (NodeId × Handlers μ)) (x) (h : x ∈ a) : x ∈ gather r a :=
    gather_grows r a x h
  have first : (t.id,t.handlers) ∈ gather t #[] := by
    rw [gather,← Array.foldl_toList]
    generalize t.children.attach.toList = cs
    have start : (t.id,t.handlers) ∈ (#[] : Array (NodeId × Handlers μ)).push (t.id,t.handlers) := by simp
    revert start
    generalize (#[] : Array (NodeId × Handlers μ)).push (t.id,t.handlers) = a
    intro start
    induction cs generalizing a with
    | nil => exact start
    | cons c cs ih => exact ih _ (grows _ _ _ start)
  apply (Roster.indexed _ _).mp
  simp only [roster,Std.HashMap.mem_ofList]
  simp only [List.contains_iff_mem,List.mem_map]
  exact ⟨_,by simpa using first,rfl⟩

/-- Liveness is independent of handler presence. -/
def alive (s : Roster μ) (i : NodeId) : Bool := s.callbacks.contains i

/-- The order list enumerates exactly the live owners. -/
@[simp] theorem alive_iff (s : Roster μ) (i : NodeId) : alive s i = true ↔ i ∈ s.ids := by
  simp [alive,s.indexed]

/-- Entry and exit of an identity. -/
inductive Change where
  | appear
  | disappear
  deriving DecidableEq, Repr

/-- An event exists even if there is no application message to enqueue. -/
structure Event (μ : Type) where
  id : NodeId
  change : Change
  message : Option μ
  deriving Repr

/-- Project a lifecycle handler from the tree that owns it. -/
def event (s : Roster μ) (c : Change) (i : NodeId) : Event μ :=
  ⟨i,c,s.callbacks[i]?.bind fun h => match c with
    | .appear => h.onAppear
    | .disappear => h.onDisappear⟩

/-- Differences use the old callback on exit and the new callback on entry. -/
def events (a b : Roster μ) : List (Event μ) :=
  ((a.ids.filter fun i => !alive b i).map (event a .disappear)) ++
  ((b.ids.filter fun i => !alive a i).map (event b .appear))

/-- Restrict a dispatch batch to one identity. -/
def forId (i : NodeId) (es : List (Event μ)) := es.filter (fun e => e.id == i)

/-- A lifetime is local to one window session. -/
structure Owner where
  id : NodeId
  birth : Nat
  deriving DecidableEq, Repr

/-- Pair a host task id with the lifetime that started it. -/
structure Ticket where
  taskId : Nat
  owner : Owner
  deriving DecidableEq, Repr

/-- Current owners, release handlers, and a monotone frame counter. -/
structure Session (μ : Type) where
  current : Roster μ
  frame : Nat
  births : Std.HashMap NodeId Nat

/-- Start a window without live identities. -/
def empty : Session μ := ⟨roster none,0,∅⟩

/-- Read a birth frame, bounded by the last committed frame. -/
def birth (s : Session μ) (i : NodeId) : Nat := min s.frame (s.births[i]?.getD s.frame)

/-- Resolve a task owner at launch or delivery. -/
def owner? (s : Session μ) (i : NodeId) : Option Owner :=
  if alive s.current i then some ⟨i,birth s i⟩ else none

/-- Preserve existing lifetimes and issue a fresh generation on each appearance. -/
def advance (s : Session μ) (b : Roster μ) : Session μ :=
  ⟨b,s.frame+1,Std.HashMap.ofList (b.ids.map fun i =>
    (i,if alive s.current i then birth s i else s.frame+1))⟩

/-- Commit one update. Pass `none` to end all lifetimes on window close. -/
def step (s : Session μ) (tree : Option (Retained μ)) : Session μ × List (Event μ) :=
  let b := roster tree
  (advance s b,events s.current b)

/-- Check the ticket at delivery time, including for already queued results. -/
def deliver (s : Session μ) (t : Ticket) (msg : μ) : Option μ :=
  if owner? s t.owner.id = some t.owner then some msg else none

private theorem one (xs : List NodeId) (hn : xs.Nodup) (i : NodeId) (p : NodeId → Bool) :
    (xs.filter p).filter (fun j => j == i) =
      if i ∈ xs ∧ p i then [i] else [] := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    rw [List.nodup_cons] at hn
    by_cases h : j = i
    · subst j
      cases hp : p i <;> simp [hp,ih hn.2,hn.1]
    · cases hp : p j <;> simp [hp,ih hn.2,h,Ne.symm h]

/-- Projecting a batch to one identity yields the singleton transition or no event. -/
theorem events_one (a b : Roster μ) (i : NodeId) :
    forId i (events a b) =
      if alive a i then
        if alive b i then [] else [event a .disappear i]
      else if alive b i then [event b .appear i] else [] := by
  rw [forId,events,List.filter_append,List.filter_map,List.filter_map]
  change (((a.ids.filter _).filter (fun j => j == i)).map _) ++
      (((b.ids.filter _).filter (fun j => j == i)).map _) = _
  rw [one a.ids a.distinct,one b.ids b.distinct]
  simp only [← alive_iff]
  cases alive a i <;> cases alive b i <;> simp

/-- Generation assignment in the actual owner index, at every live identity. -/
theorem birth_advance (s : Session μ) (b : Roster μ) (i : NodeId) (h : alive b i) :
    birth (advance s b) i = if alive s.current i then birth s i else s.frame+1 := by
  let f := fun j => (j,if alive s.current j then birth s j else s.frame+1)
  have hd : (b.ids.map f).Pairwise (fun a b => (a.1 == b.1) = false) := by
    simpa [List.pairwise_map,f,List.Nodup] using b.distinct
  have hm := List.mem_map_of_mem (f := f) ((alive_iff b i).mp h)
  have hg : (Std.HashMap.ofList (b.ids.map f))[i]? = some (f i).2 :=
    Std.HashMap.getElem?_ofList_of_mem (by simp : (i == i) = true) hd hm
  change min (s.frame+1) ((Std.HashMap.ofList (b.ids.map f))[i]?.getD (s.frame+1)) = _
  rw [hg]
  simp only [Option.getD_some,f]
  split
  · unfold birth; omega
  · omega

/-- Alternating lifecycle traces with prescribed initial and final liveness.
The indices encode which transition may occur next. -/
inductive Alternates : Bool → List Change → Bool → Prop where
  | nil (b) : Alternates b [] b
  | enter {xs b} : Alternates true xs b → Alternates false (.appear :: xs) b
  | leave {xs b} : Alternates false xs b → Alternates true (.disappear :: xs) b

/-- Project successive actual batches to their changes for one identity. -/
def history (i : NodeId) (a : Roster μ) : List (Roster μ) → List Change
  | [] => []
  | b :: rest => (forId i (events a b)).map Event.change ++ history i b rest

/-- Per-identity lifecycle events alternate across any sequence of committed trees. -/
theorem history_alternates (i : NodeId) (a : Roster μ) (bs : List (Roster μ)) :
    Alternates (alive a i) (history i a bs) (alive (bs.getLast?.getD a) i) := by
  induction bs generalizing a with
  | nil => exact .nil _
  | cons b bs ih =>
    have h := ih b
    have hl : (b :: bs).getLast?.getD a = bs.getLast?.getD b := by
      rw [List.getLast?_cons]; rfl
    rw [hl,history,events_one]
    cases ha : alive a i <;> cases hb : alive b i <;> rw [hb] at h <;>
      simp only [Bool.false_eq_true,↓reduceIte,List.map_cons,List.map_nil,
        List.nil_append,List.cons_append,event] <;>
      first | exact h | exact .enter h | exact .leave h

/-- A task owner always belongs to the current or an earlier frame. -/
theorem owner_bound (s : Session μ) (o : Owner) (h : owner? s o.id = some o) :
    o.birth ≤ s.frame := by
  unfold owner? at h
  split at h
  · have he := congrArg Owner.birth (Option.some.inj h)
    rw [← he]
    exact Nat.min_le_left _ _
  · contradiction

/-- A removed lifetime stays invalid even across arbitrary later reappearances. -/
theorem invalid_forever (s : Session μ) (o : Owner)
    (h : owner? s o.id ≠ some o) (ht : o.birth ≤ s.frame) (bs : List (Roster μ)) :
    owner? (bs.foldl advance s) o.id ≠ some o := by
  induction bs generalizing s with
  | nil => exact h
  | cons b bs ih =>
    rw [List.foldl_cons]
    apply ih
    · change (if alive b o.id then some ⟨o.id,birth (advance s b) o.id⟩ else none) ≠ some o
      split
      next hb =>
        rw [birth_advance s b _ hb]
        split
        next ha => simpa [owner?,ha] using h
        · intro he
          have heq : s.frame+1 = o.birth := congrArg Owner.birth (Option.some.inj he)
          omega
      · simp
    · exact Nat.le.step ht

end LeanGtk.Lifecycle
