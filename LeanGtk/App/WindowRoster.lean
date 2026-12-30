import LeanGtk.App.Program
import Std.Data.HashMap.Lemmas

/-!
# Window lifetimes and per-publication programs (Plan.md §3.3, §4.6 H-5, §4.7 V-2/V-5)

After one input's complete update, validate the whole scene once, then reconcile.
Drain removed windows in old order and publish live windows in declaration order.
Each window's focus, retained nodes, queues and host state travel together under
its full owner. The roster retains neither application models nor views.
-/

namespace LeanGtk.WindowRoster

variable {σ μ ε ρ α : Type}

/-- One lifetime. Siblings opened together share a generation, never a key. -/
structure Owner where
  key : WindowKey
  birth : Nat
  deriving DecidableEq, Hashable, Repr

/-- Durable metadata. Closed keys are suppressed only while continuously declared. -/
structure State where
  private mk ::
  generation : Nat
  order : List WindowKey
  private births : Std.HashMap WindowKey Nat
  private suppressed : Std.HashSet WindowKey
  -- Only open windows have an entry.
  private indexed : ∀ k : WindowKey, births[k]?.isSome = true → k ∈ order

/-- Start a new application. Never reset the generation when closing the last window. -/
def empty : State := ⟨0,[],∅,∅,fun k h => by simp at h⟩

/-- One window that is open from the start, for a driver that has no other. -/
def sole (key : WindowKey := .main) : State :=
  ⟨1,[key],(∅ : Std.HashMap WindowKey Nat).insert key 1,∅,fun k h => by
    rw [Std.HashMap.getElem?_insert] at h
    split at h
    · rename_i eq; simp [beq_iff_eq.mp eq]
    · simp at h⟩

/-- Resolve a key for newly arriving input. Queued work keeps its original owner. -/
def State.owner? (s : State) (k : WindowKey) : Option Owner :=
  s.births[k]?.map fun n => ⟨k,min n s.generation⟩

/-- All live owners in declaration order. -/
def State.owners (s : State) : List Owner := s.order.filterMap s.owner?

/-- Gate both delivery and state reuse on the entire lifetime. -/
def State.live (s : State) (o : Owner) : Bool := s.owner? o.key == some o

/-- Exactly this window is open. -/
theorem sole_live (key : WindowKey) (o : Owner) : (sole key).live o = true ↔ o = ⟨key,1⟩ := by
  obtain ⟨k,birth⟩ := o
  simp only [State.live,State.owner?,sole,Std.HashMap.getElem?_insert,beq_iff_eq]
  by_cases h : key = k
  · subst h; simp [eq_comm]
  · simp [h,Ne.symm h]

/-- Every open window is in the list. -/
theorem State.live_mem {s : State} {o : Owner} (h : s.live o = true) : o ∈ s.owners := by
  have found : s.owner? o.key = some o := beq_iff_eq.mp h
  refine List.mem_filterMap.mpr ⟨o.key,s.indexed _ ?_,found⟩
  unfold State.owner? at found
  obtain ⟨_,eq,_⟩ := Option.map_eq_some_iff.mp found
  rw [eq]; rfl

/-- A delayed focus request or result may cross a reorder but never a close. -/
def State.deliver (s : State) (o : Owner) (value : α) : Option α :=
  if s.live o then some value else none

/-- Accept closes only after runtime policy has resolved close requests.
Explicit reopening is optional. A simultaneous accepted close has priority. -/
structure Changes where
  close : List Owner := []
  reopen : List WindowKey := []

/-- A live owner paired with its current options, title and message-producing view. -/
structure Slot (μ : Type) where
  owner : Owner
  window : WindowSpec μ

/-- Ephemeral reconciliation result. Only `state` belongs to the durable roster. -/
structure Delta (μ : Type) where
  state : State
  slots : List (Slot μ)
  added : List Owner
  removed : List Owner

private def fresh (s : State) (k : WindowKey) : Nat :=
  ((s.owner? k).map Owner.birth).getD (s.generation+1)

private def active (s : State) (ws : WindowSet μ) (changes : Changes) : List WindowKey :=
  let closed := Std.HashSet.ofList ((changes.close.filter s.live).map Owner.key)
  let reopen := Std.HashSet.ofList changes.reopen
  (ws.windows.map WindowSpec.key).filter fun k =>
    !closed.contains k && (!s.suppressed.contains k || reopen.contains k)

/-- Preserve surviving lifetimes even if the primary changes. Build the next
indices from scratch so an omitted key loses all history except the clock.
Hash tables are used only for lookup. -/
def advance (s : State) (ws : WindowSet μ) (changes : Changes := {}) : State :=
  let keys := active s ws changes
  let births := Std.HashMap.ofList (keys.map fun k => (k,fresh s k))
  let suppressed := Std.HashSet.ofList ((ws.windows.map WindowSpec.key).filter
    fun k => !births.contains k)
  ⟨s.generation+1,keys,births,suppressed,fun k found => by
    simpa [births,Function.comp_def] using found⟩

/-- Reconcile only a successfully checked declaration. Transfer per-window
resources by owner, and shut down the removed owners even on last close. -/
def reconcile (s : State) (ws : WindowSet μ) (changes : Changes := {}) : Delta μ :=
  let next := advance s ws changes
  let slots := ws.windows.filterMap fun w =>
    (next.owner? w.key).map fun o => Slot.mk o w
  ⟨next,slots,next.owners.filter (!s.live ·),s.owners.filter (!next.live ·)⟩

/-- Transfer independent focus, lifecycle and host state in declaration order.
A newly created slot receives `none` even when a stale entry has the same key.
The caller handles `removed` first so outstanding work is cancelled in order. -/
def Delta.attach (d : Delta μ) (previous : Std.HashMap Owner α) :
    List (Slot μ × Option α) :=
  d.slots.map fun slot => (slot,previous[slot.owner]?)

/-- Atomic scene validation, including siblings and the post-update primary.
On error keep the committed roster unchanged and report the diagnostic. -/
def prepare (s : State) (p : Program σ μ ε ρ) (model : σ) (changes : Changes := {})
    (lim : Limits := .default) (scale : Scale := .one) : Result (Delta μ) := do
  return reconcile s (← p.windows model lim scale) changes

/-- Select the current declaration after a message. Missing means close the
window. Validation errors are distinct and prevent publication. -/
def State.select (s : State) (o : Owner) (p : Program σ μ ε ρ) (model : σ)
    (lim : Limits := .default) (scale : Scale := .one) : Result (Option (WindowSpec μ)) := do
  if !s.live o then return none
  return (← p.windows model lim scale).lookup o.key

private def single (key : WindowKey) : Option (WindowSpec μ) → Scene μ
  | some w => {toWindowSpec := w}
  | none => {key,title := "",content := (pure ⟨⟩ : ViewM μ PUnit)}

/-- Project a shared program for **one** publication of a live owner.
Call `prepare` on the final model first and publish only its live slots.
Use the shared init and commands just once across all windows. The scene
function reselects by key on its argument, falling back to an inert empty
window if the declaration disappears or fails validation. Never cache this
program across reconciliations, as a new birth requires a new projection. -/
def State.project? (s : State) (o : Owner) (p : Program σ μ ε ρ)
    (lim : Limits := .default) (scale : Scale := .one) : Option (Program σ μ ε ρ) :=
  let scene := fun m => single o.key ((s.select o p m lim scale).toOption.join)
  s.deliver o {p with scene}

/-- No list of a reconciliation is longer than the declaration, or, for the closed windows, than the roster
of before. -/
theorem reconcile_count (s : State) (ws : WindowSet μ) (c : Changes) :
    let d := reconcile s ws c
    d.state.order.length ≤ ws.windows.length ∧ d.slots.length ≤ ws.windows.length ∧
      d.added.length ≤ ws.windows.length ∧ d.removed.length ≤ s.order.length := by
  have order : (advance s ws c).order.length ≤ ws.windows.length :=
    Nat.le_trans (List.length_filter_le _ _) (by simp)
  exact ⟨order,List.length_filterMap_le _ _,
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans (List.length_filterMap_le _ _) order),
    Nat.le_trans (List.length_filter_le _ _) (List.length_filterMap_le _ _)⟩

/-- Neither reordering nor filtering can give an active key two slots. -/
theorem advance_unique (s : State) (ws : WindowSet μ) (c : Changes) :
    (advance s ws c).order.Nodup :=
  ws.unique.filter _

/-- The index installed for publication returns exactly the previous birth
for a survivor and a fresh generation for every newly live key. -/
theorem advance_owner (s : State) (ws : WindowSet μ) (c : Changes) (k : WindowKey) :
    (advance s ws c).owner? k =
    if k ∈ (advance s ws c).order then
      some ⟨k,((s.owner? k).map Owner.birth).getD (s.generation+1)⟩ else none := by
  let keys := (advance s ws c).order
  let f := fun j => (j,fresh s j)
  change (Std.HashMap.ofList (keys.map f))[k]?.map (fun b => Owner.mk k (min b (s.generation+1))) =
    if k ∈ keys then some ⟨k,fresh s k⟩ else none
  split
  next hk =>
    have hd : (keys.map f).Pairwise (fun a b => (a.1 == b.1) = false) := by
      simpa [List.pairwise_map,f,List.Nodup,keys] using advance_unique s ws c
    have hit : (Std.HashMap.ofList (keys.map f))[k]? = some (fresh s k) :=
      Std.HashMap.getElem?_ofList_of_mem (by simp : (k == k) = true) hd
        (List.mem_map_of_mem (f := f) hk)
    have bound : fresh s k ≤ s.generation+1 := by
      unfold fresh State.owner?
      cases s.births[k]? <;> simp <;> omega
    rw [hit,Option.map_some,Nat.min_eq_left bound]
  next hk =>
    have miss : (Std.HashMap.ofList (keys.map f))[k]? = none :=
      Std.HashMap.getElem?_ofList_of_contains_eq_false (by simp [List.map_map,f,hk,Function.comp_def])
    rw [miss,Option.map_none]

/-- Reconciliation includes a slot for every live generation, including
a survivor whose position in the declaration has changed. -/
theorem advance_live_slot (s : State) (ws : WindowSet μ) (changes : Changes) (o : Owner)
    (live : (reconcile s ws changes).state.live o) :
    ∃ slot ∈ (reconcile s ws changes).slots, slot.owner = o := by
  have found : (advance s ws changes).owner? o.key = some o := beq_iff_eq.mp live
  have activeKey : o.key ∈ (advance s ws changes).order := by
    rw [advance_owner] at found
    split at found <;> first | assumption | contradiction
  have key : o.key ∈ ws.windows.map WindowSpec.key := (List.mem_filter.mp activeKey).1
  obtain ⟨w,mem,eq⟩ := List.mem_map.mp key
  refine ⟨⟨o,w⟩,List.mem_filterMap.mpr ⟨w,mem,?_⟩,rfl⟩
  rw [eq,found]
  rfl

/-- An accepted close retires the current owner even if the same declaration
is present and an explicit reopen was submitted in the same batch. -/
theorem advance_close (s : State) (ws : WindowSet μ) (c : Changes) (o : Owner)
    (live : s.live o) (closing : o ∈ c.close) :
    (advance s ws c).owner? o.key = none := by
  rw [advance_owner]
  simp [advance,active]
  exact fun _ _ _ no => False.elim (no o closing live rfl)

/-- A delayed delivery after retirement cannot reach a replacement with the
same key. This holds for any subsequent generation in which the key is absent. -/
theorem advance_stale (s : State) (ws : WindowSet μ) (c : Changes) (o : Owner)
    (gone : s.owner? o.key = none) (old : o.birth ≤ s.generation) (x : α) :
    (advance s ws c).deliver o x = none := by
  have h : (Owner.mk o.key (s.generation+1)) ≠ o := by
    intro eq
    have := congrArg Owner.birth eq
    simp only at this
    omega
  simp [State.deliver,State.live,advance_owner,gone,h]

/-- **Each declared window is open or was closed**: the roster knows which ones it left out. -/
def State.Accounts (s : State) (ws : WindowSet μ) : Prop :=
  ∀ w ∈ ws.windows, (s.owner? w.key).isSome = true ∨ s.suppressed.contains w.key = true

/-- So it is after each declaration. -/
theorem advance_accounts (s : State) (ws : WindowSet μ) (c : Changes) : (advance s ws c).Accounts ws := by
  intro w mem
  cases found : (advance s ws c).births.contains w.key with
  | true =>
    left
    unfold State.owner?
    rw [Option.isSome_map,← Std.HashMap.contains_eq_isSome_getElem?]
    exact found
  | false =>
    right
    change (Std.HashSet.ofList _).contains w.key = true
    rw [Std.HashSet.contains_ofList]
    refine List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨List.mem_map_of_mem mem,?_⟩)
    change (!(advance s ws c).births.contains w.key) = true
    rw [found]; rfl

/-- If all windows close and none is opened again, no window is left. -/
theorem State.Accounts.closes {s : State} {ws : WindowSet μ} (h : s.Accounts ws) {c : Changes}
    (all : ∀ o ∈ s.owners, o ∈ c.close) (none_ : c.reopen = []) (o : Owner) : (advance s ws c).live o = false := by
  cases live : (advance s ws c).live o with
  | false => rfl
  | true =>
    exfalso
    have found : (advance s ws c).owner? o.key = some o := beq_iff_eq.mp live
    have mem : o.key ∈ active s ws c := by
      rw [advance_owner] at found
      split at found
      · assumption
      · cases found
    obtain ⟨declared,rest⟩ := List.mem_filter.mp mem
    obtain ⟨w,here,key⟩ := List.mem_map.mp declared
    simp only [none_,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true] at rest
    rcases h w here with open_ | shut
    · obtain ⟨q,owner⟩ := Option.isSome_iff_exists.mp open_
      have own : q.key = w.key := by
        unfold State.owner? at owner
        obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp owner
        exact congrArg Owner.key eq.symm
      have live : s.live q = true := by unfold State.live; rw [own,owner]; simp
      have gone := rest.1
      rw [Std.HashSet.contains_ofList] at gone
      refine absurd (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨all q (s.live_mem live),live⟩,own.trans key⟩)) ?_
      rw [gone]; exact Bool.false_ne_true
    · rw [key] at shut
      rcases rest.2 with no | no
      · rw [shut] at no; cases no
      · simp at no

/-- Without a request to open a window again, each window that is open afterwards was open before. -/
theorem State.Accounts.before {s : State} {ws : WindowSet μ} (h : s.Accounts ws) {c : Changes} (none_ : c.reopen = []) {o : Owner}
    (live : (advance s ws c).live o = true) : s.live o = true := by
  have found : (advance s ws c).owner? o.key = some o := beq_iff_eq.mp live
  rw [advance_owner] at found
  split at found <;> try contradiction
  rename_i mem
  obtain ⟨declared,rest⟩ := List.mem_filter.mp mem
  obtain ⟨w,here,key⟩ := List.mem_map.mp declared
  simp only [none_,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true] at rest
  rcases h w here with open_ | shut
  · obtain ⟨q,owner⟩ := Option.isSome_iff_exists.mp open_
    have own : q.key = w.key := by
      unfold State.owner? at owner
      obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp owner
      exact congrArg Owner.key eq.symm
    rw [← key,owner,Option.map_some,Option.getD_some,← own] at found
    cases Option.some.inj found
    unfold State.live
    rw [key] at owner
    exact beq_iff_eq.mpr owner
  · rw [key] at shut
    rcases rest.2 with no | no
    · rw [shut] at no; cases no
    · simp at no

/-- Even when invoked with a later model, the projected scene cannot substitute
another window if the requested window has disappeared. -/
theorem project_missing (s : State) (o : Owner) (p q : Program σ μ ε ρ)
    (lim : Limits) (scale : Scale) (m : σ)
    (projected : s.project? o p lim scale = some q)
    (gone : s.select o p m lim scale = .ok none) :
    (q.scene m).key = o.key ∧ (q.scene m).title = "" ∧
      (q.scene m).content.nodes = #[] ∧ (q.scene m).additional = #[] := by
  unfold State.project? State.deliver at projected
  split at projected <;> simp at projected
  subst q
  simp only [gone]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Every live address is bounded by the application clock. -/
theorem State.live_birth (s : State) (o : Owner) (h : s.live o) :
    o.birth ≤ s.generation := by
  simp only [State.live,beq_iff_eq,State.owner?] at h
  obtain ⟨n,_,he⟩ := Option.map_eq_some_iff.mp h
  have eq := congrArg Owner.birth he
  simp only at eq
  omega

/-- Non-revival is inductive. Once a previously issued owner is no longer
live, the next reconcile also refuses it, even if a replacement survives. -/
theorem advance_retired (s : State) (ws : WindowSet μ) (c : Changes) (o : Owner)
    (dead : s.live o = false) (old : o.birth ≤ s.generation) :
    (advance s ws c).live o = false ∧ o.birth ≤ (advance s ws c).generation := by
  refine ⟨?_,Nat.le_succ_of_le old⟩
  simp only [State.live,advance_owner,beq_eq_false_iff_ne] at *
  cases h : s.owner? o.key with
  | none =>
    split
    · intro he
      have eq := congrArg (Option.map Owner.birth) he
      simp at eq
      omega
    · simp
  | some x =>
    have key : x.key = o.key := by
      unfold State.owner? at h
      obtain ⟨_,_,he⟩ := Option.map_eq_some_iff.mp h
      exact (congrArg Owner.key he).symm
    split
    · rw [h] at dead
      simpa [← key] using dead
    · simp

/-- A successful post-update selection supplies the exact window with
no siblings. Update, subscription and response channels remain shared. -/
theorem project_selected (s : State) (o : Owner) (p q : Program σ μ ε ρ)
    (lim : Limits) (scale : Scale) (m : σ) (w : WindowSpec μ)
    (projected : s.project? o p lim scale = some q)
    (selected : s.select o p m lim scale = .ok (some w)) :
    (q.scene m).toWindowSpec = w ∧ (q.scene m).additional = #[] ∧
      q.init = p.init ∧ q.update = p.update ∧ q.subscriptions = p.subscriptions ∧
      q.onEffect = p.onEffect := by
  unfold State.project? State.deliver at projected
  split at projected <;> simp at projected
  subst q
  simp only [selected]
  exact ⟨rfl,rfl,trivial,trivial,trivial,trivial⟩

/-- Which windows are open next depends on the keys of the declaration alone, not on titles, options or views. -/
theorem advance_keys {ν : Type} (s : State) {ws : WindowSet μ} {vs : WindowSet ν} (c : Changes)
    (keys : ws.windows.map WindowSpec.key = vs.windows.map WindowSpec.key) : advance s ws c = advance s vs c := by
  have act : active s ws c = active s vs c := by unfold active; rw [keys]
  unfold advance
  simp only [act,keys]

end LeanGtk.WindowRoster
