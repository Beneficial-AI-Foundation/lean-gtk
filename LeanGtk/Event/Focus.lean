import LeanGtk.A11y.Tree
import LeanGtk.Tree.Lifecycle

/-! # Window focus and keyboard traversal (Plan.md §4.6 H-5)

A scope is a preorder snapshot of a subtree. Rebuild on presentation changes and
repair the window's single owner before dispatch. A subtree carries inherited
visibility and enablement from layout, including clips above the scope root.
-/

namespace LeanGtk.Focus

variable {μ : Type} {lim : Limits}

/-- A window has either one focus owner or none. -/
abbrev State := Option NodeId

/-- The properties that affect eligibility at one presented identity. -/
structure Entry where
  id : NodeId
  visible : Bool
  enabled : Bool
  focusable : Bool

/-- Include an entry only when all three independent conditions hold. -/
def Entry.eligible (e : Entry) : Bool := e.visible && e.enabled && e.focusable

/-- Built-in controls and nodes with activation or edit handlers support focus. -/
def defaultFocusable (r : Retained μ) : Bool :=
  ({} : A11y.Policy μ).focusable r

/-- Accessibility and keyboard traversal start from the same document order. -/
def nodes (t : LaidOut μ lim) : List (LaidOut μ lim) := A11y.nodes t

private def entry (accept : Retained μ → Bool) (t : LaidOut μ lim) : Entry :=
  ⟨t.id, !t.style.hidden && !decide t.visibleFrame.IsEmpty,
    !t.style.disabled, accept t.source⟩

-- Input is reverse preorder. Even a malformed duplicate identity gets one stop.
private def unique (acc : List NodeId) : List NodeId → List NodeId
  | [] => acc
  | i :: rest => unique (if i ∈ acc then acc else i :: acc) rest

private theorem unique_spec (xs acc : List NodeId) (ha : acc.Nodup) :
    (unique acc xs).Nodup ∧ ∀ i, i ∈ unique acc xs ↔ i ∈ acc ∨ i ∈ xs := by
  induction xs generalizing acc with
  | nil => simp [unique, ha]
  | cons x xs ih =>
    rw [unique]
    split
    · have h := ih acc ha
      exact ⟨h.1, fun i => by rw [h.2, List.mem_cons]; grind⟩
    · have h := ih (x :: acc) (List.nodup_cons.mpr ⟨by assumption, ha⟩)
      exact ⟨h.1, fun i => by rw [h.2, List.mem_cons, List.mem_cons]; grind⟩

attribute [local instance] Lifecycle.instHashableNodeId

-- The same pass with a table beside the accumulator. Lookup only, never iterated.
private def uniqueIn (seen : Std.HashSet NodeId) (acc : List NodeId) : List NodeId → List NodeId
  | [] => acc
  | i :: rest =>
    if i ∈ seen then uniqueIn seen acc rest else uniqueIn (seen.insert i) (i :: acc) rest

private def uniqueFast (acc xs : List NodeId) : List NodeId := uniqueIn (.ofList acc) acc xs

-- `unique` compares each stop with all others, which is quadratic in the controls of a window.
@[csimp] private theorem unique_eq_fast : @unique = @uniqueFast := by
  have aux (xs acc : List NodeId) (seen : Std.HashSet NodeId) (h : ∀ i, i ∈ seen ↔ i ∈ acc) :
      unique acc xs = uniqueIn seen acc xs := by
    induction xs generalizing acc seen with
    | nil => rfl
    | cons x xs ih =>
      rw [unique, uniqueIn]
      by_cases hx : x ∈ acc
      · rw [ite_eq_left hx, ite_eq_left ((h x).mpr hx)]
        exact ih acc seen h
      · rw [ite_eq_right hx, ite_eq_right fun hs => hx ((h x).mp hs)]
        exact ih _ _ fun i => by rw [Std.HashSet.mem_insert, List.mem_cons, h, beq_iff_eq, @eq_comm _ x i]
  funext acc xs
  exact aux xs acc _ (by simp)

/-- Active scope with a cached traversal order for successive key presses. -/
structure Scope where
  entries : List Entry
  order : List NodeId
  nodup : order.Nodup
  exactOrder : ∀ id, id ∈ order ↔
    ∃ e ∈ entries, e.id = id ∧ e.visible ∧ e.enabled ∧ e.focusable

namespace Scope

/-- Build from a preorder snapshot, including ineligible nodes for inspection. -/
def ofEntries (entries : List Entry) : Scope :=
  let xs := ((entries.filter Entry.eligible).map Entry.id).reverse
  let h := unique_spec xs [] (by simp)
  { entries, order := unique [] xs, nodup := h.1
    exactOrder := by
      intro id
      rw [h.2]
      simp [xs, Entry.eligible]
      grind }

/-- Select the whole window or a single presented subtree as the active scope. -/
def ofTree (root : LaidOut μ lim) (accept : Retained μ → Bool := defaultFocusable) :
    Scope := ofEntries ((nodes root).map (entry accept))

/-- Membership witnesses an actual visible, enabled, focusable node in this scope. -/
theorem mem_ofTree (root : LaidOut μ lim) (accept : Retained μ → Bool) (id : NodeId) :
    id ∈ (ofTree root accept).order ↔ ∃ t ∈ nodes root,
      t.id = id ∧ t.style.hidden = false ∧ ¬t.visibleFrame.IsEmpty ∧
      t.style.disabled = false ∧ accept t.source := by
  rw [Scope.exactOrder]
  change (∃ e ∈ (nodes root).map (entry accept), _) ↔ _
  constructor
  · rintro ⟨e, h, he⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
    exact ⟨t, ht, by simpa [entry, and_assoc] using he⟩
  · rintro ⟨t, ht, he⟩
    exact ⟨entry accept t, List.mem_map.mpr ⟨t, ht, rfl⟩, by simpa [entry, and_assoc] using he⟩

/-- The composition of the picture has no part in the order of the focus. -/
theorem ofTree_drawn (root : LaidOut μ lim) (c : Option Composition) (accept : Retained μ → Bool) :
    ofTree {root with composition := c} accept = ofTree root accept := by
  obtain ⟨rest,one,two⟩ := A11y.nodes_drawn root c
  rw [ofTree,ofTree,nodes,nodes,one,two]
  rfl

/-- A scope has one entry for each node of its tree, and the order of the focus has at most as many stops. -/
theorem ofTree_size (root : LaidOut μ lim) (accept : Retained μ → Bool) :
    (ofTree root accept).entries.length = (nodes root).length ∧
      (ofTree root accept).order.length ≤ (nodes root).length := by
  have size : (ofTree root accept).entries.length = (nodes root).length := List.length_map ..
  refine ⟨size,?_⟩
  rw [← size,← List.length_map (f := Entry.id)]
  refine (ofTree root accept).nodup.length_le_of_subset fun id mem => ?_
  obtain ⟨e,he,same,_⟩ := ((ofTree root accept).exactOrder id).mp mem
  exact List.mem_map.mpr ⟨e,he,same⟩

/-- Which views may have the keyboard does not depend on a private text (review/PLAN.md §4b). -/
theorem ofTree_cover (g : String → String) (root : LaidOut μ lim) (accept : Retained μ → Bool)
    (blind : ∀ r, accept (r.cover g) = accept r) : ofTree (root.cover g) accept = ofTree root accept := by
  unfold ofTree nodes
  rw [A11y.nodes_cover,List.map_map]
  refine congrArg ofEntries (List.map_congr_left fun t _ => ?_)
  simp only [Function.comp_apply,entry,LaidOut.cover_id,LaidOut.cover_style,LaidOut.cover_visibleFrame,
    LaidOut.cover_source,blind]

/-- Validity is relative to the active scope of the current presentation. -/
def Valid (s : Scope) (x : State) : Prop := ∀ id, x = some id → id ∈ s.order

/-- Validate a direct focus request or clear a stale owner after reconciliation. -/
def repair (s : Scope) (x : State) : State :=
  x.filter (fun id => decide (id ∈ s.order))

/-- Direct focus requests obey the same eligibility policy as keyboard traversal. -/
def request (s : Scope) (id : NodeId) : State := s.repair (some id)

private def advance (s : Scope) (n : Nat) (fallback x : State) : State :=
  match x with
  | none => fallback
  | some id =>
    if id ∈ s.order then s.order[(s.order.idxOf id + n) % s.order.length]?
    else fallback

/-- Tab enters at the first stop and wraps at the end. -/
def tabNext (s : Scope) (x : State) : State := s.advance 1 s.order.head? x

/-- Shift+Tab enters at the last stop and wraps at the beginning. -/
def tabPrev (s : Scope) (x : State) : State :=
  s.advance (s.order.length - 1) s.order.getLast? x

/-- Actual repeated Tab presses, including entry from an unfocused window. -/
def tabSteps (s : Scope) : Nat → State → State
  | 0, x => x
  | n + 1, x => s.tabSteps n (s.tabNext x)

/-- Reconciliation preserves precisely the eligible prior owner. -/
theorem repair_some (s : Scope) (x : State) (id : NodeId) :
    s.repair x = some id ↔ x = some id ∧ id ∈ s.order := by
  simp [repair, Option.filter_eq_some_iff]

private theorem valid_advance (s : Scope) (n : Nat) (x f : State) (hf : s.Valid f) :
    s.Valid (s.advance n f x) := by
  unfold advance
  split
  · exact hf
  · split
    · exact fun _ h => List.mem_of_getElem? h
    · exact hf

/-- Forward traversal never produces an ineligible owner. -/
theorem valid_next (s : Scope) (x : State) : s.Valid (s.tabNext x) := by
  apply valid_advance
  intro id h
  obtain ⟨ys, eq⟩ := List.head?_eq_some_iff.mp h
  simp [eq]

/-- Backward traversal never produces an ineligible owner. -/
theorem valid_prev (s : Scope) (x : State) : s.Valid (s.tabPrev x) := by
  apply valid_advance
  intro id h
  obtain ⟨ys, eq⟩ := List.getLast?_eq_some_iff.mp h
  simp [eq]

private theorem advance_at (s : Scope) (n : Nat) (f : State) (i : Nat)
    (hi : i < s.order.length) :
    s.advance n f (some s.order[i]) = s.order[(i + n) % s.order.length]? := by
  simp [advance, show s.order[i] ∈ s.order from List.mem_of_getElem rfl, s.nodup.idxOf_getElem i hi]

/-- Traversing the order is addition modulo the number of eligible identities. -/
theorem steps_at (s : Scope) (n i : Nat) (hi : i < s.order.length) :
    s.tabSteps n (some s.order[i]) = s.order[(i + n) % s.order.length]? := by
  induction n generalizing i with
  | zero => simp [tabSteps, Nat.mod_eq_of_lt hi, List.getElem?_eq_getElem hi]
  | succ n ih =>
    rw [tabSteps, tabNext, advance_at, List.getElem?_eq_getElem (Nat.mod_lt _ (by omega)),
      ih, Nat.mod_add_mod]
    congr 2
    omega

/-- Both traversal directions are inverses on all eligible nodes. -/
theorem inverses (s : Scope) (id : NodeId) (hi : id ∈ s.order) :
    s.tabPrev (s.tabNext (some id)) = some id ∧
    s.tabNext (s.tabPrev (some id)) = some id := by
  obtain ⟨i, h, rfl⟩ := List.mem_iff_getElem.mp hi
  constructor
  · rw [tabNext, tabPrev, advance_at, List.getElem?_eq_getElem (Nat.mod_lt _ (by omega)),
      advance_at, Nat.mod_add_mod,
      show i + 1 + (s.order.length - 1) = i + s.order.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt h, List.getElem?_eq_getElem h]
  · rw [tabPrev, tabNext, advance_at, List.getElem?_eq_getElem (Nat.mod_lt _ (by omega)),
      advance_at, Nat.mod_add_mod,
      show i + (s.order.length - 1) + 1 = i + s.order.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt h, List.getElem?_eq_getElem h]

/-- No keyboard trap. An eligible target is less than a full cycle away. -/
theorem reaches (s : Scope) (a b : NodeId) (ha : a ∈ s.order) (hb : b ∈ s.order) :
    ∃ n < s.order.length, s.tabSteps n (some a) = some b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  by_cases h : i ≤ j
  · refine ⟨j - i, by omega, ?_⟩
    rw [steps_at, show i + (j - i) = j by omega, Nat.mod_eq_of_lt hj,
      List.getElem?_eq_getElem hj]
  · refine ⟨s.order.length - i + j, by omega, ?_⟩
    rw [steps_at, show i + (s.order.length - i + j) = j + s.order.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj, List.getElem?_eq_getElem hj]

/-- Entry from no focus reaches every eligible target within one traversal. -/
theorem enters (s : Scope) (id : NodeId) (h : id ∈ s.order) :
    ∃ n ≤ s.order.length, s.tabSteps n none = some id := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  have hz : 0 < s.order.length := by omega
  have head : s.tabNext none = some s.order[0] := by
    change s.order.head? = _
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hz]
  refine ⟨i + 1, by omega, ?_⟩
  rw [tabSteps, head, steps_at, Nat.zero_add, Nat.mod_eq_of_lt hi, List.getElem?_eq_getElem hi]

end Scope
end LeanGtk.Focus
