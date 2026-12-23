import LeanGtk.Spec.Correctness.Columns

/-! # Retained column store refinement (Plan.md §4.12 P-2, P-5, §8.4) -/

namespace LeanGtk.Proofs
open TreeArena
variable {μ : Type}

private theorem roundtrip (a : Arena μ) : (Columns.ofArena a).toArena = a := by
  simp [Columns.ofArena,Columns.toArena,Block.rows_split]

private theorem replace_eq (c : Columns μ) (next : Option (Retained μ)) :
    (c.replace next).toArena = replace c.toArena next := by
  rw [Columns.replace,roundtrip]
  cases next <;> rfl

/-- Every publication carries the arena invariant through transposition. -/
theorem columns_roundtrip : Spec.columns_roundtrip := by
  intro μ a c next
  exact ⟨roundtrip a,replace_eq c next,(c.replace next).valid,
    by rw [Columns.abs,replace_eq,abs_replace]⟩

private theorem walk_eq (rs : Array (Row μ)) (slot : Nat) (path : List Nat) :
    Columns.walkEdges (rs.map Row.children) slot path = walk rs slot path := by
  induction path generalizing slot with
  | nil => simp [Columns.walkEdges,walk]
  | cons i path ih =>
    rw [Columns.walkEdges,walk,Array.getElem?_map]
    cases rs[slot]? with
    | none => rfl
    | some r =>
      simp only [Option.map_some,Option.bind_some]
      cases r.children[i]? with
      | none => rfl
      | some child => exact ih child

private theorem handle_eq (c : Columns μ) (path : List Nat) :
    c.handleAt path = handleAt c.toArena path := by
  have edges : c.data.edges.toArray = c.data.rows.map Row.children := by
    apply Array.ext (by simp [Block.rows])
    intros
    simp [Block.rows,Block.get]
  rw [Columns.handleAt,edges,walk_eq]
  simp [handleAt,Columns.toArena,Block.rows]

private theorem resolve_eq (c : Columns μ) (h : Handle) :
    c.resolve h = resolve c.toArena h := by
  simp [Columns.resolve,resolve,Columns.toArena,Block.rows,Array.getElem?_ofFn]

private theorem owner_eq (c : Columns μ) (h : Handle) :
    c.owner h = (c.resolve h).map (fun r => (r.id,r.state)) := by
  unfold Columns.owner Columns.resolve
  split
  · split <;> rfl
  · rfl

private theorem callbacks_eq (c : Columns μ) (h : Handle) :
    c.callbacks h = (c.resolve h).map Row.handlers := by
  unfold Columns.callbacks Columns.resolve
  split
  · split
    · rename_i ok
      rw [Array.getElem?_eq_getElem (by simpa using ok)]
      rfl
    · rename_i bad
      rw [Array.getElem?_eq_none (by simp; omega)]
      rfl
  · rfl

/-- Following edge and owner columns computes the original state lookup. -/
theorem columns_reads : Spec.columns_reads := by
  intro μ c path h
  refine ⟨handle_eq c path,resolve_eq c h,owner_eq c h,callbacks_eq c h,?_⟩
  rw [Columns.stateAt,Columns.abs,← stateAt_eq,stateAt,← handle_eq]
  cases c.handleAt path with
  | none => rfl
  | some addr => simp [owner_eq,resolve_eq]

private theorem history (c : Columns μ) (later : List (Option (Retained μ))) :
    (later.foldl Columns.replace c).toArena = later.foldl replace c.toArena := by
  induction later generalizing c with
  | nil => rfl
  | cons _ _ ih => rw [List.foldl_cons,List.foldl_cons,ih,replace_eq]

/-- The row arena's stale-handle theorem covers any later publication history. -/
theorem columns_handles : Spec.columns_handles := by
  intro μ c path h issued
  rw [handle_eq] at issued
  constructor
  · rw [Columns.abs,resolve_eq]
    exact handle_live _ _ _ issued
  · intro next later
    dsimp only
    rw [owner_eq,callbacks_eq,resolve_eq,history,replace_eq,retired _ _ _ issued]
    exact ⟨rfl,rfl,rfl⟩

/-- Validate once and use the same keyed policy, publishing only on success. -/
theorem columns_checked : Spec.columns_checked := by
  intro μ lim c v
  constructor
  · unfold Columns.checked Keyed.checked
    cases v.validate lim <;> simp [bind,Except.bind,pure,Except.pure,Except.map,
      Columns.abs,replace_eq,abs_replace]
  · intro u ok
    refine ⟨u.columns.valid,?_⟩
    unfold Columns.checked at ok
    cases hv : v.validate lim <;> simp [hv,bind,Except.bind,pure,Except.pure] at ok
    subst u
    intro path h issued
    exact (columns_handles c path h issued).2 _ [] |>.1

end LeanGtk.Proofs
