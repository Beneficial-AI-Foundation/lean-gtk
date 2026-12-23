import LeanGtk.Tree.Fast.Columns

/-! # Column storage for retained owners and handlers (Plan.md §4.12 P-2, P-5, §8.4) -/

namespace LeanGtk.Spec
open TreeArena

/-- PRIMARY SPEC
Transposing a row arena preserves every row, edge and generation. Replacing
or clearing a column store simulates arena replacement and preserves the
structural invariant and installed tree (P-2). -/
def columns_roundtrip : Prop :=
  ∀ {μ : Type} (a : Arena μ) (c : Columns μ) next,
    (Columns.ofArena a).toArena = a ∧
    (c.replace next).toArena = replace c.toArena next ∧
    WellFormed (c.replace next).data.rows ∧ (c.replace next).abs = next

/-- PRIMARY SPEC
Traversal reads only child slots and issues exactly the arena handles.
Reads of individual columns agree with resolving the full row. State lookup
agrees with the recursive tree, including missing paths (P-2, P-5). -/
def columns_reads : Prop :=
  ∀ {μ : Type} (c : Columns μ) path h,
    c.handleAt path = handleAt c.toArena path ∧
    c.resolve h = resolve c.toArena h ∧
    c.owner h = (c.resolve h).map (fun r => (r.id,r.state)) ∧
    c.callbacks h = (c.resolve h).map Row.handlers ∧
    c.stateAt path = c.abs.bind (fun t => t.stateAt path)

/-- PRIMARY SPEC
Every issued address resolves to the actual retained payload. After
replacement, all reads through the old handle fail, even after arbitrarily
many further clears or slot reuses (P-5). -/
def columns_handles : Prop :=
  ∀ {μ : Type} (c : Columns μ) path h, c.handleAt path = some h →
    (∃ t r, Retained.prior c.abs path = some t ∧ c.resolve h = some r ∧
      r = row t r.children) ∧
    ∀ next later,
      let last := List.foldl Columns.replace (c.replace next) later
      last.resolve h = none ∧ last.owner h = none ∧ last.callbacks h = none

/-- PRIMARY SPEC
Checked publication preserves keyed errors, warnings and retained payloads.
Success preserves column well-formedness and invalidates prior handles (P-2, P-5). -/
def columns_checked : Prop :=
  ∀ {μ : Type} lim (c : Columns μ) v,
    (c.checked lim v).map (fun u => (u.columns.abs,u.warnings)) =
      (Keyed.checked lim c.abs v).map (fun u => (some u.tree,u.warnings)) ∧
    ∀ u, c.checked lim v = .ok u → WellFormed u.columns.data.rows ∧
      ∀ path h, c.handleAt path = some h → u.columns.resolve h = none

end LeanGtk.Spec
