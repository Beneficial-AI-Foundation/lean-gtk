import LeanGtk.Event.Focus

/-! # Focus restricted to a presented modal subtree (Plan.md §4.6 H-5)

Use the front sheet's panel for the current frame. Recompute after every
layout change, including scroll, resize and replacement. On dismissal,
restore the saved owner only after repairing it against the newly exposed
scope. No previous presentation or model is needed for restoration.
-/

namespace LeanGtk.ModalScope
variable {μ : Type} {lim : Limits}

/-- A missing panel has no eligible controls, even during replacement. -/
def panel (front : Option (LaidOut μ lim))
    (accept : Retained μ → Bool := Focus.defaultFocusable) : Focus.Scope :=
  match front with
  | some t => .ofTree t accept
  | none => .ofEntries []

/-- Install as the focusable policy on the entire window. Compute the
eligible identity list once per presentation. -/
def restrict (front : Option (LaidOut μ lim))
    (accept : Retained μ → Bool := Focus.defaultFocusable) : Retained μ → Bool :=
  let order := (panel front accept).order
  fun r => decide (r.id ∈ order)

/-- The same scope assembled by the router from the restricted policy. -/
def active (root : LaidOut μ lim) (front : Option (LaidOut μ lim))
    (accept : Retained μ → Bool := Focus.defaultFocusable) : Focus.Scope :=
  -- `restrict` with its list built once and not for each node of the window.
  let order := (panel front accept).order
  .ofTree root fun r => decide (r.id ∈ order)

/-- Input to the focus owner while the front panel stays installed. -/
inductive Action where
  | repair | clear | next | prev | request (id : NodeId)

/-- An invalid focus request preserves the current owner if still eligible. -/
def step (s : Focus.Scope) (owner : Focus.State) : Action → Focus.State
  | .repair => s.repair owner
  | .clear => none
  | .next => s.tabNext owner
  | .prev => s.tabPrev owner
  | .request id => s.request id <|> s.repair owner

/-- Repair at entry, before any commands, then process actions in order. -/
def run (s : Focus.Scope) (owner : Focus.State) (actions : List Action) : Focus.State :=
  actions.foldl (step s) (s.repair owner)

/-- Restore after dismissal or enter a new panel. If the saved identity
is no longer eligible, try the first stop. An empty scope clears focus. -/
def restore (s : Focus.Scope) (saved : Focus.State) : Focus.State :=
  s.repair saved <|> s.tabNext none

/-- Every step removes stale owners and cannot leave the active scope. -/
theorem valid_step (s : Focus.Scope) (owner : Focus.State) (action : Action) :
    s.Valid (step s owner action) := by
  have repair (x : Focus.State) : s.Valid (s.repair x) :=
    fun id h => ((s.repair_some x id).mp h).2
  cases action with
  | repair => exact repair owner
  | clear => exact fun _ h => by contradiction
  | next => exact s.valid_next owner
  | prev => exact s.valid_prev owner
  | request id =>
    have ok := repair (some id)
    simp only [step,Focus.Scope.request]
    cases h : s.repair (some id) with
    | none => exact repair owner
    | some _ => rw [h] at ok; exact ok

/-- A modal owner always belongs to the front panel, even if other window
controls independently meet the ordinary focus eligibility requirements. -/
theorem confined (root : LaidOut μ lim) (front : Option (LaidOut μ lim))
    (accept : Retained μ → Bool) (id : NodeId) (h : id ∈ (active root front accept).order) :
    id ∈ (panel front accept).order := by
  obtain ⟨t,_,rfl,_,_,_,ok⟩ := (Focus.Scope.mem_ofTree _ _ _).mp h
  exact of_decide_eq_true ok

end LeanGtk.ModalScope
