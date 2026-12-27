import LeanGtk.App.Runtime

/-! # The shape of the mouse pointer on Windows (Plan.md §4.6 H-1, §4.10 B-9; docs/windows.md)

The runtime reports a changed shape in `HostOutput.pointer`. `State` keeps what it reported last and
what the shim was asked for last, and `Win.Loop` asks when they differ. The shim knows the shapes by
the numbers of `number`, each for one cursor of Windows.
-/

namespace LeanGtk.Win.Pointer

variable {σ μ ε ρ : Type} {lim : Limits}

/-- How many cursors the shim has. It refuses every number from here on. -/
def count : Nat := 11

/-- The cursor for a shape, in the order of the table in `c/win/lgtk_win.c`. Windows has no cursor for
a single corner, so opposite corners share the arrow with two heads that lies along their diagonal. -/
def number : PointerShape → UInt32
  | .arrow => 0
  | .pointer => 1
  | .text => 2
  | .crosshair => 3
  | .move => 4
  | .wait => 5
  | .help => 6
  | .horizontal => 7
  | .vertical => 8
  | .northWest | .southEast => 9
  | .northEast | .southWest => 10

/-- What the loop remembers. A new window has the arrow. -/
structure State where
  /-- The shape that the runtime reported last. -/
  wish : PointerShape := .arrow
  /-- The shape that the shim was asked for last. -/
  told : PointerShape := .arrow

/-- The shape to ask for, if the shim was not asked for it yet. -/
def State.due (s : State) : Option PointerShape := if s.wish = s.told then none else some s.wish

/-- Take over what one budget of the runtime reports. -/
def State.follow (s : State) (report : Option PointerShape) : State :=
  { s with wish := report.getD s.wish }

/-- What the report of one budget says about the runtime before and after it. A closed window stays
closed and reports nothing. -/
structure Follows (old new : Runtime.State σ μ lim) (report : Option PointerShape) : Prop where
  /-- Closing is for good. -/
  over : old.closed = true → new.closed = true
  /-- The runtime remembers what it reported last. -/
  kept : new.closed = true ∨ new.pointed = report.getD old.pointed

private theorem publish_closed (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (incoming : Host.Output μ lim)
    (w : Runtime.Work σ μ ε lim) (h : w.state.closed = true) :
    (Runtime.publish mode p incoming w).state.closed = true := by
  simp only [Runtime.publish, h, Bool.true_or, ↓reduceIte]
  split
  · exact h
  · rfl

private theorem update_closed (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (s : Runtime.State σ μ lim)
    (incoming : Host.Output μ lim) (cs : List (Cmd μ ε)) (e : HostInput μ ρ) (drive : Scheduler.Drive) :
    (Runtime.update mode p s incoming cs e drive).state.closed = s.closed := by
  have kept (events : List Event) (t : Runtime.State Unit μ lim) :
      (events.foldl Runtime.window t).closed = t.closed := by
    induction events generalizing t with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons, ih]
      unfold Runtime.window
      split <;> rfl
  exact kept incoming.events _

/-- Every step of the runtime reports so. -/
theorem stepWith_follows (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (s : Runtime.State σ μ lim)
    (e : HostInput μ ρ) (cs : List (Cmd μ ε)) :
    Follows s (Runtime.stepWith mode p s e cs).1 (Runtime.stepWith mode p s e cs).2.pointer := by
  let post := (Runtime.publish mode p (Runtime.receiveInput p s e)
    (Runtime.update mode p s (Runtime.receiveInput p s e) cs e)).state
  have same : post.pointed = s.pointed :=
    (Runtime.publish_pointed ..).trans (Runtime.update_pointed ..)
  refine ⟨fun h => publish_closed _ _ _ _ ((update_closed ..).trans h), ?_⟩
  change post.closed = true ∨ post.pointer =
    (if (post.closed || post.pointer == post.pointed) = true then none else some post.pointer).getD s.pointed
  rw [← same]
  cases post.closed with
  | true => exact .inl rfl
  | false =>
    refine .inr ?_
    by_cases k : post.pointer = post.pointed <;> simp [k]

end LeanGtk.Win.Pointer
