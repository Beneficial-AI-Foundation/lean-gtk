import LeanGtk.Text.Edit

/-!
# Bounded undo and redo (Plan.md §3.7, §4.4 T-3)

A history is a zipper of immutable text snapshots. Its limit counts the combined past
and future, excluding the current buffer. Every successful command, including a movement
or no-op, records a step. A new branch discards redo states. When full, recording evicts
the oldest step and increments a diagnostic counter. A zero limit disables recording.

Undo after an edit restores the exact buffer, including caret and selection direction.
It cannot recreate previously evicted history. In contrast, redo after an available
undo restores the entire zipper, because navigation never evicts a snapshot.
-/

namespace LeanGtk

/-- A current buffer with a shared capacity for undo and redo. The nearest snapshots
are at the heads of the lists. -/
structure EditHistory (lim : Limits) where
  current : TextBuffer lim
  past : List (TextBuffer lim)
  future : List (TextBuffer lim)
  evictions : Nat
  bounded : past.length + future.length ≤ lim.undo

namespace EditHistory

variable {lim : Limits}

/-- Start editing an existing buffer without any undo or redo steps. -/
def start (b : TextBuffer lim) : EditHistory lim :=
  ⟨b, [], [], 0, Nat.zero_le _⟩

/-- The number of retained steps, in both directions. -/
def length (h : EditHistory lim) : Nat := h.past.length + h.future.length

/-- Record a successful command, retaining the newest steps within the limit. -/
def record (h : EditHistory lim) (next : TextBuffer lim) : EditHistory lim :=
  if capacity : 0 < lim.undo then
    ⟨next, h.current :: h.past.take (lim.undo - 1), [],
      if h.past.length == lim.undo then h.evictions + 1 else h.evictions,
      by simp only [List.length_cons, List.length_take, List.length_nil]; omega⟩
  else ⟨next, [], [], h.evictions + 1, Nat.zero_le _⟩

/-- Execute and record a command, or report the error without a new snapshot. -/
def apply (h : EditHistory lim) (e : Edit) : Result (EditHistory lim) :=
  (h.current.apply e).map h.record

/-- Move back one step, or leave the zipper unchanged at the oldest retained buffer. -/
def undo : EditHistory lim → EditHistory lim
  | ⟨now, prev :: rest, future, dropped, bound⟩ =>
    ⟨prev, rest, now :: future, dropped, by simp only [List.length_cons] at *; omega⟩
  | h => h

/-- Move forward one step, or leave the zipper unchanged at the newest buffer. -/
def redo : EditHistory lim → EditHistory lim
  | ⟨now, past, next :: rest, dropped, bound⟩ =>
    ⟨next, now :: past, rest, dropped, by simp only [List.length_cons] at *; omega⟩
  | h => h

/-- T-3. Undoing a successful command when there is room for at least one step
restores the previous buffer exactly, even when the history was already full. -/
theorem undo_apply {h next : EditHistory lim} {e : Edit}
    (capacity : 0 < lim.undo) (he : h.apply e = .ok next) :
    next.undo.current = h.current := by
  unfold apply at he
  cases hstep : h.current.apply e with
  | error err => simp [hstep, Except.map] at he
  | ok b =>
    simp only [hstep, Except.map, Except.ok.injEq] at he
    subst next
    simp [record, capacity, undo]

/-- T-3. Redo inverts a successful undo, including the full retained history. -/
theorem redo_undo (h : EditHistory lim) (available : h.past ≠ []) : h.undo.redo = h := by
  obtain ⟨now, past, future, evictions, bound⟩ := h
  cases past with
  | nil => exact False.elim (available rfl)
  | cons => rfl

/-- Undo also inverts a successful redo, including every retained snapshot. -/
theorem undo_redo (h : EditHistory lim) (available : h.future ≠ []) : h.redo.undo = h := by
  obtain ⟨now, past, future, evictions, bound⟩ := h
  cases future with
  | nil => exact False.elim (available rfl)
  | cons => rfl

end EditHistory
end LeanGtk
