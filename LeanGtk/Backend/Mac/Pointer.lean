import LeanGtk.Backend.Win.Pointer

/-! # The shape of the mouse pointer on macOS (Plan.md §4.6 H-1, §4.10 B-9; docs/requests-plan.md §5.4)

The runtime reports a changed shape in `HostOutput.pointer`. `State` keeps what it reported last and what the
shim was asked for last, and `Mac.Loop` asks when they differ, but not while the window is minimized. What
a report means is the same as on Windows, so that part comes from `Win.Pointer`.

The shim knows a shape by its `number`. These are the cursors of `c/macos/lgtk_pointer.inc`, all of them class
methods or properties of `NSCursor` that Apple documents:

| Number | Shape | `NSCursor` | Since macOS |
|---|---|---|---|
| 0 | `arrow` | `arrowCursor` | 10.0 |
| 1 | `pointer` | `pointingHandCursor` | 10.3 |
| 2 | `text` | `IBeamCursor` | 10.0 |
| 3 | `crosshair` | `crosshairCursor` | 10.3 |
| 4 | `move` | `openHandCursor`, there is none with four arrows | 10.3 |
| 5 | `wait` | the arrow, there is none | |
| 6 | `help` | the arrow, there is none | |
| 7 | `horizontal` | `resizeLeftRightCursor` | 10.3 |
| 8 | `vertical` | `resizeUpDownCursor` | 10.3 |
| 9 to 12 | the four corners | `frameResizeCursorFromPosition:inDirections:` | 15.0, before that the arrow |

AppKit has cursors for waiting, for help and for the corners of older systems only behind private selectors, which
the shim does not use. macOS itself shows its own waiting cursor over a program that does not answer.

**Where the shape shows.** The shim keeps the number and sets the cursor only while the pointer is over the content
of the key window with no other window in front, so not over the title bar, a menu, a panel or another program.
The tracking area that brings `mouseEntered:` and `mouseExited:` also brings `cursorUpdate:`. On each of them, on a new
number and after a change of full screen the shim looks again. On leaving, on the loss of the keyboard, when the window
is minimized and when it closes, it takes back the cursor that it set, and no other. A drag with a button held may go
on outside: the pointer keeps the shape that it had until the button is up. During a change of full screen nothing is
set. While files are dragged over the window the system draws the pointer, and the shim sends no `mouseMoved:` from
which the runtime could find a new shape.
-/

namespace LeanGtk.Mac.Pointer

variable {σ μ ε ρ : Type} {lim : Limits}

/-- How many shapes the shim knows. It refuses every number from here on. -/
def count : Nat := 13

/-- The number of a shape, in the order of the table in `c/macos/lgtk_pointer.inc`. Each has its own, so the shim
decides which cursors this version of macOS has. -/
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
  | .northWest => 9
  | .northEast => 10
  | .southWest => 11
  | .southEast => 12

/-- What the loop remembers. A new window has the arrow and is not minimized. -/
structure State extends Win.Pointer.State where
  /-- The window is minimized, by the last record about that. -/
  away : Bool := false

/-- The shape to ask for, if the shim was not asked for it yet and the window is not minimized. -/
def State.due (s : State) : Option PointerShape := if s.away then none else s.toState.due

/-- Take over what one budget of the runtime reports. -/
def State.follow (s : State) (report : Option PointerShape) : State :=
  { s with toState := s.toState.follow report }

/-- The shim was asked for this shape. -/
def State.asked (s : State) (shape : PointerShape) : State := { s with told := shape }

/-- What a wait says about the window. The tag of a record is in its first byte: 5 says that the window is
shown again, 6 that it is minimized. Every other record, and none, leaves it as it was. -/
def awayAfter (before : Bool) (record : Option ByteArray) : Bool :=
  match record.bind fun b => (b[0]? : Option UInt8) with
  | some 5 => false
  | some 6 => true
  | _ => before

/-- No view of the presented tree says anything about the pointer. -/
def Plain (s : Runtime.State σ μ lim) : Prop :=
  ∀ root, s.host.route.root = some root → Pointing.anywhere root = false

/-- What one step of the runtime keeps, beside what it reports: the owner of a grab is a view of the
presented tree, and the shape reported last is the arrow if no view of that tree names one. -/
structure Follows (old new : Runtime.State σ μ lim) (report : Option PointerShape) : Prop
    extends Win.Pointer.Follows old new report where
  /-- The owner of a grab stays in the tree. -/
  anchored : old.host.route.Anchored → new.host.route.Anchored
  /-- A tree that names no shape has the arrow, and nothing else is reported for it. -/
  plain : new.host.route.Anchored → Plain new → report.getD .arrow = .arrow

/-- Every step of the runtime does so. -/
theorem stepWith_follows (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (s : Runtime.State σ μ lim)
    (e : HostInput μ ρ) (cs : List (Cmd μ ε)) :
    Follows s (Runtime.stepWith mode p s e cs).1 (Runtime.stepWith mode p s e cs).2.pointer where
  toFollows := Win.Pointer.stepWith_follows mode p s e cs
  anchored h := Runtime.publish_anchored mode p _ _ (.inr (Runtime.update_anchored mode p s cs e .grid h))
  plain h k := by
    simp only [Runtime.stepWith,Runtime.finish] at h k ⊢
    split
    · rfl
    · change Runtime.State.pointer _ = .arrow
      unfold Runtime.State.pointer
      split
      · rfl
      · exact Route.shape_silent _ _ h k

end LeanGtk.Mac.Pointer
