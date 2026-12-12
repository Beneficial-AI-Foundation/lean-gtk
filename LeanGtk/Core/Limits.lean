import LeanGtk.Core.Basic

/-!
# Limits

The resource limits of Plan.md §3.7, as one structure with defaults (`Limits.default`) that an
app may lower. Every untrusted input, queue, tree and timer in the toolkit is bounded by one
of these fields; exceeding a limit yields a `LeanGtk.Error` (`LeanGtk.Core.Error`) or a
recorded diagnostic, never a crash, an unbounded loop or silent truncation.

Field names follow the `Lim.…` names used by the properties of Plan.md §4 (`Lim.side`,
`Lim.treeDepth`, `Lim.undo`, `Lim.glyphPoints`, `Lim.secureDelay`, `Lim.msgsPerFrame`,
`Lim.springSettle`, `Lim.displayReply`, `Lim.clipboard`, `Lim.activationWindow`).
Durations are `Nat` nanoseconds (Plan.md §3.5).

`LimitKind` names one field, so an error can say which limit was exceeded; `Limits.get`
reads the field a kind names. `Limits.WellFormed` (every limit positive) is decidable, and
`Limits.default_wellFormed` proves it for the defaults.
-/

namespace LeanGtk

/-- One constructor per field of `Limits` (Plan.md §3.7), used to say which limit an error
refers to. -/
inductive LimitKind where
  /-- `Limits.side`: surface side, device pixels. -/
  | side
  /-- `Limits.nodes`: nodes per window. -/
  | nodes
  /-- `Limits.treeDepth`: tree depth. -/
  | treeDepth
  /-- `Limits.children`: children per node. -/
  | children
  /-- `Limits.paragraphBytes`: bytes in one paragraph. -/
  | paragraphBytes
  /-- `Limits.undo`: undo steps. -/
  | undo
  /-- `Limits.fontBytes`: bytes in one font file. -/
  | fontBytes
  /-- `Limits.glyphPoints`: points in one glyph outline. -/
  | glyphPoints
  /-- `Limits.glyphDepth`: composite glyph nesting depth. -/
  | glyphDepth
  /-- `Limits.imageSide`: image side, pixels. -/
  | imageSide
  /-- `Limits.eventQueue`: events in the input queue. -/
  | eventQueue
  /-- `Limits.msgsPerFrame`: messages handled per frame. -/
  | msgsPerFrame
  /-- `Limits.clipboard`: bytes in a clipboard or drop payload. -/
  | clipboard
  /-- `Limits.displayReply`: bytes in one display-server reply. -/
  | displayReply
  /-- `Limits.activationWindow`: user-activation window, nanoseconds. -/
  | activationWindow
  /-- `Limits.secureDelay`: secure-action delay, nanoseconds. -/
  | secureDelay
  /-- `Limits.animDuration`: animation duration cap, nanoseconds. -/
  | animDuration
  /-- `Limits.springSettle`: spring settle cap, nanoseconds. -/
  | springSettle
  deriving DecidableEq, Repr, Inhabited

namespace LimitKind

/-- Every limit kind, in the order of the fields of `Limits`. -/
def all : List LimitKind :=
  [side, nodes, treeDepth, children, paragraphBytes, undo, fontBytes, glyphPoints, glyphDepth,
   imageSide, eventQueue, msgsPerFrame, clipboard, displayReply, activationWindow, secureDelay,
   animDuration, springSettle]

/-- `all` lists every kind. -/
theorem mem_all (k : LimitKind) : k ∈ all := by
  cases k <;> simp [all]

/-- `all` lists each kind once. -/
theorem all_nodup : all.Nodup := by
  decide

/-- A short human-readable description of the limit, with its unit. -/
def describe : LimitKind → String
  | side => "surface side (device px)"
  | nodes => "nodes per window"
  | treeDepth => "tree depth"
  | children => "children per node"
  | paragraphBytes => "paragraph bytes"
  | undo => "undo steps"
  | fontBytes => "font file bytes"
  | glyphPoints => "glyph outline points"
  | glyphDepth => "composite glyph depth"
  | imageSide => "image side (px)"
  | eventQueue => "event queue length"
  | msgsPerFrame => "messages per frame"
  | clipboard => "clipboard / drop payload bytes"
  | displayReply => "display reply bytes"
  | activationWindow => "activation window (ns)"
  | secureDelay => "secure-action delay (ns)"
  | animDuration => "animation duration cap (ns)"
  | springSettle => "spring settle cap (ns)"

instance : ToString LimitKind := ⟨describe⟩

end LimitKind

/-- The resource limits of Plan.md §3.7. All sizes are counts or bytes; all durations are
`Nat` nanoseconds. An app may lower them; `Limits.default` holds the table's values. -/
structure Limits where
  /-- Largest surface side, in device pixels. Default 16 384. -/
  side : Nat
  /-- Most nodes in one window's tree. Default 2²⁰. -/
  nodes : Nat
  /-- Deepest tree, in levels. Default 256. -/
  treeDepth : Nat
  /-- Most children of one node. Default 2²⁰. -/
  children : Nat
  /-- Most bytes in one paragraph of text. Default 2²⁴. -/
  paragraphBytes : Nat
  /-- Most undo steps kept by an editing buffer. Default 1 000. -/
  undo : Nat
  /-- Most bytes in one font file. Default 64 MiB. -/
  fontBytes : Nat
  /-- Most points in one glyph outline. Default 65 535. -/
  glyphPoints : Nat
  /-- Deepest nesting of composite glyphs. Default 8. -/
  glyphDepth : Nat
  /-- Largest decoded image side, in pixels. Default 16 384. -/
  imageSide : Nat
  /-- Most events in the input queue. Default 4 096. -/
  eventQueue : Nat
  /-- Most messages handled in one frame. Default 1 024. -/
  msgsPerFrame : Nat
  /-- Most bytes in one clipboard or drop payload. Default 16 MiB. -/
  clipboard : Nat
  /-- Most bytes in one reply from the display server. Default 16 MiB. -/
  displayReply : Nat
  /-- How long a user activation stays valid, in nanoseconds. Default 5 s. -/
  activationWindow : Nat
  /-- How long a secure action must be visible before it accepts a press, in nanoseconds.
  Default 500 ms. -/
  secureDelay : Nat
  /-- Longest animation, in nanoseconds. Default 60 s. -/
  animDuration : Nat
  /-- Longest time a spring may take to settle, in nanoseconds. Default 10 s. -/
  springSettle : Nat
  deriving DecidableEq, Repr

namespace Limits

/-- The default limits: the values of the table in Plan.md §3.7. A closed top-level constant,
so its large literals are built once. -/
def default : Limits where
  side := 16384
  nodes := 1048576              -- 2^20
  treeDepth := 256
  children := 1048576           -- 2^20
  paragraphBytes := 16777216    -- 2^24
  undo := 1000
  fontBytes := 67108864         -- 64 MiB
  glyphPoints := 65535
  glyphDepth := 8
  imageSide := 16384
  eventQueue := 4096
  msgsPerFrame := 1024
  clipboard := 16777216         -- 16 MiB
  displayReply := 16777216      -- 16 MiB
  activationWindow := 5000000000  -- 5 s
  secureDelay := 500000000        -- 500 ms
  animDuration := 60000000000     -- 60 s
  springSettle := 10000000000     -- 10 s

instance : Inhabited Limits := ⟨default⟩

/-- The value of the limit named by `k`. -/
def get (l : Limits) : LimitKind → Nat
  | .side => l.side
  | .nodes => l.nodes
  | .treeDepth => l.treeDepth
  | .children => l.children
  | .paragraphBytes => l.paragraphBytes
  | .undo => l.undo
  | .fontBytes => l.fontBytes
  | .glyphPoints => l.glyphPoints
  | .glyphDepth => l.glyphDepth
  | .imageSide => l.imageSide
  | .eventQueue => l.eventQueue
  | .msgsPerFrame => l.msgsPerFrame
  | .clipboard => l.clipboard
  | .displayReply => l.displayReply
  | .activationWindow => l.activationWindow
  | .secureDelay => l.secureDelay
  | .animDuration => l.animDuration
  | .springSettle => l.springSettle

/-- A well-formed set of limits: every limit is positive, so every bounded structure can hold
at least one element and every timer has a non-empty window. -/
def WellFormed (l : Limits) : Prop :=
  0 < l.side ∧ 0 < l.nodes ∧ 0 < l.treeDepth ∧ 0 < l.children ∧ 0 < l.paragraphBytes ∧
  0 < l.undo ∧ 0 < l.fontBytes ∧ 0 < l.glyphPoints ∧ 0 < l.glyphDepth ∧ 0 < l.imageSide ∧
  0 < l.eventQueue ∧ 0 < l.msgsPerFrame ∧ 0 < l.clipboard ∧ 0 < l.displayReply ∧
  0 < l.activationWindow ∧ 0 < l.secureDelay ∧ 0 < l.animDuration ∧ 0 < l.springSettle

instance (l : Limits) : Decidable l.WellFormed := by
  unfold WellFormed; infer_instance

/-- Well-formedness is exactly "every limit, read through `get`, is positive". -/
theorem wellFormed_iff (l : Limits) : l.WellFormed ↔ ∀ k : LimitKind, 0 < l.get k := by
  constructor
  · intro h k
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
    cases k <;> assumption
  · intro h
    exact ⟨h .side, h .nodes, h .treeDepth, h .children, h .paragraphBytes, h .undo,
      h .fontBytes, h .glyphPoints, h .glyphDepth, h .imageSide, h .eventQueue,
      h .msgsPerFrame, h .clipboard, h .displayReply, h .activationWindow, h .secureDelay,
      h .animDuration, h .springSettle⟩

/-- In well-formed limits every limit is positive. -/
theorem WellFormed.get_pos {l : Limits} (h : l.WellFormed) (k : LimitKind) : 0 < l.get k :=
  (wellFormed_iff l).mp h k

/-- The defaults of Plan.md §3.7 are well-formed (checked by the kernel with `decide`). -/
theorem default_wellFormed : default.WellFormed := by
  decide

end Limits

end LeanGtk
