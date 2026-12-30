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
Durations are `Nat` nanoseconds (Plan.md §3.5). Six fields are the raster caps of
`Raster.Config` (`Raster.Config.ofLimits`, `LeanGtk.Graphics.Flatten`) with safe-pdf's defaults.
Seven fields bound the sound module (Plan.md §3.7, §4.15: `Lim.audioRate`,
`Lim.audioQueue`, `Lim.audioWrite`, `Lim.audioReply`, `Lim.audioClip`, `Lim.audioStreams`,
`Lim.audioVoices`). Three more bound what a program can make a session keep
(`docs/resource-bounds.md`), two bound the text of a password field (`docs/login-observer.md`), and one bounds a press on a protected
button (`docs/publications.md`). They have default values, so a full record of the older fields still compiles.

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
  /-- `Limits.rasterTol`: raster flattening tolerance, subpixel units (1/256 px). -/
  | rasterTol
  /-- `Limits.vSamples`: raster sample rows per pixel row. -/
  | vSamples
  /-- `Limits.curveSegCap`: raster chords per cubic. -/
  | curveSegCap
  /-- `Limits.coordLimit`: raster coordinate limit (subpixel units). -/
  | coordLimit
  /-- `Limits.arcSegCap`: raster chords per pen quarter-ellipse. -/
  | arcSegCap
  /-- `Limits.maxDashSteps`: raster dash steps per path. -/
  | maxDashSteps
  /-- `Limits.audioRate`: sound sample rate, frames per second. -/
  | audioRate
  /-- `Limits.audioQueue`: frames queued in one sound stream. -/
  | audioQueue
  /-- `Limits.audioWrite`: bytes in one sound write request. -/
  | audioWrite
  /-- `Limits.audioReply`: bytes in one frame from the sound server. -/
  | audioReply
  /-- `Limits.audioClip`: bytes in one sound file or clip. -/
  | audioClip
  /-- `Limits.audioStreams`: sound streams open in one session. -/
  | audioStreams
  /-- `Limits.audioVoices`: voices in one voice pool. -/
  | audioVoices
  /-- `Limits.commands`: commands waiting or decided in one turn of a session. -/
  | commands
  /-- `Limits.commandBytes`: bytes of text in those commands. -/
  | commandBytes
  /-- `Limits.activations`: live user activations of one window. -/
  | activations
  /-- `Limits.secretLength`: characters in a field for a secret. -/
  | secretLength
  /-- `Limits.secretCharacterBytes`: bytes in one character of a field for a secret. -/
  | secretCharacterBytes
  /-- `Limits.secureHold`: longest press on a secure action, nanoseconds. -/
  | secureHold
  /-- `Limits.promptQuiet`: time without a key after a password prompt, nanoseconds. -/
  | promptQuiet
  deriving DecidableEq, Repr, Inhabited

namespace LimitKind

/-- Every limit kind, in the order of the fields of `Limits`. -/
def all : List LimitKind :=
  [side, nodes, treeDepth, children, paragraphBytes, undo, fontBytes, glyphPoints, glyphDepth,
   imageSide, eventQueue, msgsPerFrame, clipboard, displayReply, activationWindow, secureDelay,
   animDuration, springSettle,
   rasterTol, vSamples, curveSegCap, coordLimit, arcSegCap, maxDashSteps,
   audioRate, audioQueue, audioWrite, audioReply, audioClip, audioStreams, audioVoices,
   commands, commandBytes, activations, secretLength, secretCharacterBytes, secureHold,
   promptQuiet]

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
  | rasterTol => "raster flattening tolerance, subpixel units (1/256 px)"
  | vSamples => "raster sample rows per pixel row"
  | curveSegCap => "raster chords per cubic"
  | coordLimit => "raster coordinate limit (subpixel units)"
  | arcSegCap => "raster chords per pen quarter-ellipse"
  | maxDashSteps => "raster dash steps per path"
  | audioRate => "sound rate (Hz)"
  | audioQueue => "sound queue (frames)"
  | audioWrite => "sound write bytes"
  | audioReply => "sound-server reply bytes"
  | audioClip => "sound clip bytes"
  | audioStreams => "sound streams"
  | audioVoices => "sound voices"
  | commands => "commands of a session"
  | commandBytes => "command text bytes"
  | activations => "live user activations of a window"
  | secretLength => "characters of a secret"
  | secretCharacterBytes => "bytes of one character of a secret"
  | secureHold => "longest press on a secure action (ns)"
  | promptQuiet => "time without a key after a password prompt (ns)"

instance : ToString LimitKind := ⟨describe⟩

end LimitKind

/-- The resource limits of Plan.md §3.7. All sizes are counts or bytes; all durations are
`Nat` nanoseconds. An app may lower them; `Limits.default` holds the table's values. -/
structure Limits where
  /-- Largest surface side, in device pixels. Default 16 384. -/
  side : Nat
  /-- Most nodes in one window's tree. Default 2²⁰. Also the most subscriptions of a program, and the most
  messages of one turn that may wait outside the queue. -/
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
  /-- Flattening tolerance per coordinate, in subpixel units (1/256 px). Default 26 (about 0.1 px). -/
  rasterTol : Nat
  /-- Sample rows per pixel row (vertical anti-aliasing levels; the filler clamps to 1 to 16). Default 4. -/
  vSamples : Nat
  /-- Most chords one cubic is flattened into (values below 1 act as 1). Default 512. -/
  curveSegCap : Nat
  /-- Device coordinates are clamped to this many subpixel units (1/256 px) either side of 0. Default 2^30. -/
  coordLimit : Nat
  /-- Most chords per quarter of the stroke pen ellipse (values below 1 act as 1). Default 64. -/
  arcSegCap : Nat
  /-- Most dash steps in one stroked path (above it the stroke is drawn solid). Default 100 000. -/
  maxDashSteps : Nat
  /-- Highest sample rate of a sound stream or clip, in frames per second. Default 192 000. -/
  audioRate : Nat
  /-- Most frames queued in one sound stream; a stream's own cap is at most this. Default 2¹⁸. -/
  audioQueue : Nat
  /-- Most bytes of PCM in one write request. Default 1 MiB. -/
  audioWrite : Nat
  /-- Most bytes in one frame received from the sound server. Default 64 KiB. -/
  audioReply : Nat
  /-- Most bytes accepted from one sound file, and in one decoded clip. Default 64 MiB. -/
  audioClip : Nat
  /-- Most sound streams open in one session. Default 8. -/
  audioStreams : Nat
  /-- Most voices in one voice pool. Default 64. -/
  audioVoices : Nat
  /-- Most commands of one session that wait or are decided in one turn, over all windows. Default 65 536. -/
  commands : Nat := 65536
  /-- Most bytes of UTF-8 text in those commands. Default 64 MiB. -/
  commandBytes : Nat := 67108864
  /-- Most user activations of one window that have not expired. Default 65 536. -/
  activations : Nat := 65536
  /-- Most characters (extended grapheme clusters) in a field for a secret, such as a password. Default 16 384.
  Whoever lowers `paragraphBytes` should lower this too: the product with `secretCharacterBytes` should not be
  above it. Otherwise a text can be refused because of its bytes, which shows more of it than its length. -/
  secretLength : Nat := 16384
  /-- Most bytes of UTF-8 in one character of such a field. A letter has 1 to 4 and the longest emoji about 40,
  but a character may have any number of accents. Default 1 024. -/
  secretCharacterBytes : Nat := 1024
  /-- How long a press on a secure action may last, in nanoseconds. A press that is held this long or longer is
  cancelled, and its release does nothing. Default 10 s. Lower it with care: some people need seconds for one click. -/
  secureHold : Nat := 10000000000
  /-- After a question to the authentication service of the desktop, keys come back to the program when none was
  pressed for this time, in nanoseconds. A press of the pointer brings them back at once. Default 2 s: longer than
  the gaps between the keys of somebody who types a password, and short enough for somebody without a pointer, who
  has to wait. Somebody who stops for longer in the middle of a password is not protected. Raise it for people who type
  slowly. -/
  promptQuiet : Nat := 2000000000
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
  rasterTol := 26
  vSamples := 4
  curveSegCap := 512
  coordLimit := 1073741824
  arcSegCap := 64
  maxDashSteps := 100000
  audioRate := 192000
  audioQueue := 262144          -- 2^18 frames
  audioWrite := 1048576         -- 1 MiB
  audioReply := 65536           -- 64 KiB
  audioClip := 67108864         -- 64 MiB
  audioStreams := 8
  audioVoices := 64
  commands := 65536             -- 2^16
  commandBytes := 67108864      -- 64 MiB
  activations := 65536          -- 2^16
  secretLength := 16384         -- 2^14
  secretCharacterBytes := 1024  -- 2^10, so a whole secret has at most 2^24 bytes
  secureHold := 10000000000     -- 10 s
  promptQuiet := 2000000000     -- 2 s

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
  | .rasterTol => l.rasterTol
  | .vSamples => l.vSamples
  | .curveSegCap => l.curveSegCap
  | .coordLimit => l.coordLimit
  | .arcSegCap => l.arcSegCap
  | .maxDashSteps => l.maxDashSteps
  | .audioRate => l.audioRate
  | .audioQueue => l.audioQueue
  | .audioWrite => l.audioWrite
  | .audioReply => l.audioReply
  | .audioClip => l.audioClip
  | .audioStreams => l.audioStreams
  | .audioVoices => l.audioVoices
  | .commands => l.commands
  | .commandBytes => l.commandBytes
  | .activations => l.activations
  | .secretLength => l.secretLength
  | .secretCharacterBytes => l.secretCharacterBytes
  | .secureHold => l.secureHold
  | .promptQuiet => l.promptQuiet

/-- A well-formed set of limits: every limit is positive, so every bounded structure can hold
at least one element and every timer has a non-empty window. -/
def WellFormed (l : Limits) : Prop :=
  0 < l.side ∧ 0 < l.nodes ∧ 0 < l.treeDepth ∧ 0 < l.children ∧ 0 < l.paragraphBytes ∧
  0 < l.undo ∧ 0 < l.fontBytes ∧ 0 < l.glyphPoints ∧ 0 < l.glyphDepth ∧ 0 < l.imageSide ∧
  0 < l.eventQueue ∧ 0 < l.msgsPerFrame ∧ 0 < l.clipboard ∧ 0 < l.displayReply ∧
  0 < l.activationWindow ∧ 0 < l.secureDelay ∧ 0 < l.animDuration ∧ 0 < l.springSettle ∧
  0 < l.rasterTol ∧ 0 < l.vSamples ∧ 0 < l.curveSegCap ∧ 0 < l.coordLimit ∧ 0 < l.arcSegCap ∧ 0 < l.maxDashSteps ∧
  0 < l.audioRate ∧ 0 < l.audioQueue ∧ 0 < l.audioWrite ∧ 0 < l.audioReply ∧ 0 < l.audioClip ∧
  0 < l.audioStreams ∧ 0 < l.audioVoices ∧
  0 < l.commands ∧ 0 < l.commandBytes ∧ 0 < l.activations ∧
  0 < l.secretLength ∧ 0 < l.secretCharacterBytes ∧ 0 < l.secureHold ∧ 0 < l.promptQuiet

instance (l : Limits) : Decidable l.WellFormed := by
  unfold WellFormed; infer_instance

/-- Well-formedness is exactly "every limit, read through `get`, is positive". -/
theorem wellFormed_iff (l : Limits) : l.WellFormed ↔ ∀ k : LimitKind, 0 < l.get k := by
  constructor
  · intro h k
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38⟩ := h
    cases k <;> assumption
  · intro h
    exact ⟨h .side, h .nodes, h .treeDepth, h .children, h .paragraphBytes, h .undo,
      h .fontBytes, h .glyphPoints, h .glyphDepth, h .imageSide, h .eventQueue,
      h .msgsPerFrame, h .clipboard, h .displayReply, h .activationWindow, h .secureDelay,
      h .animDuration, h .springSettle, h .rasterTol, h .vSamples, h .curveSegCap, h .coordLimit, h .arcSegCap, h .maxDashSteps,
      h .audioRate, h .audioQueue, h .audioWrite, h .audioReply, h .audioClip, h .audioStreams,
      h .audioVoices, h .commands, h .commandBytes, h .activations, h .secretLength, h .secretCharacterBytes, h .secureHold,
      h .promptQuiet⟩

/-- In well-formed limits every limit is positive. -/
theorem WellFormed.get_pos {l : Limits} (h : l.WellFormed) (k : LimitKind) : 0 < l.get k :=
  (wellFormed_iff l).mp h k

/-- The defaults of Plan.md §3.7 are well-formed (checked by the kernel with `decide`). -/
theorem default_wellFormed : default.WellFormed := by
  decide

end Limits

end LeanGtk
