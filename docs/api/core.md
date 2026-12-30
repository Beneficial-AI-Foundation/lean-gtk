<!-- Written by scripts/gen-api-docs.py. Change the docstrings, not this page. -->

# Errors and limits

Failures are values. Every bound of the toolkit is a field of `Limits`.

[All pages](README.md)

## LeanGtk.Core.Error

Defined in [LeanGtk/Core/Error.lean](../../LeanGtk/Core/Error.lean).

### `Error`

```lean
inductive Error : Type
```

A failure in the verified tree (Plan.md §3.7). Every constructor carries enough data to
say what went wrong; none carries a closure, so errors compare with `DecidableEq`.

- `.limitExceeded (kind : LimitKind) (value : Nat) (bound : Nat)` — `value` exceeds the limit `kind`, whose active bound is `bound`.
- `.malformed (source : String) (offset : Nat) (message : String)` — Untrusted input from `source` (e.g. `"font"`, `"png"`, `"x11"`) is malformed at byte `offset`: `message` says how.
- `.unsupported (what : String)` — A well-formed input uses a feature the toolkit does not implement.
- `.invalidArgument (what : String)` — A caller passed an argument outside a function's domain.
- `.notFound (what : String)` — A looked-up item (resource, node, glyph, atom, …) does not exist.
- `.protocol (source : String) (message : String)` — A peer (display server, D-Bus, …) named by `source` broke its protocol: `message` says how.
- `.secretRefused` — A field for a secret, such as a password, refused a text. This says neither why nor how long the text was, because everybody who sees the error would learn it.

### `Result`

```lean
abbrev Result (α : Type) : Type := Except Error α
```

The result of a fallible computation in the verified tree.

## LeanGtk.Core.Limits

Defined in [LeanGtk/Core/Limits.lean](../../LeanGtk/Core/Limits.lean).

### `LimitKind`

```lean
inductive LimitKind : Type
```

One constructor per field of `Limits` (Plan.md §3.7), used to say which limit an error
refers to.

- `.side` — `Limits.side`: surface side, device pixels.
- `.nodes` — `Limits.nodes`: nodes per window.
- `.treeDepth` — `Limits.treeDepth`: tree depth.
- `.children` — `Limits.children`: children per node.
- `.paragraphBytes` — `Limits.paragraphBytes`: bytes in one paragraph.
- `.undo` — `Limits.undo`: undo steps.
- `.fontBytes` — `Limits.fontBytes`: bytes in one font file.
- `.glyphPoints` — `Limits.glyphPoints`: points in one glyph outline.
- `.glyphDepth` — `Limits.glyphDepth`: composite glyph nesting depth.
- `.imageSide` — `Limits.imageSide`: image side, pixels.
- `.eventQueue` — `Limits.eventQueue`: events in the input queue.
- `.msgsPerFrame` — `Limits.msgsPerFrame`: messages handled per frame.
- `.clipboard` — `Limits.clipboard`: bytes in a clipboard or drop payload.
- `.displayReply` — `Limits.displayReply`: bytes in one display-server reply.
- `.activationWindow` — `Limits.activationWindow`: user-activation window, nanoseconds.
- `.secureDelay` — `Limits.secureDelay`: secure-action delay, nanoseconds.
- `.animDuration` — `Limits.animDuration`: animation duration cap, nanoseconds.
- `.springSettle` — `Limits.springSettle`: spring settle cap, nanoseconds.
- `.rasterTol` — `Limits.rasterTol`: raster flattening tolerance, subpixel units (1/256 px).
- `.vSamples` — `Limits.vSamples`: raster sample rows per pixel row.
- `.curveSegCap` — `Limits.curveSegCap`: raster chords per cubic.
- `.coordLimit` — `Limits.coordLimit`: raster coordinate limit (subpixel units).
- `.arcSegCap` — `Limits.arcSegCap`: raster chords per pen quarter-ellipse.
- `.maxDashSteps` — `Limits.maxDashSteps`: raster dash steps per path.
- `.audioRate` — `Limits.audioRate`: sound sample rate, frames per second.
- `.audioQueue` — `Limits.audioQueue`: frames queued in one sound stream.
- `.audioWrite` — `Limits.audioWrite`: bytes in one sound write request.
- `.audioReply` — `Limits.audioReply`: bytes in one frame from the sound server.
- `.audioClip` — `Limits.audioClip`: bytes in one sound file or clip.
- `.audioStreams` — `Limits.audioStreams`: sound streams open in one session.
- `.audioVoices` — `Limits.audioVoices`: voices in one voice pool.
- `.commands` — `Limits.commands`: commands waiting or decided in one turn of a session.
- `.commandBytes` — `Limits.commandBytes`: bytes of text in those commands.
- `.activations` — `Limits.activations`: live user activations of one window.
- `.secretLength` — `Limits.secretLength`: characters in a field for a secret.
- `.secretCharacterBytes` — `Limits.secretCharacterBytes`: bytes in one character of a field for a secret.
- `.secureHold` — `Limits.secureHold`: longest press on a secure action, nanoseconds.
- `.promptQuiet` — `Limits.promptQuiet`: time without a key after a password prompt, nanoseconds.

### `Limits`

```lean
structure Limits : Type
```

The resource limits of Plan.md §3.7. All sizes are counts or bytes; all durations are
`Nat` nanoseconds. An app may lower them; `Limits.default` holds the table's values.

- `side : Nat` — Largest surface side, in device pixels. Default 16 384.
- `nodes : Nat` — Most nodes in one window's tree. Default 2²⁰. Also the most subscriptions of a program, and the most messages of one turn that may wait outside the queue.
- `treeDepth : Nat` — Deepest tree, in levels. Default 256.
- `children : Nat` — Most children of one node. Default 2²⁰.
- `paragraphBytes : Nat` — Most bytes in one paragraph of text. Default 2²⁴.
- `undo : Nat` — Most undo steps kept by an editing buffer. Default 1 000.
- `fontBytes : Nat` — Most bytes in one font file. Default 64 MiB.
- `glyphPoints : Nat` — Most points in one glyph outline. Default 65 535.
- `glyphDepth : Nat` — Deepest nesting of composite glyphs. Default 8.
- `imageSide : Nat` — Largest decoded image side, in pixels. Default 16 384.
- `eventQueue : Nat` — Most events in the input queue. Default 4 096.
- `msgsPerFrame : Nat` — Most messages handled in one frame. Default 1 024.
- `clipboard : Nat` — Most bytes in one clipboard or drop payload. Default 16 MiB.
- `displayReply : Nat` — Most bytes in one reply from the display server. Default 16 MiB.
- `activationWindow : Nat` — How long a user activation stays valid, in nanoseconds. Default 5 s.
- `secureDelay : Nat` — How long a secure action must be visible before it accepts a press, in nanoseconds. Default 500 ms.
- `animDuration : Nat` — Longest animation, in nanoseconds. Default 60 s.
- `springSettle : Nat` — Longest time a spring may take to settle, in nanoseconds. Default 10 s.
- `rasterTol : Nat` — Flattening tolerance per coordinate, in subpixel units (1/256 px). Default 26 (about 0.1 px).
- `vSamples : Nat` — Sample rows per pixel row (vertical anti-aliasing levels; the filler clamps to 1 to 16). Default 4.
- `curveSegCap : Nat` — Most chords one cubic is flattened into (values below 1 act as 1). Default 512.
- `coordLimit : Nat` — Device coordinates are clamped to this many subpixel units (1/256 px) either side of 0. Default 2^30.
- `arcSegCap : Nat` — Most chords per quarter of the stroke pen ellipse (values below 1 act as 1). Default 64.
- `maxDashSteps : Nat` — Most dash steps in one stroked path (above it the stroke is drawn solid). Default 100 000.
- `audioRate : Nat` — Highest sample rate of a sound stream or clip, in frames per second. Default 192 000.
- `audioQueue : Nat` — Most frames queued in one sound stream; a stream's own cap is at most this. Default 2¹⁸.
- `audioWrite : Nat` — Most bytes of PCM in one write request. Default 1 MiB.
- `audioReply : Nat` — Most bytes in one frame received from the sound server. Default 64 KiB.
- `audioClip : Nat` — Most bytes accepted from one sound file, and in one decoded clip. Default 64 MiB.
- `audioStreams : Nat` — Most sound streams open in one session. Default 8.
- `audioVoices : Nat` — Most voices in one voice pool. Default 64.
- `commands : Nat := 65536` — Most commands of one session that wait or are decided in one turn, over all windows. Default 65 536.
- `commandBytes : Nat := 67108864` — Most bytes of UTF-8 text in those commands. Default 64 MiB.
- `activations : Nat := 65536` — Most user activations of one window that have not expired. Default 65 536.
- `secretLength : Nat := 16384` — Most characters (extended grapheme clusters) in a field for a secret, such as a password. Default 16 384. Whoever lowers `paragraphBytes` should lower this too: the product with `secretCharacterBytes` should not be above it. Otherwise a text can be refused because of its bytes, which shows more of it than its length.
- `secretCharacterBytes : Nat := 1024` — Most bytes of UTF-8 in one character of such a field. A letter has 1 to 4 and the longest emoji about 40, but a character may have any number of accents. Default 1 024.
- `secureHold : Nat := 10000000000` — How long a press on a secure action may last, in nanoseconds. A press that is held this long or longer is cancelled, and its release does nothing. Default 10 s. Lower it with care: some people need seconds for one click.
- `promptQuiet : Nat := 2000000000` — After a question to the authentication service of the desktop, keys come back to the program when none was pressed for this time, in nanoseconds. A press of the pointer brings them back at once. Default 2 s: longer than the gaps between the keys of somebody who types a password, and short enough for somebody without a pointer, who has to wait. Somebody who stops for longer in the middle of a password is not protected. Raise it for people who type slowly.

### `Limits.default`

```lean
def Limits.default : Limits
```

The default limits: the values of the table in Plan.md §3.7. A closed top-level constant,
so its large literals are built once.

## LeanGtk.Core.Storable

Defined in [LeanGtk/Core/Storable.lean](../../LeanGtk/Core/Storable.lean).

### `Storable`

```lean
class Storable (α : Type) : Type
```

Types whose values can be stored as a `Value` and read back unchanged.

- `encode : α → Value` — The value stored for `x`.
- `decode : Value → Option α` — Reads a stored value back; `none` when it is not the encoding of any `x`.
- `decode_encode : ∀ (x : α), Storable.decode (Storable.encode x) = some x` — Reading back what was stored gives the original.
