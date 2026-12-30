<!-- Written by scripts/gen-api-docs.py. Change the docstrings, not this page. -->

# Tests without a display

`UITest` drives a program through the same input, layout and paint code as a window. Controls
are found by role and accessible name.

[All pages](README.md)

## LeanGtk.Test.Harness

Defined in [LeanGtk/Test/Harness.lean](../../LeanGtk/Test/Harness.lean).

### `Query`

```lean
inductive Query : Type
```

Accessible role and name, displayed text or a stable retained identity.

- `.button (name : String)` — A button with this accessible name.
- `.textField (name : String)` — A text field with this accessible name.
- `.text (value : String)` — A text, or a text field, that shows exactly this.
- `.role (kind : NodeKind) (name : String)` — A node of this kind with this accessible name.
- `.id (value : NodeId)` — The node with this identity.

### `Element`

```lean
structure Element : Type
```

Visible geometry and control state resolved from the installed tree.

- `id : NodeId` — Identity of the node.
- `name : String` — Its accessible name.
- `text : String` — The text that it shows, or the content of a text field.
- `frame : Rect` — The visible part, in logical pixels of the window.
- `enabled : Bool` — False if the node or a container around it is disabled.

### `UITest.Config`

```lean
structure UITest.Config : Type
```

Dimensions are device pixels at scale one. All files stay with the caller.

- `fonts : LayoutFonts Limits.default` — The fonts to lay out and draw with.
- `width : Nat := 320` — Width of the window in pixels.
- `height : Nat := 200` — Height of the window in pixels.
- `background : Rgba := Rgba.transparent` — The color behind the content.
- `goldens : Array (String × ByteArray) := #[]` — The expected PNG files for `App.expectSnapshot`, by name.
- `record : Bool := false` — Accept every snapshot without comparing. The report then has the new files.

### `UITest.Report`

```lean
structure UITest.Report : Type
```

Snapshots are deterministic RGBA8 PNGs. Replay checks all intermediate
frames, including ones between named assertions.

- `snapshots : Array (String × ByteArray)` — The PNG files of `App.expectSnapshot`, by name, in order.
- `samples : Array Headless.Sample` — What the runtime did in each step.
- `replay : Unit → Result Unit` — Run all inputs again on a new instance of the program and check that every step is the same.

### `UITest.Session`

```lean
inductive UITest.Session : Type 1
```

One launched window. The types stay packaged together across do-notation.

- `.running {σ : Type} {μ : Type} {ε : Type} {ρ : Type} (mode : Runtime.Mode μ) (program : Program σ μ ε ρ) (cfg : Runtime.Config μ Limits.default) (machine : Headless.Machine σ μ ε Limits.default) (trace : Headless.Trace μ ρ)` — The program, its settings, its current state and the inputs so far.

### `UITest.Context`

```lean
structure UITest.Context : Type 1
```

Pure interpreter state local to one test invocation.

- `config : UITest.Config` — The settings of the test.
- `session : Option UITest.Session := none` — The window, once the test has launched one.
- `snapshots : Array (String × ByteArray) := #[]` — The snapshots taken so far.

### `UITest`

```lean
structure UITest (α : Type) : Type 1
```

A fallible pure computation over a test's window and captured snapshots.

- `eval : UITest.Context → Except Error (α × UITest.Context)` — Run the test from a context. The result is an answer and the next context, or the first error.

### `UITest.App`

```lean
structure UITest.App : Type
```

A handle for the single window of this test.

### `UITest.launchWith`

```lean
def UITest.launchWith {σ μ ε ρ : Type} (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (host : Host.Config μ Limits.default := { }) : UITest UITest.App
```

Construct a test window with explicit routing policy for custom controls.

### `UITest.run`

```lean
def UITest.run {α : Type} (cfg : UITest.Config) (script : UITest α) : Result (α × UITest.Report)
```

Execute a test without a display and expose a reproducible transcript.

### `launch`

```lean
def launch {σ μ ε ρ : Type} (p : Program σ μ ε ρ) : UITest UITest.App
```

Launch an ordinary application on the headless runtime.

### `launchLocal`

```lean
def launchLocal {σ μ ε ρ : Type} (p : Program σ (LocalMsg μ) ε ρ) : UITest UITest.App
```

Launch a program whose messages include typed local setters.

### `UITest.App.find`

```lean
def UITest.App.find (_app : UITest.App) (query : Query) : UITest Element
```

Resolve a unique visible element. Ambiguity is explicit so actions never
silently switch between two same-name controls.

### `UITest.App.expect`

```lean
def UITest.App.expect (app : UITest.App) (q : Query) : UITest Unit
```

Require that the displayed window contains an unambiguous match.

### `UITest.App.event`

```lean
def UITest.App.event (_app : UITest.App) (e : RawEvent) : UITest Unit
```

Send a raw event through validation and the same dispatch path as a driver. The key for a paste in a
text field gets the text of the clipboard at once, if there is any.

### `UITest.App.advance`

```lean
def UITest.App.advance (_app : UITest.App) (elapsed : Duration) : UITest Unit
```

Advance monotone time by this many nanoseconds in one scheduler sample.

### `UITest.App.scale`

```lean
def UITest.App.scale (_app : UITest.App) (value : Scale) : UITest Unit
```

Move the window to a screen with this scale. It keeps its size in device pixels, so its size in
logical pixels changes, and `Sub.windowEvents` hears it as `.resized`. Send `.window (.resized size)`
afterwards to give the window another size. Fails if the size is no whole number of 1/64 logical pixels at this scale.

### `UITest.App.fullScreen`

```lean
def UITest.App.fullScreen (_app : UITest.App) (on : Bool) : UITest Unit
```

Tell the program that the window has entered full screen or left it, as a driver does when the
system reports it. Only `Sub.fullScreen` hears it. The window itself does not change.

### `UITest.App.tap`

```lean
def UITest.App.tap (app : UITest.App) (q : Query) : UITest Unit
```

Move to the clipped center, then press and release the primary button.

### `UITest.App.type`

```lean
def UITest.App.type (app : UITest.App) (q : Query) (text : String) : UITest Unit
```

Gain focus by tapping and deliver a real text commit to the focused field.

### `UITest.App.key`

```lean
def UITest.App.key (app : UITest.App) (logical : LogicalKey) (modifiers : Modifiers := { })
    (physical : UInt32 := 1) : UITest Unit
```

Generate paired physical transitions for a logical key.

### `UITest.App.scroll`

```lean
def UITest.App.scroll (app : UITest.App) (q : Query) (delta : Point) : UITest Unit
```

Scroll at an eligible control in logical coordinates.

### `UITest.App.beginMagnify`

```lean
def UITest.App.beginMagnify (app : UITest.App) (q : Query) (change : Int := 0) : UITest Unit
```

Move the pointer to the clipped center of a view and begin a pinch there. Fails if the pinch would
not reach this view, one around it or one inside it: if nobody there has `.onMagnify`, or something
covers it.

### `UITest.App.stepMagnify`

```lean
def UITest.App.stepMagnify (app : UITest.App) (phase : MagnifyPhase) (change : Int := 0) : UITest Unit
```

The next event of the open pinch, at its last place. Fails without one. Use `App.event` for a
stream that is out of order, or to move the place.

### `UITest.App.magnify`

```lean
def UITest.App.magnify (app : UITest.App) (q : Query) (changes : List Int)
    (finish : MagnifyPhase := MagnifyPhase.ended) : UITest Unit
```

A whole pinch over a view: `began`, one `changed` for each number, and the end. A change is in
1/65536 of the scale, so 65536 doubles it and -32768 halves it.

### `UITest.App.pointer`

```lean
def UITest.App.pointer (_app : UITest.App) : UITest PointerShape
```

The shape of the mouse pointer that the window asked its host for last. Move the pointer with
`App.event`, `App.tap` or `App.scroll` first. A new window has the arrow.

### `UITest.clipboard`

```lean
def UITest.clipboard : UITest (Option String)
```

The text of the clipboard, `none` before the first write. A write of the program or of a key in a
text field counts only if it passed the same gate as with a real display.

### `UITest.setClipboard`

```lean
def UITest.setClipboard (text : String) : UITest Unit
```

Put text into the clipboard, as another program would. This is no input: the window does not hear
of it until the user pastes.

### `UITest.App.snapshot`

```lean
def UITest.App.snapshot (_app : UITest.App) : UITest ByteArray
```

Capture exact bytes of the complete displayed frame as a deterministic PNG.

### `UITest.App.expectSnapshot`

```lean
def UITest.App.expectSnapshot (app : UITest.App) (name : String) : UITest Unit
```

Compare a snapshot with supplied golden bytes, or collect it in record mode.

## LeanGtk.Backend.Headless

Defined in [LeanGtk/Backend/Headless.lean](../../LeanGtk/Backend/Headless.lean).

### `Headless.Step`

```lean
structure Headless.Step (μ ε : Type) : Type
```

A step's host transcript and the entire front on publication, even if the
backend received no damaged rectangles.

- `output : HostOutput μ ε` — What the runtime asked the host to do.
- `time : Instant` — The time of the step, in nanoseconds of the test's clock.
- `title : String` — Title of the window.
- `focus : Option NodeId` — The node with the keyboard focus.
- `surface : Option Surface` — The whole image, if this step made a new frame.

### `Headless.Machine`

```lean
structure Headless.Machine (σ μ ε : Type) (lim : Limits) : Type
```

State at a yield to the external host. Keep the unissued command suffix
with its producer until a subsequent completion or clock sample frees space.

- `state : Runtime.State σ μ lim` — The runtime's state, with the model.
- `pending : List (Cmd μ ε)` — Commands that found no room yet. They are tried again with the next input.
- `steps : Array (Headless.Step μ ε)` — The steps caused by the last input, or by the start.
- `clipboard : Option String := none` — The text of the clipboard, `none` before the first write. A test can set it to what another program wrote.
- `ended : Bool := false` — The program has given its exit code, or the window or its connection is gone. No round is refused for a limit then.

### `Headless.Machine.surface`

```lean
def Headless.Machine.surface {σ μ ε : Type} {lim : Limits} (m : Headless.Machine σ μ ε lim)
    : Result Surface
```

Read the actual displayed front, including unchanged pixels.

### `Headless.Machine.png`

```lean
def Headless.Machine.png {σ μ ε : Type} {lim : Limits} (m : Headless.Machine σ μ ε lim)
    : Result ByteArray
```

Encode a complete displayed image for a byte-for-byte golden assertion.

### `Headless.start`

```lean
def Headless.start {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ)
    (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ := Runtime.Mode.ordinary) : Result
    (Headless.Machine σ μ ε lim)
```

Launch a program and process its initial lifecycle batch.

### `Headless.send`

```lean
def Headless.send {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ)
    (m : Headless.Machine σ μ ε lim) (event : HostInput μ ρ)
    (mode : Runtime.Mode μ := Runtime.Mode.ordinary) : Result (Headless.Machine σ μ ε lim)
```

Send one external input and drain all work for that input in order.

## LeanGtk.App.Host

Defined in [LeanGtk/App/Host.lean](../../LeanGtk/App/Host.lean).

### `HostInput`

```lean
inductive HostInput (μ ρ : Type) : Type
```

One host input. Retry carries only the suffix previously returned by the
runtime. A pump drains pending work without generating a clock or input event.

- `.display (bytes : ByteArray)` — Raw bytes from a display server. A backend must decode them; the runtime itself answers with an error.
- `.native (event : RawEvent)` — A decoded key, pointer, text or window event.
- `.clock (now : Instant)` — The current time in nanoseconds. An earlier time than before counts as no change.
- `.taskDone (id : TaskId) (message : μ)` — The result of a background task. It is dropped if the task was cancelled or has already answered.
- `.effectDone (id : EffectId) (response : ρ)` — The reply to an application effect. Unknown and repeated identifiers are ignored.
- `.acknowledge (id : EffectId)` — An application effect is finished and has no reply.
- `.appearance (value : Appearance)` — The desktop's appearance settings.
- `.scale (value : Scale)` — Host device density changed at unchanged physical window dimensions. The program hears the new logical size as `.resized` (`Runtime.State.heed`).
- `.pasted (ticket : Nat) (text : String)` — The text of the clipboard for the request `Commands.Request.fieldPaste ticket`. Without an open paste with this ticket it changes nothing. A host decodes the bytes of the clipboard with `Clipboard.decode` before, as for a command of the program.
- `.retry (pending : List (Host.Pending μ))` — Messages that the last step returned because the queue was full.
- `.pump` — Go on with queued work, without new input.

## LeanGtk.Test.Audio

Defined in [LeanGtk/Test/Audio.lean](../../LeanGtk/Test/Audio.lean).

### `Test.Audio.defaultLongest`

```lean
def Test.Audio.defaultLongest : Nat
```

The longest time a run may cover, unless the test says otherwise: ten minutes.

### `Test.Audio.Config`

```lean
structure Test.Audio.Config : Type
```

How to run a list of requests. Times are in nanoseconds.

- `output : Option Audio.DeviceFormat := none` — The layout and encoding of the device; `none` takes each stream as it is.
- `tick : Nat := 10000000` — The longest step of the clock: 10 ms.
- `limit : Nat := 16777216` — The most bytes recorded of one stream: 16 MiB. What does not fit is counted, and `pcm` and `toWav` refuse such a stream.
- `stop : Option Nat := none` — When to stop; `none` is when everything queued has been played.
- `longest : Nat := Test.Audio.defaultLongest` — The latest time allowed for a request and for `stop`.

### `Test.Audio.Outcome`

```lean
structure Test.Audio.Outcome (lim : Limits) : Type
```

What came of a run.

- `rig : Audio.Null.Rig lim` — The session, the device and the recording at the end.
- `time : Nat := 0` — The time at the end.
- `heard : List (Nat × Audio.StreamId × Audio.Status) := []` — The answers to `start`, `query` and `stop`, each with the time and the stream, the newest first (`answers` has them in order).
- `logged : List (Nat × Error) := []` — The errors for the driver's log, the newest first (`log` has them in order).

### `Test.Audio.Outcome.session`

```lean
def Test.Audio.Outcome.session {lim : Limits} (o : Test.Audio.Outcome lim) : Audio.Session lim
```

The session at the end.

### `Test.Audio.Outcome.answers`

```lean
def Test.Audio.Outcome.answers {lim : Limits} (o : Test.Audio.Outcome lim) : List
    (Nat × Audio.StreamId × Audio.Status)
```

The answers the app got, in order.

### `Test.Audio.Outcome.log`

```lean
def Test.Audio.Outcome.log {lim : Limits} (o : Test.Audio.Outcome lim) : List (Nat × Error)
```

The errors for the driver's log, in order.

### `Test.Audio.Outcome.tracks`

```lean
def Test.Audio.Outcome.tracks {lim : Limits} (o : Test.Audio.Outcome lim) : List Audio.Null.Track
```

The recording of every stream that got a buffer, in the order they first did.

### `Test.Audio.Outcome.tracksOf`

```lean
def Test.Audio.Outcome.tracksOf {lim : Limits} (o : Test.Audio.Outcome lim)
    (id : Audio.StreamId) : List Audio.Null.Track
```

The recordings under an id, one for each time it was started and played.

### `Test.Audio.Outcome.pcm`

```lean
def Test.Audio.Outcome.pcm {lim : Limits} (o : Test.Audio.Outcome lim) (id : Audio.StreamId)
    (nth : Nat := 0) : Result Audio.Pcm
```

The sound of a stream, in the format of the device. `nth` counts the times the id was
started and played, from 0. A recording that did not fit is an error.

### `Test.Audio.Outcome.toWav`

```lean
def Test.Audio.Outcome.toWav {lim : Limits} (o : Test.Audio.Outcome lim) (id : Audio.StreamId)
    (nth : Nat := 0) : Result ByteArray
```

The sound of a stream as a WAV file.

### `Test.Audio.Outcome.status`

```lean
def Test.Audio.Outcome.status {lim : Limits} (o : Test.Audio.Outcome lim) (id : Audio.StreamId)
    : Audio.Status
```

The status of an id now, as a query would answer it.

### `Test.Audio.Outcome.ask`

```lean
def Test.Audio.Outcome.ask {lim : Limits} (o : Test.Audio.Outcome lim) (t : Nat)
    (q : Audio.Request) : Test.Audio.Outcome lim
```

One request at the time `t`.

### `Test.Audio.ticks`

```lean
def Test.Audio.ticks {lim : Limits} (tick : Nat) : Nat → Audio.Null.Rig lim → Audio.Null.Rig lim
```

`n` steps of the clock.

### `Test.Audio.pass`

```lean
def Test.Audio.pass {lim : Limits} (tick : Nat) (r : Audio.Null.Rig lim) (d : Nat)
    : Audio.Null.Rig lim
```

Let `d` nanoseconds pass, in steps of at most `tick`. With nothing playing there is nothing
to do.

### `Test.Audio.playOut`

```lean
def Test.Audio.playOut {lim : Limits} (tick : Nat)
    : Nat → Test.Audio.Outcome lim → Test.Audio.Outcome lim
```

Tick until no stream has frames for the device, at most `n` times. Counts the ticks.

### `Test.Audio.playOutTicks`

```lean
def Test.Audio.playOutTicks (lim : Limits) (tick : Nat) : Nat
```

The ticks in which the fullest queue at the lowest rate is played.

### `Test.Audio.unordered`

```lean
def Test.Audio.unordered : Error
```

The error of a time before the one it follows.

### `Test.Audio.tooLong`

```lean
def Test.Audio.tooLong : Error
```

The error of a time after `Config.longest`.

### `Test.Audio.reach`

```lean
def Test.Audio.reach {lim : Limits} (cfg : Test.Audio.Config) (o : Test.Audio.Outcome lim)
    (t : Nat) : Result (Test.Audio.Outcome lim)
```

Move on to the time `t`.

### `Test.Audio.runAll`

```lean
def Test.Audio.runAll {lim : Limits} (cfg : Test.Audio.Config) : List
    (Nat × Audio.Request) → Test.Audio.Outcome lim → Result (Test.Audio.Outcome lim)
```

The requests in order, each at its time.

### `Test.Audio.Config.check`

```lean
def Test.Audio.Config.check (cfg : Test.Audio.Config) (lim : Limits) : Result Unit
```

The step of the clock is positive, and no stream can have more frames due in one step than
one advance asks for; so no silence is left out of a track.

### `Test.Audio.run`

```lean
def Test.Audio.run (requests : List (Nat × Audio.Request)) (cfg : Test.Audio.Config := { })
    (lim : Limits := Limits.default) : Result (Test.Audio.Outcome lim)
```

Plays the sound requests of a program, each with the time in nanoseconds at which it was
made, on the capture device (Plan.md §5.10). The times count from any start and must not go
back. The first request is at its own time after 0.

### `Test.Audio.Style`

```lean
inductive Test.Audio.Style : Type
```

How the device of a schedule gets its frames.

- `.demand` — It must be fed: `Event.demand`.
- `.credit` — It grants credit: `Event.take`.

### `Test.Audio.Cue`

```lean
inductive Test.Audio.Cue : Type
```

One thing in a schedule.

- `.ask (q : Audio.Request)` — The app asks.
- `.want (id : Audio.StreamId) (frames : Nat)` — The device wants frames for the open stream of this id.

### `Test.Audio.Style.event`

```lean
def Test.Audio.Style.event (style : Test.Audio.Style) (key : Audio.StreamKey)
    (spec : Audio.Spec) (frames : Nat) : Audio.Event
```

The device's side of a cue: the event for the stream.

### `Test.Audio.cue`

```lean
def Test.Audio.cue {lim : Limits} (style : Test.Audio.Style) (o : Test.Audio.Outcome lim)
    (t : Nat) : Test.Audio.Cue → Result (Test.Audio.Outcome lim)
```

One cue at the time `t`.

### `Test.Audio.replayAll`

```lean
def Test.Audio.replayAll {lim : Limits} (style : Test.Audio.Style) : List
    (Nat × Test.Audio.Cue) → Test.Audio.Outcome lim → Result (Test.Audio.Outcome lim)
```

The cues in order.

### `Test.Audio.replay`

```lean
def Test.Audio.replay (style : Test.Audio.Style) (cues : List (Nat × Test.Audio.Cue))
    (output : Option Audio.DeviceFormat := none) (limit : Nat := 16777216)
    (lim : Limits := Limits.default) : Result (Test.Audio.Outcome lim)
```

Plays a schedule of requests and device demands. No clock runs: the times only have to be
in order.

### `Test.Audio.Script`

```lean
structure Test.Audio.Script : Type
```

A schedule, and what every backend must make of it.

- `name : String` — What to call it.
- `cues : List (Nat × Test.Audio.Cue)` — The requests and the demands, with their times in nanoseconds. At one time the demands come first: they are for the time that has passed.
- `sound : List (Audio.StreamId × ByteArray)` — The bytes each stream must hand over, in its own format.
- `final : List (Audio.StreamId × Audio.Status)` — The final status of each stream.

### `Test.Audio.Script.requests`

```lean
def Test.Audio.Script.requests (s : Test.Audio.Script) : List (Nat × Audio.Request)
```

The requests with their times, for a backend that has a device or a clock of its own.

### `Test.Audio.Script.length`

```lean
def Test.Audio.Script.length (s : Test.Audio.Script) : Nat
```

The time of the last cue.

### `Test.Audio.Script.differences`

```lean
def Test.Audio.Script.differences {lim : Limits} (s : Test.Audio.Script)
    (o : Test.Audio.Outcome lim) : List String
```

What is wrong with an outcome, one line for each difference; empty when the backend
conforms.

### `Test.Audio.Script.mono`

```lean
def Test.Audio.Script.mono : Audio.Spec
```

Mono, signed 16-bit, 8 000 Hz: eight frames in a millisecond.

### `Test.Audio.Script.stereo`

```lean
def Test.Audio.Script.stereo : Audio.Spec
```

Stereo, unsigned 8-bit, 8 000 Hz.

### `Test.Audio.Script.ramp`

```lean
def Test.Audio.Script.ramp (start n : Nat) : Audio.Pcm
```

Frames `start` to `start + n` of a rising mono ramp. No two of the first 200 frames are
equal.

### `Test.Audio.Script.stairs`

```lean
def Test.Audio.Script.stairs (start n : Nat) : Audio.Pcm
```

Frames `start` to `start + n` of a rising stereo ramp whose channels differ.

### `Test.Audio.Script.small`

```lean
def Test.Audio.Script.small (overflow : Audio.Overflow) : Audio.StreamConfig
```

A queue of 32 frames (4 ms) and a latency target of 16 (2 ms).

### `Test.Audio.Script.atMs`

```lean
def Test.Audio.Script.atMs (ms : Nat) (cues : List Test.Audio.Cue) : List (Nat × Test.Audio.Cue)
```

Cues at a time in milliseconds.

### `Test.Audio.Script.join`

```lean
def Test.Audio.Script.join (ps : List Audio.Pcm) : ByteArray
```

Buffers one after the other.

### `Test.Audio.Script.conformance`

```lean
def Test.Audio.Script.conformance : Test.Audio.Script
```

The script of the conformance suite (M-11). Three streams, one for each overflow policy:

* stream 0 (mono, `dropNewest`): write, half gain, pause and resume, unity gain, an overflow
  that loses the 8 newest frames, a flush that drops 16, a write after it, and a stop with a
  drain;
* stream 1 (stereo, `dropOldest`): an overflow that loses the 8 oldest frames, and a drain;
* stream 2 (mono, `flush`): an overflow that loses the 16 queued frames, and a stop without a
  drain that loses 8.

### `Test.Audio.Script.all`

```lean
def Test.Audio.Script.all : List Test.Audio.Script
```

The scripts every sound backend runs.
