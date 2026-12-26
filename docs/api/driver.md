<!-- Written by scripts/gen-api-docs.py. Change the docstrings, not this page. -->

# Running a program

`App.run` opens a program on the local X11 display. The other entry points take effects, other
display systems or desktop services. What each of them may reach is in [safety.md](../safety.md).

[All pages](README.md)

## LeanGtk.Driver.App

Defined in [LeanGtk/Driver/App.lean](../../LeanGtk/Driver/App.lean).

### `App.run`

```lean
def App.run {σ μ ρ : Type} (p : Program σ μ Empty ρ) (cfg : Driver.Config := { }) : IO UInt32
```

Launch an app in an X11 window, or on Windows in a Win32 window, with no application-defined effects.

## LeanGtk.Driver.Run

Defined in [LeanGtk/Driver/Run.lean](../../LeanGtk/Driver/Run.lean).

### `Driver.run`

```lean
def Driver.run {σ μ ε ρ : Type} (p : Program σ μ ε ρ) (cfg : Driver.Config := { })
    (effect : ε → IO (Option ρ) := fun x => throw (IO.Error.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := Runtime.Mode.ordinary) : IO Driver.Stats
```

Run to final server acknowledgement or EOF. Application effects are
interpreted in command order. Tasks run in the background and may be revoked.
This entry point only opens the display connection. On Windows it opens one Win32 window instead
(docs/windows.md); of the settings, those about X11 have no effect there.

### `Driver.runWithBus`

```lean
def Driver.runWithBus {σ μ ε ρ : Type} (p : Program σ μ ε ρ) (bus : Driver.Bus σ μ)
    (cfg : Driver.Config := { })
    (effect : ε → IO (Option ρ) := fun x => throw (IO.Error.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := Runtime.Mode.ordinary) : IO Driver.Stats
```

Explicitly grant a second Unix connection and trusted pure service
callbacks alongside the display. Check Stats.busError on return.

### `Driver.runWithPortals`

```lean
def Driver.runWithPortals {σ μ ε ρ : Type} (p : Program σ μ ε ρ) (address : DBus.Address)
    (complete : Portal.Dispatch.Completion → Option μ) (cfg : Driver.Config := { })
    (effect : ε → IO (Option ρ) := fun x => throw (IO.Error.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := Runtime.Mode.ordinary) : IO Driver.Stats
```

Grant OpenURI and notification access on a dedicated local bus.
Completion messages target only the originating window generation.

### `Driver.runWithIBus`

```lean
def Driver.runWithIBus {σ μ ε ρ : Type} (p : Program σ μ ε ρ) (address : DBus.Address)
    (cfg : Driver.Config := { })
    (effect : ε → IO (Option ρ) := fun x => throw (IO.Error.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := Runtime.Mode.ordinary) (timeout : Duration := 250000000)
    : IO Driver.Stats
```

Explicitly grant a dedicated local IBus endpoint for public editors.
On connection failure continue with local input and report Stats.busError.
The physical-key timeout is in ns, bounded by the secure input delay.

## LeanGtk.Backend.X11.Loop

Defined in [LeanGtk/Backend/X11/Loop.lean](../../LeanGtk/Backend/X11/Loop.lean).

### `Driver.Config`

```lean
structure Driver.Config : Type
```

Local startup grants. Durations are ns. Stop after the first upload plus
the requested duration. Empty authority explicitly selects anonymous setup.

- `fontDirectory : Option FontDirectory := none` — A folder with more fonts to load at the start. `none` uses only the bundled fonts.
- `display : Option String := none` — The local X11 display, such as `:0` or `:1.0`. `none` reads `$DISPLAY`.
- `authority : Option String := none` — Path of the Xauthority file. `none` reads `$XAUTHORITY`, or else `~/.Xauthority`, and connects without credentials if neither is there. An empty string connects without credentials.
- `size : Size := { w := 640, h := 480 }` — Size of the content, in logical pixels, for windows without `WindowOptions.initial`. It is moved into the bounds of the window.
- `scale : Option Scale := none` — Device pixels per logical pixel for every window. `none` follows the monitor of each window, or else the `Xft.dpi` resource, or else is 1.
- `background : Rgba := Rgba.ofRgb 255 255 255` — The color behind the content of every window.
- `interval : Duration := 16666667` — Nanoseconds between animation frames, by default 1/60 second. A program at rest draws no frames.
- `stopAfter : Option Duration := none` — Quit this many nanoseconds after the first frame was sent, for tests and measurements. `none` runs until the program ends.
- `applicationName : String := "LeanGtk"` — Name in the strip above full-screen windows, and for the input method. It is not the window title.
- `windowClass : String := "LeanGtk"` — On X11, the class of every window. The desktop groups windows by it and finds the menu entry whose `StartupWMClass` is the same. Printable Latin-1, not empty.
- `icons : Array Image := #[]` — On X11, the icon of every window, in one or several sizes. The desktop picks the best one. Elsewhere the icon comes with the installed program (`docs/tutorial.md`).
- `sharedMemory : Bool := true` — Draw through memory shared with a server on this machine that offers MIT-SHM 1.2. False sends every pixel over the socket and never asks for the extension.
- `vsync : Bool := false` — Let an X11 server with the Present extension pace animations by its refreshes instead of the timer. Off by default, and then the extension is never asked for. Without the extension, after a refusal and while answers are late, the timer paces them (`docs/perf/pacing.md`).
- `latching : Bool := false` — Let a frame on X11 show the newest waiting pointer sample instead of the oldest. With it on you promise that nothing outside the window tree depends on intermediate positions. Dragging, hover handlers, gestures and secure targets still get every sample. Off by default (`docs/perf/latency.md`).

### `Driver.Stats`

```lean
structure Driver.Stats : Type
```

Complete nonempty frames flushed to the socket, with monotone ns samples.
These are client submissions, independent of server scanout.

- `code : UInt32 := 0` — The exit code. 0 is a normal end, 1 a lost display connection before the program started.
- `frames : Nat := 0` — Number of window frames sent.
- `first : Instant := 0` — When the first frame was sent, in nanoseconds of the monotonic clock. Zero if there was none.
- `last : Instant := 0` — When the latest frame was sent, on the same clock.
- `busError : Option Error := none` — The first terminal bus failure, independent of the application's exit status.
- `refused : Nat := 0` — Commands that were refused, or that this driver cannot carry out. They do not end the run.
- `refusal : Option Error := none` — Why the first of them was.

### `Driver.Stats.elapsed`

```lean
def Driver.Stats.elapsed (s : Driver.Stats) : Instant
```

Nanoseconds spanning frames minus one intervals.

### `Driver.settings`

```lean
def Driver.settings {σ μ : Type} (address : DBus.Address) : Driver.Bus σ μ
```

Opt into the settings portal with `Driver.runWithBus app (Driver.settings address)`.
This dedicated grant neither reads application snapshots nor captures commands.
As with other explicit bus grants, a failure to open the socket fails startup.
After connection, owner loss and disconnect remove only the portal layer.
The display retains XSETTINGS even when a portal preference masks it.

## LeanGtk.Tree.FontDiscovery

Defined in [LeanGtk/Tree/FontDiscovery.lean](../../LeanGtk/Tree/FontDiscovery.lean).

### `FontDirectory`

```lean
structure FontDirectory : Type
```

Explicit local startup authority. Entry and byte budgets can only lower the
defaults. Prefer a named face per semantic style or keep its embedded primary.

- `path : String` — Absolute path of the folder, without `.`, `..` or empty parts. Only files directly in it that end in `.ttf` are read. On Windows it starts with a drive, as in `C:/fonts` or `C:\\fonts`.
- `maxEntries : Nat := 256` — Most entries that the folder may have, files of other types included. Values above 256 count as 256.
- `maxBytes : Nat := Limits.default.fontBytes` — Most bytes of all font files together. Values above the default count as the default.
- `prefer : Font → Option FontDiscovery.Request := fun x => none` — The font to use for a text style, by name. If `none`, or if the folder does not have it, the bundled font stays first.

## LeanGtk.Driver.Mac

Defined in [LeanGtk/Driver/Mac.lean](../../LeanGtk/Driver/Mac.lean).

### `Driver.Mac.room`

```lean
def Driver.Mac.room : IO Size
```

The largest content that a window can have on the main screen between the menu bar and the Dock, in logical pixels. Ask for
it before `run`, to choose the size of a window that must fit.

### `Driver.Mac.run`

```lean
def Driver.Mac.run {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ)
    (cfg : Mac.Loop.Config μ lim)
    (effect : ε → IO (Option ρ) := fun x => throw (IO.Error.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := Runtime.Mode.ordinary)
    (services : Mac.Service.Config σ μ := { }) : IO Mac.Loop.Stats
```

Run one window on the client worker launched by scripts/macos-lean.sh.
Frames go through reused surfaces unless the configuration turns them off.

## LeanGtk.Backend.Mac.Loop

Defined in [LeanGtk/Backend/Mac/Loop.lean](../../LeanGtk/Backend/Mac/Loop.lean).

### `Mac.Loop.Config`

```lean
structure Mac.Loop.Config (μ : Type) (lim : Limits) : Type
```

Initial size in whole points. The first event supplies the actual
device dimensions. Durations and absolute clock readings are nanoseconds.
Stop after the first acknowledged frame plus the requested duration.

- `backend : Mac.Backend.Config μ lim` — Fonts, background and the other settings of the runtime.
- `size : Size := { w := 640, h := 480 }` — Size of the content, in points, for a window without `WindowOptions.initial`.
- `stopAfter : Option Duration := none` — Close the window this many nanoseconds after the first frame. `none` runs until the program ends.
- `checkFrames : Bool := false` — Read every frame back and compare it with what was drawn. A difference ends the run with an error. For tests.
- `layerSurfaces : Bool := true` — Show frames through reused surfaces. Without them every frame copies the whole image, as it also does when no surface can be had.

### `Mac.Loop.Stats`

```lean
structure Mac.Loop.Stats : Type
```

Count successful layer uploads and exact model-layer comparisons.
Neither count establishes screen scanout. The other frames went through the
image path.

- `frames : Nat := 0` — Number of frames shown.
- `checked : Nat := 0` — Frames that were read back and found equal. Zero without `Config.checkFrames`.
- `code : UInt32 := 0` — The exit code. 0 is a normal end.
- `surfaces : Nat := 0` — Frames shown through a surface.
- `reused : Nat := 0` — Those among them whose surface had shown an earlier frame.
- `refused : Nat := 0` — Commands that were refused or that this driver cannot carry out, and records of `Service.optional` that were refused. They do not end the run.
- `refusal : Option Error := none` — Why the first of them was.

## LeanGtk.Driver.Wayland

Defined in [LeanGtk/Driver/Wayland.lean](../../LeanGtk/Driver/Wayland.lean).

### `Driver.Wayland.run`

```lean
def Driver.Wayland.run {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ)
    (cfg : Wayland.Loop.Config μ lim)
    (effect : ε → IO (Option ρ) := fun x => throw (IO.Error.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := Runtime.Mode.ordinary) : IO Wayland.Loop.Stats
```

Run one window using the supplied absolute socket path and shared memory
budget. Close the endpoint, mappings and queued descriptors on every exit.

## LeanGtk.Backend.Wayland.Loop

Defined in [LeanGtk/Backend/Wayland/Loop.lean](../../LeanGtk/Backend/Wayland/Loop.lean).

### `Wayland.Loop.Config`

```lean
structure Wayland.Loop.Config (μ : Type) (lim : Limits) : Type
```

Host-supplied absolute socket path and total bytes available across
the current and draining mappings. Stop after the first upload plus the
specified duration in nanoseconds, or run until close.

- `backend : Wayland.Backend.Config μ lim` — Fonts, window size, background and the other settings of the runtime.
- `path : String` — Absolute path of the compositor's socket, at most 107 bytes.
- `poolBudget : Nat` — Most bytes of shared memory for frames, between 1 and 4294967295.
- `stopAfter : Option Duration := none` — Close the window this many nanoseconds after the first frame. `none` runs until the program ends.

### `Wayland.Loop.Stats`

```lean
structure Wayland.Loop.Stats : Type
```

Count uploads only when the entire associated batch reached the socket.

- `frames : Nat := 0` — Number of frames sent.
- `code : UInt32 := 0` — The exit code. 0 is a normal end.
- `disconnected : Bool := false` — Whether the compositor ended the connection.
- `refused : Nat := 0` — Commands that were refused, or that this driver cannot carry out. They do not end the run.
- `refusal : Option Error := none` — Why the first of them was.
