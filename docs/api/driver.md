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

Launch a local X11 app with no application-defined effects.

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
This entry point only opens the display connection.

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

- `fontDirectory : Option FontDirectory := none`
- `display : Option String := none`
- `authority : Option String := none`
- `size : Size := { w := 640, h := 480 }`
- `scale : Option Scale := none`
- `background : Rgba := Rgba.ofRgb 255 255 255`
- `interval : Duration := 16666667`
- `stopAfter : Option Duration := none`
- `applicationName : String := "LeanGtk"`
- `sharedMemory : Bool := true` — Draw through memory shared with a server on this machine that offers MIT-SHM 1.2. False sends every pixel over the socket and never asks for the extension.
- `vsync : Bool := false` — Let an X11 server with the Present extension pace animations by its refreshes instead of the timer. Off by default, and then the extension is never asked for. Without the extension, after a refusal and while answers are late, the timer paces them (`docs/perf/pacing.md`).
- `latching : Bool := false` — Let a frame on X11 show the newest waiting pointer sample instead of the oldest. With it on you promise that nothing outside the window tree depends on intermediate positions. Dragging, hover handlers, gestures and secure targets still get every sample. Off by default (`docs/perf/latency.md`).

### `Driver.Stats`

```lean
structure Driver.Stats : Type
```

Complete nonempty frames flushed to the socket, with monotone ns samples.
These are client submissions, independent of server scanout.

- `code : UInt32 := 0`
- `frames : Nat := 0`
- `first : Instant := 0`
- `last : Instant := 0`
- `busError : Option Error := none` — The first terminal bus failure, independent of the application's exit status.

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

- `path : String`
- `maxEntries : Nat := 256`
- `maxBytes : Nat := Limits.default.fontBytes`
- `prefer : Font → Option FontDiscovery.Request := fun x => none`

## LeanGtk.Driver.Mac

Defined in [LeanGtk/Driver/Mac.lean](../../LeanGtk/Driver/Mac.lean).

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

- `backend : Mac.Backend.Config μ lim`
- `size : Size := { w := 640, h := 480 }`
- `stopAfter : Option Duration := none`
- `checkFrames : Bool := false`
- `layerSurfaces : Bool := true` — Show frames through reused surfaces. Without them every frame copies the whole image, as it also does when no surface can be had.

### `Mac.Loop.Stats`

```lean
structure Mac.Loop.Stats : Type
```

Count successful layer uploads and exact model-layer comparisons.
Neither count establishes screen scanout. The other frames went through the
image path.

- `frames : Nat := 0`
- `checked : Nat := 0`
- `code : UInt32 := 0`
- `surfaces : Nat := 0` — Frames shown through a surface.
- `reused : Nat := 0` — Those among them whose surface had shown an earlier frame.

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

- `backend : Wayland.Backend.Config μ lim`
- `path : String`
- `poolBudget : Nat`
- `stopAfter : Option Duration := none`

### `Wayland.Loop.Stats`

```lean
structure Wayland.Loop.Stats : Type
```

Count uploads only when the entire associated batch reached the socket.

- `frames : Nat := 0`
- `code : UInt32 := 0`
- `disconnected : Bool := false`
