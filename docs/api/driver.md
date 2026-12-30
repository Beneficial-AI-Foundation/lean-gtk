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
Returns the exit code when the program has ended. A `Cmd.task` can still run then, so a program that uses one
gives the code to `IO.Process.exit`.

### `App.runRestricted`

```lean
def App.runRestricted {σ μ ρ : Type} (profile : Windows.Restricted.Profile)
    (p : Program σ μ Empty ρ) (cfg : Driver.Config)
    (access : Windows.Restricted.Scoped.Access μ := Windows.Restricted.Scoped.Access.scoped (Windows.Restricted.Scoped.Config.standard profile))
    (native : X11.Native.Grant := X11.Native.Grant.ordinary) : IO UInt32
```

Launch with a fixed application profile on Linux X11. Use bundled fonts
and set `sharedMemory := false`. By default every clipboard transfer needs its own grant.
See `Driver.runRestricted` for host grants, for `access` and for `native`.

### `App.runSealed`

```lean
def App.runSealed {σ μ ρ : Type} (profile : Windows.Restricted.Profile)
    (p : Program σ μ Empty ρ) (cfg : Driver.Config) (arguments : List String)
    (access : Windows.Restricted.Scoped.Access μ := Windows.Restricted.Scoped.Access.scoped (Windows.Restricted.Scoped.Config.standard profile))
    : IO UInt32
```

Launch as `App.runRestricted` does, in the sandbox of docs/restricted-linux.md. `arguments` are those of the
program, which `c/lgtk_launch.c` wrote. See `Driver.runSealed`.

## LeanGtk.Driver.Run

Defined in [LeanGtk/Driver/Run.lean](../../LeanGtk/Driver/Run.lean).

### `Driver.bell`

```lean
def Driver.bell (ear : Driver.Posix.Socket) : Driver.XHost.Bell IO Driver.Posix.Socket
```

The waits of the X11 loop, which a byte sent to the other end of `ear` ends too. The bytes are
taken before the wait returns.

### `Driver.run`

```lean
def Driver.run {σ μ ε ρ : Type} (p : Program σ μ ε ρ) (cfg : Driver.Config := { })
    (effect : ε → IO (Option ρ) := fun x => throw (IO.Error.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := Runtime.Mode.ordinary)
    (late : Option (Driver.LateEffects ε ρ) := none) : IO Driver.Stats
```

Run to final server acknowledgement or EOF. Application effects are
interpreted in command order. Tasks run in the background and may be revoked.
This entry point only opens the display connection. On Windows it opens one Win32 window instead
(docs/windows.md); of the settings, those about X11 have no effect there.

With `late` the handler in it takes the effects in place of `effect`, and may leave one to be
answered later from another thread (`Driver.Late`).

### `Driver.target`

```lean
def Driver.target : PlatformCapability.Target
```

The system that the program runs on, with the connection that `run` opens there.

### `Driver.checkTarget`

```lean
def Driver.checkTarget (host adapter : PlatformCapability.Target) : Result Unit
```

Whether a restricted application can start on this host with this adapter. Only X11 on Linux ties every
clipboard transfer to a grant. AppKit, Win32, Wayland and an embedding host have no path for a profile, so
they are refused, also on Linux.

### `Driver.runRestricted`

```lean
def Driver.runRestricted {σ μ ρ : Type} (profile : Windows.Restricted.Profile)
    (p : Program σ μ Empty ρ) (cfg : Driver.Config)
    (access : Windows.Restricted.Scoped.Access μ := Windows.Restricted.Scoped.Access.scoped (Windows.Restricted.Scoped.Config.standard profile))
    (adapter : PlatformCapability.Target := PlatformCapability.Target.linuxX11)
    (native : X11.Native.Grant := X11.Native.Grant.ordinary) : IO Driver.Stats
```

Run a restricted application on Linux X11. Choose the profile and the
configuration in trusted host code. Set `sharedMemory := false` and leave
`fontDirectory` unset. The host still resolves the local display, reads its
authority file when configured, queries settings and uses the bundled fonts.
There is no effect handler, late channel, desktop bus or input-method grant.

Every clipboard transfer needs a grant of its own: one window, one gesture of
the user and one deadline. A field paste needs `fieldPaste` in the profile. An
application read also needs a recipient, which the host registers with
`.scoped {reads := .application, recipient := some r}`. `Cmd.clipboardRead` is
refused then. For a program that uses this command, choose `.classOnly`: there
the profile alone decides for all requests of a class.

A host that chooses between adapters passes its choice as `adapter`. Every other one than `.linuxX11`, and
every other system, is refused before anything else happens (`runRestricted_refused`).

`native` limits which display and which authority file the start may open, however they were named.
`{displays := .only 7, authority := .only "/run/app/auth"}` pins both, and `{}` permits neither. A start
outside it ends with an error before it opens either. By default any local display and any file may be named,
as for an ordinary program. An unsupported grant
fails before display setup. The restriction
covers application requests. The host and its native calls require separate
deployment controls.

### `Driver.sealedArguments`

```lean
def Driver.sealedArguments : List String → Result (Nat × String)
```

What `c/lgtk_launch.c` hands to the program: the number of the display and the path of the authority file.

### `Driver.runSealed`

```lean
def Driver.runSealed {σ μ ρ : Type} (profile : Windows.Restricted.Profile)
    (p : Program σ μ Empty ρ) (cfg : Driver.Config) (number : Nat) (authority : String)
    (access : Windows.Restricted.Scoped.Access μ := Windows.Restricted.Scoped.Access.scoped (Windows.Restricted.Scoped.Config.standard profile))
    : IO Driver.Stats
```

Run a restricted application in the sandbox of docs/restricted-linux.md, on Linux X11. The program has to be
started by `c/lgtk_launch.c`. In any other process this throws before the first use of `p`, and so it does if any
part of the sandbox is missing.

The grant has exactly the display and the authority file that are given here. What the settings and the
environment name must be the same two, or the start is refused. The rest is as for `runRestricted`.

### `Driver.runWithBus`

```lean
def Driver.runWithBus {σ μ ε ρ : Type} (p : Program σ μ ε ρ) (bus : Driver.Bus σ μ)
    (cfg : Driver.Config := { })
    (effect : ε → IO (Option ρ) := fun x => throw (IO.Error.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := Runtime.Mode.ordinary)
    (late : Option (Driver.LateEffects ε ρ) := none) : IO Driver.Stats
```

Explicitly grant a second Unix connection and trusted pure service
callbacks alongside the display. Check Stats.busError on return. `late` is as in `run`.

### `Driver.runWithPortals`

```lean
def Driver.runWithPortals {σ μ ε ρ : Type} (p : Program σ μ ε ρ) (address : DBus.Address)
    (complete : Portal.Dispatch.Completion → Option μ) (cfg : Driver.Config := { })
    (effect : ε → IO (Option ρ) := fun x => throw (IO.Error.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := Runtime.Mode.ordinary)
    (late : Option (Driver.LateEffects ε ρ) := none) : IO Driver.Stats
```

Grant OpenURI, notification and file dialog access on a dedicated local bus.
Completion messages target only the originating window generation.

`Cmd.openDialog` shows the file chooser of the desktop portal, with the window as its parent. `complete`
gets `.dialog owner outcome` once for each accepted request: `.selected grant`, `.cancelled request` or
`.failed request reason`. On `.failed` a program can show its own `FileChooser`. One dialog can be open at
a time. It may stay open as long as the user likes, and is closed with its window. A folder needs a portal
with version 3 of the file chooser.

`late` is as in `run`.

### `Driver.runWithIBus`

```lean
def Driver.runWithIBus {σ μ ε ρ : Type} (p : Program σ μ ε ρ) (address : DBus.Address)
    (cfg : Driver.Config := { })
    (effect : ε → IO (Option ρ) := fun x => throw (IO.Error.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := Runtime.Mode.ordinary) (timeout : Duration := 250000000)
    (late : Option (Driver.LateEffects ε ρ) := none) : IO Driver.Stats
```

Explicitly grant a dedicated local IBus endpoint for public editors.
On connection failure continue with local input and report Stats.busError.
The physical-key timeout is in ns, bounded by the secure input delay.
`late` is as in `run`.

## LeanGtk.Driver.Late

Defined in [LeanGtk/Driver/Late.lean](../../LeanGtk/Driver/Late.lean).

### `Driver.Late`

```lean
structure Driver.Late (ρ : Type) : Type
```

Answers to effects from other threads, for one run. Make it before the run, and give it to
`Driver.run` with a handler that may say `.later` (`LateEffects`).

It serves one run, because effect ids start again in the next one. A second run with the same
value, at the same time or afterwards, throws before it opens anything, also if the first one
could not start.

### `Driver.Late.new`

```lean
def Driver.Late.new {ρ : Type} : BaseIO (Driver.Late ρ)
```

Make the queue for one run.

### `Driver.Late.answer`

```lean
def Driver.Late.answer {ρ : Type} (late : Driver.Late ρ) (id : EffectId) (reply : Option ρ)
    : BaseIO (Result Unit)
```

Answer an effect that the handler left with `.later`: with a reply, or with `none` to finish it
without a message. Call it from any thread or task, also before the handler has returned. It does
not wait for the loop and never throws.

`.ok` means that the answer is on its way to the loop. The loop refuses an answer for an id that
does not wait (unknown, answered before, its window closed) and counts it in `Stats.refused`.

`.error` means that the answer was dropped here and nothing was counted:
* `.notFound`: no run is in progress, because it has not begun or has ended.
* `.limitExceeded`: `Limits.eventQueue` (4096) answers already wait for the loop. The effect still
  waits, so the same answer can be given again later.

### `Driver.Late.take`

```lean
def Driver.Late.take {ρ : Type} (late : Driver.Late ρ) : BaseIO (Option (EffectId × Option ρ))
```

For a driver: the oldest answer that waits, once. Returns immediately.

### `Driver.Late.serve`

```lean
def Driver.Late.serve {ρ α : Type} (late : Driver.Late ρ) (wake : IO Unit) (use : IO α) : IO α
```

For a driver: accept answers during `use`. `wake` runs on the thread that answers and must end
the present or the next wait of the loop. It must not block and must not use this `Late`; what it
throws is ignored. Throws if this `Late` has served a run.

### `Driver.LateEffects`

```lean
structure Driver.LateEffects (ε ρ : Type) : Type
```

What a run needs to answer effects later. The handler runs in the loop, like the ordinary effect
handler and in place of it, and must not wait. After `.later` the program gets the message when
`late.answer` is called with the same id. Fill it as `some ⟨late,fun id e => …⟩`.

- `late : Driver.Late ρ`
- `handler : EffectId → ε → IO (Backend.Jobs.Answer ρ)`

### `Driver.Late.within`

```lean
def Driver.Late.within {ε ρ α : Type} (wake : IO Unit) (late : Option (Driver.LateEffects ε ρ))
    (use : IO α) : IO α
```

For a driver: run its loop, which `wake` wakes for late answers as in `Late.serve`. Without late
effects nothing is added to the loop.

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
- `refused : Nat := 0` — Commands that were refused, or that this driver cannot carry out, cursors that the X server did not give, late answers for which no effect waited, and key tables of XKB that could not be read. They do not end the run.
- `refusal : Option Error := none` — Why the first of them was. The commands come before the late answers.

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

### `Driver.Mac.wake`

```lean
def Driver.Mac.wake : IO Unit
```

End the present or the next wait of the loop, from any thread. It does not wait for the window. `run` calls
it for late answers; a host with a loop of its own over `operations` calls it after it has put an answer where
`Jobs.Ops.arrived` finds it.

### `Driver.Mac.operations`

```lean
def Driver.Mac.operations {μ ε ρ : Type} (effect : ε → IO (Option ρ)) (about : Bool := false)
    (late : Option (Driver.LateEffects ε ρ) := none) : Mac.Loop.Ops IO μ ε ρ
    (_root_.Task μ)
```

The native operations of `run`, for a host that runs `Mac.Loop` itself. `about` says that the program has a
message for About. With `late`, the loop must run in `Late.within wake late`.

### `Driver.Mac.run`

```lean
def Driver.Mac.run {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ)
    (cfg : Mac.Loop.Config μ lim)
    (effect : ε → IO (Option ρ) := fun x => throw (IO.Error.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := Runtime.Mode.ordinary)
    (services : Mac.Service.Config σ μ := { })
    (late : Option (Driver.LateEffects ε ρ) := none) : IO Mac.Loop.Stats
```

Run one window on the client worker launched by scripts/macos-lean.sh.
Frames go through reused surfaces unless the configuration turns them off.
With `late` the handler in it takes the effects in place of `effect`, and may leave one to be answered later
from another thread (`Driver.Late`).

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
- `mergeInput : Bool := true` — Take input that waited while a frame was built as one record where `Mac.Merge` allows it. So a program that is slower than its input keeps up with it. What it gives up: of pointer moves with the same modifiers, also during a drag, it gets only the last place. Precise scrolls (a trackpad) at one place and in one direction arrive as one with the sum of the distances, so a control that moves one step for each scroll moves fewer steps. The changes of a pinch at one place and in one direction arrive as one with their product. Everything else arrives one by one and in order, also the clicks of a wheel, and nothing is merged across it. A secure action waits for its delay again after merged input. Turn it off in a program that needs every position, for example to draw with the pointer.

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
- `refused : Nat := 0` — Commands that were refused or that this driver cannot carry out, records of `Service.optional` that were refused, choices in the system menu whose row is gone, changed or disabled (`Error.notFound "row of a menu choice"`), accessibility actions of an older tree whose view is gone or no longer offers them, paths of file panels that were refused, records and names of files from outside that were refused, pastes into a text field for which the clipboard had no text or too much of it, changes of full screen that no report followed, refused texts of input methods, shapes of the mouse pointer that the host refused, and late answers that no effect waited for. They do not end the run.
- `refusal : Option Error := none` — Why the first of them was.
- `unchanged : Nat := 0` — Publications that changed no pixel and were not presented. `frames` does not count them.
- `merged : Nat := 0` — Records of the input that were merged into the one after them and not delivered on their own. Zero without `Config.mergeInput`.

## LeanGtk.Backend.Mac.Service

Defined in [LeanGtk/Backend/Mac/Service.lean](../../LeanGtk/Backend/Mac/Service.lean).

### `Mac.Service.Config`

```lean
structure Mac.Service.Config (σ μ : Type) : Type
```

What the macOS driver does for the program besides the window. Each service is off unless the
program sets it here.

- `menu : Option (σ → MenuCommands.Table μ) := none` — The commands of the menu bar with their shortcuts, built together for each published model. With no menu, the application's configured routing policy is untouched.
- `title : String → String := id` — The heading in the menu bar for the key of a group in `menu`.
- `appearance : Bool := false` — Follow the settings of macOS for dark mode, contrast, reduced motion and text size.
- `accessibility : Bool := false` — Publish installed accessibility nodes and accept their checked actions.
- `pasteboard : Bool := false` — Open the clipboard to the program: for copy, cut and paste in text fields, and for `Cmd.clipboardRead` and `Cmd.clipboardWrite`. A write still needs a recent user action. When this is off, each of them is refused and counted in `Stats.refused`, and a cut still deletes the text in its field.
- `panel : Option (Mac.Panels.Completion → μ) := none` — Opt into panels by mapping validated results to application messages.
- `about : Option μ := none` — The message for About in the application menu. Without it the row opens the standard panel of macOS.
- `opened : Option (FileDrop.Grant → μ) := none` — The message for a file that the user opened with the app: in the Finder with a double click or Open With, or by a drop on the icon of the app. One for each file, in order, after the first frame. The `Info.plist` of the app says which types it opens. Without a handler such files are refused and counted. It brings no `UserActivation`.

## LeanGtk.Driver.Wayland

Defined in [LeanGtk/Driver/Wayland.lean](../../LeanGtk/Driver/Wayland.lean).

### `Driver.Wayland.run`

```lean
def Driver.Wayland.run {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ)
    (cfg : Wayland.Loop.Config μ lim)
    (effect : ε → IO (Option ρ) := fun x => throw (IO.Error.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := Runtime.Mode.ordinary)
    (late : Option (Driver.LateEffects ε ρ) := none)
    (authentication : Option (Driver.Authentication.Grant ε ρ) := none)
    : IO Wayland.Loop.Stats
```

Run one window using the supplied absolute socket path and shared memory
budget. Close the endpoint, mappings, pipes and queued descriptors on every exit.

With `late` the handler in it takes the effects in place of `effect`, and may leave one to be
answered later from another thread (`Driver.Late`).

With `authentication` the requests in the effects of the program go to the authentication service of the desktop
(`Driver.Authentication`, docs/authentication.md), and not to `effect` or `late`. From such a request on the program
gets no keys, until the user presses a button of the pointer or types nothing for `Limits.promptQuiet` after the end of
the request (`Authentication.Hold`). If this run ends before that, the next run in this process begins without keys,
whatever its arguments are. A run that is open already in another thread does not learn of it.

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
- `refused : Nat := 0` — Commands that were refused, or that this driver cannot carry out, and transfers of the clipboard that failed. They do not end the run. A read counts once if the program or the field got no text: there was nothing to read, the owner failed or took too long, or the bytes were too many or no UTF-8. A text for another program counts once if that program did not take all of it: it went away, it took longer than `Limits.activationWindow`, its descriptor could not be written, or 8 others were being served. A text that is still being taken when the run ends is not counted. At the end the late answers that no effect waited for, and the effects over the limit, are added (`Jobs.State.refused`).
- `refusal : Option Error := none` — Why the first of them was.
