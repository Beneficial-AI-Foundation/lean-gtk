<!-- Written by scripts/gen-api-docs.py. Change the docstrings, not this page. -->

# Programs, commands and windows

A program is a model, an `update` function, a `scene` and a list of subscriptions. Commands ask
the host for something; subscriptions bring messages in.

[All pages](README.md)

## LeanGtk.App.Program

Defined in [LeanGtk/App/Program.lean](../../LeanGtk/App/Program.lean).

### `Program`

```lean
structure Program (σ μ ε ρ : Type) : Type
```

A pure model, message, effect and response program.

- `init : σ × List (Cmd μ ε)` — The first model and the commands to run at the start.
- `update : μ → σ → σ × List (Cmd μ ε)` — Handle one message: the new model and the commands to run. Messages arrive one at a time, in order.
- `scene : σ → Scene μ` — The windows for a model. The runtime evaluates it again after messages.
- `subscriptions : σ → List (Sub μ) := fun x => []` — The event sources wanted for a model. A source stays active while the list contains it.
- `onEffect : EffectId → ρ → Option μ := fun x x_1 => none` — Turn the host's reply to an application effect into a message. `none` drops the reply, which is also the default.

### `Program.windows`

```lean
def Program.windows {σ μ ε ρ : Type} (p : Program σ μ ε ρ) (model : σ)
    (lim : Limits := Limits.default) (scale : Scale := Scale.one) : Result (WindowSet μ)
```

Evaluate the scene once for this model and validate every declared
window before the runtime installs any of them.

### `App.simple`

```lean
def App.simple {σ : Type} (init : σ) (view : σ → View (Update σ)) (title : String := "")
    : Program σ (Update σ) Empty Unit
```

Build a command-free application from a model and a view of state transformers.

## LeanGtk.App.Cmd

Defined in [LeanGtk/App/Cmd.lean](../../LeanGtk/App/Cmd.lean).

### `EffectId`

```lean
abbrev EffectId : Type := Nat
```

A host-assigned reference for routing the response to an application effect.

### `TaskId`

```lean
abbrev TaskId : Type := Nat
```

A runtime reference for a background computation.

### `Task`

```lean
structure Task (μ : Type) : Type
```

A pure deferred computation whose result is a message.

- `run : Unit → μ` — The computation. The native drivers run it on another thread, so it does not block the window.

### `DialogMode`

```lean
inductive DialogMode : Type
```

Requested file dialog operation. No path grants are implied by this request.

- `.openFile` — Choose one existing file.
- `.saveFile` — Choose a name for a file to write.
- `.directory` — Choose a folder.

### `DialogRequest`

```lean
structure DialogRequest : Type
```

A dialog request with an application reference for routing later responses.

- `id : Nat` — A number chosen by the application. The answer carries the whole request, so it tells dialogs apart.
- `mode : DialogMode` — What the user is asked to choose.
- `title : String := ""` — The heading. `FileChooser.State.view` replaces a blank title by a standard one for the mode.
- `types : List String := []` — The types of files to offer, as file name extensions without the dot: `["png","jpg","jpeg"]`. Empty offers every file. At most 16, each of 1 to 16 ASCII letters or digits; a request with any other list is refused and counted, and no dialog opens (`checkTypes`). Upper and lower case are the same, and a type may be there twice. Only the part after the last dot counts, so `tar.gz` cannot be asked for: use `gz`. List every spelling, because a file with an extension that is not in the list is not granted, also where the system thinks that `jpeg` and `jpg` are one type. A dialog for a folder ignores the list. The panel of macOS, the dialog of Windows and `FileChooser` offer these types and grant no others. In the dialog of Windows the user can still type another name; the answer is then `.failed`. The name says nothing about the content, so check what you read.

### `NotificationPriority`

```lean
inductive NotificationPriority : Type
```

Requested urgency for a plain-text desktop notification.

- `.low` — Sent to the desktop as `low`.
- `.normal` — Sent as `normal`, the default of a request.
- `.high` — Sent as `high`.
- `.urgent` — Sent as `urgent`.

### `NotificationRequest`

```lean
structure NotificationRequest : Type
```

Add or replace a notification by its application-local identifier.
The portal validates all text before constructing a desktop request.

- `id : String` — Name within the application, 1 to 255 bytes without control characters. A second request with the same name replaces the first notification.
- `title : String` — One line of 1 to 1024 bytes, without control characters.
- `body : String := ""` — Plain text of at most 16 KiB. Line feeds and tabs are allowed. No markup.
- `priority : NotificationPriority := NotificationPriority.normal` — How urgent the desktop should consider it.

### `Cmd`

```lean
inductive Cmd (μ ε : Type) : Type
```

Application requests. Only the host can interpret a value of type ε.
A command that is refused, or that a native driver cannot carry out, has no effect and does not end
the program. The program gets no message about it. The drivers count such commands in the `refused`
field of their statistics.

- `.app (effect : ε)` — Give an application-defined effect to the host. Its reply comes back through `Program.onEffect`.
- `.task (job : Task μ)` — Run a pure computation in the background and send its result as a message. After the window is closed the message no longer arrives, but the computation goes on, because nothing can stop it. A `main` that returns waits for it. One that ends with `IO.Process.exit` does not.
- `.after (delay : Duration) (message : μ)` — Send a message once, `delay` nanoseconds from now.
- `.clipboardWrite (act : UserActivation) (text : String)` — Put text on the clipboard. Needs a recent user action.
- `.clipboardRead (reply : String → μ)` — Read text from the clipboard and send it as a message. A read that fails sends nothing.
- `.openURI (act : UserActivation) (uri : String)` — Ask the desktop to open an address. Needs a recent user action. On X11 only `Driver.runWithPortals` carries it out.
- `.notify (act : UserActivation) (request : NotificationRequest)` — Show or replace a desktop notification. Needs a recent user action. On X11 only `Driver.runWithPortals` carries it out.
- `.removeNotification (act : UserActivation) (id : String)` — Withdraw a notification by its `NotificationRequest.id`. Needs a recent user action, and the same driver as `notify`.
- `.openDialog (act : UserActivation) (request : DialogRequest)` — Ask the host for a file dialog. Needs a recent user action. The macOS driver shows one if its service configuration has a `panel` handler, and the Windows driver if its configuration has a `dialog` handler. On X11, `Driver.runWithPortals` shows the one of the desktop portal. The other drivers show none and count the command as refused. A request whose `types` cannot be used is refused.
- `.startDrag (act : UserActivation) (text : String)` — Start to drag text. Needs a recent user action and a primary button that is still held.
- `.focus (id : NodeId)` — Move the keyboard focus to a node. If that node cannot take the focus, nothing changes.
- `.scrollTo (id : NodeId) (offset : Len) (animation : Option Animation := none)` — Position an installed viewport in logical units. Omit animation to jump.
- `.announce (text : String)` — Text for a screen reader. An embedding host receives it as `Embed.Op.announce`; no native driver passes it on yet.
- `.closeWindow` — Close the window whose message issued the command. Other windows stay open.
- `.quit` — Close all windows and end the application.

## LeanGtk.App.Activation

Defined in [LeanGtk/App/Activation.lean](../../LeanGtk/App/Activation.lean).

### `Instant`

```lean
abbrev Instant : Type := Nat
```

A reading of the runtime's monotonic clock, in nanoseconds.

### `Duration`

```lean
abbrev Duration : Type := Nat
```

A time interval in nanoseconds.

### `UserActivation`

```lean
structure UserActivation : Type
```

An opaque serial scoped to one runtime. Authorization always checks the record.

- `serial : Nat` — Counts the accepted user actions. It carries no authority: the runtime looks up when it issued the number, and accepts it for `Limits.activationWindow` nanoseconds.

## LeanGtk.App.Sub

Defined in [LeanGtk/App/Sub.lean](../../LeanGtk/App/Sub.lean).

### `FrameInfo`

```lean
structure FrameInfo : Type
```

The clock of `Sub.frames`. It counts only while frames run, so it is not the time of day and not
the time since the program started.

- `time : Instant` — Animation time in nanoseconds: the sum of all deltas so far. It never goes back.
- `delta : Duration` — Nanoseconds since the frame before. Zero on the first frame of a subscription, and at most `Host.Config.frameCap` (100 ms by default) after a pause.

### `Appearance`

```lean
structure Appearance : Type
```

Appearance inputs supplied by a host or the headless driver.

- `dark : Bool := false` — The desktop prefers a dark color scheme.
- `highContrast : Bool := false` — The desktop asks for increased contrast.
- `reduceMotion : Bool := false` — The desktop asks for less motion. Transitions and animations then finish at once.
- `textScale : Rat := 1` — Factor for all text sizes. Zero and negative values count as 1.

### `ChosenCommands`

```lean
structure ChosenCommands (μ : Type) : Type
```

The functions `MenuCommands.Command.activated` of a table of commands, for the router. Make it with
`MenuCommands.Table.install` or `MenuCommands.Table.subscription`.

- `keys : List (Option (UserActivation → μ)) := []` — One entry for each binding of the shortcut table, in the same order.
- `rows : List (CommandRef × Option (UserActivation → μ)) := []` — One entry for each command, at its `CommandRef.index`.

### `CommandSet`

```lean
structure CommandSet (μ : Type) : Type
```

The commands of a window: its shortcuts, and what a choice by the user sends.

- `shortcuts : Shortcut.Table μ` — The shortcuts that work in the window.
- `activated : ChosenCommands μ := { }` — The messages that take the token of the user's action.

### `Sub`

```lean
inductive Sub (μ : Type) : Type
```

A pure description of messages requested while the subscription is active.

- `.frames (f : FrameInfo → μ)` — Send a message for every animation frame. The program does not rest while this is in the list.
- `.every (interval : Duration) (msg : μ)` — Send `msg` every `interval` nanoseconds, first after one whole interval. After a delay it is sent once, not once per missed interval.
- `.rawKeys (f : KeyEvent → μ)` — Send every key press and release of the focused window, also those that a control or a shortcut has used.
- `.windowEvents (f : WindowEvent → μ)` — Send the window events of all windows. With this subscription a window stays open on `.closeRequested` until the program closes it. `.inWindow` limits both to one window.
- `.appearance (f : Appearance → μ)` — Send the desktop's appearance settings when the host reports them.
- `.activated (f : Event → UserActivation → μ)` — Send every key press, button press and button release by the user, with the token that commands such as `Cmd.openURI` need. Key repeats do not count.
- `.scale (f : Scale → μ)` — Send the scale of each window, in device pixels per logical pixel. A window tells it with the first view that it shows and then with every view whose scale is another one. It is always the scale with which that view was drawn, so a program that prepares images, for `TiledCanvas` above all, can make them in the right size. `.inWindow` says which window it is. The view comes first and the message right after it, before any new input. So the first view, and the first one after a change, still shows what the model had for the old scale. If the scale can be known earlier, give it to the model at the start. **Order.** At the start the scale comes before the first `.resized`. A driver can also report a new size and a new scale in one input, as macOS, Windows and Wayland do. Then `.resized` comes first and the scale after it: the scale is only told once a view was shown with it, and such a view has to contain the new size. On X11 a change of the scale alone keeps the size in device pixels. The size in logical pixels is then another one, and `.resized` tells it, also before the scale. If no view can be made with the new scale, `.resized` tells the old size again. A program that adds this to its list later gets the present scale with the next view, and so does a window that a changed `.inWindow` names for the first time or again. Of several in the list, one that is added while another is there hears from the next change on.
- `.fullScreen (f : Bool → μ)` — Send whether a window is in full screen, `true` after entering and `false` after leaving, also when the user did it with a control of the system. `.inWindow` limits it to one window. Of the native drivers only that of macOS sends it so far; tests send it with `Headless.fullScreen` and `UITest.App.fullScreen`.
- `.commands (set : CommandSet μ)` — The commands of the window for this model. `MenuCommands.Table.subscription` makes it. Their shortcuts take the place of `Route.Config.shortcuts`, and `MenuCommands.Command.activated` gets its token for a shortcut and for a row of a menu inside the window. It sends nothing by itself. If a list has several for a window, the first one counts.
- `.inWindow (key : WindowKey) (sub : Sub μ)` — Hear `sub` only from the window with this key: `.inWindow (.named "about") (.rawKeys f)` sends the keys of the window "about" and of no other. `Window` gives its window the key `.main`. The drivers with a single window (macOS, Wayland, Windows and the headless ones) call that window `.main`, whatever its key is. A window whose `.windowEvents` nobody hears closes when the user asks for it. So with `.inWindow .main (.windowEvents f)` only the main window stays open on `.closeRequested`. `.frames`, `.every` and `.appearance` belong to the application and not to a window. Inside `.inWindow` they do the same as without it, whether or not the window exists. In nested wrappers all keys must name the same window, otherwise nothing is heard.

### `Sub.bare`

```lean
def Sub.bare {μ : Type} : Sub μ → Sub μ
```

The subscription without its `.inWindow` wrappers.

### `Sub.wrapped`

```lean
def Sub.wrapped {μ : Type} : Sub μ → Bool
```

Whether this is an `.inWindow`.

### `Sub.shared`

```lean
def Sub.shared {μ : Type} : Sub μ → Bool
```

Whether a source belongs to the application and to no window: frames, periods, appearance.

### `Sub.heard`

```lean
def Sub.heard {μ : Type} (here : WindowKey → Bool) : Sub μ → Bool
```

Whether every wrapper names a window that `here` accepts. True without a wrapper.

### `Sub.within`

```lean
def Sub.within {μ : Type} (here : WindowKey → Bool) (sub : Sub μ) : Sub μ
```

The subscription as the windows that `here` accepts hear it. One for another window stays an
`.inWindow`, which no reader of a resolved list reacts to.

### `Sub.resolve`

```lean
def Sub.resolve {μ : Type} (here : WindowKey → Bool) (subs : List (Sub μ)) : List (Sub μ)
```

Resolve a program's list for the windows that `here` accepts: `subs.map (within here)`
(`resolve_eq`). Every entry keeps its place, because a periodic subscription is known by its place
in the list. A list without `.inWindow` is returned after one pass, without a copy.

### `Sub.weigh`

```lean
def Sub.weigh {μ : Type} (n : Nat) : Sub μ → Nat
```

`n` and what a subscription counts for `Limits.nodes`: one, one for each `.inWindow` around it, and for the
commands of a window one for each entry of their lists.

### `Sub.total`

```lean
def Sub.total {μ : Type} (subs : List (Sub μ)) : Nat
```

What a list of subscriptions counts for `Limits.nodes`.

### `CommandSet.Gives`

```lean
structure CommandSet.Gives {μ : Type} (Q : μ → Prop) (set : CommandSet μ) : Prop
```

Every message of these commands satisfies `Q`, with the token of the user's action or without it.

- `shortcuts : ∀ (b : Shortcut.Binding μ), b ∈ set.shortcuts.bindings → Q b.message` — A proof.
- `keys : ∀ (f : UserActivation → μ) (token : UserActivation), some f ∈ set.activated.keys → Q (f token)` — A proof.
- `rows : ∀ (ref : CommandRef) (f : UserActivation → μ) (token : UserActivation), (ref, some f) ∈ set.activated.rows → Q (f token)` — A proof.

### `Sub.Gives`

```lean
def Sub.Gives {μ : Type} (Q : μ → Prop) : Sub μ → Prop
```

Every message of this subscription satisfies `Q`.

## LeanGtk.App.Scene

Defined in [LeanGtk/App/Scene.lean](../../LeanGtk/App/Scene.lean).

### `WindowKey`

```lean
inductive WindowKey : Type
```

Stable identity across scene updates. The default main window and
user-supplied names and numbers occupy distinct key spaces.

- `.main` — The key of a window that names no other, as made by `Window`.
- `.named (name : String)` — A key by name. A blank name or one with a NUL character is an error.
- `.number (id : Nat)` — A key by number, for windows that belong to numbered data.

### `WindowOptions`

```lean
structure WindowOptions : Type
```

Logical client sizes. The initial size applies on creation. Bounds and
the full-screen request remain live when the scene is recomputed. The host
reports actual geometry independently of the request.

- `initial : Option Size := none` — Size of the content when the window opens. Later changes have no effect. `none` takes the driver's size, moved into the bounds. A size outside the bounds is an error.
- `minimum : Option Size := none` — Smallest size the user may choose. `none` sets no bound.
- `maximum : Option Size := none` — Largest size the user may choose. `none` sets no bound.
- `fullScreen : Bool := false` — Ask for full screen while true. The runtime then keeps a strip with the application's name above the content.

### `WindowSpec`

```lean
structure WindowSpec (μ : Type) : Type
```

One window with a typed message channel shared by all its siblings.

- `title : String` — Text of the title bar. It may be empty, but it may not contain a NUL character.
- `content : View μ` — The view that fills the window.
- `key : WindowKey := WindowKey.main` — Which window this is from one scene to the next. Two windows of a scene may not share a key.
- `options : WindowOptions := { }` — Size, bounds and full screen.

### `Scene`

```lean
structure Scene (μ : Type) : Type
```

A primary window with zero or more siblings. Legacy single-window
snapshots read the primary title and content directly.

- `title : String` — Text of the title bar. It may be empty, but it may not contain a NUL character.
- `content : View μ` — The view that fills the window.
- `key : WindowKey := WindowKey.main` — Which window this is from one scene to the next. Two windows of a scene may not share a key.
- `options : WindowOptions := { }` — Size, bounds and full screen.
- `additional : Array (WindowSpec μ) := #[]` — The other windows, in order. A window that the user has closed stays closed while its key is still listed.

### `Window`

```lean
def Window {μ : Type} (title : String) (content : ViewM μ PUnit) : Scene μ
```

Make a single application window. Empty titles are permitted.

### `Scene.addWindow`

```lean
def Scene.addWindow {μ : Type} (s : Scene μ) (key : WindowKey) (title : String)
    (content : ViewM μ PUnit) (options : WindowOptions := { }) : Scene μ
```

Append a sibling without changing the primary or any earlier keys.

## LeanGtk.App.GameLoop

Defined in [LeanGtk/App/GameLoop.lean](../../LeanGtk/App/GameLoop.lean).

### `GameLoop.subscriptions`

```lean
def GameLoop.subscriptions {μ : Type} (frame : FrameInfo → μ) (key : KeyEvent → μ)
    (window : WindowEvent → μ) : List (Sub μ)
```

Observe animation frames, raw transitions and focus barriers together.
Use KeyState.update and KeyState.window on the respective messages.

### `GameLoop.Rate`

```lean
structure GameLoop.Rate : Type
```

Fixed frequency and maximum number of simulation ticks per callback.
A zero cap discards all whole ticks.

- `hz : Nat` — Simulation ticks per second.
- `positive : 0 < hz` — A proof.
- `cap : Nat` — Most ticks in one call. The others are dropped.

### `GameLoop.Clock`

```lean
structure GameLoop.Clock : Type
```

Last accepted timestamp and fractional tick in billionths. Start with
`{}` and restart with `{}` when replacing the simulation.

- `last : Option Instant := none` — `FrameInfo.time` of the latest frame, in nanoseconds. `none` before the first frame, which only starts the clock.
- `fraction : Nat := 0` — The part of the next tick that has already passed, in billionths of a tick.

### `GameLoop.Batch`

```lean
structure GameLoop.Batch : Type
```

A clock update reports overload explicitly. Dropped ticks do not become
a backlog on the next callback.

- `clock : GameLoop.Clock` — The clock to keep for the next frame.
- `steps : Nat` — Ticks to simulate now, at most `Rate.cap`.
- `dropped : Nat` — Ticks that were due but exceed the cap.

### `GameLoop.Clock.advance`

```lean
def GameLoop.Clock.advance (c : GameLoop.Clock) (rate : GameLoop.Rate) (frame : FrameInfo)
    : GameLoop.Batch
```

The first frame sets an anchor. Late and duplicate readings add no time.
Use the absolute timestamp so skipped frame messages still contribute.

### `GameLoop.Batch.run`

```lean
def GameLoop.Batch.run {σ : Type} (b : GameLoop.Batch) (step : σ → σ) (initial : σ) : σ
```

Apply exactly the scheduled number of constant-size updates. Capture
the current polled controller state in the supplied function.

## LeanGtk.App.Storage

Defined in [LeanGtk/App/Storage.lean](../../LeanGtk/App/Storage.lean).

### `Storage.Address`

```lean
structure Storage.Address : Type
```

A logical name in a host-approved scope. Neither string is a path.

- `scope : String` — Names a group of settings. The host decides which scopes a program may use.
- `name : String` — Names one setting in the scope.

### `Storage.Key`

```lean
structure Storage.Key (α : Type) : Type
```

One type and schema version per setting. Bump the version when changing
the encoding, including when another type shares the same Value encoding.

- `address : Storage.Address` — Where the setting is stored.
- `version : Nat := 1` — Version of the encoding. A stored value with another version is reported as unsupported.

### `Storage.Stored`

```lean
structure Storage.Stored : Type
```

The host persists the schema version alongside the storable payload.

- `version : Nat` — `Key.version` at the time of writing.
- `value : Value` — The encoded setting.

### `Storage.Request`

```lean
inductive Storage.Request : Type
```

The complete settings protocol, with no operation on ambient state.

- `.read (address : Storage.Address)` — Read a setting.
- `.write (address : Storage.Address) (item : Storage.Stored)` — Store a setting, replacing the old value.
- `.remove (address : Storage.Address)` — Delete a setting. In `Memory` a missing one is not an error.

### `Storage.Response`

```lean
inductive Storage.Response : Type
```

Missing values, host errors and successful mutations are distinct.

- `.read (address : Storage.Address) (result : Result (Option Storage.Stored))` — The stored item, or `none` if there is none.
- `.write (address : Storage.Address) (result : Result Unit)` — Whether the value was stored.
- `.remove (address : Storage.Address) (result : Result Unit)` — Whether the setting was removed.

### `Storage.Key.encode`

```lean
def Storage.Key.encode {α : Type} [Storable α] (key : Storage.Key α) (x : α) : Storage.Stored
```

Pack a typed value for a write, including writes inside larger effect types.

### `Storage.Key.read`

```lean
def Storage.Key.read {α μ : Type} (key : Storage.Key α) : Cmd μ Storage.Request
```

Ask the host for a setting. Only a successful missing result means absence.

### `Storage.Key.write`

```lean
def Storage.Key.write {α μ : Type} [Storable α] (key : Storage.Key α) (x : α) : Cmd μ Storage.Request
```

Ask the host to persist one value.

### `Storage.Key.remove`

```lean
def Storage.Key.remove {α μ : Type} (key : Storage.Key α) : Cmd μ Storage.Request
```

Ask the host to remove a setting, including one with an obsolete schema.

### `Storage.Key.decode`

```lean
def Storage.Key.decode {α : Type} [Storable α] (key : Storage.Key α) (reply : Storage.Response)
    : Result (Option α)
```

Decode a read reply for this key. Preserve host errors, reject unrelated
responses and require the expected schema before accepting the payload.

### `Storage.Memory`

```lean
structure Storage.Memory : Type
```

An immutable reference host. Retain the returned state across invocations.

- `entries : Std.HashMap Storage.Address Storage.Stored := ∅` — The stored items.

### `Storage.Memory.run`

```lean
def Storage.Memory.run (m : Storage.Memory) : Storage.Request → Storage.Memory × Storage.Response
```

Interpret one explicit request. Reading leaves the store unchanged.
Removing a missing key succeeds and does not create a replacement.

### `Storage.Memory.read`

```lean
def Storage.Memory.read {α : Type} [Storable α] (m : Storage.Memory) (key : Storage.Key α)
    : Result (Option α)
```

Observe a typed key through a read response from the reference host.

## LeanGtk.Core.FileDrop

Defined in [LeanGtk/Core/FileDrop.lean](../../LeanGtk/Core/FileDrop.lean).

### `FileDrop.Grant`

```lean
structure FileDrop.Grant : Type
```

A path from a local file URI. The existential proof retains provenance
without keeping a second copy of the input bytes.

- `path : String` — Absolute path, decoded from the URI. The file was not opened or checked.
- `valid : FileDrop.validPath path = true` — A proof.
- `localUri : ∃ uri, FileDrop.path? uri = some path` — A proof.

## LeanGtk.App.Fs

Defined in [LeanGtk/App/Fs.lean](../../LeanGtk/App/Fs.lean).

### `Grant`

```lean
structure Grant : Type
```

A choice and its provenance, never a handle or an assertion of authority.
The originating dialog includes its identifier and open/save/directory mode.

- `path : String` — The path that the user chose. The file was not opened or checked.
- `dialog : DialogRequest` — The request that the choice answers.

### `FileChooser.Ticket`

```lean
structure FileChooser.Ticket : Type
```

The generation distinguishes a revisit or a retry at the same path.

- `dialog : DialogRequest` — The request that opened the chooser.
- `generation : Nat` — Counts the listings that the chooser has asked for. The first is 0.
- `directory : String` — The folder to list, as a path of the host.

### `FsRequest`

```lean
inductive FsRequest : Type
```

Listing is the only host operation a chooser can request.

- `.list (ticket : FileChooser.Ticket)` — List the ticket's folder. Answer with `FileChooser.Input.reply` and the same ticket.

### `FileChooser.Input`

```lean
inductive FileChooser.Input : Type
```

Hosts report denial or failure as none. User events are scoped like
responses so a delayed row click cannot navigate a different folder.

- `.reply (ticket : FileChooser.Ticket) (entries : Option (Array FileChooser.Entry))` — The entries of the ticket's folder, or `none` if the host could not list it. An answer to an old ticket is ignored.
- `.user (ticket : FileChooser.Ticket) (action : FileChooser.Action)` — What the user did in the chooser. An action on an old listing is ignored.

### `FileChooser.State`

```lean
structure FileChooser.State : Type
```

Back navigation pops a previous prefix length, stopping at the host root.

- `ticket : FileChooser.Ticket` — The current folder and listing request.
- `limits : Limits` — Bounds for names, paths and the number of entries.
- `parents : List Nat := []` — Lengths, in characters, of the paths to go back to. The nearest comes first. Empty in the starting folder.
- `listing : FileChooser.Listing := FileChooser.Listing.loading` — What is known of the current folder.
- `name : String := ""` — The selected file, or the name typed in a save dialog.

### `FileChooser.Output`

```lean
inductive FileChooser.Output : Type
```

A transition either continues with optional host work or finishes.
A terminal none is cancellation. Discard the session after either finish.

- `.active (state : FileChooser.State) (request : Option FsRequest := none)` — The chooser goes on with this state. Give the request, if there is one, to the host.
- `.finished (choice : Option Grant)` — The user confirmed a choice, or cancelled (`none`).

### `FileChooser.start`

```lean
def FileChooser.start (dialog : DialogRequest) (directory : String)
    (limits : Limits := Limits.default) : Result FileChooser.Output
```

Start at the host-selected root after activation. Use a fresh id while
any replies from a previous chooser could still arrive.

### `FileChooser.State.candidate`

```lean
def FileChooser.State.candidate (s : FileChooser.State) : Option String
```

A selection must belong to a successful listing. Saving may also name
a new child. A directory choice names the current folder itself. A file
must have one of the types of the request, if it has any (`DialogRequest.allows`).

### `FileChooser.State.shown`

```lean
def FileChooser.State.shown (s : FileChooser.State) : FileChooser.Listing
```

What the chooser shows of a listing: every folder, and the files that the request allows.

### `FileChooser.step`

```lean
def FileChooser.step (s : FileChooser.State) (i : FileChooser.Input) : FileChooser.Output
```

Only explicit confirmation of the currently displayed selection can
return a grant. A listing reply by itself can never finish a chooser.

### `FileChooser.State.view`

```lean
def FileChooser.State.view {μ : Type} (s : FileChooser.State) (send : FileChooser.Input → μ)
    (listHeight : Len := 192) : View μ
```

Render a chooser and tag its controls with the current request.

## LeanGtk.App.Embed

Defined in [LeanGtk/App/Embed.lean](../../LeanGtk/App/Embed.lean).

### `Embed.Op`

```lean
inductive Embed.Op (μ ε : Type) : Type
```

Only external work leaves the adapter. An application effect remains
a host value paired with its runtime completion identifier.

- `.app (id : EffectId) (effect : ε)` — Carry out an application effect. Answer with `Input.effectDone`, or with `Input.acknowledge` if there is no reply.
- `.task (id : TaskId) (job : Task μ)` — Run a computation in the background and return its message with `Input.taskDone`.
- `.privileged (token : UserActivation) (action : Privileged)` — An operation with a user action that the runtime has just checked. Check it again before a delayed start.
- `.clipboardRead (reply : String → μ)` — Read text from the clipboard. Send `reply text` back with `Input.clipboardReply`.
- `.fieldPaste (ticket : Nat)` — The user pressed the paste key in a text field. Read text from the clipboard and send it back with `Input.pasteReply` and this ticket. A host that ignores this loses nothing but the paste: an unanswered one is in nobody's way, and the next press asks again with another ticket.
- `.announce (text : String)` — Have a screen reader speak this text.

### `Embed.operation`

```lean
def Embed.operation {μ ε : Type} : Commands.Request μ ε → Option (Embed.Op μ ε)
```

Inspect only the execution decision. Denials are already in the output
diagnostics. The runtime handles scheduling, navigation and shutdown.

### `Embed.Batch`

```lean
structure Embed.Batch (μ ε : Type) : Type
```

One delivery channel per operation, with publication, diagnostics,
task cancellation and scheduling separate from the ordered requests.

- `present : Array PresentOp` — Pixels to copy to the window, in order.
- `ops : List (Embed.Op μ ε)` — Work for the host, in the order in which the program asked for it.
- `cancelTasks : List TaskId` — Background tasks whose result is no longer wanted.
- `errors : List Error` — What went wrong in this step, refused commands included.
- `blockedSlots : List Nat` — Positions in the subscription list of the `.every` timers that found no room. The runtime tries them again.
- `published : Bool` — A new frame was made in this step. It may have no changed pixels.
- `frame : Bool` — More drawing is wanted. `wakeAt` says when.
- `wakeAt : Option Instant` — When to send the next `Input.clock` at the latest, on the clock of those inputs. `none` waits for other input.
- `exit : Option UInt32` — The exit code once the program has ended.

### `Embed.batch`

```lean
def Embed.batch {μ ε : Type} (out : HostOutput μ ε) : Embed.Batch μ ε
```

Project a native output exactly once. Retry suffixes stay in the session.

### `Embed.Input`

```lean
inductive Embed.Input (μ ρ : Type) : Type
```

The host can resume pending work or submit a fresh external event.
A message reply is for a validated clipboard callback.

- `.resume` — Go on with unfinished work. Allowed exactly while `Session.more` is true.
- `.native (event : RawEvent)` — A key, pointer, text or window event.
- `.clock (now : Instant)` — The current time in nanoseconds on a clock that never goes back.
- `.taskDone (id : TaskId) (message : μ)` — The result of a background task.
- `.effectDone (id : EffectId) (response : ρ)` — The reply to an application effect, for `Program.onEffect`.
- `.acknowledge (id : EffectId)` — An application effect is finished and has no reply.
- `.clipboardReply (message : μ)` — The message made from the clipboard text.
- `.pasteReply (ticket : Nat) (text : String)` — The text of the clipboard for `Op.fieldPaste ticket`. Decode foreign bytes with `Clipboard.decode` first. A late or second answer, or one with another ticket, does nothing (`field_paste_stale`). A text that is too long is refused as a whole and reported in `Batch.errors`.
- `.appearance (value : Appearance)` — The desktop's appearance settings changed.
- `.scale (value : Scale)` — The window's device pixels per logical pixel changed.

### `Embed.Session`

```lean
structure Embed.Session (σ μ ε ρ : Type) (lim : Limits) : Type
```

Keep exactly the latest session. The host cannot construct a continuation
or supply pending commands through the input interface.

- `program : Program σ μ ε ρ` — The program that runs in this session.
- `state : Runtime.State σ μ lim` — The runtime's state, with the model.
- `deferred : List (Cmd μ ε)` — Commands that found no room yet. They are tried again in every step.
- `pending : Option (HostInput μ ρ)` — Work left from the last input. While there is some, only `Input.resume` is accepted.

### `Embed.Session.ended`

```lean
def Embed.Session.ended {σ μ ε ρ : Type} {lim : Limits} (s : Embed.Session σ μ ε ρ lim) : Bool
```

The program has given its exit code, or the host has submitted `closed` or `disconnected` for the window.
The limits hold until then.

### `Embed.Session.more`

```lean
def Embed.Session.more {σ μ ε ρ : Type} {lim : Limits} (s : Embed.Session σ μ ε ρ lim) : Bool
```

True precisely when the next input must be a resume.

### `Embed.Session.leftover`

```lean
def Embed.Session.leftover {σ μ ε ρ : Type} {lim : Limits} (s : Embed.Session σ μ ε ρ lim)
    : List (Host.Pending μ)
```

The messages that found no room in the queue. The next turn brings them back.

### `Embed.Session.select`

```lean
def Embed.Session.select {σ μ ε ρ : Type} {lim : Limits} (s : Embed.Session σ μ ε ρ lim)
    (input : Embed.Input μ ρ) : Result (HostInput μ ρ)
```

Reject out-of-order calls before changing the runtime. The caller keeps
the original input on error and may resubmit it after draining.

### `Embed.start`

```lean
def Embed.start {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ)
    (cfg : Runtime.Config μ lim) (model : σ) (commands : List (Cmd μ ε) := [])
    : Embed.Session σ μ ε ρ lim × Embed.Batch μ ε
```

Transfer a fresh model and initial commands to an ordinary single-window
session. This entry point deliberately never evaluates program.init.

It has no way to refuse, so it does not check how much the commands ask for. If they are over a limit, every
later step is refused until the end. `startChecked` says so at once.

### `Embed.startChecked`

```lean
def Embed.startChecked {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ)
    (cfg : Runtime.Config μ lim) (model : σ) (commands : List (Cmd μ ε) := []) : Result
    (Embed.Session σ μ ε ρ lim × Embed.Batch μ ε)
```

`start`, if the commands stay within the limits, and otherwise the limit error of `Session.step`. Then there
is no session, and nothing was handed to the host.

### `Embed.startRestricted`

```lean
def Embed.startRestricted {σ μ ε ρ : Type} {lim : Limits}
    (_profile : Windows.Restricted.Profile) (_p : Program σ μ ε ρ)
    (_cfg : Runtime.Config μ lim) (_model : σ) (_commands : List (Cmd μ ε) := []) : Result
    (Embed.Session σ μ ε ρ lim × Embed.Batch μ ε)
```

Embedding refuses a restricted application, whatever the profile grants. In a session the host answers
`Op.clipboardRead` with a message of its own, and nothing ties this message to a grant or to the text that was
read. So there is no session that takes a profile and ignores it. A restricted application needs
`Driver.runRestricted`.

### `Embed.Session.verdict`

```lean
def Embed.Session.verdict {σ μ ε ρ : Type} {lim : Limits} (s : Embed.Session σ μ ε ρ lim)
    (next : HostInput μ ρ) : Result Unit
```

What the limits say to the turn for this input. `Session.step` asks once and keeps the result of the turn.
This is the same question for a statement.

### `Embed.Session.step`

```lean
def Embed.Session.step {σ μ ε ρ : Type} {lim : Limits} (s : Embed.Session σ μ ε ρ lim)
    (input : Embed.Input μ ρ) : Result (Embed.Session σ μ ε ρ lim × Embed.Batch μ ε)
```

Process one input or continuation and return the next host transaction.
A command blocked on capacity is retried on every subsequent step.

A turn over a limit is an error: its commands and those that wait are more than `Limits.commands` or have more
than `Limits.commandBytes` bytes of text, or the window has more than `Limits.activations` live user actions.
Or more than `Limits.nodes` messages found no room in the queue, or the subscriptions count more than that
(`Sub.total`). Nothing of such a turn is kept or handed out, and the host still has the old session. The turn
with the exit
code is never refused. A turn after the window is gone is asked like any other.
