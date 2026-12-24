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

- `init : σ × List (Cmd μ ε)`
- `update : μ → σ → σ × List (Cmd μ ε)`
- `scene : σ → Scene μ`
- `subscriptions : σ → List (Sub μ) := fun x => []`
- `onEffect : EffectId → ρ → Option μ := fun x x_1 => none`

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

- `run : Unit → μ`

### `DialogMode`

```lean
inductive DialogMode : Type
```

Requested file dialog operation. No path grants are implied by this request.

`.openFile`, `.saveFile`, `.directory`

### `DialogRequest`

```lean
structure DialogRequest : Type
```

A dialog request with an application reference for routing later responses.

- `id : Nat`
- `mode : DialogMode`
- `title : String := ""`

### `NotificationPriority`

```lean
inductive NotificationPriority : Type
```

Requested urgency for a plain-text desktop notification.

`.low`, `.normal`, `.high`, `.urgent`

### `NotificationRequest`

```lean
structure NotificationRequest : Type
```

Add or replace a notification by its application-local identifier.
The portal validates all text before constructing a desktop request.

- `id : String`
- `title : String`
- `body : String := ""`
- `priority : NotificationPriority := NotificationPriority.normal`

### `Cmd`

```lean
inductive Cmd (μ ε : Type) : Type
```

Application requests. Only the host can interpret a value of type ε.

- `.app (effect : ε)`
- `.task (job : Task μ)`
- `.after (delay : Duration) (message : μ)`
- `.clipboardWrite (act : UserActivation) (text : String)`
- `.clipboardRead (reply : String → μ)`
- `.openURI (act : UserActivation) (uri : String)`
- `.notify (act : UserActivation) (request : NotificationRequest)`
- `.removeNotification (act : UserActivation) (id : String)`
- `.openDialog (act : UserActivation) (request : DialogRequest)`
- `.startDrag (act : UserActivation) (text : String)`
- `.focus (id : NodeId)`
- `.scrollTo (id : NodeId) (offset : Len) (animation : Option Animation := none)` — Position an installed viewport in logical units. Omit animation to jump.
- `.announce (text : String)`
- `.closeWindow`
- `.quit`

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

- `serial : Nat`

## LeanGtk.App.Sub

Defined in [LeanGtk/App/Sub.lean](../../LeanGtk/App/Sub.lean).

### `FrameInfo`

```lean
structure FrameInfo : Type
```

Monotone frame time and elapsed interval in nanoseconds.

- `time : Instant`
- `delta : Duration`

### `Appearance`

```lean
structure Appearance : Type
```

Appearance inputs supplied by a host or the headless driver.

- `dark : Bool := false`
- `highContrast : Bool := false`
- `reduceMotion : Bool := false`
- `textScale : Rat := 1`

### `Sub`

```lean
inductive Sub (μ : Type) : Type
```

A pure description of messages requested while the subscription is active.

- `.frames (f : FrameInfo → μ)`
- `.every (interval : Duration) (msg : μ)`
- `.rawKeys (f : KeyEvent → μ)`
- `.windowEvents (f : WindowEvent → μ)`
- `.appearance (f : Appearance → μ)`
- `.activated (f : Event → UserActivation → μ)`

## LeanGtk.App.Scene

Defined in [LeanGtk/App/Scene.lean](../../LeanGtk/App/Scene.lean).

### `WindowKey`

```lean
inductive WindowKey : Type
```

Stable identity across scene updates. The default main window and
user-supplied names and numbers occupy distinct key spaces.

- `.main`
- `.named (name : String)`
- `.number (id : Nat)`

### `WindowOptions`

```lean
structure WindowOptions : Type
```

Logical client sizes. The initial size applies on creation. Bounds and
the full-screen request remain live when the scene is recomputed. The host
reports actual geometry independently of the request.

- `initial : Option Size := none`
- `minimum : Option Size := none`
- `maximum : Option Size := none`
- `fullScreen : Bool := false`

### `WindowSpec`

```lean
structure WindowSpec (μ : Type) : Type
```

One window with a typed message channel shared by all its siblings.

- `title : String`
- `content : View μ`
- `key : WindowKey := WindowKey.main`
- `options : WindowOptions := { }`

### `Scene`

```lean
structure Scene (μ : Type) : Type
```

A primary window with zero or more siblings. Legacy single-window
snapshots read the primary title and content directly.

- `title : String`
- `content : View μ`
- `key : WindowKey := WindowKey.main`
- `options : WindowOptions := { }`
- `additional : Array (WindowSpec μ) := #[]`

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

- `hz : Nat`
- `positive : 0 < hz` — A proof.
- `cap : Nat`

### `GameLoop.Clock`

```lean
structure GameLoop.Clock : Type
```

Last accepted timestamp and fractional tick in billionths. Start with
`{}` and restart with `{}` when replacing the simulation.

- `last : Option Instant := none`
- `fraction : Nat := 0`

### `GameLoop.Batch`

```lean
structure GameLoop.Batch : Type
```

A clock update reports overload explicitly. Dropped ticks do not become
a backlog on the next callback.

- `clock : GameLoop.Clock`
- `steps : Nat`
- `dropped : Nat`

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

- `scope : String`
- `name : String`

### `Storage.Key`

```lean
structure Storage.Key (α : Type) : Type
```

One type and schema version per setting. Bump the version when changing
the encoding, including when another type shares the same Value encoding.

- `address : Storage.Address`
- `version : Nat := 1`

### `Storage.Stored`

```lean
structure Storage.Stored : Type
```

The host persists the schema version alongside the storable payload.

- `version : Nat`
- `value : Value`

### `Storage.Request`

```lean
inductive Storage.Request : Type
```

The complete settings protocol, with no operation on ambient state.

- `.read (address : Storage.Address)`
- `.write (address : Storage.Address) (item : Storage.Stored)`
- `.remove (address : Storage.Address)`

### `Storage.Response`

```lean
inductive Storage.Response : Type
```

Missing values, host errors and successful mutations are distinct.

- `.read (address : Storage.Address) (result : Result (Option Storage.Stored))`
- `.write (address : Storage.Address) (result : Result Unit)`
- `.remove (address : Storage.Address) (result : Result Unit)`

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

- `entries : Std.HashMap Storage.Address Storage.Stored := ∅`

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

- `path : String`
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

- `path : String`
- `dialog : DialogRequest`

### `FileChooser.Ticket`

```lean
structure FileChooser.Ticket : Type
```

The generation distinguishes a revisit or a retry at the same path.

- `dialog : DialogRequest`
- `generation : Nat`
- `directory : String`

### `FsRequest`

```lean
inductive FsRequest : Type
```

Listing is the only host operation a chooser can request.

- `.list (ticket : FileChooser.Ticket)`

### `FileChooser.Input`

```lean
inductive FileChooser.Input : Type
```

Hosts report denial or failure as none. User events are scoped like
responses so a delayed row click cannot navigate a different folder.

- `.reply (ticket : FileChooser.Ticket) (entries : Option (Array FileChooser.Entry))`
- `.user (ticket : FileChooser.Ticket) (action : FileChooser.Action)`

### `FileChooser.State`

```lean
structure FileChooser.State : Type
```

Back navigation pops a previous prefix length, stopping at the host root.

- `ticket : FileChooser.Ticket`
- `limits : Limits`
- `parents : List Nat := []`
- `listing : FileChooser.Listing := FileChooser.Listing.loading`
- `name : String := ""`

### `FileChooser.Output`

```lean
inductive FileChooser.Output : Type
```

A transition either continues with optional host work or finishes.
A terminal none is cancellation. Discard the session after either finish.

- `.active (state : FileChooser.State) (request : Option FsRequest := none)`
- `.finished (choice : Option Grant)`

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
a new child. A directory choice names the current folder itself.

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

- `.app (id : EffectId) (effect : ε)`
- `.task (id : TaskId) (job : Task μ)`
- `.privileged (token : UserActivation) (action : Privileged)`
- `.clipboardRead (reply : String → μ)`
- `.announce (text : String)`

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

- `present : Array PresentOp`
- `ops : List (Embed.Op μ ε)`
- `cancelTasks : List TaskId`
- `errors : List Error`
- `blockedSlots : List Nat`
- `published : Bool`
- `frame : Bool`
- `wakeAt : Option Instant`
- `exit : Option UInt32`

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

- `.resume`
- `.native (event : RawEvent)`
- `.clock (now : Instant)`
- `.taskDone (id : TaskId) (message : μ)`
- `.effectDone (id : EffectId) (response : ρ)`
- `.acknowledge (id : EffectId)`
- `.clipboardReply (message : μ)`
- `.appearance (value : Appearance)`
- `.scale (value : Scale)`

### `Embed.Session`

```lean
structure Embed.Session (σ μ ε ρ : Type) (lim : Limits) : Type
```

Keep exactly the latest session. The host cannot construct a continuation
or supply pending commands through the input interface.

- `program : Program σ μ ε ρ`
- `state : Runtime.State σ μ lim`
- `deferred : List (Cmd μ ε)`
- `pending : Option (HostInput μ ρ)`

### `Embed.Session.more`

```lean
def Embed.Session.more {σ μ ε ρ : Type} {lim : Limits} (s : Embed.Session σ μ ε ρ lim) : Bool
```

True precisely when the next input must be a resume.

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

### `Embed.Session.step`

```lean
def Embed.Session.step {σ μ ε ρ : Type} {lim : Limits} (s : Embed.Session σ μ ε ρ lim)
    (input : Embed.Input μ ρ) : Result (Embed.Session σ μ ε ρ lim × Embed.Batch μ ε)
```

Process one input or continuation and return the next host transaction.
A command blocked on capacity is retried on every subsequent step.
