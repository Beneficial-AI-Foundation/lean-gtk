<!-- Written by scripts/gen-api-docs.py. Change the docstrings, not this page. -->

# Input, gestures and shortcuts

Most programs need only the handlers of the controls. These types appear in raw key and window
subscriptions, drags, drops and shortcuts.

[All pages](README.md)

## LeanGtk.Event.Keys

Defined in [LeanGtk/Event/Keys.lean](../../LeanGtk/Event/Keys.lean).

### `Modifiers`

```lean
structure Modifiers : Type
```

Modifier and lock state attached to a key or pointer sample.

- `shift : Bool := false` — Shift is held.
- `control : Bool := false` — Control is held.
- `alt : Bool := false` — Alt is held. On macOS this is Option.
- `meta : Bool := false` — Meta (Super) is held. On macOS this is Command.
- `capsLock : Bool := false` — Caps Lock is on.
- `numLock : Bool := false` — Num Lock is on. The macOS backend never reports it.

### `LogicalKey`

```lean
inductive LogicalKey : Type
```

Layout-dependent meaning of a key. Keep unrecognized symbols for raw subscribers.

- `.character (value : Char)` — A key that produces a character, as the keyboard layout and the held modifiers give it.
- `.enter` — Enter or Return, also on the keypad.
- `.escape` — The Escape key.
- `.space` — The space bar.
- `.tab` — The Tab key.
- `.backspace` — Delete the character before the caret.
- `.delete` — Delete the character after the caret.
- `.insert` — The Insert key.
- `.left` — The left arrow.
- `.right` — The right arrow.
- `.up` — The up arrow.
- `.down` — The down arrow.
- `.home` — The Home key.
- `.end` — The End key.
- `.pageUp` — The Page Up key.
- `.pageDown` — The Page Down key.
- `.shift` — A Shift key itself.
- `.control` — A Control key itself.
- `.alt` — An Alt key itself. On macOS this is Option.
- `.meta` — A Meta (Super) key itself. On macOS this is Command.
- `.capsLock` — Caps Lock itself.
- `.numLock` — Num Lock itself.
- `.function (number : Nat)` — A function key. F1 has number 1.
- `.other (symbol : UInt32)` — A key without a name here. `symbol` is the keysym on X11 and the key code on macOS.

### `CompositionKey`

```lean
inductive CompositionKey : Type
```

An opt-in local Compose key is processed by the focused editor in
the physical event's own dispatch. It has no separate text companion.
A continuation can never start a sequence on a replacement editor.

- `.plain` — An ordinary key.
- `.start` — The key starts a compose sequence.
- `.continuation` — The key belongs to a compose sequence that has started.

### `KeyEvent`

```lean
structure KeyEvent : Type
```

One physical key transition. Auto-repeat presses are explicitly distinguishable.

- `physical : UInt32` — The key's number on the platform: X11 keycode, Linux evdev code, macOS key code or Windows scan code. It does not depend on the keyboard layout.
- `logical : LogicalKey` — What the key means in the current layout.
- `down : Bool` — True for a press, false for a release.
- `modifiers : Modifiers := { }` — The modifiers reported with the event.
- `repeat : Bool := false` — A further press sent because the key is held.
- `composition : CompositionKey := CompositionKey.plain` — Whether the key belongs to a compose sequence.

## LeanGtk.Event.KeyState

Defined in [LeanGtk/Event/KeyState.lean](../../LeanGtk/Event/KeyState.lean).

### `KeyState`

```lean
structure KeyState (lim : Limits) : Type
```

Keys currently held for one window. The input queue budget bounds the
number of distinct simultaneous presses, even with missing releases.

### `KeyState.empty`

```lean
def KeyState.empty (lim : Limits := Limits.default) : KeyState lim
```

No keys are initially pressed.

### `KeyState.pressed`

```lean
def KeyState.pressed {lim : Limits} (s : KeyState lim) (code : UInt32) : Bool
```

Poll by physical code, independent of modifiers and keyboard layout.

### `KeyState.update`

```lean
def KeyState.update {lim : Limits} (s : KeyState lim) (key : KeyEvent) : Result
    (KeyState lim × KeyEvent)
```

Apply one raw sample and return its edge, preserving explicit repeat
presses and identifying repeated downs from hosts without a repeat bit.
A stray release is harmless and always clears the corresponding physical key.

### `KeyState.window`

```lean
def KeyState.window {lim : Limits} (s : KeyState lim) (event : WindowEvent) : KeyState lim
```

Feed window subscriptions too. Focus loss and other input reset barriers
invalidate held keys whose releases may now go to another window.

## LeanGtk.Event.Input

Defined in [LeanGtk/Event/Input.lean](../../LeanGtk/Event/Input.lean).

### `PointerAction`

```lean
inductive PointerAction : Type
```

Per-window pointer transitions. Each backend supplies a stable byte per button.

- `.enter` — The pointer came into the window.
- `.leave` — The pointer left the window.
- `.move` — The pointer moved.
- `.down (button : UInt8)` — A button was pressed. 1 is the primary, 2 the middle and 3 the secondary button.
- `.up (button : UInt8)` — A button was released.

### `PointerEvent`

```lean
structure PointerEvent : Type
```

Pointer coordinates use signed logical lengths, including outside during a grab.

- `action : PointerAction` — What happened.
- `position : Point` — Where, in logical pixels from the top left corner of the content. Outside the window it can be negative.
- `modifiers : Modifiers := { }` — The modifier keys at that moment.
- `gestureTimeMs : Option UInt32 := none` — Optional wrapping device timestamp for measuring pointer gestures. It is untrusted and must never supply the runtime or activation clock.

### `ScrollEvent`

```lean
structure ScrollEvent : Type
```

Scroll displacement and the pointer position to hit-test.

- `position : Point` — Where the pointer is, in logical pixels from the top left corner of the content.
- `delta : Point` — How far to scroll, in logical pixels. Positive values go right and down in the content. One step of a wheel is 48 on X11.
- `modifiers : Modifiers := { }` — The modifier keys at that moment.
- `precise : Bool := false` — The device reports fine distances, as a touchpad does. False for the steps of a wheel on X11.

### `TextEvent`

```lean
inductive TextEvent : Type
```

Committed text and a separate composition buffer with a scalar cursor.

- `.commit (text : String)` — Finished text to insert.
- `.preedit (text : String) (cursor : Nat)` — Unfinished text of an input method. `cursor` counts characters (Unicode scalars) from its start.
- `.cancel` — Drop the unfinished text.
- `.replace (old : String) (new : String)` — Put `new` in the place of `old`, which an input method wrote a moment ago, as the accent menu of a held key does on macOS. It is carried out only if `old` stands directly before the caret, nothing is selected and there is no unfinished text. Otherwise nothing changes, and `new` is not inserted either. A secure field ignores it. `TextBuffer.exchange` has the exact conditions.

### `WindowEvent`

```lean
inductive WindowEvent : Type
```

Window lifecycle, focus, exposure and geometry notifications.

- `.focus (active : Bool)` — The window got (`true`) or lost the keyboard focus.
- `.mapped` — The window became visible.
- `.unmapped` — The window was hidden, for example minimized.
- `.disconnected` — The connection to the display server ended. The program ends as well.
- `.closeRequested` — The user asked to close the window. Without a `Sub.windowEvents` subscription it closes.
- `.closed` — The window is gone.
- `.resized (size : Size)` — The content has this new size, in logical pixels.
- `.expose` — The window's pixels were lost and must be drawn again. The runtime does that by itself.

### `RawEvent`

```lean
inductive RawEvent : Type
```

Stream input after backend decoding, before clamping and validation.

- `.pointer (sample : PointerEvent)` — The pointer moved, or a button changed.
- `.scroll (sample : ScrollEvent)` — A wheel or touchpad scrolled.
- `.magnify (sample : MagnifyEvent)` — Two fingers pinched on a trackpad.
- `.key (sample : KeyEvent)` — A key was pressed or released.
- `.text (sample : TextEvent)` — Text from the keyboard or an input method.
- `.window (sample : WindowEvent)` — A change of the window itself.

### `Event`

```lean
structure Event : Type
```

Keep cancellation releases distinct from physical input for handlers and activation.

- `raw : RawEvent` — The event, with coordinates and sizes limited to the allowed range.
- `synthetic : Bool := false` — Made by the runtime to complete the stream, for example the release of a button when the focus is lost. It never counts as a user action.

## LeanGtk.View.Gesture

Defined in [LeanGtk/View/Gesture.lean](../../LeanGtk/View/Gesture.lean).

### `Drag.onChanged`

```lean
def Drag.onChanged {μ : Type} (changed : Point → μ) (minimumDistance : Len := 3) : DragGesture μ
```

Receive the total window-space displacement on each recognized motion.
The default threshold is three logical pixels. A nonpositive threshold claims
the primary press immediately, suppressing taps even without movement.

### `DragGesture.onEnded`

```lean
def DragGesture.onEnded {μ : Type} (g : DragGesture μ) (ended : Point → μ) : DragGesture μ
```

Receive the final displacement on a matching physical release, even
when the threshold was first reached at that release. Cancellation is silent.

### `ViewM.gesture`

```lean
def ViewM.gesture {μ : Type} (v : ViewM μ PUnit) (g : DragGesture μ) : View μ
```

Register a drag on each emitted root, replacing any previous drag there.
The nearest declaration on the hit path participates in recognition.

### `View.gesture`

```lean
abbrev View.gesture {μ : Type} (v : View μ) (g : DragGesture μ) : View μ := ViewM.gesture v g
```

Namespace form of the drag modifier.

## LeanGtk.View.DragDrop

Defined in [LeanGtk/View/DragDrop.lean](../../LeanGtk/View/DragDrop.lean).

### `ViewM.onDrop`

```lean
def ViewM.onDrop {μ : Type} (v : ViewM μ PUnit) (receive : TextDrop → μ) : View μ
```

Accept internal text at each emitted root. The handler receives the
source and target identities and window position at completion.

### `ViewM.onDropText`

```lean
def ViewM.onDropText {μ : Type} (v : ViewM μ PUnit) (receive : String → μ) : View μ
```

Accept the text alone when the application needs no geometry.

### `View.onDrop`

```lean
abbrev View.onDrop {μ : Type} (v : View μ) (receive : TextDrop → μ) : View μ := ViewM.onDrop v receive
```

Namespace form of the complete text drop callback.

### `View.onDropText`

```lean
abbrev View.onDropText {μ : Type} (v : View μ) (receive : String → μ) : View μ := ViewM.onDropText v receive
```

Namespace form of the text-only callback.

### `ViewM.onFileDrop`

```lean
def ViewM.onFileDrop {μ : Type} (v : ViewM μ PUnit) (receive : DroppedFiles → μ) : View μ
```

Register a local file target on each emitted root. It takes files dropped on the
view and on what is inside it, such as a label, unless a view in between has a handler
of its own. Only a completed validated list is delivered.

### `ViewM.onDropFiles`

```lean
def ViewM.onDropFiles {μ : Type} (v : ViewM μ PUnit) (receive : Array FileDrop.Grant → μ) : View μ
```

Receive the local grants alone, in source order.

### `View.onFileDrop`

```lean
abbrev View.onFileDrop {μ : Type} (v : View μ) (receive : DroppedFiles → μ) : View μ := ViewM.onFileDrop v receive
```

Namespace form of the full file callback.

### `View.onDropFiles`

```lean
abbrev View.onDropFiles {μ : Type} (v : View μ) (receive : Array FileDrop.Grant → μ) : View μ := ViewM.onDropFiles v receive
```

Namespace form of the grants-only callback.

## LeanGtk.Event.Shortcut

Defined in [LeanGtk/Event/Shortcut.lean](../../LeanGtk/Event/Shortcut.lean).

### `Shortcut.Chord`

```lean
structure Shortcut.Chord : Type
```

A logical key with explicit non-lock modifiers. Physical codes are for raw keys.

- `key : LogicalKey` — The main key. ASCII letters match in upper and lower case.
- `shift : Bool := false` — Whether Shift must be held. For all four modifiers, false means that it must not be held.
- `control : Bool := false` — Whether Control must be held.
- `alt : Bool := false` — Whether Alt must be held.
- `meta : Bool := false` — Whether Meta (Command on macOS) must be held.

### `Shortcut.Scope`

```lean
inductive Shortcut.Scope : Type
```

Window commands and commands scoped to a particular retained subtree.

- `.window` — Active wherever the focus is in the window.
- `.subtree (id : NodeId)` — Active while the focus is on this node or inside it. It is tried before `.window`.

### `Shortcut.Binding`

```lean
structure Shortcut.Binding (μ : Type) : Type
```

One binding as supplied by the application for this snapshot.

- `chord : Shortcut.Chord` — The keys to press.
- `message : μ` — Sent when the chord is pressed.
- `scope : Shortcut.Scope := Shortcut.Scope.window` — Where the shortcut works.
- `enabled : Bool := true` — Whether it works now. A disabled shortcut still counts as a conflict.
- `allowRepeat : Bool := false` — Whether holding the keys sends the message again and again.

## LeanGtk.App.MenuCommands

Defined in [LeanGtk/App/MenuCommands.lean](../../LeanGtk/App/MenuCommands.lean).

### `MenuCommands.Command`

```lean
structure MenuCommands.Command (σ μ : Type) : Type
```

The application selects its platform chord before building the table.
Keys must be unique within each rendered menu.

- `group : String` — Key of the menu that lists the command. `Table.groups` can translate it to a title.
- `key : String` — Identity of the row within its menu.
- `title : String` — Text of the row, and its accessible name.
- `message : μ` — Sent when the command is chosen or its shortcut is pressed.
- `enabled : σ → Bool := fun x => true` — Whether the command is available in a model. The default is always.
- `shortcut : Option Shortcut.Chord := none` — Keys that trigger the command. The row shows them.
- `scope : Shortcut.Scope := Shortcut.Scope.window` — Where the shortcut works. The default is the whole window.
- `allowRepeat : Bool := false` — Whether holding the shortcut sends the message again and again.
- `activated : Option (UserActivation → μ) := none` — If set, a choice that counts as a user action sends this message with its token in place of `message`, so that the program can answer with `Cmd.openDialog` or another privileged command. It holds for the shortcut of the command, for its row in a `MenuBar`, `ContextMenu` or `Toolbar` inside the window, and for its row in the menu bar of macOS (`Mac.Service.Config.menu`). The first two need the table in force: put `Table.subscription` into `Program.subscriptions`. On macOS `Mac.Service.Config.menu` alone is enough. The token is that of the key press or of the release of the button which chose the command. `message` is still sent for a choice that is no such action of the user: a repeat of a held shortcut with `allowRepeat`, a press by an accessibility client, and a row of the macOS menu when macOS does not say that a mouse or key event caused the choice, as with a script. So give `message` a way that needs no token: for a file, show the `FileChooser` inside the window.

### `MenuCommands.Table`

```lean
structure MenuCommands.Table (μ : Type) : Type
```

Snapshot of the declarations and their scope-specific diagnostics.

- `rows : List (MenuCommands.Row μ)` — The commands in declaration order, with `enabled` already evaluated.
- `shortcuts : Shortcut.Table μ` — The shortcuts of the rows. `shortcuts.conflicts` lists chords that were declared twice in a scope.

### `MenuCommands.build`

```lean
def MenuCommands.build {σ μ : Type} (model : σ) (cmds : List (MenuCommands.Command σ μ))
    : MenuCommands.Table μ
```

Compile in declaration order. All duplicates appear in shortcuts.conflicts
by normalized address, independently of which menus are visible.

### `MenuCommands.Table.items`

```lean
def MenuCommands.Table.items {μ : Type} (t : MenuCommands.Table μ)
    (includeRow : MenuCommands.Row μ → Bool) : List (Menu.Item μ)
```

Select rows in declaration order for menus and contextual subsets.

### `MenuCommands.Table.groups`

```lean
def MenuCommands.Table.groups {μ : Type} (t : MenuCommands.Table μ)
    (title : String → String := id) : List (MenuBar.Group μ)
```

Group by stable key in first-declaration order with localized titles.

### `MenuCommands.Table.install`

```lean
def MenuCommands.Table.install {μ α : Type} {lim : Limits} (t : MenuCommands.Table μ)
    (cfg : Route.Config μ lim α) : Route.Config μ lim α
```

Replace the keyboard table on the window's existing routing policy. `Sub.commands` in the
subscriptions of the program has precedence over it.
