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

- `shift : Bool := false`
- `control : Bool := false`
- `alt : Bool := false`
- `meta : Bool := false`
- `capsLock : Bool := false`
- `numLock : Bool := false`

### `LogicalKey`

```lean
inductive LogicalKey : Type
```

Layout-dependent meaning of a key. Keep unrecognized symbols for raw subscribers.

- `.character (value : Char)`
- `.enter`
- `.escape`
- `.space`
- `.tab`
- `.backspace`
- `.delete`
- `.insert`
- `.left`
- `.right`
- `.up`
- `.down`
- `.home`
- `.end`
- `.pageUp`
- `.pageDown`
- `.shift`
- `.control`
- `.alt`
- `.meta`
- `.capsLock`
- `.numLock`
- `.function (number : Nat)`
- `.other (symbol : UInt32)`

### `CompositionKey`

```lean
inductive CompositionKey : Type
```

An opt-in local Compose key is processed by the focused editor in
the physical event's own dispatch. It has no separate text companion.
A continuation can never start a sequence on a replacement editor.

`.plain`, `.start`, `.continuation`

### `KeyEvent`

```lean
structure KeyEvent : Type
```

One physical key transition. Auto-repeat presses are explicitly distinguishable.

- `physical : UInt32`
- `logical : LogicalKey`
- `down : Bool`
- `modifiers : Modifiers := { }`
- `repeat : Bool := false`
- `composition : CompositionKey := CompositionKey.plain`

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

- `.enter`
- `.leave`
- `.move`
- `.down (button : UInt8)`
- `.up (button : UInt8)`

### `PointerEvent`

```lean
structure PointerEvent : Type
```

Pointer coordinates use signed logical lengths, including outside during a grab.

- `action : PointerAction`
- `position : Point`
- `modifiers : Modifiers := { }`
- `gestureTimeMs : Option UInt32 := none` — Optional wrapping device timestamp for measuring pointer gestures. It is untrusted and must never supply the runtime or activation clock.

### `ScrollEvent`

```lean
structure ScrollEvent : Type
```

Scroll displacement and the pointer position to hit-test.

- `position : Point`
- `delta : Point`
- `modifiers : Modifiers := { }`
- `precise : Bool := false`

### `TextEvent`

```lean
inductive TextEvent : Type
```

Committed text and a separate composition buffer with a scalar cursor.

- `.commit (text : String)`
- `.preedit (text : String) (cursor : Nat)`
- `.cancel`

### `WindowEvent`

```lean
inductive WindowEvent : Type
```

Window lifecycle, focus, exposure and geometry notifications.

- `.focus (active : Bool)`
- `.mapped`
- `.unmapped`
- `.disconnected`
- `.closeRequested`
- `.closed`
- `.resized (size : Size)`
- `.expose`

### `RawEvent`

```lean
inductive RawEvent : Type
```

Stream input after backend decoding, before clamping and validation.

- `.pointer (sample : PointerEvent)`
- `.scroll (sample : ScrollEvent)`
- `.key (sample : KeyEvent)`
- `.text (sample : TextEvent)`
- `.window (sample : WindowEvent)`

### `Event`

```lean
structure Event : Type
```

Keep cancellation releases distinct from physical input for handlers and activation.

- `raw : RawEvent`
- `synthetic : Bool := false`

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

Register a local file target on each emitted root. Attach this directly
to the foremost leaf. Only a completed validated list is delivered.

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

- `key : LogicalKey`
- `shift : Bool := false`
- `control : Bool := false`
- `alt : Bool := false`
- `meta : Bool := false`

### `Shortcut.Scope`

```lean
inductive Shortcut.Scope : Type
```

Window commands and commands scoped to a particular retained subtree.

- `.window`
- `.subtree (id : NodeId)`

### `Shortcut.Binding`

```lean
structure Shortcut.Binding (μ : Type) : Type
```

One binding as supplied by the application for this snapshot.

- `chord : Shortcut.Chord`
- `message : μ`
- `scope : Shortcut.Scope := Shortcut.Scope.window`
- `enabled : Bool := true`
- `allowRepeat : Bool := false`

## LeanGtk.App.MenuCommands

Defined in [LeanGtk/App/MenuCommands.lean](../../LeanGtk/App/MenuCommands.lean).

### `MenuCommands.Command`

```lean
structure MenuCommands.Command (σ μ : Type) : Type
```

The application selects its platform chord before building the table.
Keys must be unique within each rendered menu.

- `group : String`
- `key : String`
- `title : String`
- `message : μ`
- `enabled : σ → Bool := fun x => true`
- `shortcut : Option Shortcut.Chord := none`
- `scope : Shortcut.Scope := Shortcut.Scope.window`
- `allowRepeat : Bool := false`

### `MenuCommands.Table`

```lean
structure MenuCommands.Table (μ : Type) : Type
```

Snapshot of the declarations and their scope-specific diagnostics.

- `rows : List (MenuCommands.Row μ)`
- `shortcuts : Shortcut.Table μ`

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

Replace the keyboard table on the window's existing routing policy.
