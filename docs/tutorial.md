# Tutorial: a factor notebook

This page builds a small program: you type numbers, and it finds their prime factors in the
background. You need to know some Lean 4: structures, pattern matching and `do` blocks. You do
not need to know this library, or GTK.

![The finished program](gallery/notebook-light.png)

Each step adds one idea.

1. [A window](#1-a-window)
2. [State and input](#2-state-and-input)
3. [Messages and a list](#3-messages-and-a-list)
4. [Work in the background](#4-work-in-the-background)
5. [A timer](#5-a-timer)
6. [Layout, color and animation](#6-layout-color-and-animation)
7. [A test without a display](#7-a-test-without-a-display)
8. [A proof](#8-a-proof)

The code on this page is compiled and tested with the library. It comes from
[Tests/Tutorial](../Tests/Tutorial).

## Before you start

You need [elan](https://github.com/leanprover/elan), a C compiler called `cc` (not on Windows, see
[On Windows](#on-windows)), and Python 3, which the build uses to embed the fonts. The library has no other Lean packages to fetch.

Make a folder for your program next to your copy of this repository, so that you have
`lean-gtk/` and `notebook/` side by side. Copy the file `lean-toolchain` from `lean-gtk/` into
it, so that both use the same version of Lean. Then write this `lakefile.toml`:

<!-- project: lakefile.toml -->
```toml
name = "notebook"
defaultTargets = ["notebook"]

[[require]]
name = "lean-gtk"
path = "../lean-gtk"

[[lean_lib]]
name = "Notebook"

[[lean_exe]]
name = "notebook"
root = "Main"

[[lean_exe]]
name = "check"
root = "Check"
```

`Notebook` and `check` are for steps 6 and 7. Until then you only build `notebook`.

What you can run depends on your system:

| System | What to use |
| --- | --- |
| Linux with X11 | `App.run`, as on this page. |
| Linux with Wayland | `App.run` too. It needs an X11 display, which most Wayland desktops provide through XWayland. There is also a native driver for one window, with the clipboard, [`Driver.Wayland.run`](api/driver.md#driverwaylandrun). This page does not use it. |
| Windows | `App.run`, as on this page, with one more tool to install first. See [On Windows](#on-windows). |
| macOS | Another `main` and another build command. See [On macOS](#on-macos). |

`App.run` connects to a display on the same machine only, not to one across a network.

## 1. A window

Write this into `Main.lean`:

<!-- code: Tests/Tutorial/Hello.lean#hello -->
```lean
import LeanGtk
open LeanGtk

def view (_ : Unit) : View (Update Unit) :=
  (Text "Hello from Lean" |>.font .title).padding 20

def main : IO UInt32 :=
  App.run (App.simple () view "Notebook") {size := ⟨420,480⟩}
```

Build and run it:

```sh
lake exe notebook
```

The first build also compiles the library, which takes a while. Then a window opens and shows
the text. Close it to end the program.

* `view` describes what the window shows. It is a plain function: it draws nothing itself.
* `Text` makes a piece of text. `.font` and `.padding` are modifiers. A modifier takes a view and
  returns a changed one.
* `App.simple` makes a program from a first state, a view and a window title. This program has
  nothing to remember, so its state is `()`.
* `App.run` opens the window. Sizes are in logical pixels: on a screen with a scale of 2, each is
  two device pixels wide.

### On macOS

On a Mac, `App.run` compiles, but it looks for an X11 display and stops with an error. Use the
macOS driver instead. Its program is a single file:

<!-- code: Tests/Tutorial/HelloMac.lean#mac -->
```lean
import LeanGtk
import LeanGtk.Driver.Mac
open LeanGtk

def view (_ : Unit) : View (Update Unit) :=
  (Text "Hello from Lean" |>.font .title).padding 20

def main : IO UInt32 := do
  let fonts ← Driver.startupFonts none
  let stats ← Driver.Mac.run (App.simple () view "Notebook")
    {backend := {fonts}, size := ⟨420,480⟩} (services := {pasteboard := true})
  IO.Process.exit stats.code.toUInt8
```

`services` says what the driver may do for the program besides the window. Nothing in it is on by itself.
`pasteboard` opens the clipboard, which copy, cut and paste need in the text fields of the later steps. The
other settings are in [`Mac.Service.Config`](api/driver.md#macserviceconfig).

AppKit wants to own the main thread, so `lake build` cannot link this program. A script does it.
It needs Apple's command line tools. Run it from the `lean-gtk` folder:

```sh
lake build
scripts/macos-lean.sh --driver ../notebook/Mac.lean ../notebook/hello
../notebook/hello
```

The script compiles one file, and that file can import only this library. To run a later step on
a Mac, put its code and the `main` above into one file, with `program` instead of
`(App.simple () view "Notebook")`. The macOS driver opens one window. Step 2 says why `main` ends
with `IO.Process.exit`.

If you only want to follow along, you can skip the window. Step 7 runs the program without a
display, with the same commands on Linux, macOS and Windows.

### On Windows

The window needs the compiler of [MSYS2](https://www.msys2.org), because Lean's own has no Windows
headers. Install MSYS2 in its usual place, `C:\msys64`, and then the compiler:

```sh
C:\msys64\usr\bin\pacman -S mingw-w64-clang-x86_64-clang
```

If MSYS2 is somewhere else, set `LGTK_CLANG64` to its folder `clang64`. Python must answer to the name
`python3`. Then everything on this page works as it stands, for one window. Without the compiler the
program also builds, and says what is missing when you start it.

Lake builds a console program, so a second window with text opens beside yours when you start it from
the desktop. A script makes the program that you give to others. Run it from the folder `notebook`:

<!-- project: windows -->
```sh
python3 ../lean-gtk/scripts/win-program.py .lake/build/bin/notebook.exe Notebook.exe --name "Factor notebook"
```

`Notebook.exe` is a single file that needs nothing else installed, only Windows 10 or later. It opens no console.
Add `--icon notebook.ico` for an icon, or give square `.png` files of several sizes, and `--version 1.2.0`.
What such a program prints is lost when it is started from the desktop, and so is the message of an error that
ends it. To see them, start the one in `.lake/build/bin` from a terminal.

## 2. State and input

Now the program remembers something: the text that the user types. Replace everything in
`Main.lean` below `open LeanGtk` with this:

<!-- code: Tests/Tutorial/Input.lean#input -->
```lean
structure Model where
  draft : String := ""

/-- The number in the text field, if there is one that can be factored. -/
def Model.number? (m : Model) : Option Nat := do
  let n ← m.draft.trimAscii.toString.toNat?
  if n < 2 then none else some n

def view (m : Model) : View (Update Model) :=
  (VStack (alignment := .leading) (spacing := 12) do
    Text "Factor notebook" |>.font .title
    TextField "Number" (bind% m.draft)
    match m.number? with
    | some n => Text s!"{n} is {if n % 2 == 0 then "even" else "odd"}"
    | none => Text "Type a whole number from 2 up" |>.foreground .secondary
    Button "Clear" (fun m => {m with draft := ""}) |>.disabled m.draft.isEmpty)
  |>.padding 20

def program := App.simple ({} : Model) view "Notebook"
```

and end the file with a new `main`. It stays the same until step 6:

<!-- project: step-main -->
```lean
def main : IO UInt32 := do
  let code ← App.run program {size := ⟨420,480⟩}
  IO.Process.exit code.toUInt8
```

* `Model` holds all the state. The view is computed from it, so the text below the field is
  always right for the current draft. You never update a label yourself.
* `VStack` puts its children below each other. The children are the lines of its `do` block, and
  you can use `if` and `match` there.
* `App.run` returns when the window is closed, and `IO.Process.exit` then ends the program at once.
  Work in the background, which step 4 adds, would otherwise keep it running.
* `bind% m.draft` connects the field with one part of the state. It says how to read the draft
  and how to replace it.
* A button takes what should happen on a click. Here that is a function from the old state to the
  new one.
* `.disabled` turns the button off while there is nothing to clear.

`"Number"` is not only a hint in the empty field. It is also the name that a screen reader says,
and that the test in step 7 uses. The field is only as wide as its text for now.
Step 6 changes that.

## 3. Messages and a list

Functions from state to state are fine for small programs. A larger program is easier to read,
and to test, if you give each event a name. The state now has a list, and `Msg` names everything
that can happen:

<!-- code: Tests/Tutorial/List.lean#list-model -->
```lean
structure Entry where
  id : Nat
  number : Nat

structure Model where
  draft : String := ""
  next : Nat := 0
  entries : List Entry := []

def Model.number? (m : Model) : Option Nat := do
  let n ← m.draft.trimAscii.toString.toNat?
  if n < 2 then none else some n

inductive Msg where
  | edit (text : String)
  | add
  | remove (id : Nat)
```

One function says what each message does:

<!-- code: Tests/Tutorial/List.lean#list-update -->
```lean
def update : Msg → Model → Model × List (Cmd Msg Empty)
  | .edit text, m => ({m with draft := text}, [])
  | .add, m =>
    match m.number? with
    | none => (m, [])
    | some number =>
      ({draft := "", next := m.next + 1,
        entries := ⟨m.next, number⟩ :: m.entries}, [])
  | .remove id, m => ({m with entries := m.entries.filter (·.id != id)}, [])
```

It returns the new state and a list of commands. A command asks the library to do something, such
as run a task. There are none yet. `Empty` says that this program defines no commands of its own.

The view sends messages:

<!-- code: Tests/Tutorial/List.lean#list-view -->
```lean
def row (e : Entry) : View Msg :=
  HStack (spacing := 12) do
    Text (toString e.number) |>.monospacedDigits
    View.Spacer
    IconButton .trash s!"Remove {e.number}" (.remove e.id)

def view (m : Model) : View Msg :=
  (VStack (alignment := .leading) (spacing := 12) do
    Text "Factor notebook" |>.font .title
    TextField "Number" ⟨m.draft, .edit⟩
    Button "Add" Msg.add |>.disabled m.number?.isNone
    ScrollView do
      ForEach m.entries (·.id) row)
  |>.padding 20

def program : Program Model Msg Empty Unit where
  init := ({}, [])
  update := update
  scene m := Window "Notebook" (view m)
```

* `⟨m.draft, .edit⟩` is a binding written out: the current text, and the message to send for a
  new one.
* Copy, cut, paste and undo work in the field without any code. Only on macOS does `main` have to open the clipboard, as
  [the one of step 1](#on-macos) does. A pasted text reaches the program like a typed one, through `.edit`.
* `ForEach` makes a row for every entry. Its second argument gives each entry a key. The key
  tells the library which row is which when the list changes, so it must be different for every
  entry. That is why the state counts with `next`.
* `View.Spacer` takes the space that is left, so the button goes to the right.
* `IconButton` shows only a symbol. Its text is the name for screen readers and tests.
* `ScrollView` scrolls when the rows need more space than there is.
* `Program` replaces `App.simple`. It joins the first state, `update` and the view, here called
  `scene`.

## 4. Work in the background

Now the numbers get their factors. This is ordinary Lean:

<!-- code: Tests/Tutorial/Task.lean#factors -->
```lean
/-- The prime factors of `n` that are at least `d`, smallest first. -/
def factorsFrom (n d : Nat) (h : 2 ≤ d) : List Nat :=
  if small : n < d * d then [n]
  else if n % d = 0 then d :: factorsFrom (n / d) d h
  else factorsFrom n (d + 1) (by omega)
termination_by (n, n - d)
decreasing_by
  all_goals
    have : 2 * d ≤ d * d := Nat.mul_le_mul_right d h
  · exact Prod.Lex.left _ _ (Nat.div_lt_self (by omega) h)
  · exact Prod.Lex.right _ (by omega)

def factors (n : Nat) : List Nat := factorsFrom n 2 (Nat.le_refl 2)

/-- The factors as a product: `[2,2,3]` is "2^2 × 3". -/
def product (fs : List Nat) : String :=
  " × ".intercalate (fs.eraseDups.map fun p =>
    if fs.count p = 1 then s!"{p}" else s!"{p}^{fs.count p}")
```

`factorsFrom` divides by 2, 3, 4 and so on. Lean wants to know that this ends. The last lines are
the proof: either the number gets smaller, or the divisor gets closer to it. You can use the
function without following the proof.

For a large number this takes seconds. If `update` did the work, the window would freeze. So an
entry starts without factors, and a new message brings them:

<!-- code: Tests/Tutorial/Task.lean#task-model -->
```lean
structure Entry where
  id : Nat
  number : Nat
  /-- `none` while the task runs. -/
  factors : Option (List Nat) := none

inductive Msg where
  | edit (text : String)
  | add
  | remove (id : Nat)
  | factored (id : Nat) (factors : List Nat)
```

`update` returns its first command:

<!-- code: Tests/Tutorial/Task.lean#task-update -->
```lean
def update : Msg → Model → Model × List (Cmd Msg Empty)
  | .edit text, m => ({m with draft := text}, [])
  | .add, m =>
    match m.number? with
    | none => (m, [])
    | some number =>
      let id := m.next
      ({draft := "", next := id + 1, entries := {id, number} :: m.entries},
        [.task ⟨fun _ => .factored id (factors number)⟩])
  | .remove id, m => ({m with entries := m.entries.filter (·.id != id)}, [])
  | .factored id factors, m =>
    let entries := m.entries.map fun e =>
      if e.id == id then {e with factors := some factors} else e
    ({m with entries}, [])
```

`.task` runs a function in the background. Its result is a message, and that message comes back to
`update` like a click does. If the user removed the entry in the meantime, no entry has that `id`,
and the late answer changes nothing. Nothing can stop a task that runs. That is why `main` ends with
`IO.Process.exit`: a `main` that just returns waits for the task after the window is gone.

The row shows the result:

<!-- code: Tests/Tutorial/Task.lean#task-row -->
```lean
def Entry.result (e : Entry) : String :=
  match e.factors with
  | none => "working"
  | some [_] => "prime"
  | some fs => product fs

def row (e : Entry) : View Msg :=
  HStack (spacing := 12) do
    Text (toString e.number) |>.monospacedDigits
    View.Spacer
    Text e.result |>.foreground .secondary
    IconButton .trash s!"Remove {e.number}" (.remove e.id)
```

`Model`, `number?`, `view` and `program` stay as they were. Try 360, and then 9223372036854775783,
which is a prime. You can go on typing while the program works on it.

## 5. A timer

It would be nice to see how long a number is taking. An entry gets a counter, and there is one
more message:

<!-- code: Tests/Tutorial/Timer.lean#timer-model -->
```lean
structure Entry where
  id : Nat
  number : Nat
  /-- `none` while the task runs. -/
  factors : Option (List Nat) := none
  /-- Seconds spent waiting for the task. -/
  waited : Nat := 0

inductive Msg where
  | edit (text : String)
  | add
  | remove (id : Nat)
  | factored (id : Nat) (factors : List Nat)
  | tick
```

Add a case to `update`. It counts for every entry that still waits:

<!-- code: Tests/Tutorial/Timer.lean#timer-update -->
```lean
  | .tick, m =>
    let entries := m.entries.map fun e =>
      if e.factors.isNone then {e with waited := e.waited + 1} else e
    ({m with entries}, [])
```

Durations are numbers of nanoseconds, so a name helps:

<!-- code: Tests/Tutorial/Timer.lean#timer-second -->
```lean
/-- Durations are nanoseconds. -/
def second : Duration := 1000000000
```

The first case of `Entry.result` shows the counter:

<!-- code: Tests/Tutorial/Timer.lean#timer-result -->
```lean
def Entry.result (e : Entry) : String :=
  match e.factors with
  | none => s!"working, {e.waited} s"
  | some [_] => "prime"
  | some fs => product fs
```

Last, the program says when it wants ticks:

<!-- code: Tests/Tutorial/Timer.lean#timer-program -->
```lean
def program : Program Model Msg Empty Unit where
  init := ({}, [])
  update := update
  scene m := Window "Notebook" (view m)
  subscriptions m :=
    if m.entries.any (·.factors.isNone) then [.every second .tick] else []
```

`subscriptions` is a function of the state, like the view. While an entry waits, there is a tick
every second. When none waits, there is no timer, and you do not have to stop it yourself.

## 6. Layout, color and animation

The program works. This step makes it look like the picture at the top. It adds a switch for dark
colors, so there is one more field in the state and one more message:

<!-- code: Tests/Tutorial/Notebook.lean#style-model -->
```lean
structure Model where
  draft : String := ""
  next : Nat := 0
  entries : List Entry := []
  dark : Bool := false

inductive Msg where
  | edit (text : String)
  | add
  | remove (id : Nat)
  | factored (id : Nat) (factors : List Nat)
  | tick
  | dark (on : Bool)
```

<!-- code: Tests/Tutorial/Notebook.lean#style-update -->
```lean
  | .dark on, m => ({m with dark := on}, [])
```

A stack gives each child the width it asks for. To make the text field fill the window, use a
grid. This one has a column that takes the free width and a column that is as wide as its content:

<!-- code: Tests/Tutorial/Notebook.lean#style-grid -->
```lean
/-- One row: the first child takes the free width, the second is as wide as it needs. -/
def fill : Grid where
  columns := #[.fraction 1, .auto]
  rows := #[.auto]
  cells := #[{column := 0, row := 0}, {column := 1, row := 0}]
  columnGap := 10
  valid := by decide
  apart := by decide
```

The last two lines are proofs that the cells lie inside the grid and do not overlap. `decide`
finds them. If you give two children the same cell, the file does not compile.

A row gets a background and some space:

<!-- code: Tests/Tutorial/Notebook.lean#style-row -->
```lean
def row (e : Entry) : View Msg :=
  (HStack (spacing := 12) do
    Text (toString e.number) |>.monospacedDigits
    View.Spacer
    Text e.result |>.foreground (if e.factors matches some [_] then .positive else .secondary)
    IconButton .trash s!"Remove {e.number}" (.remove e.id) |>.buttonStyle .plain)
  |>.insets {leading := 14, trailing := 6, top := 6, bottom := 6}
  |>.background .surface
  |>.insets {bottom := 8}
  |>.transition .opacity
```

* The order of modifiers matters. The first `.insets` is inside the background, the second is
  outside it and makes the gap between rows. The `spacing` of a stack around `ForEach` would not
  do that, because `ForEach` is one child of the stack.
* `.surface`, `.positive` and `.secondary` name a purpose, not a color. The theme picks the color.
* `.transition .opacity` lets a new row fade in.

The view uses the grid twice, for the heading and for the field:

<!-- code: Tests/Tutorial/Notebook.lean#style-view -->
```lean
def view (m : Model) : View Msg :=
  (VStack (alignment := .leading) (spacing := 14) do
    View.Grid (grid := some fill) do
      Text "Factor notebook" |>.font .title
      Toggle "Dark" ⟨m.dark, .dark⟩ |>.frame
    View.Grid (grid := some fill) do
      TextField.singleLine "Number" ⟨m.draft, .edit⟩
      Button.prominent "Add" Msg.add |>.disabled m.number?.isNone
    if m.entries.isEmpty then
      Text "Type a whole number from 2 up." |>.foreground .secondary
    ScrollView do
      ForEach m.entries (·.id) row
        |>.animation .easeOut (value := m.entries.length))
  |>.padding 20
  |>.background .canvas
  |>.theme (if m.dark then .dark else .light)
```

* `.animation` animates the changes below it whenever `value` changes. Here that is the number of
  entries.
* `.theme` sets the colors of everything inside.
* A grid stretches its children to fill their cells. The empty `.frame` around the switch lets it
  keep its own size.

The whole program is [Tests/Tutorial/Notebook.lean](../Tests/Tutorial/Notebook.lean). For the
next step it has to be a module of its own. Copy that file to `Notebook.lean` in your folder, and
write `Notebook` instead of `Tests.Tutorial.Notebook` in its `namespace` and `end` lines.
`Main.lean` is then short:

<!-- project: Main.lean -->
```lean
import LeanGtk
import Notebook
open LeanGtk

def main : IO UInt32 := do
  let code ← App.run Notebook.program {size := ⟨420,480⟩}
  IO.Process.exit code.toUInt8
```

One thing is left as it is: a result that is too long for its row is cut off.

## 7. A test without a display

A program is a value, so a test can run it without a window. The test types, clicks and looks at
the result, and it can move the clock.

In a test, nothing runs in the background, so a task never ends. This function changes a program
so that every task ends at once:

<!-- code: Tests/Tutorial/Check.lean#immediate -->
```lean
/-- The same program, with every background task finished at once. -/
def immediate {σ μ ε ρ : Type} (p : Program σ μ ε ρ) : Program σ μ ε ρ :=
  {p with update := fun msg s =>
    let (s, cmds) := p.update msg s
    cmds.foldl (init := (s, [])) fun (s, rest) cmd =>
      match cmd with
      | .task job =>
        let (s, more) := p.update (job.run ()) s
        (s, rest ++ more)
      | cmd => (s, rest ++ [cmd])}
```

Then come two tests:

<!-- code: Tests/Tutorial/Check.lean#script -->
```lean
/-- Let the fade of a new row end. One clock step moves an animation by at most 100 ms, and a
row that is still transparent cannot be found. -/
def settle (app : UITest.App) : UITest Unit := do
  for _ in [:5] do app.advance 100000000

def script : UITest ByteArray := do
  let app ← launch (immediate program)
  app.type (.textField "Number") "91"
  app.tap (.button "Add")
  app.expect (.text "7 × 13")
  app.type (.textField "Number") "97"
  app.tap (.button "Add")
  settle app
  app.expect (.text "prime")
  app.tap (.button "Remove 91")
  settle app
  app.expect (.text "97")
  app.snapshot

/-- Without `immediate` the task never finishes, and the timer counts. -/
def waiting : UITest Unit := do
  let app ← launch program
  app.type (.textField "Number") "91"
  app.tap (.button "Add")
  app.expect (.text "working, 0 s")
  app.advance second
  app.expect (.text "working, 1 s")
```

* `launch` starts the program. `app.tap` and `app.type` find a control by its name, as a screen
  reader would.
* `app.expect` fails the test if there is no such element.
* `app.snapshot` returns the window as a PNG file.
* `app.advance` moves the clock. The test does not wait: a second in the test takes much less
  than a second.

This function runs both and saves the picture:

<!-- code: Tests/Tutorial/Check.lean#test-main -->
```lean
def test : IO UInt32 := do
  let fonts ← Driver.startupFonts none
  let cfg : UITest.Config := {fonts, width := 420, height := 480}
  match UITest.run cfg script, UITest.run cfg waiting with
  | .ok (png, _), .ok _ =>
    IO.FS.writeBinFile "notebook.png" png
    IO.println "ok"
    return 0
  | .error e, _ | _, .error e =>
    IO.eprintln s!"failed: {e}"
    return 1
```

Put the three blocks into `Check.lean`, between these lines:

<!-- project: check-head -->
```lean
import LeanGtk
import Notebook

namespace Check
open LeanGtk Notebook
```

<!-- project: check-tail -->
```lean
end Check

def main : IO UInt32 := Check.test
```

Then run it. It needs no display, and prints `ok`:

```sh
lake exe check
```

## 8. A proof

`update` is an ordinary function, so you can also prove facts about it. This one says that after
`remove id`, no entry has that `id`, whatever the state was:

<!-- code: Tests/Tutorial/Check.lean#example -->
```lean
example (id : Nat) (m : Model) : ∀ e ∈ (update (.remove id) m).1.entries, e.id ≠ id := by
  simp [update]
```

Put it into `Check.lean` before `end Check`. A test tries some cases. This covers all of them.
It is a fact about `update` only, not about what the window shows.

The library has proofs of its own, about layout, drawing and input among other things.
[safety.md](safety.md) says what they cover and what they do not, and
[specs.csv](../specs.csv) lists the main statements.

## In a package of your own

Next to a copy of this repository, a `path` is enough. A package that others build names the
repository instead, in `lakefile.toml`:

<!-- project: require.toml -->
```toml
[[require]]
name = "lean-gtk"
git = "https://github.com/Beneficial-AI-Foundation/lean-gtk"
rev = "main"
options = {libraryOnly = "true"}
```

or in `lakefile.lean`:

<!-- project: require.lean -->
```lean
require «lean-gtk»
  from git "https://github.com/Beneficial-AI-Foundation/lean-gtk" @ "main"
  with NameMap.empty.insert `libraryOnly "true"
```

`rev` can also be the full hash of a commit. With `main`, `lake update lean-gtk` takes the newest one, and
`lake-manifest.json` records which one you have. Use the `lean-toolchain` of that commit.

Set `libraryOnly` if your package has modules named `Tests.*`. This library has some too, and without the
option Lake looks for yours in its folder and stops with `no such file or directory`. The option leaves out
the library's tests and the demos that use them. The value is the text `"true"`, not `true`.
It works with a path as well: write `path = "../lean-gtk"` instead of the lines `git` and `rev`, or
`from "../lean-gtk"` instead of `from git …`.

## Where to go next

* [The gallery](gallery/README.md) shows the common controls with their code.
* [The API reference](api/README.md) describes what an application can use.
* [sound.md](sound.md) explains how to play sound.
* [protected-buttons.md](protected-buttons.md) shows how to protect a button for a payment or a deletion.
* The programs in [apps](../apps) are larger examples. [The README](../README.md) says how to run
  some of them.
