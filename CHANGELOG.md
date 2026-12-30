# Changelog

## 1.0.0-rc2 — 2026-12-30

The second preview of 1.0. In short:

* **Windows** 10 and 11: the same program opens a window there, with sound, file dialogs, input methods and screen readers.
* **Copy, cut and paste** in text fields on every system. The native Wayland driver has the clipboard and key repeat.
* **macOS:** the application menu, dropped files, files opened from the Finder, full screen, the pinch of a trackpad.
* **Protected buttons and password fields** follow stricter rules, and a restricted program can run in a sandbox on
  Linux (aarch64). [What is promised](docs/security.md), and who has reviewed it.
* **Proofs:** 90 of the 117 properties of the design are proved, 20 partly, and 7 are only tested.
  [What that means](docs/safety.md), [each property](docs/property-map.md).

**If you come from 1.0.0-rc1,** some programs need a change. The entries below that start with "Changed" say what behaves
differently. A `match` on every case of `Error`, `LimitKind`, `Sub`, `RawEvent`, `TextEvent`, `Embed.Op`, `Embed.Input`,
`Commands.Request` or `HostInput` needs new cases. Write `DialogRequest` and `Menu.Item` with named fields. The
[known limits](docs/safety.md#known-limits-of-10) are still there, also the ones on wrapped text in stacks.

### Everything that is new

* **Wayland:** a program can ask polkit to authenticate the user, if its host gives `Driver.Wayland.run` the new argument
  `authentication`. It works only where the compositor is GNOME Shell, which draws the prompt. The program learns one of five
  outcomes, and its window hears nothing while the prompt is open. After a
  request the program gets no keys until the user presses a button of the pointer or types nothing for 2 seconds (the new
  `Limits.promptQuiet`), so a prompt that goes away does not send the rest of a password to it. In that time Shift, Control and the other modifiers are missing
  from the events of the pointer and the wheel too, because they can be part of the password. So Control with a click or a scroll acts like the click or the
  scroll alone, also for the press that ends that time. The next run of the driver in
  the same process begins that way if the window closed too early. **Known limit:** a window that was open already in another
  thread does not. A `match` on every case of `LimitKind` needs one more. All other drivers answer `unavailable`. The host can learn why (`Grant.report`),
  the program cannot. It was tested with the real polkit 126 and the prompt of GNOME Shell 48.7. [What it promises, and how to use it](docs/authentication.md).
* **Changed, protected buttons** (`secureDefault`, or named by `routing.secure`): a press that lasts 10 seconds is cancelled, and its
  release sends nothing. The new `Limits.secureHold` sets the time. The time stamps of the display count too, so a
  long press is also cancelled if the program was stuck meanwhile. A press is also refused or cancelled if another layer lies over
  any part of the button, even one that takes no input. So a badge over a corner of such a button now blocks it: put it inside
  the button. What is painted counts as well: views that enter, leave or fade on or around the button make it wait, and then the full
  rest begins. The whole button has to be in sight: one that is scrolled out in part, clipped or cut by the edge of the window cannot be
  pressed, and a cut during the press cancels it. **A protected button that is larger than its window or its `ScrollView` can never be
  pressed.** The ink of a text that reaches the button blocks it, so leave the usual 8 pixels of room. **A protected button that is always
  translucent, or in a translucent view, can never be pressed.** The click sends the message that the button had when it was pressed, also if the program has changed it since. If the
  visible text of the button changes during the press, the press is cancelled, so put a countdown beside the button and not in it.
  Other buttons are as before. A `match` on every case of `LimitKind` needs one more.
  [The rules](docs/publications.md#covers-and-long-presses).
* **Changed, password fields:** Control or ⌘ with the left and right arrow goes to the beginning and the end of a `SecureField`.
  Until now it stopped at the words of the password, and everybody could see the caret there.
* **Changed:** a space typed into a text field no longer scrolls the `ScrollView` around the field. The field could lose the
  keyboard by it.
* **Changed, password fields:** a `SecureField` sends its text after every insertion, deletion, undo and redo, also if the text is the
  same as before. A missing message showed that a guess for one character was right. Other fields send changes only, as before.
* **Changed, password fields:** a password has at most `Limits.secretLength` characters (16 384), each of at most
  `Limits.secretCharacterBytes` bytes (1 024). A longer text is refused with the new `Error.secretRefused`, which names no
  number, and the program goes on. Before, the error told how many bytes the password had and ended a native program. A
  `match` on every case of `Error` or `LimitKind` needs one or two more.
  [Who learns what about a password](docs/login-observer.md).
* **Changed, password fields:** assistive technology and `A11y.perform` can no longer set the value of a `SecureField`. `setValue` is
  refused with `Error.unsupported`, and the field does not list the action. A right guess for the whole password left the caret in
  its place and a wrong one did not. The screen reader bridges never offered it. A test that filled a password this way now has to
  type: focus the field and send `.text (.commit "…")`, as `App.type` of `UITest` does.
* **Changed, all text fields:** only a view that the program has made after its last message can replace the text of a field. If
  `scene` fails, for example because a title is too long, the old windows stay, and a field keeps what the user typed,
  with its caret and its undo history, until the next view that can be made. Until now the next redraw put the old text back.
  In a `SecureField` this showed whether a character was typed again. A refused edit goes back to the text of
  the program as before. A text field made by hand without `onChange` sends no message, so it now keeps what was typed.
* **Changed, password fields:** if a `SecureField` gets the keyboard while an old view is on the screen, because the last one could
  not be made, the next view that can be made always gives it the text of the program, with the caret at the end and no undo
  history. Until now this happened only if the two texts differed, which showed whether they did. This holds also in a window
  that was closed and opened again while the last view could not be made.
* **Changed, password fields:** if the new view of the program has no longer a `SecureField` that the old one had, and the new view
  cannot be drawn, for example because the window is too large for a picture, then the old view is withdrawn. Its picture stays on
  the screen, but it takes no input, and the password with its undo history is gone at once, not only with the next picture. In
  this rare case the window also loses its local state, scroll positions and focus, a button that is held is cancelled,
  and `onDisappear` is sent. The window can still be resized and closed, and the next view that can be drawn starts afresh.
  `HostOutput.withdrawn` and `Publication.withdrawn` are new. All other views that fail leave the old one, as before.
* **Changed:** after the window or the connection is lost, the turns that are left have the same limits as all others. A program that
  still adds commands above a limit then ends with that error. In the embedding, `.native (.window .closed)` can be refused
  for this reason; then drop the session.
* **Changed, X11:** the driver reads no more from the display server than it has room for. A host with its own operations that
  returns more bytes than asked for ends the run with an error.
* **Linux, aarch64:** `App.runSealed` starts a restricted program in a sandbox made of Landlock and seccomp, by the
  launcher `c/lgtk_launch.c`. `scripts/restricted-hello.sh` does it for the greeting.
  [What it does and does not enforce](docs/restricted-linux.md). `scripts/test-restricted.sh` attacks it.
  `scripts/profile-evidence.py` records a pinned installation and refuses every other set.
* **X11:** `App.runRestricted` and `Driver.runRestricted` take `native`, which can pin the display and the
  authority file of a restricted program. A start outside it ends before either is opened. For a host with its
  own `XHost.Ops`: `display` and `credentials` now get an operation of a checked plan, and the new optional
  `authorityEnvironment` says what the environment holds about the authority file.
* **Windows:** a program opens one window on Windows 10 and 11, x86-64, from the same source. It has the
  clipboard, file drops, file dialogs, full screen, screens of any scale, dead keys, input methods, screen
  readers through UI Automation, and sound through WASAPI. Dark mode, contrast, reduced motion and text size
  reach a program that asks for them. [How it works](docs/windows.md),
  [how to build a program](docs/tutorial.md#on-windows).
* A window on Windows no longer opens partly under the taskbar when there is room for it, and one with
  equal least and greatest sizes has no button to maximise.
* `scripts/win-program.py` turns a program of Lake into one without a console window, with an icon, a name
  and a version. It does not sign it and makes no installer.
* `FontDirectory` works on Windows. Its path starts with a drive, as in `C:/fonts`.
* [What the twelve requests of users asked for](docs/requests-evidence.md), and which test or theorem shows each.
* **macOS, Windows:** `Driver.Mac.room` and `Driver.Win.room` tell the largest content that a window can have
  on the main screen, for a program that chooses the size of its window.
* **macOS:** the window follows the title and the size bounds of the view, also when they change. A window
  whose smallest and largest size are equal cannot be resized.
* **X11:** a program also starts when there is no `~/.Xauthority`, as on a display that asks for no
  password. A file named by `Config.authority` or `$XAUTHORITY` must still exist.
* **X11:** a program opens under GNOME's Wayland session (Ubuntu, Debian and others). GNOME's compositor leaves
  the display number out of the authority file for XWayland, and such a record was refused before.
* **X11:** `Driver.Config.icons` gives the windows an icon, and `windowClass` the name by which the desktop
  groups them and finds their menu entry.
* **X11:** another program that closes while it reads the clipboard, or while it drops something, no longer
  ends the program. Only that transfer ends (#47).
* **Copy, cut and paste work in text fields** (`TextField`, `SecureField`, `TextEditor.editable`) with Control+C, X and V, or ⌘ on
  macOS. On X11 and Windows this needs no code in the program (#49). On macOS `main` has to open the clipboard with
  `services := {pasteboard := true}`, as [the tutorial](docs/tutorial.md#on-macos) does. A cut or a paste is one undo step, and a held
  paste key pastes again. A password field
  takes a paste and never copies. `UITest.setClipboard` and `UITest.clipboard` stand for the clipboard in a test.
* **Wayland:** the native driver has the clipboard. `Cmd.clipboardWrite`, `Cmd.clipboardRead` and copy, cut and paste in
  text fields work, for text. Another program that stalls or ends in the middle ends one transfer and not the program.
  [What it does not do](docs/safety.md).
* **Wayland:** a program starts under compositors with libxkbcommon 1.12 or later (Ubuntu 26.04), and with a keymap of several
  layouts. Only the first layout gives keys. Latin-1 letters such as é work with older versions, too.
* **Wayland:** a held key repeats, with the delay and the rate of the compositor, until it is released or the window loses the
  keyboard. [Its limits](docs/safety.md).
* While a field has the focus, a shortcut of the program on Control+C, X or V no longer fires. One with Shift as well still does.
* **X11:** AltGr types the third level of the layout, `@` and `€` on a German keyboard, also with several layouts, and a change
  of the layout is followed while the program runs (#48).
* A program that embeds the toolkit gets `Embed.Op.fieldPaste` and answers with `Embed.Input.pasteReply`.
  [How](docs/embedding.md). A program that matches on every case of `Embed.Op`, `Embed.Input`, `Commands.Request` or `HostInput` needs
  one more each.
* **macOS:** a program inside an app bundle no longer ends at once with status 1 and no message.
* **macOS:** an open menu no longer closes when the window draws a frame, unless the menu itself changes.
* **macOS:** a choice in the menu bar is no longer lost when the window draws a frame before the program reads it (#54). If the
  chosen row was removed, disabled or renamed in between, the choice does nothing and is counted in `Stats.refused`.
* **Changed, macOS:** input that waited while a frame was built is merged: pointer moves, the scrolls of a trackpad and the changes
  of a pinch. A program that is slower than its input keeps up with it and gets fewer of these events (#59). The clicks of a
  wheel, presses and keys arrive one by one as before. `Mac.Loop.Config.mergeInput := false` gives every event.
  [What is merged](docs/safety.md).
* **macOS:** a frame that changed no pixel is no longer presented. `Stats.unchanged` counts it, and `Stats.frames` only what was
  shown (#60).
* A program whose window is closed while a `Cmd.task` runs can end at once: the `main` of the tutorial now ends with
  `IO.Process.exit`. Until now such a process went on without a window until the task was done, and still does if `main` just
  returns. The documentation said that closing the window cancels the task, which was wrong.
* **Faster image rows** (#61). A page that fills a window of 3456×1956 and is moved took about 16 ms a frame on the Linux reference
  machine and takes 1.7 ms, at double size 4.5 ms, and converted for macOS 4.7 ms in place of 20.
  [Measurements](docs/perf/phase26.md).
* A custom drawing that is one clipped image now scrolls vertically by copying the frame before, as a drawing in a container already did.
* **macOS:** an action of VoiceOver or of another assistive program that arrives after a new frame reaches its view, or is
  counted if the view is gone or no longer offers it.
* **Changed:** a button, switch, checkbox, segment, link or list row acts whenever the mouse button is released over it. Until
  now a click was lost, without any sign, if the button was held for more than 250 ms or moved by more than 8 pixels. A release
  outside still does nothing. Views with `.onTap` keep both limits.
* **macOS:** a shortcut that another program sends, for example `osascript`, no longer ends the program with
  "not a modifier".
* A view with `.onFileDrop`, `.onDropFiles`, `.onDrop` or `.onDropText` also takes a drop on what is inside it, such
  as its label. Before, only a view with nothing over it could.
* **macOS:** `Command.activated` now gets its token for a click on a row of the menu bar on macOS 27 too. Before, File >
  Open… could not open the panel there.
* `Sub.inWindow key sub` hears a subscription from one window only, so a program can tell which window a key,
  a click or a close request came from.
* `Sub.scale` tells the program the scale of each window, with its first view and at every change, so
  `TiledCanvas` can be sharp on every screen. `UITest` has the steps `scale` and
  `fullScreen`.
* **X11:** when only the scale of a window changes, `Sub.windowEvents` hears its new logical size as `.resized`,
  before `Sub.scale`. If no view can be made with the new scale, it hears the old size again.
* **macOS:** `WindowOptions.fullScreen` works, and `Sub.fullScreen` tells the program every change, also one that
  the user made. No other driver sends `Sub.fullScreen` yet.
* The notations `⟦d⟧` for `DisplayList.denote d` and `t₁ ≫ t₂` for `Aff.mul t₁ t₂` are in `LeanGtk.Graphics.Notation`.
  With `import LeanGtk` nothing changes. A program that imports single modules and uses them needs this import too.
* A program that matches on every case of `Sub` needs four more: `inWindow`, `scale`, `fullScreen` and
  `commands`.
* **macOS:** the application menu has About, Hide, Hide Others, Show All and Quit, also in a program without a
  menu of its own. Quit asks the program to close, as the red button does. `Mac.Service.Config.about` gives
  About a message; without it the standard panel opens. ⌘Q and ⌘H now go to this menu and no longer reach
  the program as keys.
* **macOS:** `MenuCommands.Command.activated` gives a command that was chosen in the menu bar a
  `UserActivation`, so File > Open… can open the system panel. A file whose path is refused answers `.failed` and
  no longer ends the program.
* On every system `Command.activated` also gets the token when the command is chosen by its shortcut or in a menu
  inside the window. Add `(table m).subscription` to the program's `subscriptions`; this also puts the shortcuts
  in force. An exhaustive `match` on `Sub`, or a pattern `⟨…⟩` on a `Menu.Item`, needs an update.
* `Driver.run` and its siblings take `late` as their last optional argument: an effect handler may leave an
  effect for another thread to answer (`Driver.Late`), and the loops on X11, Windows, macOS and Wayland wake for the answer
  without asking again and again. `Driver.Mac.wake` and `Driver.Mac.operations` are for a host
  that runs the macOS loop itself. Calls stay as they are; only code that uses
  `@Driver.run` as a value of the old type has to change.
* **macOS:** files can be dropped on the window. `onFileDrop` gets the paths as on Windows, and the pointer shows
  whether the view under it takes them. A refused drop is counted and does not end the program.
* **macOS:** `Mac.Service.Config.opened` gives a program one message for each file that the user opens with it
  (double click, Open With, a drop on its icon, `open -a`), also when the file starts the program. The bundle's
  `Info.plist` names the file types. A refused path is counted and does not end the program. AppKit no longer
  opens files that are named on the command line.
* **macOS:** a program built with `scripts/macos-lean.sh` can be started from the Finder and with `open`. Until now
  it claimed to need macOS 99.0, and only a start from a shell worked. `MACOSX_DEPLOYMENT_TARGET` names an older
  system than the one that builds.
* **macOS:** input methods write into text fields and editors, but not into secure fields. The same way serves dead
  keys and the emoji picker; of these three only accented letters were tried by hand. A held key is meant to bring the accent menu in
  a text field, but nobody has seen it yet, and in CI the key repeated instead. It repeats where no text field has the focus.
  `defaults write <bundle id> ApplePressAndHoldEnabled -bool false` gives repeats everywhere.
* `TextEvent` has the new case `replace`, for the accent menu. A program that matches on every case needs one more.
* The Lake option `libraryOnly` leaves out the library's tests and the demos that use them, so that a package
  that requires lean-gtk can have `Tests.*` modules of its own.
  [How to write it](docs/tutorial.md#in-a-package-of-your-own).
* `.pointer shape` and `.pointerAt f` choose the shape of the mouse pointer over a view, and text controls have
  the text shape. X11, Windows and macOS show it, and Wayland if the compositor offers
  `wp_cursor_shape_v1`. On X11 the arrow is the cursor of the desktop. On macOS wait and help are the arrow, and
  so are the corners before macOS 15. `UITest` reads it with `app.pointer`.
* `.onMagnify` gives a view the pinch of a trackpad, on macOS. `UITest` has `magnify`,
  `beginMagnify` and `stepMagnify`. A program that matches on every case of `RawEvent` needs one more: `magnify`.
* `DialogRequest.types` limits a file dialog to files with some file name extensions, on macOS, on
  Windows and in `FileChooser`. In the dialog of Windows the user can still type another name; the answer is then
  `.failed`. A program that writes a request as `⟨id, mode, title⟩` must use named
  fields now: `{id := …, mode := …, title := …}`.
* For authors of a host loop: `Jobs.Ops` has the optional `defer` and `arrived`, by which a host can answer an
  application effect later. `Jobs.Work` has the new case `arrived`, and code that builds `Jobs.Work.effect`
  itself gives `(late := none)`.
* On X11, `Cmd.openDialog` shows the file chooser of the desktop in a program run by `Driver.runWithPortals`. A
  program that matches on every case of `Portal.Dispatch.Completion` or `Portal.Commands.Payload` needs one more
  each, called `dialog`. `Portal.Commands.Peer` has the new field `version`: write it with named fields.
* Not on Windows: programs with several windows, links, notifications and menus of the system. The
  [known limits](docs/safety.md#screens-windows-and-input) have the rest.

## 1.0.0-rc1 — 2026-12-24

The first version meant for use outside this repository. There was no release before it.

### What is in it

* **Applications:** a program is a model, an update function and a view. Commands, subscriptions and
  application effects are values. [Tutorial](docs/tutorial.md), [API reference](docs/api/README.md).
* **Drawing, text and layout** written in Lean: fills, strokes, gradients, shadows, images; TrueType
  fonts with kerning, right-to-left and mixed text; stacks, grids, scroll views and virtual lists.
* **Widgets:** buttons, toggles, sliders, pickers, text fields and a text editor, lists, outlines,
  menus, dialogs, a tiled canvas and a pixel view. [Gallery](docs/gallery/README.md).
* **Systems:** Linux with X11 (several windows), Linux with Wayland (one window), macOS (one window).
* **Desktop services**, which differ between the systems: clipboard, file drops, notifications, links,
  input methods and screen readers on X11; clipboard, file dialogs, menus and accessibility on macOS.
* **Sound:** playback on Linux (PulseAudio protocol) and macOS. [Guide](docs/sound.md).
* **Tests without a display:** `Headless`, `UITest`, golden images.
* **Proofs:** 90 of the 117 properties of the design are proved, 19 partly, 7 are only tested and 1 is
  deferred. [What that means](docs/safety.md), [each property](docs/property-map.md).

### Known limits

[docs/safety.md](docs/safety.md#known-limits-of-10) has the full list. You will most likely meet
these:

* Text that wraps inside a stack is cut to one line unless it has a `.frame` with a height.
* `spacing` on a stack around `ForEach` puts no gap between the rows.
* A text field in a stack is only as wide as its text.
* There is no Windows driver, and a program is not told the scale of its screen.

### If you used a version from the repository

* The names of the 0.9 interface are all still there. Two records got new fields; see
  [the notes](docs/migration/editor-control.md).
* `LeanGtk.versionString` is now `1.0.0-rc1`. It was `0.1.0` in every earlier commit.
* Large windows update faster: with 16,000 children in 0.37 s instead of 2.3 s.
* A command that a driver has to refuse no longer ends the program. The other commands of the same
  step still run.

## How versions work

Versions follow [Semantic Versioning](https://semver.org). From 1.0.0 on:

* **The public interface** is what `import LeanGtk` gives: the names in
  [docs/api-0.9.md](docs/api-0.9.md) and [docs/api-additions.tsv](docs/api-additions.tsv).
  `scripts/check-api.sh` compares both with the code on every commit.
* **A patch** (1.0.1) corrects behaviour. **A minor version** (1.1.0) may add names. **A major version**
  (2.0.0) may remove or rename them.
* Not covered: names in `LeanGtk.Proofs`, helper lemmas, modules that `import LeanGtk` does not reach,
  the bytes of rendered images, and how fast something is.
* A new field with a default value in a record counts as an addition. Write records with named fields.
* **Lean:** each version works with the one Lean version in `lean-toolchain`, now 4.36.0. A change of it
  needs at least a new minor version.
* A preview such as `1.0.0-rc2` may still change.

The version is written in `lakefile.lean` and in `LeanGtk/Core/Basic.lean`. The suite `smoke` fails
if they differ, or if this file has no section for it.
