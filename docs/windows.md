# The Windows backend: design

Plan.md §1.3, §3.4, §4.10; ledger phase 22, task 22.3. This is a design, written before the
code. A later task that finds a decision wrong changes it here and in the ledger's Decisions.
One window per program, `windows-x86_64` only.

Measured on 2026-12-24 with a C probe on the phase's virtual machine (Windows 11 26300 on
ARM64, x64 emulation, 1920×1080 at 100 %):

| What | Median | p95 |
|---|---|---|
| Copy of a 1920×1080 frame into a DIB section | 0.12 ms | 0.21 ms |
| `BitBlt` of it to the window, with `GdiFlush` | 0.28 ms | 0.74 ms |
| Wait of 5 ms with an event's timeout | 11.1 ms | 19.1 ms |
| Wait of 5 ms with a high-resolution waitable timer | 5.3 ms | 6.2 ms |

A window opened from the agent's session came to the front and received a click and a key sent
with `SendInput`, so the smoke test of 22.7 can run there. The times do not say when a frame is
on the screen.

## Parts

| Part | File | Work |
|---|---|---|
| Shim | `c/win/lgtk_win.c`, `lgtk_win.h`, `lgtk_win_lean.c` | window, events, pixels, clock. No parsing, no policy |
| Screen readers | `c/win/lgtk_uia.c`, `lgtk_uia.h` | a copy of the tree, as the elements of UI Automation |
| Decoder | `Backend/Win/Event.lean`, `Backend/Win/Keymap.lean` | bytes to `RawEvent` (B-1, B-6) |
| Loop | `Backend/Win/Loop.lean` | which operation comes next; pure |
| Driver | `Driver/Win.lean` | binds the operations; `Driver.Win.run` |
| Clipboard | `Backend/Win/Clipboard.lean` | text for Windows and back, permission; pure |
| File drops | `Backend/Win/Drop.lean` | names of Windows to checked paths, the view that takes them; pure |
| File dialogs | `Backend/Win/Dialog.lean` | permission, path checks; pure |
| Mouse pointer | `Backend/Win/Pointer.lean` | the shape that is due, the number of its cursor; pure |
| Settings for the look | `Backend/Win/Appearance.lean` | what they mean for a program; pure |
| Sound | `c/win/lgtk_wasapi.c`, `lgtk_wasapi.h`, `lgtk_wasapi_lean.c`; `Backend/Audio/Mac.lean`, `Driver/DeviceAudio.lean`, `Driver/WinAudio.lean` | a stream on the default device; the machine and the driver are shared with macOS |
| Input methods | `Backend/Win/Loop.lean`, `lgtk_win.c` | see [below](#input-methods-2211b-imm32) |
| Accessibility | `Backend/Win/Uia.lean` | when a tree is made, and what an action does; pure |

## Threads

* **The window thread** belongs to the shim. `open` starts it; it creates the window, runs the
  message loop and owns every window and GDI handle. Unlike AppKit, Windows does not ask for the
  main thread, so the shim needs no `main` of its own and an ordinary `lean_exe` works.
* **The client** is the Lean thread that called `run`. It makes all calls of the shim, one at a
  time. It never handles a window message.
* **No Lean code runs on the window thread**, and no Lean object reaches it.
* Dragging a border or opening the system menu keeps the window thread inside
  `DefWindowProc` with a message loop of its own. The client goes on drawing, because it is
  another thread.
* Events go through a ring of 4,096 records under one lock, and an event object wakes the client.
  A full ring is a fault that ends the run, as on macOS; nothing is dropped silently. Pointer
  moves and geometry records that follow each other without another record between them are
  merged, since only the last counts.
* The window thread never waits for the client. The client waits for the window thread only in
  `open`, `close` and the calls that are messages to it, such as `present`, `readback` and `pointer`. So neither can block the other for ever, provided
  that no system call on the window thread waits for the client; the shim must not call one that
  does.
* `WM_CLOSE` only becomes a record. The window is destroyed by `close`.

* As built in 22.6: the picture and all GDI handles belong to the window thread as well. `present`
  and `readback` are messages that the client sends to it, so only the ring needs a lock.
* **Title, bounds and full screen** (22.6b). After the frame of a view, the loop hands the shim what
  this view asks for, if the window does not have it yet (`win_settings_followed`). Bounds are in
  logical pixels; the shim applies the density in `WM_GETMINMAXINFO`. New bounds do not resize the
  window until its size changes. With equal bounds in both directions the window has no button to
  maximise. Full screen is a window without a frame over the whole monitor,
  free of the bounds; leaving it restores the old place. A title that is too long or has a NUL ends
  the run, as on X11.

## Event record, version 2

136 bytes, little endian, one size for all. Every field is untrusted for the
decoder.

| Offset | Field | Meaning |
|---|---|---|
| 0 | `tag` u32 | 1 geometry, 2 focus, 3 blur, 4 close request, 5 shown, 6 hidden, 7 expose, 8 enter, 9 leave, 10 move, 11 down, 12 up, 13 scroll, 14 key down, 15 key up |
| 4 | `code` u32 | button: 0 left, 1 right, 2 middle, 3 and 4 the extra ones; or the scan code: low 8 bits, bit 8 for the extended prefix |
| 8 | `modifiers` u32 | bits 0 to 9: left and right Shift, Control, Alt, Windows; Caps Lock; Num Lock |
| 12 | `repeat` u32 | 0 or 1 |
| 16 | `x`, `y` i32 | device pixels from the top left of the client area; its size for geometry |
| 24 | `dx`, `dy` i32 | wheel movement as Windows gives it, 120 for one notch |
| 32 | `dpi` u32 | geometry only |
| 36 | `lines` u32 | scroll only: the user's lines per notch, `0xffffffff` for a page |
| 40 | `virtual` u32 | keys only: the virtual-key code |
| 44 | `size` u32 | bytes of text used, at most 80 |
| 48 | `text` 80 bytes | key down only: what the key types, UTF-16LE, zero padded |
| 128 | `stamp` u32 | tags 8 to 13 only: `GetMessageTime()` of the message, in ms. It wraps, and 0 is a time like any other |
| 132 | `stamped` u32 | 1 if the record has a time, 0 if not. Then `stamp` is 0 too |

* **Pixels stay pixels.** The decoder is given the current scale and converts to `Len`. The scale
  is `dpi / 96`. AppKit sends points; here the shim would have to divide, which is policy.
* **UTF-16 is decoded in Lean**, because Windows hands out strings with lone surrogates. An
  emoji sent by another program arrives as two key presses with half a character each (measured).
  So the decoder has a state of at most one high surrogate: a key press that ends with one keeps
  it for the next press that has text. A half that never gets its partner is dropped and
  counted. It never ends the run. The decoder is its own module, `Core/Utf16.lean`, since the
  clipboard, dropped names and dialogs need it too; `Text/Font/Name.lean` has a strict one for
  big-endian names, private to it.
* **The time** is only for the rest on a protected button ([publications.md](publications.md) §4). The client samples its own
  clock, and the program gets the event without a stamp (`Event.decode_unstamped`), because a tap would else be measured
  by another clock than before. `Event.stamp?` gives it to the monitor. `GetMessageTime()` is about the message that the
  thread took last from its queue. So a message that was **sent** has no time, and neither has one that a loop of Windows
  itself took (a menu, moving the window). Such a record says so.
* Version 1 had the first 128 bytes. A record of that length is refused.
* Tag 16 is a file drop: the place in `x` and `y`, a number that is not 0 in `code`, and nothing else.
  `Drop.notice?` reads it before the event decoder, which refuses all tags from 16 on.
* Tag 17 is the end of a file dialog: its number in `code`, and in `x` 1 for a choice, 2 for none, 3 for
  a failure. `Dialog.notice?` reads it.
* Tag 18 is the user's settings for the look: bits in `code`, the text size in percent in `lines`, and
  nothing else. `Appearance.notice?` reads it. Tag 19 is text of an input method, see below. Tag 20 is about screen readers, see below. Sound has no records.

* **Between records** the decoder remembers the scale and size of the last geometry record and the
  waiting half. Losing the focus drops the half.
* **Wheel.** A line is 16 logical pixels, so the usual three lines per notch are the 48 of the
  other backends. A page is the height of the window, or its width for a sideways wheel, for which
  `lines` has the user's characters per notch. Parts of a notch are marked precise.
* A field that does not belong to its event must be 0.

What 22.4 states and proves (`Spec/Stability/WinEvent.lean`; the second reader is `fuzz win`): what `mac_event_progress` says for macOS, here for exactly 136 bytes: they
are consumed, text is bounded, coordinates obey `Limits`; and for the UTF-16 decoder that it is
total, bounded by its input and inverse to an encoder on every valid string, also when the string is cut into pieces at any
place.

## Keys

* `KeyEvent.physical` is the scan code of the record. It names the key's place and does not depend
  on the layout. The documentation of the field must name Windows too.
* `logical` comes from the virtual-key code for named keys and from the text for the others.
* The shim gets the text with `ToUnicodeEx` in `WM_KEYDOWN`, with the flag that leaves the
  keyboard state alone (bit 2, since Windows 10 1607). It does not call `TranslateMessage` for
  those keys. So one key press is one record, and the text cannot be separated from its key.
* **AltGr** arrives as left Control and right Alt together. The decoder must not take it for the
  shortcut Control+Alt when the key has text. Left Control with a key that has text and right Alt
  held is therefore reported without Control and Alt.
* **Dead keys** (22.11a). A dead key types nothing. The shim keeps up to four, and shows them to
  `ToUnicodeEx` again before the next key, this time without the flag, so Windows composes the text
  by the user's layout: `^` and `e` give `ê`, `^` and a space give `^`, and `^` and `x` give `^x` as the text
  of one key. Then it empties the state again. Backspace and Escape take the accent back, and the
  program does not see that press. A shortcut, an arrow, a character of another program, another layout
  and the loss of the focus drop it. The program is not told that an accent waits, as with other
  programs of Windows.
* **Tests of dead keys.** `WinDeadKeys.c` plays five layouts on a stand-in for `ToUnicodeEx`. In CI it
  also uses the real ones (US International, German, Brazilian, French, US). Windows loads a layout only
  into the list of the user who is there, so on your own machine that needs `LGTK_WIN_LAYOUTS=1`.
* Characters sent by other programs with `KEYEVENTF_UNICODE` arrive as `VK_PACKET` with scan code
  0, and `ToUnicodeEx` gives their text without `TranslateMessage` (measured). They become a key
  with text. Whether the emoji panel uses this way or an input method, both reach the editor.
* When the window loses the focus the runtime forgets held keys, as on the other systems.

## Painting

**A DIB section and `BitBlt`.** The shim keeps one 32-bit section of the client's size. `present`
takes the first row, the number of rows and their bytes, already in BGRX order, copies them under
a lock and asks the window thread to draw these rows. `WM_PAINT` draws from the same section, so an
uncovered part is right without the client.

* Lean decides which rows: all of them for a new size, otherwise those of the damage. There is one
  buffer, and the copy to the window ends before the next write, so the pool of `Mac.Surfaces` is
  not needed. The channel order is converted in Lean with the code that X11 uses.
* `present` returns when the rows are drawn. Copy and `BitBlt` take about 0.4 ms for a full
  screen. The switch to the window thread and back is not in that figure; 22.6 measures it.
* A frame whose size is no longer the client's size is drawn at the top left. The next one fits.
* A desktop that is not displayed refuses to draw (seen on a window station without a screen; a
  locked screen was not tried). That is not an error: the section is right, and the shim asks for a
  `WM_PAINT`.
* `readback` returns the bytes of the section, not of the screen. That is what B-9 compares.
* **Not chosen: a DXGI flip chain.** It gives control over tearing and vsync, but needs COM, a
  Direct3D device, recovery from a lost device and a software path anyway. Reconsider if 22.8
  shows tearing or bad pacing.

## Clipboard (22.9a)

* A copy or paste is **one call**, made when its command's turn comes, so there is no protocol and no
  state between calls as on X11 and macOS. A paste's message reaches the program when the runtime
  has nothing else to do.
* **Permission.** The loop checks a copy once more just before the call, with the check that AppKit
  uses (`Mac.Transfer`), and passes the last moment at which the user input counts. The shim compares
  it with the clock after it got hold of the clipboard (`win_clipboard_asked`).
* **Text.** Copies get CR LF for a line feed that has no carriage return yet; pastes get LF for
  CR LF. Halves of characters are left out. A text without carriage returns comes back exactly
  (`win_clipboard_roundtrip`). A text with a zero character is refused, because Windows would cut it.
* **Who waits.** A copy runs in the window thread, because the clipboard needs an owner. A paste runs
  in the client's thread: another program may deliver its text late, and the window must stay
  alive meanwhile. If the clipboard is in use, both try for some 50 ms. Then a copy is counted as
  refused, and a paste gives no message, as when there is no text.
* **Text fields** copy, cut and paste through the same calls. The text of a paste goes to the field before the next input is
  read, with the ticket of the request, and makes no message (`win_field_paste_read`, `win_field_paste_once`).
* The text belongs to Windows after the copy, so it survives the program. Windows may keep a
  history of the clipboard or send it to other devices if the user switched that on; the toolkit
  does not mark texts to prevent it.
* **Tests** run on a window station of their own (`Tests/Backend/WinStation.c`), which has its own
  clipboard. The user's is neither read nor changed.

## File drops (22.9b)

* **Path of a drop.** Windows sends `WM_DROPFILES` once, when the user lets go. The shim copies the
  names, puts a record with the place and a number into the ring, and gives the names once, for that
  number. A later drop replaces names that were not fetched. All names together have at most
  64 MiB in the shim, and `Limits.clipboard` bytes, as file URIs, in the loop.
* **Names.** They become file URIs and go through `FileDrop.decode`, the decoder of X11, and are
  compared with the dropped names at the end (`win_drop_exact`). One bad name refuses the whole drop,
  which is counted as refused. Taken are files on a drive with a letter. Not taken: names of other
  computers (`\\server\share`), names of devices (`\\?\`), parts of files (`a.txt:part`), halves of
  characters, and what the decoder refuses everywhere, such as control characters.
* **Which name to use.** `path` is the path of the URI, `/C:/a.txt`, on every system.
  Windows cannot open that. `FileDrop.Grant.file` is the name to open: `C:/a.txt` on Windows, and
  the path itself elsewhere.
* **Which view.** The view in front at the place of the drop gets the files if it takes any
  (`win_drop_target`). It is looked up when the names are there, in the frame shown by then.
* **What the user sees.** With `WM_DROPFILES` the pointer shows a permitted drop over the whole
  window, also over a view that takes no files; letting go there does nothing. Only an OLE drop
  target could show the difference, at the price of COM in the shim.
* A program that runs as administrator gets no drops from an Explorer that does not. Windows
  blocks them, and the toolkit does not lift that.

## File dialogs (22.9d)

* **Who shows it.** `Driver.Win.run` with `Config.dialog`, the message for the end of a dialog, as on
  macOS with `panel`. Without it, and with `App.run`, `Cmd.openDialog` is counted as refused.
* **Which dialog.** `IFileDialog`, the usual one of Windows, over COM. `Lean`'s linker has `ole32`; the
  interface identifiers are compiled into the shim, because there is no `uuid` library.
* **Threads.** The dialog has a thread of its own. The window is its owner: it takes no input while
  the dialog is shown, but it draws, and the program goes on. A record tells the end, so nothing is
  polled.
* **Permission.** The loop checks it when the command's turn comes, and never shows a second dialog
  (`win_dialog_asked`). The shim compares the clock with the last moment of the user input when the
  dialog's thread starts. Loading the dialog may then take longer; the user may take any time.
* **Types.** `DialogRequest.types` becomes one filter, `*.png;*.jpg`, which is also its name in the dialog, so
  nothing needs translation. A name typed without an extension gets the first type when a file is saved. Lean
  makes both texts (`win_dialog_filter`); without types, and for a folder, they are empty and Windows is told
  nothing. The filter only guides the user, who can type another name or `*.*`. So the path is checked again,
  and one with another extension is a failure and counted as refused (`win_dialog_typed`).
* **Answer.** Every dialog that a command asks for ends with exactly one message: chosen, cancelled or
  failed. A `Grant` has the exact path with slashes (`win_dialog_grant`), such as `C:/a/b.txt`, which
  Windows can open. A path that is not on a drive with a letter, such as `\\server\share`, is a failure and
  counted as refused. The dialog asks before a file is replaced, but it opens and writes nothing.
* **End of the program.** Closing the window dismisses the dialog, and answers its question whether to
  replace a file with No. If it does not go within five seconds, it is left to the end of the
  process.
* **Privacy.** The choice is not added to the recent files. Windows itself remembers the last folder
  of each program.
* **Tests** need the user's desktop, because Windows does not show these dialogs on a private one:
  `Tests/Backend/WinDialog.c` and `win-smoke.py` show them for a moment and fill them in by messages.

## Settings for the look (22.9c)

* **Who follows them.** `Driver.Win.run` with `Config.appearance`, as on macOS with
  `services.appearance`. The default, and `App.run`, look the same for every user, because a program
  with colours of its own would be hard to read in a dark theme that it does not know. A program that
  follows them should also take its background from the theme.
* **What is read.** `AppsUseLightTheme` and `TextScaleFactor` in the user's registry, the contrast theme
  and "Animation effects" from `SystemParametersInfoW`, and two system colours. Nothing is written. In
  a contrast theme the two colours tell whether it is a dark one. The colours of the theme themselves
  are not taken over; the program gets the toolkit's own high-contrast theme.
* **When.** The loop asks after the window is open and before it takes the first record
  (`win_appearance_first`), so the first frame is right. Then the shim looks again when Windows
  announces a change of settings, colours or theme, and when the window gets the focus, and sends a
  record only if something is new. Nothing is polled.
* **Title bar.** It follows dark mode if the program does. `dwmapi.dll` is loaded by hand from the system
  folder, because Lean's linker has no library for it; without it the title bar stays light.
* **Tests.** `Tests/Backend/WinAppearance.c` compiles the shim with stand-ins for the functions that
  read the settings and changes those, never the user's. `win-smoke.py` compares what a program is
  told with what it reads itself. Not tested: a change made in the Settings app, and a look at the
  dark title bar.

## Sound (22.10)

* **One program for every system.** `Driver.Audio.withSession` is that of `Driver.WinAudio` on
  Windows. [sound.md](sound.md) is the guide.
* **One machine for Windows and macOS.** `c/win/lgtk_wasapi.h` has the contract and the 64-byte status
  of `c/macos/lgtk_audio.h`. So `Audio.Mac` decides on both, all `audio_mac_*` theorems hold for both,
  and there is no `Backend/Win/Audio.lean`. `Driver.DeviceAudio` is the driver of both.
* **The stream.** Shared mode, on the device that Windows has as default when the stream starts.
  Windows converts the rate. A thread of its own, in C, fills the device's buffer from a ring whenever
  the device asks, and adds silence when the ring is empty. It never calls Lean.
* **Another default device.** If the device goes away, or its format changes, the shim goes on with the
  default device of that moment, at the position that the ring has. What the old device had not played
  is lost. A default that changes while the old device stays does not move a running stream.
* **No device.** The stream goes on in silence, and the log says `no sound device`. A build without
  CLANG64 is silent in the same way.
* **Waiting.** The driver waits on an event of Windows, since there is no local socket pair. Its waits
  are as coarse as the system timer, up to 16 ms. The ring covers that; the device's thread does not
  use them.
* **Tests.** `scripts/test-win-sound.sh`: `WinSound.c` compares every byte and counter on a stand-in
  device, with each call failing once, and plays one second on the real one; `WinSoundLean.c` tests the
  glue; `win-sound.py` drives `tests-sound-client`, the whole driver. On the real device the sound has
  amplitude 1 of 32767, which nobody hears. The conformance script (M-11) runs on the machine in
  `suite backend.macAudio`. It is not played on the real device, because it can be heard:
  `tests-sound-client` with `conform 0 DIR` does it.
* **Not tested.** Pulling out a real device. A person heard Lantern Bay play cleanly (22.15).

## Menus (22.9c)

There is no binding to the menus of Windows, on purpose. On macOS the menu bar is outside the window,
so a program needs the system for it. On Windows it is a part of the window, and there the
toolkit's `MenuBar` and `Menu` are: they follow the theme, the text size and the density, have goldens,
and are in the checked tree that 22.12 gives to screen readers. A menu of Windows has no documented
dark mode and would be a second tree beside it. What is missing against Windows' own: Alt and F10 do
not go to the menu bar, and there are no underlined letters. Shortcuts of the items work, and the
system menu opens with Alt+Space.

## Mouse pointer

`HostOutput.pointer` reports a changed shape (requests-plan.md §5.4). `Win.Loop` hands it to
`lgtk_win_pointer` after the frame that it belongs to and before it waits again.

* **Which cursor.** `Win.Pointer.number` turns the thirteen shapes into eleven numbers, and the shim has one
  system cursor for each: `IDC_ARROW`, `HAND`, `IBEAM`, `CROSS`, `SIZEALL`, `WAIT`, `HELP`, `SIZEWE`,
  `SIZENS`, `SIZENWSE`, `SIZENESW`. Windows has no cursor for a single corner, so the upper left and the lower right
  share the arrow with two heads along their diagonal, and so do the other two. The cursors are shared
  ones of the system: they follow the user's pointer scheme and are never destroyed.
* **Only over the content.** `WM_SETCURSOR` with `HTCLIENT` sets the shape. Borders, the title and a window
  behind a file dialog stay with Windows.
* **At once.** Windows sends that message only when the mouse moves. So the call also sets the
  cursor itself if the pointer rests over the content, or if a button is held that went down there. It does not
  if another window lies on top or has the mouse, or while a border is dragged or a menu is open; the
  shape then comes with the next move over the content.
* **Threads.** The call is a message to the window thread, like `present`, and that thread waits for nobody.
* **Refusals.** If Windows does not give the cursor, the shape before stays, `Stats.refused` counts it once, and the
  loop does not try again before the next change. A host of its own without `Ops.pointer` keeps the arrow, and nothing
  is counted.
* **Statements** (`Spec/Correctness/WinCursor.lean`): when the loop waits or ends, the shape that it asked for last
  is the one that the runtime reported last (`win_cursor_followed`); none is asked for twice in a row
  (`win_cursor_once`); the turns of the driver are the ones meant there (`win_cursor_driven`); a refusal changes
  only the count (`win_cursor_harmless`); the numbers are in range (`win_cursor_numbers`).
* **Tests.** `Tests/Win/Loop.lean` has whole runs. `Tests/Backend/WinPointer.c` checks the rules above
  with stand-ins for the place of the pointer and for who has the mouse. Then it moves the real pointer over the
  content, the title and a border and reads with `GetCursorInfo` what Windows shows. In a session that does not
  let it, or shows no pointer, it prints that this part was skipped.

## Clock and waiting

* `now` is `QueryPerformanceCounter`, as `lgtk_clock` already does. The wait uses nanoseconds.
* `lgtk_win_wake` ends the present or the next wait, for an effect that another thread answers late
  (`Driver.Late`). It is the only call for every thread. Records that are there come first and leave the
  wake-up for the next wait. The loop then asks for answers before it blocks again (`win_late_kept`).
* `next` waits for the ring's event object and for a waitable timer made with
  `CREATE_WAITABLE_TIMER_HIGH_RESOLUTION`. A timeout of the event object alone is off by up to
  one tick of 15.6 ms (table above). `timeBeginPeriod` is not used: it changes the timer of
  the whole process and costs energy.
* A program with nothing to do waits without a timer and makes no wake-ups.

## Size and scale

* The shim makes the window thread aware of the density of each monitor (version 2) with
  `SetThreadDpiAwarenessContext`, so that no manifest is needed for it. 22.13 adds the manifest.
* `open` gets the size in logical pixels and applies the density of the monitor on which the
  window appears; `AdjustWindowRectExForDpi` adds the frame. This is the one computation in the
  shim, because the density is known only there.
* Windows chooses the corner before it knows the size. The shim then moves the window so that it does
  not reach under the taskbar or beyond the screen, as far as it fits.
* `WM_DPICHANGED` takes the rectangle that Windows proposes and sends a geometry record with the
  density of the message.
* A size of zero (minimised) is sent as *hidden*, not as geometry.

## The compiler and the libraries

* Lean's clang has no Windows headers. The shim is compiled with **MSYS2 CLANG64's clang**, found
  through `LGTK_CLANG64`, else `C:/msys64/clang64`. Without it the lakefile compiles the same
  file with Lean's clang, and the file then contains only refusals. So `lake build` still needs
  nothing but Lean and Python, and says at run time what is missing. Declaring COM interfaces by
  hand for 22.9 to 22.12 would be the alternative, and every mistake there is silent.
* Lean's clang links. Its toolchain has import libraries for kernel32, user32, gdi32, shell32,
  ole32 and advapi32, and all functions named here are in them. It has none for dwmapi, imm32,
  UIAutomationCore, oleaut32 and uuid. Functions of those are looked up at run time with
  `LoadLibraryExW` and `LOAD_LIBRARY_SEARCH_SYSTEM32`; a missing one is a refusal. Interface IDs
  are defined in the shim.
* **CI** installs CLANG64 into the MSYS2 of the runner.

## Input methods (22.11b): IMM32

The messages `WM_IME_STARTCOMPOSITION`, `WM_IME_COMPOSITION` and `WM_IME_ENDCOMPOSITION` give the
text being composed, and `ImmSetCandidateWindow` places the list. That fits the record model and
stays small. TSF would ask the shim to answer questions about the document at any time, on the
window thread, which cannot call Lean. `imm32.dll` is looked up at run time, because Lean's linker has
no import library for it.

* **Which editor.** Whenever another editor gets the focus, `Ime.State.follow` gives it a new number, and
  the loop tells the shim this number and where the caret is. Every record of text has the number. Text
  with an old number is dropped, so a late text never reaches another editor.
* **Secrets.** For a secure field the number is 0. The shim then takes the input method away from the
  window (`ImmAssociateContext` with no context), and drops what still comes. `win_input_public` says
  when the loop may turn it on. Between a click on a secure field and the program's answer to
  it, some milliseconds, the input method is still on.
* **Tag 19** is a text: the number in `code`, in `lines` 0 for finished and 1 for unfinished text, in
  `again` 1 if another piece follows, in `y` how many units came before, in `x` the cursor of unfinished
  text. `Ime.notice?` reads it. A lost piece ends the run. A text above the limit for a paragraph is
  counted as refused; the shim leaves out texts of more than 65,536 units.
* **The end of a composition.** A click and the loss of the focus finish the text; another editor
  cancels it.
* **Panels.** `WM_CHAR` and `WM_IME_CHAR` are taken as finished text, two halves of a character as one.
  Keys never come that way: only keys that the input method took (`VK_PROCESSKEY`) go
  through `TranslateMessage`.
* **Tests.** `Tests/Win/Ime.lean` (records and whole runs), `WinIme.c` (the window with a stand-in
  for IMM32, and with the real one to see that it is on and off when it should be). No input method is
  installed on the machines for tests, so typing Japanese or Chinese has no test on record. A person used the emoji panel (22.15).

## Accessibility (22.12): UI Automation

* **The tree** is the one of `Mac/Ax.lean`, which does not depend on the system: rows from the root down
  with a handle, a role, flags, the offered actions, two rectangles, a name and a value. A tree has a
  number that grows. The shim keeps a copy and answers screen readers from it on the window thread,
  without calling Lean.
* **On demand.** Making a tree costs time for every picture, and most users have no program that reads it.
  So the shim reports the first question of such a program (tag 20, `code` 1), and from then on every
  picture has a tree. Before it comes, the window has the title and no content.
* **Actions.** The shim keeps the bytes of a request, in the form of `Ax.Request.encode`, and sends tag 20 with
  `code` 2. The loop fetches requests until there are no more. The record comes only when the shim had
  no request, and it keeps 256 at most, so a flood of them cannot fill the queue of events.
* **Late requests.** The clients of Windows move the focus to a control before they press it
  (`IUIAutomation2::AutoSetFocus`, on by default). The focus makes a new tree, so the press always comes for
  an old one, and a running animation makes a new tree for every picture. So `Snapshot.late` takes a
  request for an older tree if its view is still there. A handle belongs to one lifetime of one view and
  is never used again, and every check is made against the tree of now. A request for a view that is
  gone does nothing. macOS keeps `Snapshot.current`, which drops every older request.
* **Refusals.** On macOS a request that cannot be carried out ends the run. Here it is counted as refused,
  because any program of the user can send one. A tree that breaks a limit is replaced by an empty one, and the
  reason is in `Stats.treeless`.
* An action never counts as an input of the user, so it opens no protected request such as a copy.
* **Elements.** An element is only a handle. Each call looks it up in the copy of now, so an element of a
  view that is gone answers `UIA_E_ELEMENTNOTAVAILABLE`, and one that stays is current. The window itself
  stands for the first row. Hidden views are left out.
* **Threads.** The window thread is a single-threaded apartment, and Windows brings all questions there.
  Events to the readers go out from a posted message, because calls to other programs are not allowed
  in a message that the client waits for.
* **Patterns.** Buttons and links have Invoke, check boxes and switches Toggle, radio buttons and tabs
  SelectionItem, disclosures ExpandCollapse, and fields Value. A password field says so, has the dots as
  its value and cannot be set.
* A refusal is never `E_OUTOFMEMORY`. After that answer Windows takes the element for dead and does not ask it
  again.
* **Missing:** a slider has its value as text and no RangeValue, so a reader cannot move it; a field has no
  Text pattern, so a reader does not know the caret and the selection; list boxes have no Selection
  pattern. With Narrator a person could read and press the controls of Counter and the gallery (22.15).
* **Tests:** `Tests/Backend/WinUia.c` is the loop and a client of the real UI Automation in one program:
  order, names, states, places, actions, a flood, events, views that go, wrong trees, and a second
  window. In the smoke test `scripts/win-access.ps1`, a program of its own, reads Counter, types a name and
  presses its buttons, without a key or the pointer.
* `Spec/Correctness/WinUia.lean` says when there is a tree, that it belongs to the picture on the screen,
  and where the effect of an action comes from. `Tests/Win/Uia.lean` has whole runs.

## Programs (22.13a)

`scripts/win-program.py` makes the program to give away from any executable of Lake. So it may have any
number of modules, and no other compiler or linker is needed.

* **One file.** Lean links its runtime into the executable. The libraries it names are all part of Windows.
  `icu.dll` is there from Windows 10 version 1903.
* **No console.** The script sets the subsystem in the header from 3 to 2. Everything else, the entry
  point too, is the same for both kinds.
* **Printing.** Without a console and without redirection the C runtime has no output, and then every
  print of Lean is an error, which would end the program. `lgtk_win.c` opens `NUL` in such a
  case before `main`. Output that goes to a pipe or a file still does.
* **Resources** are added by `UpdateResourceW`: a manifest (sharp text on every monitor, long paths,
  the current dialogs), the version with the name that the Task Manager shows, and the icon with number 1, which
  the shim gives to its windows. The copy has no symbols of the linker, about 4 MB less.
* It is not signed, so SmartScreen warns about a copy from the internet. Signing needs a
  certificate and works on the finished file.
* `scripts/test-win-program.py`, part of the smoke test, looks at the icon, the version and the console of a
  running program, at a program that prints, and at refusals. `check-tutorial.sh` runs the command
  of the tutorial.

## Fonts from a folder (22.13b)

`FontDirectory.windowsPath` checks the path and `lgtk_read_fonts` in `c/win/lgtk_posix.c` reads the folder, with
the rules of [safety.md](safety.md), "Optional font directory". Lean's own clang compiles that file, so the eight
functions and two records of Windows are declared in it by hand. Three things to know:

* The extension is `.ttf` in small letters, as on Linux. `ARIAL.TTF` is passed over.
* `C:/Windows/Fonts` does not work: it has more than 256 entries, and its files have more than one
  link. Copy the fonts that you want to a folder of your own.
* The path must be the real one. A short name such as `C:/PROGRA~1` and a drive made with `subst`
  are refused like links.

## Shared with AppKit

* **Used as they are:** `Backend/Jobs.lean`, `Runtime`, `Commands`, damage areas, `Interface`.
* **Copied and adapted:** `Mac/Event.lean` and `Mac/Loop.lean`. The loop depends on `Mac.Backend`,
  which depends on the AppKit records for menus, panels and accessibility. Making it general first
  would change proved code whose native tests run only on a Mac, and this phase has none at hand.
  After 22.9 it will be clear what the two have in common; a merge of the two is a task then, not a
  promise.
* What 22.5 states and proves about `Win.Loop` (`Spec/Correctness/WinLoop.lean`): a drawn frame is
  shown before anything else happens (`win_frame_first`) and none is left at the end
  (`win_end_shown`); the rows that are sent make the section equal to the new picture
  (`win_rows_rebuild`); refused commands are counted and do not end the run
  (`win_refusals_harmless`); the clean-up closes an opened window once, also after a failure
  (`win_closes_once`); waits are exact to the nanosecond (`win_wait_exact`).
* `present` gets width, height, first row and whole rows. No rows at all is allowed, for a frame
  that changed nothing. For a new size it gets all rows. `next` gets nanoseconds, and
  `0xffffffffffffffff` means no timer. `closeWindow` is called only if `openWindow` returned
  normally; so an `openWindow` that fails must clean up after itself.

## Trust

* Budget: 1,500 lines for `c/win/lgtk_win.c` with its header and the services, as for AppKit.
  Sound (300; `lgtk_wasapi.c` has 319) and UI Automation are counted apart. `docs/shims.md` keeps the count.
* `scripts/envscan.lean` lets `LeanGtk.Driver.Win` call exactly these: `now`, `openWindow`,
  `configure`, `closeWindow`, `next`, `wakeWindow`, `present`, `readback`, `copy`,
  `paste`, `files`, `dialog`, `chosen`, `appearance`, `ime`, `setPointer`, `publish`, `request` and
  `screenRoom`. `Driver.WinAudio` may call its own nine: six for a stream, and three for the event that wakes
  its worker.
* **One program for every system** (22.6). `Driver.run`, and with it `App.run`, opens a Win32 window
  when `System.Platform.isWindows`, so the demos need no second root. For that the foreign
  functions of `Driver.Win` exist everywhere: where `lgtk_win_lean.c` is compiled without
  `LGTK_WIN_NATIVE`, they refuse. A program with several windows is refused on Windows, and so is
  `Config.scale`; the settings about X11 have no effect.
* The window's shim opens no file and no socket. It reads settings of the user (dark mode, contrast, text
  size) only for a program that asks, see [above](#settings-for-the-look-229c). `lgtk_posix.c` reads one folder
  of fonts, if the program names one.

## Tests

`lake exe tests` runs every suite on Windows, and the goldens are the same bytes (S-5). `.gitattributes`
keeps the line ends as committed whatever `core.autocrlf` says. Suites that test less there:

| Suite | On Windows | Reason | Until |
|---|---|---|---|
| `driver.sound` | The worker, its waits, and a session on a device that refuses; not the socket pair and the session without a sound server | Windows has neither | — |

As on Linux, `lake exe tests` alone opens no display and no bus: the live parts of suites such as
`portal.live` run only when a script in `scripts/` asks for them. Those scripts need Linux.

**Guards** (22.2b) run in Git Bash with `python3` on the path: `check-hygiene.sh`, `test-hygiene.sh`,
`check-specs.sh`, `check-property-map.py`, `check-probes.sh`, `check-codegen.sh`, `gen-api-docs.py`
and `check-tutorial.sh`. An environment scan of `check-hygiene.sh` reserves 4 to 5 GB, so the script
runs only as many at a time as have room (`HYGIENE_JOBS` overrides it). Not on Windows:

| Script | Reason |
|---|---|
| `test-fuzz-campaign.sh`, `fuzz.sh --campaign` | Signals and process groups. `lake exe fuzz` itself runs. |
| `test-posix.sh`, `test-wayland-*.sh`, `test-shm.sh`, `test-audio.sh`, `x11-*.sh` and `macos-*.sh` | They test the systems they are named after. |

The Linux job of CI runs all guards for every commit, and what they read does not depend on the
system. The Windows job runs four of them, so that the scripts keep working there.

**Sanitizers (22.14).** `scripts/sanitize-win.sh`, or `scripts/sanitize.sh`, which goes there, runs the C tests
with ASan and UBSan. [shims.md](shims.md#windows) says what they cannot see.

**Smoke test (22.7).** `scripts/win-smoke.sh` runs Counter and the RGB24 animation in real windows
and compares what the window shows with the goldens, byte for byte: the start, the start at 150
percent and back, and the picture after two clicks and three typed letters, the last one sent as a
character without a key. Then Alt+F4, full screen with F11 and back in
the PDF demo, an animation of four seconds, and a resize while frames are in
flight. It uses the real pointer and keyboard for a few seconds and stops if another window would get
the input. The display settings stay as they are: 150 percent is `WM_DPICHANGED` sent to the test's
window. A window that really moves between two monitors was not tried.

## Open

* Whether `BitBlt` under the compositor tears visibly. The person of 22.15 reported nothing, but was not asked.
* Several monitors with different densities were not tested; the virtual machine has one.
