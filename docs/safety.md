# Safety: what is proved, what is tested, what you must trust

This page says what the safety claims of lean-gtk cover and where they end. It has four parts:

1. [What is proved](#what-is-proved), with the properties that are not.
2. [Known limits of 1.0](#known-limits-of-10).
3. What can leave the toolkit, for each driver and each optional grant.
4. [The trusted code](#trusted-code-inventory) and the guard that watches it.

It keeps three things apart: Lean theorems, checks that a program runs, and code that a person has to
review.

## What is proved

[Plan.md](../Plan.md) §4 lists 117 properties. [property-map.md](property-map.md) has one row for
each: the verdict, the names of the statements, and what they leave out.
`scripts/check-property-map.py` checks that every name exists.

| Verdict | Properties |
|---|---:|
| Proved | 90 |
| Partly proved | 20 |
| Only tested | 7 |
| Deferred | 0 |

The theorems are about the Lean code. They depend on no axioms but the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). They do not cover the C shims, the `IO` code of the
drivers, Lean's compiler and runtime, the display server, or how a screen looks and a speaker sounds.

### Properties that are not fully proved

The reasons, and what protects you meanwhile, are in
[property-map.md](property-map.md#deferred-and-partly-proved).

* **Only tested:**
  * S-1, S-2, S-3: no forbidden construct and no other axiom. A scan checks this on every commit.
  * S-5: the same result on every platform. CI runs the suites and compares the pictures on x86-64 Linux, x86-64 Windows
    and arm64 macOS. On arm64 Linux it builds three programs, attacks the sandbox and checks the C shims, but runs no suite.
  * B-9, P-7, M-11: programs against real servers, golden images, and the sound paths compared.
* **Partly proved:**
  * S-4, no recursion so deep that it exhausts the stack: proved for the views of a window, which
    are refused if they are too deep. What the toolkit does with a view before that, such as
    `View.map`, uses no stack for each level. Not proved for all compiled code: a suite lists every
    function that recurses and fails for a new one, and another runs the loops over large data
    on a stack of 1 MiB. `List.foldlM` and `Nat.forM` of the Lean library overflow such a stack
    in a view builder from about 30 000 rounds; `for` does not.
  * S-6, linear work: not for all decoders, by a factor of the depth for hit testing, and
    [not for one kind of view](#speed).
  * S-7, bounded storage: the queues, windows, texts, services and sound that a program keeps have
    a limit each, and their sum has one too (`program_total_bounded`). With the default limits this
    sum is far above any real use. It says that these parts cannot grow without end, and
    nothing about the size of the process. Some lists have no proved limit, and neither has what
    the program itself allocates, such as its messages. The table in
    [resource-bounds.md](resource-bounds.md) names them.
  * G-4 and G-5, drawing: number ranges of some fast paths; curves so large that 512 chords do not
    reach the tolerance.
  * T-5, L-8, L-9: some font tables that no widget uses; size rules of controls other than buttons
    and text fields.
  * H-1: that the user sees the view that input is tested against. Proved is that this is always the view that was published last
    (`route_last_publication`, `native_publication`), and that no input and no failed view replaces it in between
    (`presentation_steps`). But no display says when the user sees a picture, so the one on the screen can be older.
    [publications.md](publications.md) §8 lists the cases.
  * H-8: that a press which waited while the program was busy was made after the rest on a protected
    button, if the display gives no time stamp with it. Then it counts as made when it was read. The stamps
    are checked on all systems (`press_made`, `wayland_made`, `win_made`, `mac_made`), with the limits in
    [publications.md](publications.md) §4. A press on a protected button that lasted
    longer than `Limits.secureHold` does not count either if the program was stuck and read the press and the release
    together: all systems compare the stamps of both (`secure_stamps_short`, `native_stamps_short`). Also open: a gesture (`onGesture`) or a drag on a protected button. If the program
    changes its message and not its text, the new message is sent. So use the button's own action, not a
    gesture. Proved is that this action sends the message of the press (`secure_click_message`), that another
    visible text ends the press with its gesture and drag (`secure_change_ends`), and that the press was
    shorter than `Limits.secureHold` (10 s) with no published view over a part of the button
    (`secure_hold_reachable`, `native_secure_hold`).
    The whole button has to be in sight: one that is scrolled out in part, clipped or cut by the edge of the window is
    refused, and one that is larger than its window can never be pressed. That its label fits into it is not checked.
    A view that enters, leaves or fades on or around the button makes it wait: when the transition is over, the full rest
    begins. A button that is always translucent can never be pressed. Leave room around a protected button: ink of a
    neighbouring text that reaches it blocks it as long as it is there. The usual 8 pixels are enough for the stock fonts; borders and focus rings
    of the stock widgets stay inside their frames. [How to protect a button](protected-buttons.md), and [the rules](publications.md#covers-and-long-presses). Proved is that at each
    publication the whole frame of the button is in sight and nothing is painted over it (`secure_unpainted`), and that every tree on a screen has its picture
    (`screen_composed`). That nothing is drawn between two publications was found by reading.
    In a protected view that is not a button (a stack with a tap), a press on a child without a handler is refused,
    because `SecureAction.candidate` asks only the frontmost layer. That is on the safe side and stays.
  * V-9 and A-5, rest when idle: a hidden Wayland window still draws.
  * B-1, B-6, B-7: some readers of display and desktop messages; Wayland input; the macOS pasteboard.
    For RandR the first pending request expecting a reply fixes the operation and
    absolute serial. Both X11 receivers reject a malformed reply or mismatched
    sequence without returning events or a successor. A monitor reply must match the outstanding
    ticket. Closing keeps the previous snapshot and supersession queues a refresh.
    A qualified monitor notification invalidates the snapshot without replacing
    it. The proof checks client fields and the wire flag. The display server
    can still fabricate input. Queue consistency holds at initialization
    and across session polling. Reads and other writers remain open.
    XSETTINGS properties have exact record and padding coverage. A live X11
    session shows only defaults or preferences of one accepted whole read,
    confirmed by a later owner query that named the same window without news
    in between (`xsettings_published`). A refused answer gives no event and
    leaves nothing behind (`xsettings_session_answer`).
  * C-0, C-1, C-3, C-5: the last step to the system. For protected requests on X11 and Wayland the
    statements reach from the input to the first byte offered to the socket. The driver behind it
    is `IO` code. The [capability guard](#reproducing-the-capability-guard) and review cover it.
  * P-1: that a compressed PNG written by the fast compressor decompresses to the same data.

## Known limits of 1.0

### Layout

These contradict no statement above. All were measured in this version.

* **Text that wraps in a stack is cut to one line**, already in a single `VStack`. A stack asks a text
  for its height before it knows the width, so it reserves the height without wrapping. The layout
  marks such a text as overflowing. Give the text a `.frame` with a width and a height, put it in a
  `ScrollView`, or break the lines yourself with `\n`.
* **`VStack (spacing := 8) do ForEach …` puts no gap between the rows**, because `ForEach` is one child
  of the stack. Give each row an outer `.insets {bottom := 8}`.
* **A `Spacer` in an `HStack` also lets the row grow vertically** inside a `VStack`.
* **A `TextField` in a stack is only as wide as its text.** `.frame` makes room around it and does not
  widen it.
* **A disabled `Menu` item looks like a disabled standard button**, with a fill and a border, among
  enabled items that have neither.
* **In the two high-contrast themes a disabled standard button has the same colors as an enabled one.**
  Its state is still in the accessibility tree, and it does not react.

### Behaviour

* **Timers.** If an X11 program wakes up late and finds a delayed message (`Cmd.after`) and a periodic
  one (`Sub.every`) due, it gets all delayed ones first. The macOS, Wayland and headless code, and so
  also `UITest`, delivers by due time. A test can therefore see another order than the X11 program.
* **Background work.** A `Cmd.task` that runs cannot be stopped. After the window is closed its message no longer
  arrives, but a `main` that returns still waits for it, and the process keeps a processor busy without a window. End `main`
  with `IO.Process.exit`, as in the [tutorial](tutorial.md).
* **Hidden Wayland windows** send nothing, but the program still computes their animation frames.
* **`Cmd.announce`** does nothing in the native drivers. Only a program that embeds the toolkit gets it.
* **Frame pacing** by the display (`vsync`) and late input sampling (`latching`) are off unless the
  application turns them on. They were not measured on a real X11 display.
* **Sound clocks.** Nothing corrects the drift between the computer's clock and a sound card.
* **Sound underruns.** M-5 counts one underrun for each gap, not one for each demand within it.
* On macOS, if the deadline of an activation passes in the middle of a write, the pasteboard can stay
  empty.

### Screens, windows and input

* **Windows** (new in 1.0.0-rc2): one window per program. Links and notifications do nothing. Files on
  network paths are refused, from drops, dialogs and font folders. While files are dragged over the window,
  the pointer shows a permitted drop everywhere. A screen reader cannot move a slider and is not told the
  caret or the selection. An error that ends a program without a console is not shown to anybody. A
  person has used the demos, with sound, Narrator and scales up to 200 %. Two monitors were not tried, and no
  test with an input method for Chinese or Japanese is on record.
  The evidence is from two machines: a virtual machine with Windows 11 Pro 26300 on ARM64, which runs the
  x86-64 programs by emulation, with one monitor and a sound device; and the x86-64 machine of CI, without a
  sound device. No physical PC was used.
* **The scale comes after the view.** `Sub.scale` tells a program the scale of its window right after the
  first view with it, so that view still has images for the old scale. On X11 a change of the scale alone also
  changes the logical size; `.resized` tells it before that view is made. On macOS, Windows and Wayland, if a
  view with a new size fails, the window keeps its old geometry, but the program is not told the old size again.
* **Late answers to effects** (`Driver.Late`) work on X11, Windows, macOS and Wayland. On Wayland the loop first asks for one
  after the first `.later` of the run, and an answer waits while bytes for the compositor or a descriptor from it are on their way.
* **File dialogs** (`Cmd.openDialog`) exist on macOS and Windows, if the program gives the driver a message
  for the answer (`panel` and `dialog`), and on X11 with `Driver.runWithPortals` and a desktop portal. Without
  it, and on Wayland, the command is counted as refused. Without a portal the answer is `.failed`, and the
  program can show `FileChooser`, a view for a dialog inside the window. `zenity` and `kdialog` are not tried, because no
  driver may start another program. A folder needs version 3 of the
  portal's file chooser. A name typed for saving without a listed extension answers `.failed`, unless the portal
  adds one. The path is the one the portal names; for a program in a sandbox it lies in the document store.
  Only a test portal was used so far, not one of a desktop.
* **File types in a dialog** (`DialogRequest.types`) limit the macOS panel, the dialog of Windows, that
  of the portal and `FileChooser`. On Windows the filter only guides the user: a typed name of another type answers `.failed` and
  counts in `Stats.refused`. The extension says nothing about the content, and on macOS a package is a folder, so a
  program must check what it reads. List every spelling: with `jpg` alone, a file `a.jpeg` answers `.failed`.
* **Links and notifications** on X11 need `Driver.runWithPortals`. Without it they do nothing, and are not
  counted as refused.
* **Dark mode, contrast, reduced motion and text size** reach a program on Windows only through
  `Driver.Win.run` with `appearance := true`. Alt and F10 do not open a `MenuBar`.
* **The shape of the mouse pointer** that a view names (`.pointer`, `.pointerAt`) is shown on X11, Windows and
  macOS, and on Wayland if the compositor offers `wp_cursor_shape_v1`. Without that nothing is sent and the compositor's
  shape stays, because a cursor theme would mean reading files of the user. On macOS move is an open
  hand, wait and help are the arrow, and so are the corners before macOS 15. On Windows opposite corners share one cursor. On X11 it comes from the server's cursor font, not from
  the desktop's cursor theme, except the arrow. A shape that the server refuses is counted in `Stats.refused` and
  not tried again, and the pointer stays as it was.
* **Files opened with the app on macOS**: at most 64 wait for the program; further ones are dropped, which counts
  once. One bad path refuses all files that were opened together with it. They bring no `UserActivation`.
  Messages that still wait when the window closes are lost.
* **Full screen on macOS**: a change that failed is not tried again until the view's wish changes. If macOS does
  not report a change at all, the loop waits 10 s and counts a refusal. A window with a largest size gets full
  screen only when the program asks; its green button zooms up to that size. `Sub.fullScreen` comes on macOS only.
* **Input methods** (for example for Chinese or Japanese) work on X11 through IBus, in single-line
  fields, and on Windows and macOS in every text control that is not secure. There are none on Wayland. On
  macOS nobody has tried an input method, a dead key or the emoji picker by hand yet. The system's input method
  sees the keys of a public editor, and is told the place of the caret but no text of the program. It sees no
  key of a secure field. It can read back only the letters that went
  through it a moment ago. The accent menu of a held key is written but untried: it is not known when AppKit reads the
  setting that allows it, and if that is only at the start, a held key repeats. In CI a key held by made events repeated and
  brought no menu, which does not settle it for a real keyboard. If the program itself moves the caret
  behind the same letter elsewhere while the menu is open, that letter is exchanged.
* **The keyboard on X11.** With the XKB extension, which every usual server has, a key gives the symbol of its
  layout, up to four, and of its level. The level comes only from Shift and AltGr: the key types of XKB are not read. So
  Caps Lock changes the case of letters and nothing else, and a fifth level is never reached. If the server's answer
  cannot be used, `Stats.refused` counts it and the older key table is read: exact for one layout, but with several,
  AltGr can give a wrong symbol. Without XKB, AltGr reads the second layout, as before.
* **Copy, cut and paste in fields** work on X11, Wayland and Windows, on macOS if the program sets
  `Mac.Service.Config.pasteboard`, and in a host that embeds the toolkit if it answers
  `Embed.Op.fieldPaste`. While a field has the
  focus, Control+C, X and V (⌘ on macOS) without Shift and Alt belong to it, and a shortcut of the program on them does not
  fire. A restricted field without clipboard write permission keeps its selection on cut.
  Ordinary fields and fields with permission delete the text when they ask for the write.
  If the write is then refused, by the system or on macOS because `pasteboard` is off, the text is only in the undo
  history of the field. A held key for a paste pastes again, but not before the paste
  before it is answered; copy and cut need a press each time. A paste is dropped if the field or its window loses the keyboard, or a composition begins, before the text
  comes. A clipboard that another program holds on Windows looks like an empty one: nothing is pasted or counted.
* **The clipboard on Wayland** carries text only, through the core protocol, for the one window of that driver. Its limits:
  * A paste needs the keyboard: the compositor tells a program without it nothing about the clipboard. Such a paste is
    refused and counted in `Stats.refused`.
  * There is no middle-button selection. Something dragged from another program is not accepted.
  * The program owns its text while it runs. Whether the text outlives it is up to the compositor.
  * The compositor may ignore a copy without a word, for example if another program copied after the key press. So a paste
    always asks the compositor, also for the program's own text, and gives what is really on the clipboard.
  * A paste right after a copy in the same step still gives the older text. A second copy from one key press or click
    replaces the first, but a clipboard manager that has read the first may keep that one.
  * One paste is read at a time and 16 wait; the next one is refused. Up to 8 programs can read a copy at once; the next one
    gets an empty text. A transfer that is not over after `Limits.activationWindow` (5 s) ends, and so does one with more than
    `Limits.clipboard` bytes.
  * If the other program ends before it writes, the paste is an empty text; if it ends in the middle, the paste is the part
    that it wrote, unless that stops inside a character. Nobody can tell either from a whole text.
  * A program that gave us a pipe can make it blocking again. A later write to it, when it is full, can then hold up this
    program. Nothing prevents that.
* **The keyboard on Wayland.** Only the first layout of the compositor's keymap gives keys; while another one is active, keys
  give nothing. The level comes from Shift, Caps Lock, Num Lock and AltGr; key types and actions are not read. With libxkbcommon
  before 1.12, letters outside ASCII and Latin-1 that have an old keysym name (Cyrillic, Greek, Latin-2) give nothing.
* **A held key on Wayland** repeats after the delay and at the rate that the compositor asks for, at most 200 times a second.
  Before the compositor has asked, it is 25 times a second after 660 ms. The repeats end with the release of the key and when
  the window loses the keyboard. Their limits:
  * The keymap says with `repeat=` which keys repeat. Where it does not, the symbol of the key decides: Shift and the other
    modifiers and locks do not repeat, everything else does. The `interpret` entries of the keymap are not read. Compared with
    libxkbcommon 1.7.0 on 1184 keymaps, 10 of 829,984 key codes differ.
  * What has arrived from the compositor is read before a key repeats. So a connection that always has something to read holds
    up the repeats.
* **A pinch on a trackpad** (`.onMagnify`) comes on macOS only. X11 and Wayland report none here. On Windows many
  touchpads send it as a wheel step with Control held, which arrives as `RawEvent.scroll` with `modifiers.control`.
* **macOS merges input that waited while a frame was built** (#59). Without it a program that needs 20 ms a frame falls behind a
  trackpad by seconds. `Mac.Loop.Config.mergeInput := false` turns it off, for example to draw with the pointer.
  * *Merged:* pointer moves with the same modifiers, also during a drag, into the last one; precise scrolls (a trackpad) at
    one place, with the same modifiers and in one direction, into their sum; the changes of a pinch at one place and in one
    direction, into their product. A sum or a product beyond the limits of one event is not made.
  * *Never merged:* presses, releases, keys, texts, the clicks of a wheel, the begin and the end of a pinch, a scroll or a pinch
    that turns round, and anything across another record. No record is lost, given twice or moved (`mac_loop_merges`,
    `mac_merge_order`); `Stats.merged` counts those that were not given on their own.
  * A control that moves one step for each scroll event, such as a `Slider`, moves fewer steps for a trackpad then.
  * After merged input the delay of a secure button starts anew, because nobody looked at the places in between. This is tested,
    not proved.
  * More than 4096 records that wait still end the program with a fault. X11 merges moves in its own way, Wayland and Windows as
    before.
* **macOS does not present a frame that changed no pixel** (#60). The title, the menu, accessibility and the rest of the turn go on. Such
  a frame is counted in `Stats.unchanged` and not in `Stats.frames` (`mac_present_due`, `mac_present_same`).
* A program cannot resize its window.
* An X11 program can use one desktop service at a time: screen readers, portals or IBus.

### Speed

* Updating a window takes time proportional to its nodes (`reconcile_linear`) if in every block all
  children have a key or none has. Blocks that mix both, nested in each other, can take much longer:
  the share of the old tree doubles with each level (`reconcile_steps`). So give a key to all children
  of a block or to none.
* A field lays out its whole text again for every change. Measured once each on X11, on a quiet machine without a screen:
  a paste of 16 kB into a `TextField` took 0.3 s and one letter typed after it 0.6 s; with 64 kB 1.2 s and 2.6 s. In
  `TextEditor.editable` with 16 kB both took 0.1 s.
* Scrolling a `ScrollView` with rows of views, or a `ListView`, lays out and draws the whole list again for every step of
  the wheel, and steps that wait are worked off one after the other. Measured on X11 with an Intel i9-12900KF, ten steps of
  the wheel keep the window busy for 1 to 3.4 s with 100 rows, 4.6 to 10.5 s with 300, and 16 to 34 s with 1,000. So keep
  such lists to about 100 rows. [`LazyVStack`](api/widgets.md#lazyvstack) scrolls 100,000 rows without delay, but its rows
  are drawings: no buttons in them, and no selection.
* Filling or stroking a path on a `Canvas` is slow, and slower the larger the shape. Measured on the same machine, a change
  of five bars with round corners on 210 by 100 points takes 0.7 to 1.1 s and of five plain rectangles 0.13 to 0.22 s. A
  line of five segments across 600 by 300 points takes over 20 s, and the window stays black until its first picture is
  made. A drawing that does not change is not drawn again. For pictures that change often use
  [`PixelView`](api/widgets.md#pixelview).
* A shadow under a `.transform`, or in a tree with a translucent group, is drawn by the slow path.
* A window can have at most 2²⁰ nodes (`Limits.nodes`). More are refused with an error.

### Missing from the API

* Plan.md §5.4 and §5.6 show `.aspectRatio`, `.alignmentGuide` and `.layoutPriority` on views, and the
  gestures `LongPress` and `DoubleTap`. Views do not have them. The pinch is `.onMagnify`.
* `UITest` cannot complete a background task, and `TextField` has no handler for the Enter key.
* `scripts/macos-lean.sh --driver` compiles one file. A macOS program with modules of its own needs the
  longer command in [the nes-lean guide](migration/nes-lean.md). It links; the result was not started.

### Never tried

Nobody has listened to the sound on Linux and macOS, nor compared colours and tearing on a real macOS screen
by eye. The
Wayland driver ran against `weston`, without a screen and on a private X server, and against test peers, not in a daily
desktop. Copy and paste ran there with made key presses and clicks, with two programs of this toolkit and with `wl-copy` and
`wl-paste` (`scripts/wayland-clipboard.sh`), and so did held keys. GNOME, KDE and sway were not tried; which key press they accept
for a copy is not known.
Pointer shapes on Wayland ran only against the project's own test peer and the hostile compositor of
`fuzz wayland`, because Weston 14.0.2 does not offer the protocol. On Windows the CI machine shows no pointer,
so the shapes were checked up to the call that sets the cursor. On macOS they are read back from `NSCursor` in CI,
on macOS 15, with a stand-in for the place of the pointer. Nobody has seen them on either.

One person used a check program on a Mac with macOS 27.2, on 2026-12-27, while the program wrote down what it was told.
What CI covers of each is in [requests-evidence.md](requests-evidence.md). Seen to work: a file opened with the app (#24);
File > Open… with the mouse and with Return, after a fault with real clicks was corrected, and a file chosen in the panel
(#26); About and a refused close (#33); full screen both ways, equal in the program and in macOS (#41); a file dropped on
a view and on its label (#42); accented letters typed in both text controls (#43); a new scale on a second screen (#44); a
pinch (#45).

Not settled: a held key repeated and brought **no accent menu** (#43). That Mac has `ApplePressAndHoldEnabled` off for all
programs, and it is not known whether it was on for the program in that run.

Not tried, or no answer:

* File > Open… through VoiceOver (#26). Hide, Hide Others and Show All (#33).
* A menu of the menu bar with a real pointer, or with Control+F2, the arrows and Return, while the program draws all the
  time (#54). CI makes the choices on AppKit's own menu bar through `performActionForItemAtIndex:`, in the process. Also
  not tried: a row that opens a file panel while the program draws, and the program of the issue.
* A button pressed with VoiceOver while the program draws all the time.
* A real trackpad with a program that is slower than its input (#59, #61): the viewer of the issues with 1200 scrolls and with a
  pinch, the time of a frame on a Mac, and a drawing with merging off. CI gives made events to the view of a real window, and
  for the pinch a stand-in for the event. Every time in `docs/perf/` is from Linux.
* Several files dropped at once, and a drop on a view that takes none (#42).
* Japanese and Pinyin input in both text controls, the place of the candidate window, the emoji picker, and a secure field,
  which must take none of them (#43).
* Whether each pointer shape looks right (#31), and whether text stays sharp when a window changes between screens (#44).

On Linux no file dialog of a real desktop was opened, and no compositor showed the pointer shapes.

The clipboard in fields (#49) was tried by hand on macOS on 2026-12-27, before a held paste key pasted again, and worked: a word to
and from TextEdit, cut and undo, three lines, 4499 characters into one line, a password field, and paste after Option+E. On X11 and
Windows only scripts tried it, with made key presses.

AltGr and several layouts on X11 (#48) were tried only by scripts too. Nobody has used a real German keyboard, the layout switch of a
desktop, or a dead key on a third level (AltGr+ü, then A).

## What can leave the toolkit

The [Hello program](../LeanGtk/App/Hello.lean) starts and updates without issuing
commands (`hello_no_commands`). The runtime also processes automatic requests, including
field paste. The [platform inventory](../LeanGtk/Backend/PlatformCapabilities.lean) and
[application classifier](../LeanGtk/App/Capabilities.lean) describe separate sources of work.
The ordinary driver still runs without a restricted policy. See the [Linux native call audit](native-calls.md).

`Windows.Restricted` checks command classes at both flush sites and checks field paste
before it can enter the transfer slot. The host chooses a fixed profile that includes
display, scheduling and shutdown. The X11 backend has two opt-in launches. By default
(`Multi.startScoped`) every clipboard transfer needs its own grant of one window, one gesture
and one deadline, and `Cmd.clipboardRead` of the program is refused
([proofs](../LeanGtk/Spec/Security/ClipboardPermissions.lean)). With `.classOnly`
(`Multi.startRestricted`) the profile alone decides about a class. Both recheck the transfer slot
before selection submission. The proofs of the run, of the drops and of Hello below cover both
launches: `launch_handoff_allowed`, `launch_drop_denied` and `hello_launch_no_clipboard` hold for
every `access`. The earlier `profile_handoff_allowed`, `restricted_drop_denied` and
`hello_no_clipboard` say the same about `.classOnly` alone.

Three theorems cover the clipboard reads of a scoped X11 launch, at every step of every run:

* `read_has_grant`: a read that is handed over has one grant, and one press of the paste key asked for
  it. Without scopes, a paste into a field also has its one key press. An application read there has
  none: with `.classOnly` the class in the profile permits it, and in an ordinary launch nothing
  restricts it.
* `read_at_most_once`: each transfer ID is handed over and delivered at most once. A late or repeated
  reply does nothing.
* `read_denied_silent`: when a check denies a read, nothing is handed over or delivered, then or later.
  A permission that goes away and comes back between two checks is not noticed.

`write_payload_exact` says that the claim for a permitted copy has exactly the bytes of the grant and of
the command. It does not follow these bytes to the program that pastes them. Embedding, macOS, Windows
and Wayland refuse the restricted mode. In every ordinary run of the drivers for macOS, Windows and Wayland,
each read of the clipboard for a text field has its one press of the paste key in that field, and two
pastes never share a press (`native_paste_key`, `mac_paste_key`, `win_paste_key`, `wayland_paste_key`). A
read that the program asks for itself needs no key there. The embedding interface is not covered by this.

Incoming display events can still arrive. The startup proof covers the first window handoffs.
The [run proof](../LeanGtk/Spec/Privacy/Capabilities.lean) derives policy and transfer
slot authority from startup through every finite sequence of successful X11 turns.
It covers each intermediate application handoff, including admitted prefixes before
an error. Without a task grant, the host receives neither launches nor cancellations.
The [selection proof](../LeanGtk/Spec/Privacy/SelectionObservation.lean) matches the
observations to accepted slot calls in both directions. A local paste can occupy the
slot without network transmission. A class grant alone does not identify a recipient.
These results cover the pure backend. The mapping from its outputs to native calls
remains a separate review.
The queue proof preserves the owner and order of the blocked suffix. A missing
permission consumes one item with a payload-free denial. The separate paste proof
counts refusals for live tickets and shows that denial leaves the transfer slot alone.

When the profile denies clipboard writes, a field cut preserves the selected
text and emits no field change. The key still reaches passive observers with
its usual activation. Their handlers can still update the application.
`Route.refusedCut_spec` covers the field and `Windows.Restricted.cutInput_spec`
covers events, activation and clipboard requests. The write waits in order
for the fixed refusal. Its selected text can remain in the internal queue
behind a blocked command. No text reaches the refusal record or transfer slot
from this denied write. A later system failure after a granted cut still
requires undo.

A direct `.pasted` input without field permission now fails before admission,
including an answer matching a previously denied ticket. The restricted session
treats a denied field completion as cancellation. It accepts a callback message
only on a granted ordinary read slot. This checks the channel. The host still
supplies the message, and the class grant does not prove its origin or freshness.
Raw machine APIs remain available to ordinary hosts.

When the host serializes clipboard requests, `Windows.accept` rejects
direct `.pasted` replies even after cancellation frees the slot. The
field may still remember its ticket. X11 uses `Machine.completePaste`
on the occupied slot. Hosts without serialization can still send direct
answers. The [channel proofs](../LeanGtk/Spec/Security/ClipboardPermissions.lean)
cover admission and slot cleanup. The legacy completion API has no
transfer ID, so the host must still associate each reply with the
correct slot when a later request reuses it.

The scoped window session reserves a routed read separately from the
ordinary command queue. Its default read mode is denial. The coverage
check reviews this namespace separately and detects changes to the
command filter, slot check and ordering barrier. The class-only host
keeps its own path.

X11 file drops use a separate selection. Without drag/drop permission the
backend disables registration and declines delivery. It rechecks deferred work
before polling the wire, allowing cleanup and negative responses.
[The finite-run proof](../LeanGtk/Spec/Privacy/DropCapabilities.lean) checks
the first byte of each permitted XDND poll packet, including synchronization
and retry. It excludes ChangeProperty and ConvertSelection on that path.
Ordinary display metadata and the separate clipboard protocol can use these
operations. The
[wire tests](../Tests/X11/Multi.lean) exercise a live handler with and without
the grant. See the [audit](capability-audit.md) for the earlier gaps.

On Linux, `lake exe restricted-hello` launches the shared greeting with only display,
scheduling and shutdown grants. Trusted host code passes the profile to `App.runRestricted`
with shared memory off and bundled fonts. The entry point rejects other systems,
extra font directories, shared memory and unsupported grants before display setup.
It still uses the local display, authority discovery and X11 settings. Applications
use the ordinary APIs unless they choose this entry point. The process has no
camera sandbox from this policy alone.

A separate program, `sealed-hello`, starts in a sandbox of the kernel (Landlock and seccomp), on aarch64 Linux
with X11 only: `scripts/restricted-hello.sh`, specified in [the sandbox page](restricted-linux.md). The launcher
opens the display connection, gives up every other right and starts the program, whose files it compares with their
SHA-256. A step that fails ends the start. This is C code and rules of the kernel, which are tested
(`scripts/test-sealed-hello.sh`, `scripts/test-restricted.sh`) and not proved. The CI job
`sandbox` runs these tests on ARM Linux, and the developers ran them on one aarch64 machine. Only for an installation that belongs to
root and that `scripts/profile-evidence.py verify` accepts is the answer to "Can this program open my
camera?" "No, not by itself". For every other build it is "unknown". Other programs on the same X11 screen are not
isolated from it, and it does not stop somebody who can write to the installed files.

In the pure X11 backend, `hello_launch_no_clipboard` excludes clipboard reads, field
paste and claims from Hello's reports, slots and selection submissions, including
prefixes before failure. No transfer is ever in progress. This covers the default launch,
which `restricted-hello` uses, and `.classOnly`. The server may still send events and receive
replies. `hello_launch_witness` gives a successful setup and first pump for both. Rendering after
a server response is exercised separately by the peer test.

The [window history](../LeanGtk/Spec/Security/ActivationHistory.lean) projects
ordinary histories to the earlier run relation. Host stages preserve each ledger
in both profiles. The earlier relation alone admits a ledger edit that creates an
accepted token. The new rule excludes that edit. For every initialized run in either
profile, replay reconstructs the stored ledgers. An accepted token traces to
a validated gesture in that window generation, through the deadline itself.
Equal serials across prefixes identify the same generation, call and event.
The model cannot establish physical origin or consent to a particular action.
For X11, `handoff_has_mint` traces a protected portal start to its issuing
receipt, exact serialized method and fresh authorization. Every retry at
offset zero needs a fresh sample. A positive offset continues the same
frame. A privileged clipboard claim carries the checked text as UTF-8 and
the live owner's token at submission, and the approval is checked again at its
first byte (`x11_claim_write_history`, `x11_claim_refusal_history`; for portal
requests `portal_write_history`, `portal_write_refused`; on Wayland
`wayland_selection_write`, `wayland_selection_denied`). Before that byte the
socket is offered only bytes that end where the claim begins. The [handoff inventory](history-sites.md)
separates these results from native sends, clock accuracy and other platforms.

These theorems are about ordinary and class-only launches. A launch with a clipboard scope runs other
budgets and has [its own history](../LeanGtk/App/ScopedHistory.lean). On X11,
`scoped_claim_write_history` traces each permitted first byte of a clipboard claim to the budget
that issued its token for a genuine event of the same window, and to the budget that took the command
from the queue. The history has exactly the events that the host got. `scoped_claim_refusal_history`
says that an expired approval sends no byte of the claim, and `scoped_claim_slot_history` what the slot holds then.

For the single-window runtime, `single_token_history` characterizes accepted
tokens by validated issuance and expiry. `single_receipt_history` preserves
command order through retries. An ordinary Tab press issues authority at an
idle input opportunity. A repeated Tab event is delivered without a new
token. The embedding and single-window X11 guarantees stop at the emitted
operation or report.

`win_transfer_history` and `mac_transfer_history` cover protected copy and
dialog attempts in the Lean worker loops, including calls that fail.
The observation proofs preserve the original result and host state for
the modeled operations. They do not certify native execution, completion
or the time between the worker sample and the main-thread check.
Ordinary clipboard reads are outside these activation guarantees. The key press behind a read for a
text field is covered by `win_paste_key` and `mac_paste_key`.

A macOS menu choice can mint when a mouse or key cause reaches an
activated handler. The backend retains at most four prior menu revisions.
For an older revision it must match the enabled row to its current group,
key, title and shortcut hint. It dispatches the current handler. The shim
remains responsible for reporting the physical cause accurately.

The [resource inventory](resource-bounds.md) lists every queue and traversal with its limit, and in a
table of its own those that have none (S-7).

On a private display, [the clipboard peer](../scripts/test-restricted-hello.py) compares
the day and evening frames with ordinary Hello and watches both PRIMARY and CLIPBOARD
until exit. Positive controls test its ability to detect requests and ownership changes.
It cannot see requests that the server rejects before notifying the owner.

This part covers the X11, Wayland and AppKit drivers, sound, local socket bindings and the C-0
contract in [Plan.md](../Plan.md#34-trust-boundary).

[Runtime.stepWith](../LeanGtk/App/Runtime.lean) returns a new state and a
`HostOutput`. The macOS, Wayland, embedding and headless code uses it for startup, ordinary programs,
retained local state and retries. The X11 driver uses [Windows.step](../LeanGtk/App/Windows.lean),
see below. This pure transition has no file, socket, process or
environment operation. The following properties are checked in
[Footprint.lean](../LeanGtk/Proofs/Privacy/Footprint.lean).

* `host_footprint` lists every field of the native output. It contains pixel
  transfers, ordered command receipts, task and effect arrays projected from
  those receipts, cancellations, retry suffixes, input and message traces,
  errors, blocked slots, publication and frame flags, wake time and exit code.
  Native wire bytes are empty.
* `host_authority` traces each receipt to command processing. Privileged
  requests must match the original guarded command and an activation accepted
  by the ledger for that input.
* `display_footprint` lists the fields of the wire backend's outer output: also
  display bytes, upload counts, the batch of native outputs and polling
  controls. It holds for any value of that type, so it says what a batch can hold, not
  where the content comes from. With `Empty` as the effect type, neither the effect array nor
  any receipt can carry an application effect.

The [X11 driver](../LeanGtk/Driver/Run.lean) runs every program through
[X11.Multi](../LeanGtk/Backend/X11/Multi.lean), sharing one socket and
one model across all the windows. The
[multi_display_footprint](../LeanGtk/Proofs/Privacy/MultiFootprint.lean)
theorem lists the outer, window output, frame and receipt
fields of every possible batch. The task and effect projections retain
receipt order and window lifetime. An empty effect type excludes application
effects from both the projections and the receipts.

This theorem covers the output shape only. What the window runtime puts into it is the subject of the
[window_runtime](../LeanGtk/Spec/Correctness/WindowRuntime.lean) statements, for any number of windows:

* `window_runtime_order`, `window_runtime_run`: messages and commands are processed once and in order.
* `window_runtime_budget`, `window_runtime_kept`: a turn has a limit, and what exceeds it is kept.
* `window_runtime_authority`: each receipt comes from its own command. A protected action needs a
  token that the ledger of the window that sent the command accepts at that moment.
* `window_runtime_footprint`: each record, effect, task and frame comes from the processing of that
  turn.

What they leave open is listed under
[Gap W](property-map.md#gap-w-the-window-runtime) of the property map.
The driver processes application effects and pure tasks once in receipt order,
handles cancellations and feeds results back with their original owner and ID.
The runtime handles retries and serializes explicit clipboard commands.
URI launches and notification changes require the dedicated portal grant
described below. Dialogs and outgoing drag requests remain host responsibilities.

The [selection transport](../LeanGtk/Backend/X11/SelectionWire.lean)
uses the same display connection. A write rechecks the window generation
and activation at handoff. Other X11 clients can request copied text while
the application owns the selection. A read requires an explicit command
and no activation token. Only complete, bounded UTF-8 reaches a live
window's paste callback. A refusal or timeout produces a denied receipt
and skips that callback. The driver ignores denied receipts. Another program
can close while it is being answered. The server's error about its window ends
that one transfer, or the drag that came from it, and nothing else
(`x11_peer_error_survives`). A drag whose source closes without a word while
the program waits for it holds the target for up to 5 seconds. Errors about the program's own windows and
about the root still close the connection. Application commands use
`CLIPBOARD`. The lower-level transport also supports `PRIMARY`.

Windows with file-drop handlers advertise XDND. The
[receiver](../LeanGtk/Backend/X11/XdndWire.lean) checks the selection
owner before and after conversion. Delivery requires an accepted Copy
drop over the same live target and a complete, bounded list of local
file URIs. The application receives validated path values. The toolkit
never opens them. A drop supplies no activation token. X11 messages
cannot establish that a physical user initiated the transfer. A host
that opens paths must enforce its own directory and symlink policy.

**Text fields use the clipboard without the program.** The keys for copy and cut in a field write the selected text, and the
program is not asked. This is how C-1 is read here: the key press is the user action. The write carries the token of that press
and passes the same gate as `Cmd.clipboardWrite` (`field_copy_gate`). A secret field never writes
(`field_copy_secret`). Only the key for a paste makes a field read the clipboard (`field_paste_private`), and the text goes
into the field that asked, or nowhere (`field_paste_once`, `field_paste_stale`). A scoped launch makes its own
grant for the paste, and `scoped_field_private`, `scoped_field_once` and `scoped_copy_secret` say the same there. The program then sees the new text of the field through
its `onChange`, as for typed text. What the clipboard holds otherwise stays unknown to it, unless it uses `Cmd.clipboardRead`.
On macOS the driver refuses what these keys ask for and counts it in `Stats.refused`, unless the program sets
`Mac.Service.Config.pasteboard`.

A host supplying its own effect interpreter to `Driver.run` must audit that
interpreter separately. The demos use an empty application effect type.

## Startup and runtime access

1. `Driver.run` uses the supplied display address or reads `DISPLAY`. The
   [startup parser](../LeanGtk/Backend/X11/Startup.lean) accepts local
   `:N[.S]` or `unix:N[.S]` addresses only. The driver connects to
   `/tmp/.X11-unix/XN` over a local Unix stream socket. The shim gets the number N only.
   `App.runRestricted` and `Driver.runRestricted` take a `native` grant, which can pin the display and
   the authority file. A start outside it ends before either is opened (`native_plan_permitted`,
   `native_start_permitted`, `native_start_refused`). By default the grant has every local display and
   every file, as for an ordinary start. The path of the file is compared as text: a link, a pipe or a
   device behind it is not noticed.
2. [The driver](../LeanGtk/Driver/Display.lean) uses an explicit
   authority path when supplied. An explicitly configured empty string
   selects anonymous setup. Otherwise, absent an explicit path, the driver
   reads `XAUTHORITY` and falls back to `HOME/.Xauthority` only when that
   variable is absent. If that default file does not exist, or `HOME` is
   absent, setup is anonymous, and a server that wants a password refuses it.
   A named file must exist. It opens the chosen file read-only and reads up to
   16 MiB plus one byte for overflow detection, in chunks of at most 64 KiB.
   It queries the OS host name to prefer a matching local record over a
   wildcard record. Setup sends the selected 16-byte MIT-MAGIC-COOKIE-1
   credential to the display. Choose the display and authority source with
   care. The selected server receives this credential.
3. The build verifies and embeds six font files (2,360,400 bytes). At startup
   the driver copies Inter Regular, Inter SemiBold and JetBrains Mono Regular
   from linked data into Lean byte arrays and parses them. By default
   it never opens a font file or directory. The host can opt in to the
   [startup grant](#optional-font-directory) before the connection opens.
4. The driver reads the monotonic clock, polls the socket and exchanges X11
   packets. The connection carries setup, keyboard and modifier maps,
   resource data including `Xft.dpi`, XSETTINGS preferences, window properties such as the title,
   events and pixel uploads. The host uses in-process references, tasks and
   synchronization. It closes the connection on return or exception.
5. The Counter demo accepts optional `--idle-test`, `--windows-test`,
   `--clipboard-owner`, `--clipboard-reader` and `--drop-test` arguments.
   The [file-drop test](../scripts/x11-drop.sh) uses a separate Xlib
   source on a private display and sends only test URIs.
   The [clipboard test](../scripts/x11-clipboard.sh) exchanges test strings
   between two Counter processes on a private display.
   The [two-window test](x11-windows.md) uses an external test
   peer on a private display. No peer code runs in the driver.
6. The pixel demo reads its duration argument and prints usage or measured
   submission statistics to standard output. Its rate counts complete client
   uploads, independent of display scanout.

The display server and window manager are untrusted peers. The C shim moves
bytes and reports readiness. Protocol decoding and budget checks run in Lean.
The server can see the window contents and provide input. The C-0 statement
does not promise confidentiality from that server or prove the honesty of
native events.

## Memory shared with the X server

On Linux the X11 driver shares memory with a local display server when the server supports it
(MIT-SHM). [Host.lean](../LeanGtk/Backend/X11/Host.lean) asks for it without an option of the host.

* The [shim](../c/lgtk_shm.c) creates a sealed anonymous file and sends its descriptor to the
  connected server. The memory has no name, and the peer cannot change its size. It holds window
  pixels only, which the server receives in any case.
* A pool has at most three segments. The [pool](../LeanGtk/Backend/X11/Shm.lean) is pure. It never
  writes to a segment that the server may still read.
* Any failure, also a server on another machine, makes the driver use ordinary pixel uploads.

Run `scripts/test-hygiene.sh` for the capability cases. `Tests/Backend/Shm.c` tests the shim.

## Optional local bus transport

The [transport](../LeanGtk/Driver/Posix.lean) provides a separate scoped
`withBus address use` operation. The X11 driver does not invoke it by
default. This transport requires a host-supplied endpoint. It never reads
a bus address from the environment, launches a bus or uses TCP. Grant only
a trusted endpoint. A Unix socket can carry application data to another
process, and an [abstract name](https://man7.org/linux/man-pages/man7/unix.7.html) bypasses filesystem permissions. Ordinary
filesystem socket connection follows the host's path resolution rules.

* [Address.parse](../LeanGtk/Backend/DBus/Address.lean) accepts a single
  explicit Unix endpoint with an optional GUID. The
  [transport parameters](../LeanGtk/Backend/Posix.lean) recheck even
  hand-built names for absolute filesystem paths, a nonempty name of at
  most 107 bytes and no embedded zero. Linux receives the exact bytes
  including the leading abstract marker or final filesystem terminator.
  The [Darwin shim](../c/macos/lgtk_posix.c) accepts only absolute
  filesystem paths fitting the native socket address, including the final
  terminator. It sets nonblocking mode, close-on-exec and suppression of
  broken-pipe signals on each socket before connecting. On Darwin a
  concurrent process launch can race the close-on-exec setup between
  socket creation and the descriptor flag update. The host should avoid
  launching processes during this interval.
  Run `scripts/test-posix.sh` on either platform to check the selected
  transport with a temporary local listener.
* The only new native primitive is `geteuid` via the private
  `LeanGtk.Driver.Posix.effectiveUid`. The scoped callback receives the
  socket and numeric effective user ID. EXTERNAL sends that identity to
  the selected peer. The peer can also obtain Unix socket credentials.
  The [pump](../LeanGtk/Backend/DBus/Pump.lean) uses the
  [session](../LeanGtk/Backend/DBus/Session.lean) handshake and checks
  the optional GUID before starting the service. A GUID comparison does not establish
  trust in the endpoint. Descriptor passing is disabled.
* Both socket scopes close on normal and exceptional exits. All aliases
  share a closed flag protected by a per-socket mutex. Dual polling
  rejects equal descriptor numbers, locks in increasing descriptor order
  and reports flags in caller order. Both locks cover [poll](https://man7.org/linux/man-pages/man2/poll.2.html), so
  use a finite timeout when another task may need to close a socket.
  The interrupted flag applies to both sockets.
* The capability guard confines socket, UID and clock declarations to
  Posix and the linked asset primitive to Assets. Manual review checks
  native symbols, callback use and endpoint provenance. Run
  `scripts/test-hygiene.sh caps-posix caps-uid caps-random` to exercise the negative
  cases. On Linux with dbus-daemon installed, run
  `scripts/test-bus-transport.sh` for private filesystem and abstract
  endpoint registration, paired polling and cleanup. This test grants
  only its temporary daemon addresses and uses no ambient bus.

### Opting in with Driver.runWithBus

Call `Driver.runWithBus program ⟨Model, config⟩` only after reviewing
the service. Its pure callbacks see the settled shared application state,
including window data, and can send typed requests over the granted
connection. They may also change the appearance or deliver an application
message to a live window generation. The driver drops retired owners.
Service messages carry no user activation. The host must audit callback
data disclosure, caller authorization, message effects and the bounds on
its own service model. The display footprint theorem does not cover
service traffic.

The [host](../LeanGtk/Backend/X11/Host.lean) sequences typed socket, clock,
task and effect operations. [Driver.Run](../LeanGtk/Driver/Run.lean) binds
these operations to the granted resources and runs the outer loop.
The [scheduler](../LeanGtk/Backend/X11/Loop.lean) coalesces snapshots
and handles one bus transition per display turn or short write. It pauses
new callbacks while a notification batch is pending. Authentication and
registration have a shared ten-second deadline. A pending application
write gets ten seconds between advances. Setup failures opening the socket
or constructing the initial pump fail startup. After startup, a failed
service retires independently, with its diagnostic in `Stats.busError`.
Orderly EOF runs the disconnect handler without a failure diagnostic.
Display shutdown closes both sockets and can discard unsent service output.

Run `scripts/test-bus-run.sh` with Xvfb and dbus-daemon installed. It
exercises two rounds of calls, stale generation rejection and a timer
after the test stops its private bus.

### Display and portal settings

The native X11 host tracks the XSETTINGS selection on the granted
display. It subscribes to manager and property changes. The
[watcher](../LeanGtk/Backend/X11/SettingsWatch.lean) treats the owner
and its properties as untrusted. While changing subscriptions under a
server grab, the host suspends unrelated work and uses an absolute
500 ms deadline. Expiry closes the display connection. The grab can
temporarily delay other clients on the same X server.

`Driver.runWithBus program (Driver.settings address)` also grants a
[settings service](../LeanGtk/Backend/Portal/Appearance.lean) access to
the supplied bus. It resolves the desktop portal, requests preferences
and watches the owner's signals. The service ignores application snapshots.
A portal value overrides its individual XSETTINGS fallback. Losing the
portal owner or the connection restores the current display preferences.
Opening an invalid socket fails startup. Run `scripts/test-settings.sh`
for the independent peer and pixel checks on a private display and bus.

### Input method grant

`Driver.runWithIBus program address` grants a dedicated input method
connection instead of a general desktop service. Supply only a trusted
local endpoint. If the socket cannot open, the program starts once with
local input and reports the failure in `Stats.busError`. The default key
timeout is 250 ms. The host can set a positive timeout in nanoseconds up
to the configured secure input delay.
The service can learn the application name, focus transitions and
eligible keystrokes, including key symbols, physical codes and modifier
state. An input method can consume those keys and supply preedit or
committed text. The service receives no surrounding text from the editor.

The [focus check](../LeanGtk/Backend/IBus/Adapter.lean) requires a live
public single-line field. It checks the focused node and its ancestors
for hidden, disabled and secure controls. Local Compose remains local.
The [X11 adapter](../LeanGtk/Backend/X11/InputMethod.lean) rechecks focus
when delivering each response. A focus change invalidates old tickets.
Forwarded text cannot create an activation token. A timeout or disconnect
can release the original key for local handling in the same field.
It cannot retract a key already disclosed to the peer.

### Opting in with Driver.runWithPortals

`Driver.runWithPortals program address complete` grants one dedicated local
connection to the desktop portal. It can disclose requested web links,
notification IDs, titles, bodies and urgency, and for a file dialog its title,
file types and the X11 identifier of the window. OpenURI uses an empty parent
identifier. Neither `run` nor a snapshot-only service installed with
`runWithBus` dispatches these receipts automatically.

The [adapter](../LeanGtk/Backend/X11/Portal.lean) selects matching runtime
commands and decisions once per finished display batch. Their FIFO is
bounded by `eventQueue` entries and `displayReply` payload bytes. One
operation at a time may resolve the peer, subscribe for an OpenURI response,
send and retire. A busy operation, including match cleanup, times out
after 60 seconds. A file dialog on the screen is no busy operation and has no
limit of time; it is closed with its window. Queue overflow, entropy failure or a denied first write
retires the service. Check `Stats.busError` for terminal errors, including
overflow that prevents delivery of all denials. A mapped completion is
delivered only to its original live window generation.

Only Driver.Run receives the additional `IO.getRandomBytes` capability.
For each queued OpenURI or file dialog submission it requests exactly 16 bytes from the
[pinned Linux runtime](https://raw.githubusercontent.com/leanprover/lean4/v4.36.0/src/runtime/io.cpp)
using the system entropy source. Review the request size and call site by
hand. The adapter rejects any other length and encodes every byte as an
underscore followed by decimal digits in the request handle token.

The [dispatch checks](../LeanGtk/Backend/Portal/Dispatch.lean) tie the
payload to its original receipt, acknowledged match where required and
current activation ledger. The transport takes a fresh monotone sample
under the socket lock and checks the latest settled snapshot immediately
before the nonblocking send, including retries at byte zero. A started
batch continues at its recorded offset. The Lean proofs cover pure dispatch.
Socket scheduling, clock sampling and kernel delivery require review.
Closing the connection cannot retract bytes already sent.

### AT-SPI application grant

Pass `AtSpi.Bridge.bus {address, name}` to `Driver.runWithBus` only with
a trusted accessibility bus. The [bridge](../LeanGtk/Backend/AtSpi/Bridge.lean)
publishes the current accessibility trees for all windows and broadcasts
object changes. Readers can inspect names, geometry, state and public
values, including text in ordinary fields. Secure fields expose the bullet
mask. Ordinary object paths and AccessibleId omit retained keys. No
peer-to-peer address or ambient discovery is provided.

Registry mode watches the bus for the owner of `org.a11y.atspi.Registry`
and calls [Socket.Embed](https://github.com/GNOME/at-spi2-core/blob/main/xml/Socket.xml)
on the resolved unique peer. Only that peer can assign the application
Id. Owner replacement revokes that authority and clears the old desktop
parent. The registry detects application teardown by disconnection.

Application actions are read-only by default. Configure
`options.authorizeAction` only for callers and operations the host trusts.
A successful reply acknowledges a queued request. At delivery, the
runtime checks the window generation, node birth frame, presented entry
and live handler again. Changes can invalidate a queued action. Assistive
actions cannot mint a user activation.

For isolated tests only, `.privateBus "org.leangtk.Gallery" true` requests
the supplied bus name after publishing the first window and enables
reversible retained IDs. **Raw retained keys can contain private data.**
Use a dedicated test daemon and synthetic data. Passing false keeps keys
opaque. Private mode never registers with the desktop registry.

## Optional font directory

Set `Driver.Config.fontDirectory := some {path := "/srv/example/fonts"}`
only for a directory whose immediate files the host intends to grant.
There is no environment lookup, system search, recursive descent, cache
or subsequent request from layout. The driver takes one snapshot shared
by all windows. The caller chooses a stable local directory on a trusted
filesystem and controls its ancestors and mount namespace. File contents
and entry names may be untrusted.

* [Lean policy](../LeanGtk/Tree/FontDiscovery.lean) requires an absolute
  non-root path under 4096 UTF-8 bytes without NUL, empty, dot or parent
  components. The driver passes the exact case-sensitive suffix `.ttf`,
  a maximum of 256 immediate entries excluding dot and dot-dot, and a
  combined 64 MiB content budget to the shim. The host can lower either
  budget with `maxEntries` and `maxBytes`. Ignored entries count toward
  the first and malformed fonts count toward the second. Overflow fails
  startup instead of selecting a filesystem-dependent subset.
* On Windows the path starts with a drive, `C:/fonts` or with backslashes. Network shares, characters that
  Windows gives a meaning, and drives without a slash are refused. Lean makes the form with `\\?\`,
  which Windows takes literally. The [Windows shim](../c/win/lgtk_posix.c) refuses a path with a
  junction, a symbolic link or a short name in it, keeps the folder open so that it stays the same place,
  and takes only plain files with one link. Nobody can write to a file while it is read; one that is being
  written is an error. The budgets are the same.
* On Darwin the optional directory grant returns an unsupported-operation
  error before any directory access. Embedded faces remain available.
* The [Linux shim](../c/lgtk_posix.c) needs Linux headers with `openat2`
  and a kernel permitting that call for opt-in reads. It rejects links
  throughout the directory path and pins each candidate relative to the
  directory descriptor with `O_PATH`, forbidding mount crossings, symlink
  traversal and escape. Only regular, singly linked files with a nonempty
  stem qualify. Reopening through trusted procfs at `/proc/self/fd` keeps
  the checked inode pinned across renames. The shim checks identity,
  link count and size, closes all descriptors and fails on read errors.
  Missing kernel or procfs support has no fallback. The grant assumes
  ordinary local file semantics, stable directory contents and trusted
  descriptor ownership. It provides no atomic snapshot under concurrent
  writes, bound on filesystem latency or protection against a hostile OS.
* [Driver.fontCatalog](../LeanGtk/Driver/Fonts.lean) rechecks lengths
  and requires valid UTF-8 identifiers, then returns the checked catalog
  with per-file errors. Startup ignores rejected faces when usable faces
  remain and fails when there are none. A role's `prefer` request can
  select a matching primary by name and style. Otherwise the embedded
  primary stays first. Remaining granted faces follow bundled fallbacks,
  regular styles first, ordered by identifier within priority.
* Only `LeanGtk.Driver.Fonts` gets the private
  `LeanGtk.Driver.readFontDirectory` primitive. The scan checks names
  and call sites. Manual review covers the native binding, flags,
  budgets, startup timing and path source. Run
  `scripts/test-hygiene.sh caps-fonts` to check rejection of another
  foreign declaration and a general file read in that module.

## Wayland display grant

On Linux import `LeanGtk.Driver.Wayland` explicitly and call
`Driver.Wayland.run program config`. Supply an absolute Unix socket path
and an aggregate shared memory budget in bytes. The path identifies a
compositor that can see submitted frames and supply input. The driver
does not search the environment or launch a compositor. Ordinary filesystem
path resolution applies. A resize can require both a new pool and the
previous one until the compositor releases the old buffers.

The [driver](../LeanGtk/Driver/Wayland.lean) uses the monotonic clock and
sixteen operations from the [native binding](../c/lgtk_wl_lean.c). The
[scheduler](../LeanGtk/Backend/Wayland/Loop.lean) orders buffer operations
and handles short writes, backpressure and pending keyboard descriptors.
The [Linux transport](../c/lgtk_wl.c) limits each receive to 64 KiB and
holds at most 28 received descriptors. A keyboard map must fit in 256 KiB
and come from a regular file on tmpfs. The transport copies it with
`pread`, then closes the descriptor. The decoder treats the contents
as untrusted.

Pixels go to size-sealed anonymous files with `pwrite`. The compositor
receives a pool descriptor on the first successful send of the associated
segment. Retries after a positive short write send only remaining bytes.
The size seals allow pixel writes. A peer can retain its
own descriptor after shutdown. Cleanup closes the local endpoint and
releases queued descriptors, pools, the open pipe of a paste and the descriptors of open copies.

With the argument `authentication` the driver also asks the kernel for the process behind the socket and opens the
session bus. If that process is GNOME Shell it opens the system bus for polkit as well. Without the argument neither bus is
opened. The two sockets are fixed and no environment variable is read. See [Trusted authentication](authentication.md).
The program gets one of five outcomes and never a password (`auth_result_only`), a success only for a good answer of polkit
to the open request (`auth_adapter_evidence`), and one prompt at most for a press (`auth_press_once`). **Not stopped:** a hostile process
of the same user, which can do what the user can; an application that draws an imitation of the prompt; keys typed after the
prompt has gone and 2 seconds have passed; and another window of the same process in another thread. X11, macOS and Windows have no
service, and a host there has to use `Door.elsewhere` to answer `unavailable`.

**A password field in an application.** Who watches a sign-in program with the field of this toolkit learns the number of characters,
the place of the caret, the number and kind of the inputs, and the answer of the check, and not which characters were typed
(`login_public_trace`). After a logout, when the program waits for an input, the places named in `login_logout_forgets` have no text of
the password. Both are proved for the sign-in program of `App/Login.lean` on X11, in the ordinary launch and in the restricted launch
that allows kinds of requests. They are **not** proved for the default restricted launch, for Wayland, macOS and Windows, or for another program.
Physical time and the memory of the process are outside: what is freed is not overwritten. The whole list is in
[Who learns what about a password](login-observer.md).

Run `scripts/test-wayland-transport.sh`, `scripts/test-wayland-lean.sh`
and `scripts/test-wayland-driver.sh` to check the transport, native value
conversion and the worker against a private socket peer, and
`scripts/wayland-clipboard.sh` for copy and paste under a private Weston.

The text of a copy goes to every program that the compositor names, through a
descriptor that the program gives. The driver writes to it or closes it, and
does nothing else with it. A paste comes through a pipe that the driver makes.
Its bytes are untrusted until `Clipboard.decode` accepts them. `SIGPIPE` is
blocked in one thread for one write; what the process does with it is never changed.

## AppKit window and event access

A macOS program explicitly imports `LeanGtk.Driver.Mac` and runs
`Driver.Mac.run program config`. Build the executable with
`scripts/macos-lean.sh --driver Root.lean Output`. The
[AppKit shim](../c/macos/lgtk_appkit.m) owns the process main thread
and launches the Lean application on a worker. The native window receives
its title, dimensions and full premultiplied RGBA frames. Input events
include geometry, pointer, key and text data. The
[event decoder](../LeanGtk/Backend/Mac/Event.lean) validates 128-byte
records before the backend consumes them.

The [driver](../LeanGtk/Driver/Mac.lean) binds 21 native operations:
opening and closing the window, setting its title and size bounds, reading its room on the screen, waiting for an event, ending
a wait from another thread, changing full screen, telling the place of the caret, setting the pointer shape, presenting a
frame, reading back its contents, publishing desktop services,
exchanging transfers, publishing accessibility nodes, sampling the monotonic clock, answering a drag of files, and five for the
reused window surfaces.

Files dropped on the window go to the view at that place that has `onFileDrop`, as on Windows. AppKit asks on
the main thread, which never waits for Lean: the pointer shows the last answer of the program for this drag, and
nothing is taken before the first one or if the source does not allow a copy. So a quick move to another view just
before the drop can look accepted and deliver nothing. The shim keeps the names of one drop and gives them
once. A file that its source only promises is not taken. Refused names are counted and do not end the program.

Files that the user opens with the app reach a program only if `Mac.Service.Config.opened` is set. They pass the same
checks as dropped files. Another program can send them too, for example with `open -a`, so they give no activation.
The toolkit opens none of them.

While a public text control has the focus, the input method that the user chose in macOS sees its keys and is told the
place of its caret. It can write text into this control only, and that text gives no activation. A secure field never
gets this far. The [known limits](#screens-windows-and-input) say what it can read back.

The optional `services` argument defaults to no menu of the program and no appearance access.
The shim's own application menu is there while a window is open. Its Quit sends a close request, and
its About sends a record without other data if the program has a message for it. An About record that
the program did not ask for is refused and counted.
Only `Driver.Mac` may bind the service operation. With a menu, the worker
sends group titles, labels with shortcut hints, enabled flags, numeric tags
and a revision. Application messages stay in Lean. The bridge borrows
typed rows synchronously, checks the node cap and retains no Lean pointers.
[Service.decode](../LeanGtk/Backend/Mac/Service.lean) validates selections
before lookup against the installed snapshot. A selection grants
an activation only if its command has `activated`, the row is in the installed menu, and the shim reports a
mouse button released or a key pressed within the last 2 seconds. A script that chooses a row within 2 seconds of
such an event gets one too, and so does a program that posts events. VoiceOver's own press action may give none,
so the ordinary message of the command needs a way without a token. A refused record of a choice and a refused
path of a file panel are counted and do not end the program.
A shortcut or a menu row inside the window gives `activated` the token of that very key press or button release,
if the program's subscriptions name its table. Key repeats, synthetic events and accessibility actions send the
ordinary message.
The revision stands for the rows of the menu: headings, labels, shortcut hints, tags and flags. A frame
with the same rows keeps it and asks the shim for nothing, so a choice that waits while the window draws keeps
its row (#54). It gets the message that the row has when the choice is read, not the one of the moment of the
click. If the rows change, the revision goes up by one and the menu bar is replaced. macOS closes a menu that is
open at that moment. The four menus before the installed one are remembered. A choice from one of them is
delivered if its row was enabled there and the menu of now has an enabled row with the same key, title and hint
in the group with the same key. Any other late choice does nothing: its row is gone, disabled or renamed,
or its menu is older than those four. It is counted in `Stats.refused`, with the reason
`.notFound "row of a menu choice"` if it is the first refusal, and the user is not told
(`menu_choice_late`, `mac_menu_delivered`, `mac_menu_quiet`).
With appearance enabled, AppKit samples dark mode, contrast, reduced motion
and preferred body font size relative to the system font every half second.
Before macOS 11 the text multiplier stays at one. The callback includes no
other preferences. Close removes the menu and timer and drops queued events.

With `accessibility` enabled, the Mac worker publishes the checked tree
after each frame. The shim copies public strings and fixed geometry, state,
action flags and addresses. No application message crosses this binding.
Press, focus, text editing, increment, decrement and custom range and page
actions enqueue LAA1 records in the same FIFO as ordinary events. Pointer
positions and wheel deltas remain on the native input path. Secure fields
expose only their masked values and focus. The queue bounds aggregate
action storage to 16 MiB. Closing clears both the tree and pending bytes.
Lean checks the complete action, its revision, its owner and its permissions
before dispatch. An action that was made on an older tree goes to the view with
the same handle in the tree of now, if that view still offers it, also if the
view has another name since: a press that waits on "Cancel, 43 %" still
cancels. If the view is gone or does not offer the action any more, the action
is counted in `Stats.refused` and the program goes on (`mac_ax_late`).

The pasteboard and file panels require separate opt-ins. The one for the
pasteboard also covers copy, cut and paste in text fields. Only the Mac
worker can invoke the transfer binding. Reads require an explicit command
or the key for a paste in a text field.
For writes and panel presentation, Lean rechecks the activation ledger
and the main thread compares the inclusive expiry to the same Darwin
monotonic clock used by the worker. A write can fail after clearing the
board, including if the deadline expires during the clear. Native strings
are copied into a bounded reply only after checking the UTF-8 length.
AppKit may already have allocated the source string. An asynchronous
sheet belongs to one invocation and window. Selection returns a local
path for validation in Lean. The shim opens no file. Closing invalidates
the callback before dismissal.

Run `scripts/macos-smoke.sh` on macOS to check menu selection, appearance,
reopening, layer readback, a private pasteboard, expiry and cancellation
of open, save and directory sheets. The test build uses a uniquely named
pasteboard and releases it on close.

With `checkFrames` enabled, the scheduler compares the image stored in
the window layer to the submitted frame. This does not establish what
appears on the physical display. The shared worker retains each completed
state so cleanup can cancel jobs and close an opened window after a failure.

Run `scripts/test-macos-driver.sh` for the portable ABI and worker tests.
They use a stand-in for AppKit. Display integration requires a macOS host.

## Sound

A sound session is a host service that an application opens with
`Driver.Audio.withSession` (Linux and Windows) or, on macOS, `Driver.MacAudio.withSession`. A program that opens none
connects to no sound server and reads no cookie. [sound.md](sound.md) is the guide.

* **What leaves.** Frames that the application wrote, after its gain, and the two names in
  `Config`. On Linux they go to one local Unix socket, `$PULSE_SERVER` or
  `$XDG_RUNTIME_DIR/pulse/native`; TCP addresses are refused. On macOS they go to the default
  output device through AudioToolbox, on Windows through WASAPI, without the two names.
* **What is read.** At start-up, the first cookie file of the documented places that has exactly
  256 bytes. It is sent to that server only.
* **What cannot be asked.** The request type has no recording, no module loading, no sample upload
  and no change to other clients, sinks or defaults.
* **What is untrusted.** Every byte of the server, the status of the macOS and Windows shims and every sound
  file goes through a total, bounded decoder.
* **What the server learns.** The user, as with any local client, and when and what is played.
  Other clients of the same server may be able to record its output; that is the server's policy.

The theorems below are examples; `specs.csv` lists all primary statements. They speak about the
pure machines. The drivers, the C shims, the servers, AudioToolbox, WASAPI and the device are outside.
Nothing is claimed about latency, about drift against a device's clock, or about what is heard.

| ID | Property | Statements in `LeanGtk/Spec/` | Theorems, and what is tested instead |
|---|---|---|---|
| M-1 | Formats and time are exact | `Correctness/AudioFormat`, `Correctness/Pcm` | `audio_bytes_eq_frames_channels_width`, `audio_clock_no_drift`, `pcm_decode_then_encode_is_identity` |
| M-2 | Gain and mixing never wrap | `Correctness/AudioMix`, `Correctness/Voices` | `audio_mix_is_exact_sum_saturated_once`, `audio_gain_never_wraps`, `audio_fade_reaches_target_at_last_frame` |
| M-3 | Resampling is exact in count and bounded in value | `Correctness/Resample` | `resample_count_exact`, `resample_chunks_equal_whole`, `resample_output_between_inputs` |
| M-4 | WAV files are untrusted | `Stability/Wav` | `wav_decode_bounded`, `wav_decode_work_bounded`, `wav_roundtrip`; mutated files (test) |
| M-5 | Queues are bounded and account for every frame | `Stability/AudioQueue`, `Stability/AudioSession`, `Correctness/AudioDelivery` | `audio_queue_accounts_for_every_frame`, `audio_session_is_bounded`, `audio_stream_one_underrun_per_gap` |
| M-6 | The sound-server codec is total, bounded and well formed | `Stability/PulseFrame`, `PulseValue`, `PulseCodec`, `PulseMessage` | `pulse_message_bounded`, `pulse_request_roundtrip`, `pulse_frame_progress`; mutated streams (test) |
| M-7 | Protocol discipline: replies, credit, lifetime | `Stability/PulseClient`, `Correctness/PulseStream`, `Stability/PulseLoop` | `pulse_client_reply_attributed`, `pulse_stream_credit`, `pulse_stream_lifetime`, `pulse_loop_falls_back` |
| M-8 | What is sent is what was queued | `Correctness/AudioDelivery`, `Correctness/PulseStream`, `Correctness/MacAudio` | `audio_stream_sends_what_was_queued`, `pulse_stream_sends_session_bytes`, `audio_mac_writes_what_the_session_sent`; real servers (test) |
| M-9 | Closed footprint: no recording, no control of the server | `Privacy/AudioFootprint`, `Stability/PulseClient` | `pulse_closed_commands`, `pulse_create_plain_playback`, `pulse_server_address`; capability scan |
| M-10 | Quiet when nothing plays | `Stability/AudioSession`, `Stability/PulseLoop`, `Correctness/MacAudio` | `audio_session_is_quiet_when_nothing_plays`, `pulse_loop_quiescent`, `audio_mac_rests_when_nothing_plays`; 0 wake-ups in 5 s (test) |
| M-11 | Backends agree | `Correctness/AudioDevices` | `audio_credit_and_demand_agree` for the two device styles; the paths themselves by the conformance script (test) |

## Trusted code inventory

Physical lines include comments and blank lines. `scripts/check-property-map.py` compares the counts of files in `c/`,
`scripts/` and `LeanGtk/` with the files. The commands below print them after `lake build`.

| Component | Lines | Responsibility |
| --- | ---: | --- |
| `LeanGtk/Driver/App.lean` | 27 | Program entry |
| `LeanGtk/Driver/Authentication.lean` | 203 | Authentication on GNOME: two buses, a thread, a mutex |
| `LeanGtk/Driver/Assets.lean` | 8 | Foreign access to linked bytes |
| `LeanGtk/Driver/Display.lean` | 41 | Startup authority reads |
| `LeanGtk/Driver/Fonts.lean` | 19 | Startup grant and linked font loading |
| `LeanGtk/Driver/WriteHistory.lean` | 372 | Checked writes to a service, one decision for each attempt |
| `LeanGtk/Driver/Late.lean` | 94 | Answers to effects from other threads: queue under a mutex |
| `LeanGtk/Driver/Posix.lean` | 334 | Socket lifetime, wake-up pair and foreign declarations |
| `LeanGtk/Driver/Run.lean` | 316 | Display and optional bus IO |
| `LeanGtk/Driver/Shm.lean` | 36 | Memory shared with a local X server |
| `LeanGtk/Driver/Mac.lean` | 67 | Native AppKit bindings |
| `LeanGtk/Driver/Worker.lean` | 26 | Worker loop, cleanup and task handles |
| `LeanGtk/Driver/Wayland.lean` | 131 | Wayland socket, pool and pipe bindings, wake-up for late answers |
| `LeanGtk/Driver/AudioSession.lean` | 58 | Session type, worker thread on a socket pair |
| `LeanGtk/Driver/Audio.lean` | 136 | Sound session on Linux: mutex, cookie reads; budget 150 |
| `LeanGtk/Driver/DeviceAudio.lean` | 156 | Sound session on macOS and Windows: mutex, native streams, shutdown |
| `LeanGtk/Driver/MacAudio.lean` | 39 | AudioToolbox bindings |
| `LeanGtk/Driver/Win.lean` | 95 | Win32 window bindings |
| `LeanGtk/Driver/WinAudio.lean` | 49 | WASAPI bindings, worker on an event |
| **Lean driver total** | **2207** | 1769 without sound |
| `c/lgtk_posix_common.h` | 169 | Shared socket IO, wake-up pair, polling, user ID and clock |
| `c/lgtk_posix.c` | 120 | Linux connection and bounded directory reads |
| `c/lgtk_launch.c` | 217 | Launcher of the sandbox: checks of the files, display connection, Landlock, first filter; aarch64 Linux only |
| `c/lgtk_seal.c` | 59 | The second filter of the sandbox, set by the sealed program itself |
| `c/lgtk_seal.h` | 101 | The tables of both filters |
| `c/lgtk_shm.c` | 106 | Sealed memory and its descriptor for the X server |
| `c/macos/lgtk_posix.c` | 71 | Darwin connection and unsupported directory grant |
| `c/lgtk_wl.c` | 241 | Wayland transport, descriptor, pool and pipe operations |
| `c/lgtk_wl.h` | 68 | Transport interface and limits |
| `c/lgtk_wl_lean.c` | 371 | Wayland endpoint ownership, its peer, and Lean value conversion |
| `c/macos/lgtk_appkit.m` | 1061 | Main thread, window, event queue and layer access |
| `c/macos/lgtk_ax.inc` | 198 | Native accessibility elements |
| `c/macos/lgtk_menu.inc` | 110 | Menu bar and application menu |
| `c/macos/lgtk_drop.inc` | 267 | File drops and files opened with the app. The shim, its header and the seven `.inc` files are over their budget of 1500 together |
| `c/macos/lgtk_screen.inc` | 85 | Full screen: requests and reports |
| `c/macos/lgtk_ime.inc` | 394 | Input methods: keys, composed text and the place of the caret |
| `c/macos/lgtk_pointer.inc` | 186 | The shape of the mouse pointer over the content |
| `c/macos/lgtk_pinch.inc` | 58 | The pinch of a trackpad as records |
| `c/macos/lgtk_appkit.h` | 199 | AppKit record layout and sizes |
| `c/macos/lgtk_appkit_lean.c` | 233 | Lean value conversion |
| `c/macos/lgtk_audio.c` | 263 | Sound ring, AudioToolbox queue and its callback, budget 300 |
| `c/macos/lgtk_audio.h` | 77 | Sound status layout and limits |
| `c/macos/lgtk_audio_lean.c` | 121 | Ownership of native sound queues and Lean value conversion |
| `c/win/lgtk_win.c` | 1320 | Window thread, events, pixels, clipboard, drops, dialogs, settings, input methods |
| `c/win/lgtk_win.h` | 101 | Record layout and limits; budget 1,500 with the shim |
| `c/win/lgtk_uia.c` | 642 | A copy of the accessibility tree as elements of UI Automation |
| `c/win/lgtk_uia.h` | 37 | Its interface |
| `c/win/lgtk_win_lean.c` | 253 | Lean value conversion; without MSYS2 only refusals |
| `c/win/lgtk_wasapi.c` | 319 | Sound ring and WASAPI stream, budget 300 |
| `c/win/lgtk_wasapi.h` | 56 | Sound status layout and limits |
| `c/win/lgtk_wasapi_lean.c` | 211 | Ownership of sound streams, wake-up events, Lean value conversion |
| `c/win/lgtk_posix.c` | 206 | Clock, bounded directory reads, refusals of what only POSIX has |
| `scripts/win-program.py` | 173 | Changes a copy of a program: no console, icon, name, manifest |
| `c/lgtk_assets.c` | 20 | Copy from generated font tables |
| `scripts/embed-assets.py` | 55 | Build-time asset verification and generation |
| `.lake/build/c/lgtk_assets.inc` | 73,792 | Generated byte arrays and index, counted separately |
| Lean 4.36.0, build toolchain, libc and OS | — | Kernel, elaboration, compilation, runtime, linking and system services |

Some parts are longer than Plan.md §3.4 allows. The Lean drivers have a budget of 300 without
sound, `lgtk_wasapi.c` has 300, and `lgtk_posix.c` has 200 with the shared header. [shims.md](shims.md)
says how each C file is tested. `lgtk_poll` waits forever for a timeout of 2³¹ to 2³² − 2 ms. No Lean caller passes such a value.

```sh
wc -l LeanGtk/Driver/*.lean
wc -l c/lgtk_wl* c/macos/lgtk_appkit* c/macos/lgtk_ax.inc c/macos/lgtk_menu.inc c/macos/lgtk_drop.inc c/macos/lgtk_screen.inc c/macos/lgtk_ime.inc c/macos/lgtk_pointer.inc c/macos/lgtk_pinch.inc c/macos/lgtk_audio*
wc -l c/lgtk_posix_common.h c/lgtk_posix.c c/macos/lgtk_posix.c c/lgtk_launch.c c/lgtk_seal.*
wc -l c/win/* scripts/win-program.py
wc -l c/lgtk_shm.c c/lgtk_assets.c scripts/embed-assets.py .lake/build/c/lgtk_assets.inc
wc -c assets/fonts/*.ttf
```

## Reproducing the capability guard

Run `scripts/gate.sh`. It builds the targets and runs the test suites,
[safety scans](../scripts/check-hygiene.sh), planted violations, specification
checks and available probes. The scan rejects stale executable modules.

### Reviewing application and automatic X11 work

After building, run `python3 -I scripts/test-capability-coverage.py`. The
[coverage check](../scripts/test-capability-coverage.py) asks Lean to compile
the application request classifier and review inventories for X11 transport
work, staged window actions, optional service work and host jobs. It copies
the corresponding declarations into temporary namespaces, adds a distinct
constructor to each copy and requires five missing-case diagnostics. A
wildcard that swallows a new operation breaks the control.

The script also checks source digests for selected declarations listed in
`REVIEWED`. These cover the capability mapping, restricted window decisions,
X11 work scheduling, selection and XDND packets, host dispatch and the
restricted driver entry. `SINKS` adds definitions using selected calls in
`X11/Multi` and `X11/Host`. Controls change a clipboard classification, disable
the deferred XDND check, force premature display batch completion, replace the
service write permit with unconditional approval, skip the service exchange
and add a new selection handoff without changing the work type. POSIX
controls bypass the first-byte check and remove the native offset bound.
Each must change the reviewed inventory.

For a flagged change, inspect the named declarations in the diff. Trace each
operation from its producer through deferral and retry to the packet or driver
call. Record the grant or host assumption, the first check and the denial
behavior in the review. Include a successful case and a denied case. Account
for unsolicited peer responses, withdrawal and cleanup separately. Update
the exhaustive inventory, proofs, fixtures and call patterns as needed.
Replace the affected digest with the reported value only after that review,
and run the gate again.

These are source review checks. They ignore ordinary comments and whitespace
and expect top-level declarations at column zero. New helper names, alternate
syntax, aliases, changes outside the selected sites and nested comments may
escape the scan or require a scanner update. A matching digest cannot certify
the meaning of a mapping, execution of a packet or the native implementation.
The runtime tests and proofs remain necessary.

### Environment and executable checks

* The verified-tree environment scan checks declarations and generated
  helpers, including those unreachable from demos. The source guard checks
  layer imports. Driver and development modules are outside that proof base.
* `--host` examines all driver modules, even unused definitions. The
  [capability list](../scripts/envscan.lean) restricts foreign declarations
  and calls to reviewed primitive names by module.
* `--demo` follows each shipped application's entry point and project startup
  functions, including reachable code in test modules. It checks executable
  bodies, implementation replacements and compiler recursion helpers.
  The root can enter the driver through an effectful `main`. Only
  `DemoPixels.main`, `NesShellDemo.main` and `DemoSound.main` may print measurements with `IO.println`. The last two say with `IO.eprintln` why they have no sound, and `NesShellDemo.main` also samples `LeanGtk.Driver.Posix.now`.
* The strict `Bench` scan permits the five scene modules to use IO.
  `benchGrant` lists the exact clock, sleep and sample output callers.
  The Counter probe uses the normal display driver. The external Linux
  harness reads process statistics for its own child.
* The development tools `Snap` and `Fuzz` retain root I/O privileges. The
  test executable `TestsMain` is exempt. All other roots in `apps/` go
  through the strict demo policy. Run
  `scripts/test-hygiene.sh caps-demo caps-host` to exercise rejection of an
  environment read in a shipped entry point and unapproved driver output.

The guard checks Lean declarations and call edges. Reviewers must still
check arguments such as environment names, file paths and open modes, native
symbol bindings and C bodies. Compiler or runtime behavior, arbitrary native
code and application-supplied effect interpreters are outside its guarantee.
