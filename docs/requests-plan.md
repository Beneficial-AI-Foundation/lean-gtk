# Phase 23: the open issues

The plan for the twelve issues that were open on 2026-12-26: #24, #26, #31, #32, #33 and #39 to #45.
They come from the three programs that are moving to lean-gtk: LeanNES (nes-lean), Lean 2048 and the
viewer of leanpdf. The task rows are in [progress.md](../progress.md), "Phase 23"; this document has
the design that the rows cite by section. It was written by reading the code at `edf7d62` (the head of
#38); nothing in it was built or measured.

## 1. How to use this document

* The ledger row says what a task owns and needs. The section named in the row says what to build,
  what to state and how to check it. A brief gives the section number, the text of the issue
  (`gh issue view N`) and the rules of section 3.
* A section's "Enough" list is the issue's own list. A task is done when every item on it has a test
  or a statement by name, or the item is recorded as a known limit with its reason (CLAUDE.md,
  "never weakened silently").
* The defaults of section 4 hold until the human answers the matching entry in the ledger's Blocked
  list. A task that finds a default wrong stops, reports, and the orchestrator records the change in
  Decisions.
* Names of new definitions in this document are proposals. File names, record tags and call names
  of section 6 are fixed, because several tasks depend on them.

## 2. Issues and rows

| Issue | What is asked | Rows | Section |
|---|---|---|---|
| #39 | A package that depends on lean-gtk can have its own `Tests` modules | 23.1 | 5.1 |
| #32 | A subscription says which window an event came from | 23.2 | 5.2 |
| #44 | The program is told the scale of its window | 23.3 | 5.3 |
| #31 | A view chooses the shape of the pointer | 23.4, 23.18, 23.20, 23.23, 23.24 | 5.4 |
| #45 | Pinch gesture | 23.5, 23.19 | 5.5 |
| #40 | An application effect is answered later, and the loop wakes for it | 23.6, 23.7, 23.17, 23.21 | 5.6 |
| #33 | macOS: the application menu has About, Hide and Quit | 23.8 | 5.7 |
| #26 | System file dialog: from a menu choice, with a filter, and on Linux | 23.9, 23.9b, 23.10, 23.22, 23.25, 23.26 | 5.8 |
| #42 | macOS: files dropped on the window | 23.11, 23.12 | 5.9 |
| #24 | macOS: a file opened with the app | 23.11, 23.13 | 5.9 |
| #41 | macOS: full screen | 23.3 (the subscription), 23.14 | 5.10 |
| #43 | macOS: input methods | 23.15, 23.16 | 5.11 |
| all | Documents, evidence, by-hand checks | 23.27, 23.28 | 8 |

## 3. Rules for every row

**Base.** The branch `phase-23-consumer-requests` is cut from `merge-open-prs` (#38), which holds #27
to #30 and #34 to #37. Several rows build on them: `lgtk_mac_configure` and `Mac.Loop.Settings` (#27),
the menu comparison of #36, the bundle test of #35. When #38 is merged, merge `origin/main` into the
phase branch. If #38 gets new commits first, merge `origin/merge-open-prs`. If the eight pull requests
are merged one by one instead, merge `origin/main` and resolve as #38 did.

**Machines.** Every row can be written on Linux. The pure Lean side is checked there by the gate. The
AppKit shim is compiled and run only by the CI job `macos`, and the Win32 shim only by the job
`windows` (or on the Windows virtual machine of phase 22). So a row that changes a shim is finished
when the CI run of its wave is green; a red run becomes a row `23.cK` in the next wave, as the skill
says. On a Mac the same rows can run `scripts/macos-smoke.sh` and `scripts/sanitize.sh` directly. What
needs a person at a Mac is collected in row 23.28.

**The public interface only grows.** `scripts/check-api.sh` must show additions only.

* No new case in `WindowEvent`. Programs match on it, and a new case would break them. News about a
  window comes as a new `Sub` (sections 5.3 and 5.10).
* One new case in `RawEvent`, for the pinch (section 5.5, decision R7).
* New fields of public records have defaults, so that a program written with named fields still
  compiles.
* New fields of `Jobs.Ops`, `Mac.Loop.Ops`, `Win.Loop.Ops` and `XHost.Ops` are an `Option` with the
  default `none`, which means "this host cannot". These records have no `Monad` at hand for another
  default, and leanpdf fills them itself. A loop that needs an operation that is `none` counts a
  refusal and goes on.
* The orchestrator adds the new names to `docs/api-additions.tsv` and regenerates `docs/api/` at
  integration, as it does for `specs.csv`.

**Nothing from outside ends the program.** Every new record, path, text or number from AppKit, Win32,
the X server, a compositor or a portal goes through a total, bounded decoder (B-1, B-6). A value that
is refused is counted in `Stats.refused` with its reason, as since task 21.7, and the loop goes on.
Each new decoder has a statement and a fuzz case or target.

**No parsing and no policy in C.** The shim reports facts (a place, a count, bytes as the system gave
them, the kind of the current system event) and carries out calls. Which view takes a drop, whether a
path is good, whether a menu choice counts as a user action, and when full screen is asked for again
are decided in Lean.

**Shared files in this phase.** Besides the registries of CLAUDE.md, subagents do not edit
`CHANGELOG.md`, `docs/safety.md`, `docs/shims.md`, `docs/property-map.md` and
`docs/api-additions.tsv`. They report the lines, and the orchestrator writes them at integration. Row
23.27 reads them once more at the end.

**Budgets.** `c/macos/lgtk_appkit.m` has 926 lines of a budget of 1,500 (Plan.md §3.4). This phase adds
perhaps 500. Keep each feature in an `.inc` file of its own beside `lgtk_ax.inc`
(`lgtk_text.inc`, `lgtk_files.inc`), count them in `docs/shims.md`, and if the sum passes 1,500 say so
in Blocked; do not leave a feature out for the count. `LeanGtk/Driver/` is already over its budget
(ledger, Blocked, 2026-12-24); the same holds there.

**Issues.** The pull request body has a section "Issues" with one line for each issue: `Closes #N`
once all its rows are done and its "How to check it" was run, `Part of #N` before that. Regenerate it
with the body every wave. When an issue's last row is done, the orchestrator comments on the issue
with the names of the tests and statements and with what is left to a person (row 23.28). Never close
an issue by hand: merging the pull request closes them.

## 4. Decisions with their defaults

Each is also a question in the ledger's Blocked list. None stops the loop.

| | Question | Default | Reason |
|---|---|---|---|
| R1 | #32: one wrapper `.inWindow key sub`, or two more constructors that pass the key? | `.inWindow` | It also covers `windowEvents`, which has the same fault, and the new `scale` and `fullScreen`. Existing programs do not change. |
| R2 | #44, #41: how is the program told the scale and the full screen state? | New cases `Sub.scale` and `Sub.fullScreen`, no new `WindowEvent` case | The issue of #44 proposes it; a `WindowEvent` case breaks exhaustive matches. |
| R3 | #31: one shape for a view, or a function of the position? | Both modifiers, `.pointer shape` and `.pointerAt f`; one field holds the function | 2048 draws several buttons in one view. |
| R4 | #31 on Wayland without `wp_cursor_shape_v1` | The pointer keeps the compositor's shape; known limit | A cursor theme means reading and decoding files of the user, a new grant. |
| R5 | #26: does a choice in the system menu count as a user action (C-1)? | Yes, if the shim reports that a mouse or key event of the system caused it, and the row is the current one | It is the user's click. The token is minted by the runtime, as for a key. Changes the reading of C-1, so `docs/safety.md` says it. |
| R6 | #26: `zenity` or `kdialog` when there is no portal? | Not built. Without a portal the answer is `.failed` and the program shows `FileChooser` | Starting another program is a capability that no driver has (C-0). |
| R7 | #45: a new case `RawEvent.magnify`? | Yes | The validator, the trace format and `UITest` work on `RawEvent`. Programs rarely match on it; the changelog says it. |
| R8 | #45: which systems? | macOS, `Headless` and `UITest`. X11, Wayland and Windows are documented: no pinch event; on Windows a touchpad's pinch arrives as a wheel step with Control | The issue allows it. |
| R9 | #33: is the application menu there without `services.menu`? | Yes, always, once the window is open | A Mac program without Quit and Hide is broken. ⌘Q and ⌘H then go to the system and no longer reach the program as keys; the changelog says it. |
| R10 | #33: About without a message of the program | The standard About panel of macOS | It shows the name and version of the bundle, and nothing leaves the process. |
| R11 | #40: Wayland | Not done | The issue says leanpdf does not need it. Known limit. |
| R12 | #42: the pointer while files are over the window | Lean answers each reported place; the shim shows the last answer | The decision stays in Lean. If it flickers on a real Mac, fall back to what Windows does (always permitted) and list it. |

## 5. The issues

### 5.1 #39: a consumer's own `Tests` modules (row 23.1)

**Today.** `lean_lib Tests` in `lakefile.lean` claims every module named `Tests.*`, also for a package
that requires lean-gtk.

**Change.** The option of the issue: `meta if get_config? libraryOnly != some "true" then` before
`lean_lib Tests` and before every `lean_exe` whose root imports `Tests.*` (today `tests`,
`tests-sound-client`, `lgtk-snap`, `fuzz`, `bench`, `demo-counter`, `demo-editor`, `demo-gallery`,
`demo-notes`; find them with `grep -l 'import Tests' apps/*.lean`). Without the option nothing
changes: `scripts/check-hygiene.sh` still needs every root built.

**Check.** `scripts/check-consumer.sh`, in the gate and in the three CI jobs: a package in
`scripts/consumer-fixtures/` with `Tests.A`, `Tests.Main` and a `Tests.Fuzz.Common` of its own, which
requires the checkout by path with `libraryOnly`. It builds, runs, and its `Tests.Fuzz.Common` is the
one used. A second run without the option must fail in the way the issue shows, so that the test
cannot pass by accident. `docs/tutorial.md` gets a paragraph on depending on lean-gtk.

### 5.2 #32: which window (row 23.2)

**Today.** `Windows.publish` gives every window the same list `localSubs subs`
(`App/Windows.lean`), so `rawKeys`, `activated` and `windowEvents` cannot tell windows apart.

**Change.** `Sub.inWindow (key : WindowKey) (sub : Sub μ)`. For the window with that key it is `sub`;
for any other it is nothing. Resolve it once where the list is read, so that the rest of the runtime
sees no new case: `Windows` resolves for each slot with the slot's key, and `Runtime.stepWith` (one
window: macOS, Wayland, Windows, headless, `UITest`) with `.main`. `frames`, `every` and `appearance`
inside `.inWindow` are as without it, since they belong to no window; say so in the docstring. Nested
wrappers need both keys to match.

**Statements** (`Correctness/WindowSubs`): a list without `.inWindow` resolves to itself (existing
programs are unchanged); a message of a wrapped subscription is sent only for an event of the window
with that key; `Host.reconcile` sees the same periodic slots as before.

**Check.** The example of the issue as a test in `Tests/App/`: a click in "About" reaches only the
subscription of `.named "about"`; the same for a key and for `closeRequested`. On X11 once, in
`scripts/x11-windows.sh`.

### 5.3 #44: the scale of the window (row 23.3)

**Today.** Every backend puts the scale it draws with into `cfg.context.scale` of the window's
runtime state; `HostInput.scale` and `Windows.Input.scale` change it. The program never sees it.

**Change.** `Sub.scale (f : Scale → μ)`. The runtime remembers the scale it last reported for a
window. When it publishes a view and the scale differs, or nothing was reported yet, it sends `f` of
the scale that this view was drawn with. Because it is done at publication in `App/Runtime.lean`, it
holds for X11, macOS, Windows, Wayland and headless alike; `.inWindow` says which window. Order: the
scale message is queued before the `resized` message of the same input. If one case cannot keep that
order, the docstring says which. `UITest` gets a step that changes the scale. `PdfShell` subscribes
and drops its test-only way of setting `Msg.scale`.

The same row declares `Sub.fullScreen (f : Bool → μ)` with a routing function and a way for
`Headless` and `UITest` to send it. No native backend sends it before row 23.14. It is declared here
so that only one chain of rows edits `App/Sub.lean`.

**Statements** (`Correctness/ScaleReport`): the first published view of a window reports its scale;
a reported scale equals the scale of the view published with it; no report without a change.

**Check.** The issue's: the PDF sample headless at 1, 3/2 and 2 without setting the scale by hand,
the page covering the same logical size; a change while it runs. By hand (23.28): two monitors.

### 5.4 #31: the shape of the pointer (rows 23.4, 23.18, 23.20, 23.23, 23.24)

**Today.** `Backend/X11/Cursor.lean` has thirteen shapes and the requests, used by nothing. Win32
sets an arrow, AppKit nothing, Wayland has no code.

**Change, pure (23.4).** `PointerShape` in `Core/` with the shapes of `X11.Cursor.Shape` (all four
systems have them, but macOS has none for wait and help). `NodeProps.pointer : Option (Point → Option PointerShape)`, the position relative
to the view's frame; modifiers `.pointer shape` and `.pointerAt f` in `View/Modifiers.lean`. The shape
of a window is that of the innermost view under the pointer that names one, found over the presented
tree like hover (H-1), again after every published frame and every pointer move; during a grab it is
the shape of the view that holds the grab; `arrow` otherwise and when the pointer is outside.
`TextField` and `TextEditor` name `text`. The runtime keeps the current shape in its state and puts it
into `HostOutput` when it changed (a new field with a default).

**Statements** (`Correctness/PointerShape`): the reported shape belongs to a view that `hitTest`
would reach at that point, or is `arrow`; a hidden or disabled view never sets it; one report per
change.

**Backends.** X11 (23.20): open the cursor font once for the connection, make each cursor on first
use, keep them in the session shared by the windows, set the window's cursor attribute on a change,
free them at the end (B-4, B-5 hold through the existing resource checks). macOS (23.18):
`lgtk_mac_pointer(shape)`, applied on the main thread and again in `cursorUpdate:`. Windows (23.23):
`lgtk_win_pointer(shape)`, applied in `WM_SETCURSOR` for the client area. Wayland (23.24):
`wp_cursor_shape_v1` when the compositor offers it (R4).

**Check.** Headless: the shape over a `Props.draw` view with `.pointerAt`, over a text field, during
a drag, after the view goes away. X11: `scripts/x11-pointer.sh` reads the cursor of the window back
(`xdotool` moves; the cursor name through XFixes if the server has it, else the request log of the
session). macOS and Windows: the shim tests read the current cursor back. By hand: 23.28.

### 5.5 #45: pinch (rows 23.5, 23.19)

**Change, pure (23.5).** `MagnifyEvent` with the position, the change since the last event and the
phase (`began`, `changed`, `ended`, `cancelled`); `RawEvent.magnify`. The change is a ratio in fixed
point, never a `Float`: the shim sends AppKit's `magnification` times 65536 as a signed integer, and
the decoder bounds it. `Event/Validate.lean` repairs the stream as it does for buttons (H-3): a
`changed` or `ended` without `began` is dropped, a second `began` first cancels the open one, and
focus loss, unmap, close and disconnect cancel it. The target is fixed at `began`: the innermost view
under the pointer with `Handlers.onMagnify`, so the gesture stays with one view (as a grab, H-4). A
modifier `.onMagnify`. `Headless` and `UITest` send it, and the trace format records it. `PdfShell`
zooms its canvas about the pointer with it, so that row 23.28 has something to try.

**Statements** (`Correctness/Magnify`): after validation every `began` is followed by exactly one
`ended` or `cancelled` before the next `began`; every event of one gesture goes to the view chosen at
`began`, or to none if it is gone; the decoder is total and bounded.

**macOS (23.19).** `magnifyWithEvent:` sends record tag 22 with the place, the change and the phase
bits as AppKit gives them. `Backend/Mac/Magnify.lean` decodes it; a phase that is unknown or out of
order is the validator's business, not an error.

**Other systems (R8).** `docs/safety.md` says what a program gets on each.

**Check.** Recorded and mutated records through the decoder (fuzz); the stream statement; by hand on
a Mac in `demo-pdf`.

### 5.6 #40: answer an effect later (rows 23.6, 23.7, 23.17, 23.21)

**Today.** `Jobs.Ops.effect : ε → m (Option ρ)` is called inside the loop and must answer at once.
The runtime already takes `.effectDone id reply` at any time and ignores unknown and repeated ids.

**Change, pure (23.6).** In `Backend/Jobs.lean`:

* `Jobs.Answer ρ`: `now (reply : Option ρ)` or `later`.
* `Jobs.Ops.defer : Option (EffectId → ε → m (Jobs.Answer ρ)) := none`. When it is there, the loop
  calls it in place of `effect`, so the host learns the id.
* `Jobs.Ops.arrived : Option (m (Option (EffectId × Option ρ))) := none`: one finished late reply,
  without waiting.
* `Jobs.State` keeps the ids that wait. `later` adds one, checked against `lim.eventQueue` together
  with the replies that wait for delivery. A reply for an id that does not wait is refused and
  counted. A reply for one that waits removes it and joins the same FIFO as the other replies.
  Cleanup forgets them all, so a reply after the window closed is dropped.

**Statements** (`Correctness/LateEffects`): a late reply is delivered at most once and only for an
effect that was issued and answered `later`; the waiting set never passes the limit; with
`defer = none` every function of `Jobs` gives what it gave before; the order of replies is the order
of arrival.

**Loops.** Each loop asks `arrived` when it wakes, and its wait must end when a reply is ready:

* X11 (23.7): the host gives the loop a descriptor that becomes readable (`lgtk_pair` already makes
  such a pair for the sound worker). `XHost.Ops` gets optional operations to wait on the display, the
  optional bus and this descriptor together, and to drain it. Without them the loop waits as today.
* macOS (23.17): `lgtk_mac_wake()`, callable from any thread, makes `lgtk_mac_next` return `EAGAIN`
  early, which the loop already treats as a spurious wake.
* Windows (23.21): `lgtk_win_wake()`, the same for `lgtk_win_next`.

A program without late effects must wait exactly as before: `scripts/idle-test.sh` stays at zero
wake-ups, and a statement says that the planned timeout does not depend on the new fields when
nothing waits.

**Driver.** `Driver.Late ρ`: made before `run`, given to `run`, `runWith…` , `Driver.Mac.run` and
`Driver.Win.run` as a new optional argument together with a handler `EffectId → ε → IO (Answer ρ)`.
`late.answer id reply` may be called from any thread or task: it queues the reply under a mutex and
wakes the loop. `docs/migration/safe-pdf.md` replaces its advice to ask again every 15 ms.

**Check.** The issue's: a handler that answers from another thread after 200 ms; frames and input go
on meanwhile, the message arrives once, and no wake-up happens in between (count them). On X11 in
`scripts/x11-late-effect.sh` in the gate; on macOS and Windows in the driver tests of the CI jobs. An
unknown id, a second answer and an answer after close are refused or dropped without ending the run.

### 5.7 #33: the application menu (row 23.8)

**Today.** `lgtk_mac_service` makes the first menu empty, and only with `services.menu`.

**Change.** The shim fills the first menu itself: About, a separator, Hide (⌘H), Hide Others (⌥⌘H),
Show All, a separator, Quit (⌘Q). Hide, Hide Others and Show All are AppKit's own actions. Quit sends
`LGTK_MAC_CLOSE_REQUEST`, exactly what the red button sends, so the program can save or refuse; it
never calls `terminate:`. The name is that of the bundle if there is one, else of the process. The
menu is there from the moment the window opens, also without `services.menu` (R9), and the
comparison of #36 keeps treating it as unchanged. About: `Mac.Service.Config.about : Option μ := none`.
With a message the shim sends record tag 23 and the backend queues the message, as for a menu row
(an ordinary message, no activation). Without one the shim opens the standard About panel (R10).

**Check.** `Tests/Backend/AppKit.c`: the titles and key equivalents of the first menu, with and
without `services.menu`; Quit produces a close request and the window stays open until the program
closes it; About produces the record. `Tests/Mac/`: the record decodes, and is refused when no
message is configured. The example of the issue in `scripts/macos-fixtures/`.

### 5.8 #26: the system file dialog (rows 23.9, 23.9b, 23.10, 23.22, 23.25, 23.26)

**(1) From a menu choice (23.9, 23.9b).** `Mac.Backend.accept` turns a menu record into an ordinary
message on purpose, so the program has no `UserActivation` for `Cmd.openDialog`. Change (R5):

* `MenuCommands.Command.activated : Option (UserActivation → μ) := none`. A command that has it gets
  the token of the action that chose it, and `activated token` is sent in place of `message`.
* The shim adds to the menu record what kind of system event was current when the action ran (mouse
  up, key down, or other). Lean mints a token only for a mouse or key event and a row of the current
  revision (`Snapshot.lookup`); otherwise `message` is sent as today. The mint goes through
  `Activation.State`, with the time of the loop, like `observe`, so the deadline rules of C-1 apply
  unchanged.
* 23.9b, after the core chain: the same field is honoured when the command is chosen by its shortcut
  or in a `MenuBar` inside the window, with the token of that key or button, so that one declaration
  serves all three ways on every system.

Statements (`Security/MenuActivation`): a token from a menu choice is recorded like one from a key;
none is minted for a stale revision, an unknown tag or a record whose cause is not a mouse or key
event; a command without `activated` behaves as before.

Changed after a check by hand on macOS 27: the current event is the press of the button there, so a real click
gave no token. The shim now asks how long ago a button was released or a key pressed (at most 2 seconds).

**(3) A refused path (23.9).** `Panels.State.receive` throws when `selection` refuses the path, which
ends the loop. It must finish the panel and answer `.failed d`, with the reason counted in
`Stats.refused`. `grant_origin` keeps its statement.

**(2) A filter (23.10, 23.22).** `DialogRequest.types : List String := []`: file name extensions
without the dot. Validation with the request: at most 16, each 1 to 16 ASCII letters or digits.
Empty means every file. macOS passes them to the panel as allowed types for open and save; Windows
(23.22) as one filter entry of `IFileDialog`; the portal (23.25) as one `filters` entry of globs. A
`directory` request ignores them. The in-window `FileChooser` hides other files if that is small;
otherwise it is listed as not filtering.

**(4) Linux (23.25, 23.26).** `org.freedesktop.portal.FileChooser` on the bus that
`Driver.runWithPortals` already opens: `OpenFile` (with `directory` for that mode) and `SaveFile`,
with the X11 window as parent (`x11:` and the id in hexadecimal), the title and the filter. The answer
is the `Response` signal of the request object, matched by its handle as `OpenURI` does. Its `uris`
go through `FileDrop.decode`, exactly one local file is taken, and the grant names the original
`DialogRequest`. `Portal.Dispatch.Completion` gets a case for it, which the program maps to its
message. A missing portal, a denial, a cancel, more than one file, a path that is refused and a
closed window each give `.cancelled` or `.failed` and never an error. Without `runWithPortals`, and on
Wayland, the command stays refused and counted; `docs/safety.md` says so (R6).

Statements (`Security/PortalDialog`): a grant comes only from a `Response` whose handle belongs to a
request that an accepted, activated `openDialog` made, names that dialog, and has a path that
`FileDrop.path?` produced; the codec has B-1 and B-2 for the new calls.

**Check.** macOS: `AppKit.c` opens a panel from a menu action, with a filter, and gets `.failed` for
a path with a line break. Linux: `scripts/portal-peer.py` learns `FileChooser`; `scripts/test-portal.sh`
covers choose, cancel, denial, no portal, two files, a remote URI, a late answer after close.
Windows: `Tests/Backend/WinDialog.c` with a filter.

### 5.9 #42 and #24: files from outside on macOS (rows 23.11, 23.12, 23.13)

Both need names that can be longer than an event record, so they share one path.

**Pure (23.11, new files).** `Backend/Mac/Files.lean`, on the model of `Backend/Win/Drop.lean`:

* A notice record, tag 20: a serial, the kind (1 dropped on the window, 2 opened with the app), and
  for a drop its place in the units of pointer events. Tag 21 while files are over the window: the
  place, and whether they left.
* The names are fetched with transfer operation 8 and the serial, bounded by the budget of the call.
  The shim gives the file URLs as AppKit has them, one per line. They go through `FileDrop.decode`,
  so the checks and the limits on number and size are those of X11 and Windows. A URL that is not a
  local file, or a path that is refused, refuses the whole batch, which is counted.
* A drop is delivered as `Win.Drop.message` does: to the handler of the front view at that place
  that takes files (`Route.fileTargets`, `FileDrop.targetAt`). For tag 21 the same lookup gives the
  answer whether the view there takes files.
* Opened files: `Mac.Service.Config.opened : Option (FileDrop.Grant → μ) := none`, one message for
  each file in order. Without a handler they are refused.

Statements (`Privacy/MacFiles`): the files delivered are exactly those of the decoded list, in
order; a drop reaches only a view that accepts files and is in front at that place (C-4); the
decoders are total and bounded.

**Drop (23.12).** The view registers for file URLs. `draggingEntered:` and `draggingUpdated:` send
tag 21 and return the answer Lean gave for the last place (`lgtk_mac_drag_answer`), `none` before
the first answer (R12). `performDragOperation:` stores the URLs under a new serial and sends tag 20.
At most one batch is stored; a new one replaces it, and close drops it.

**Opened with the app (23.13).** The application delegate implements `application:openURLs:`. What
arrives before the window has sent its first geometry is kept, at most 64 URLs and the transfer cap
in bytes, and sent as tag 20 notices after it; more than that is dropped and counted. With the app
running it is sent at once. `scripts/macos-smoke.sh` builds a bundle whose `Info.plist` claims a file
type and runs `open -a` on a file, once with the app closed and once with it running, also with
three files and with a name that has a line break.

**Check.** #42's list in `AppKit.c` through a pasteboard that the test fills: one file, several, a
non-ASCII name, a view without `onFileDrop`. By hand: 23.28.

### 5.10 #41: full screen on macOS (row 23.14)

**Change.** `Mac.Loop.Settings.full`, read from `WindowOptions.fullScreen` as on Windows. New call
`lgtk_mac_fullscreen(on)`. The window delegate reports every finished change, also a failed one, with
record tag 19 and the state the window has. The loop keeps three things: what the window has, what
the view last asked, and whether a change is under way.

* It asks only when the view's wish changes and differs from what the window has. A change by the
  user alone (green button, the system's shortcut) therefore is never undone.
* While a change is under way it asks nothing; when the record arrives and the wish still differs,
  it asks then. Nothing is lost during the animation.
* Every record is passed on as `Sub.fullScreen`, so the model can follow.
* While full screen is asked, the largest size of #27 does not apply, as on Windows; it applies
  again afterwards.

AppKit itself restores the size and the place on leaving.

**Statements** (`Correctness/MacFullScreen`): the loop asks for a state only if the view asked for
it after the last report and the window does not have it; with a change under way no request is
made, and one follows the report if the wish still differs; the program is told every reported
state.

**Check.** `Tests/Mac/Loop.lean` with a stand-in: by the program both ways, by the user both ways, a
wish during a change, a failed change. `AppKit.c` on a real window if the CI machine allows full
screen; if not, say so and leave it to 23.28. The limit in `docs/safety.md` goes.

### 5.11 #43: input methods on macOS (rows 23.15, 23.16)

**Pure (23.15, new files).** `Backend/Mac/Ime.lean` on the model of `Backend/Win/Ime.lean`, reusing
its `focused`, `caret` and `Ask` (import it; do not move it):

* After each frame the loop tells the shim the number of the editor that may take composed text and
  the rectangle of its caret, or 0 for none. A secure field, a hidden or disabled one, and no editor
  give 0.
* Text comes in records of their own kind and of variable length (magic `LTX1`, through
  `lgtk_mac_record` like `LAA1`): the editor's number, and commit, pre-edit with a cursor, or cancel.
  Text is checked as UTF-8 and bounded. It becomes a `TextEvent` only while the editor with that
  number still has the focus.
* With a number set, a key record carries no text of its own: text arrives only through `LTX1`, so
  nothing is inserted twice (H-10).

Statements (`Security/MacInput`): composed text reaches only the editor it was composed for; never
a secure field; the decoder is total and bounded; a commit is inserted once.

**Shim (23.16).** The view implements `NSTextInputClient`. With a number set, `keyDown:` hands the
event to the input context; `insertText:`, `setMarkedText:` and `unmarkText` become `LTX1` records;
a key that the input method did not use comes back through `doCommandBySelector:` and only then is
sent as a key record, so Return and the arrows do not reach the program during composition.
(As built: a key that only types its own letter also sends its key record, before its text, as on X11 and
Windows; see the ledger, 2026-12-27.)
`firstRectForCharacterRange:` answers with the caret rectangle of `lgtk_mac_ime`. With number 0 the
old path runs. Losing the focus, closing and a change of the number discard the marked text and send
cancel. This also brings dead keys and the emoji picker; test what the CI machine can show and leave
the rest to 23.28. The accent menu of a held key replaces a letter that is already in the text:
`TextEvent.replace` and kind 4 of `LTX1` (row 23.16b).

**Check.** `Tests/Mac/Ime.lean` with recorded sequences for Japanese and Pinyin (pre-edit, change,
commit, cancel, focus moves during composition, secure field). `AppKit.c` calls the client methods
on the view of a real window. A fuzz case for `LTX1`. By hand: 23.28.

## 6. Names fixed for the macOS shim

| Kind | Value | Meaning | Row |
|---|---|---|---|
| Event tag | 19 `LGTK_MAC_FULLSCREEN` | `code` 1 in full screen, 0 not | 23.14 |
| Event tag | 20 `LGTK_MAC_FILES` | `code` serial, `repeat` kind (1 drop, 2 opened), `x`, `y` place | 23.12, 23.13 |
| Event tag | 21 `LGTK_MAC_DRAG` | `x`, `y` place, `code` 1 over the window, 0 left | 23.12 |
| Event tag | 22 `LGTK_MAC_MAGNIFY` | `x`, `y` place, `dx` change times 65536, `code` phase bits | 23.19 |
| Event tag | 23 `LGTK_MAC_ABOUT` | no fields | 23.8 |
| Menu record (tag 17) | field `x` | kind of the system event that caused it: 0 other, 1 mouse, 2 key | 23.9 |
| Variable record | magic `LTX1` | composed text; layout in `Backend/Mac/Ime.lean` | 23.16 |
| Transfer reply | magic `LPF1` (`0x3146504c`), operation 1, status 2 (files) or 4 (gone or too large) | the URLs of a serial, one per line, as `filePathURL`; layout in `Backend/Mac/Files.lean` | 23.12 |
| Transfer operation | 8 `LGTK_FILES` | the URLs of a serial | 23.12 |
| Call | `lgtk_mac_wake` | end the current or next wait early | 23.17 |
| Call | `lgtk_mac_pointer` | set the shape | 23.18 |
| Call | `lgtk_mac_fullscreen` | ask for or leave full screen | 23.14 |
| Call | `lgtk_mac_ime` | editor number and caret | 23.16 |
| Call | `lgtk_mac_drag_answer` | whether the last reported place takes files | 23.12 |

Unused fields of a record are zero and the decoder checks it, as for tags 17 and 18. So `x` and `y`
are zero in tag 21 with `code` 0 and in tag 20 with kind 2; a serial is never 0. Each new call
gets its line in the capability scan (`scripts/envscan.lean`), in `scripts/sanitize.sh` and in
`Tests/Backend/AppKitLean.c`, as #27 and #30 did. The fake shim of `scripts/test-macos-driver.sh`
learns every new call, so that the Linux gate keeps testing the bridge.

## 7. Order of work

Three chains do not share files and can run side by side, one row of each in a wave (three `wt`
tasks), with the `new` rows filling the wave:

1. **Core:** 23.2, 23.3, 23.4, 23.5, then 23.9b. They share `App/Route.lean` and `App/Runtime.lean`.
2. **macOS shim:** 23.8, 23.9, 23.10, 23.12, 23.13, 23.14, 23.16, 23.17, 23.18, 23.19. Each edits
   `c/macos/lgtk_appkit.m` and `Backend/Mac/Loop.lean`, so they never share a wave.
3. **Others:** 23.1, 23.6, 23.7, 23.20, 23.21, 23.22, 23.23, 23.24, 23.26.

The `new` rows 23.11, 23.15 and 23.25 can start early; 23.11 and 23.15 in the first wave.
Rows 23.27 and 23.28 close the phase. If the weekly limit forces a choice, leanpdf waits for #39,
#40, #44 and #41 to #43, in that order.

## 8. The end of the phase

[requests-evidence.md](requests-evidence.md) says for every wish of every issue what shows it.

**Row 23.27** reads the documents once more: `docs/safety.md` (the limits that went: scale, full
screen and drops on macOS, input methods on macOS, pointer shapes, file dialogs on X11; the new ones
of R4, R6, R8, R11; the grants of the portal file chooser and of opened files; the new reading of
C-1), `docs/shims.md` with counts and budgets, `docs/property-map.md`, `CHANGELOG.md`,
`docs/migration/nes-lean.md` and `safe-pdf.md` (what each can now drop), `docs/tutorial.md`,
`README.md`. It runs the "How to check it" of every issue and puts the commands and results into the
pull request.

**Row 23.28, for a person at a Mac** (answers go to Blocked, as for 22.15):

1. #24: double-click a claimed file in the Finder, Open With, drop on the Dock icon, with the app
   closed and running.
2. #26: File > Open… from the menu bar with the mouse opens the panel; only the filtered type can
   be chosen.
3. #33: About, Hide, Hide Others, Show All, Quit; ⌘Q and ⌘H; Quit while the program refuses to close.
4. #41: full screen by the program and by the green button, both ways; the model agrees each time.
5. #42: drop one file, several, one with a non-ASCII name; over a view that does not take files the
   pointer says so.
6. #43: Japanese and Pinyin in a `TextField` and a `TextEditor`; the candidate window is at the
   caret; a secure field takes none; a dead key, a held key's accent menu, the emoji picker.
7. #31: hand over a drawn button, text shape over a field, back to the arrow.
8. #44: move a window between two monitors of different scale; `demo-pdf` stays sharp and the same
   size.
9. #45: zoom `demo-pdf` about the pointer with two fingers.
10. #40: nothing to see; the tests cover it.

On Linux, if a desktop is at hand: the portal dialog of #26 under GNOME or KDE, and the pointer
shapes of #31 on X11 and Wayland.
