# Migrating safe-pdf to lean-gtk

**Checked against** safe-pdf `5818a78` (2026-12-17), on 2026-12-24. Paths such as `Viewer.lean:720`
are in that commit. [Plan.md](../../Plan.md) §1.4 surveyed the older commit `c5e694d`.

**safe-pdf cannot move today without losing something its users have.** The table
under "What the client has now that this toolkit does not" names each one. The driver for Windows, pinch zoom on
macOS and the scale of the window as a message came only after 1.0.0-rc1.
[What is missing](#what-the-client-has-now-that-this-toolkit-does-not) lists them all. The Linux
viewer is the nearest candidate.

[Coast atlas](../../LeanGtk/App/PdfShell.lean) is a viewer for 4,096
generated pages. Use its navigation, tile requests and overlays as a starting
point. Keep PDF parsing, rendering, grant validation and file access in
safe-pdf's monitored effect layer. The [demo](../../apps/PdfShellDemo.lean)
needs no PDF files and never persists edits.

## What safe-pdf has today

| | Linux and Windows (also builds on macOS) | macOS |
|---|---|---|
| Toolkit | Tcl/Tk 9 through a C shim, `SRC/NATIVE/c/tk_shim.c` (399 lines) | AppKit in Swift, `SRC/NATIVE/macos/App/` |
| Logic | Lean: `SRC/LEAN/CODE/SafePdf/Shell/App/`. `Viewer.lean` (7,018 lines) drives Tk with scripts. `Menu`, `Toolbar`, `Sidebar`, `View`, `Select`, `Marks`, `Bubble` hold the rules. | Swift for windows and events. The rules come from the same Lean modules through a C API (`SRC/NATIVE/macos/README.md`). |
| Pixels | RGBA page images, `Shim.lean:58` (`photoPut`) | page images from the C API, drawn by `PageCanvasView.swift` |
| Input | Tk bindings call `::safepdf::emit`, which reaches Lean as strings (`Shim.lean:85`) | AppKit events |
| Dialogs | `tk_getOpenFile`, `tk_getSaveFile`, `tk_messageBox` (`Viewer.lean:2028`, `:2100`, `:2106`); the answer becomes a grant (`Effect.lean:327`) | native panels and alerts |
| Clipboard | text only, on request (`Viewer.lean:5419`, `:6452`) | text only, on request |
| Sound | none | none |

What a move has to keep:

* Pages are rendered in a **confined worker process** (seccomp, seatbelt, AppContainer). The viewer
  asks for them through `Op.workerSend` and `Op.workerRecv` (`Effect.lean:351`) and looks for results
  every 15 ms (`Viewer.lean:720`).
* The viewer is an `App` program over a closed list of operations (`Effect.lean:307`). Theorems speak
  about its trace: which files it touches, and that no Tcl command names a forbidden word
  (`tclStream_safe`).
* It scrolls **through all pages** by default (`Viewer.lean:558`), also with two pages side by side.
* It selects, searches and copies page text, and edits highlights, notes, text boxes and drawings with
  undo. It saves them into the PDF and exchanges them as XFDF.
* It follows the open settings of a document, such as page layout, full screen and window size
  (`SRC/DOC/viewer.md`, "Document open settings").

## Run the viewer

- `lake exe demo-pdf` opens the X11 viewer. Try Page Down, Fit width,
  Zoom in, then scroll. Right-click for page actions. F1 displays a hint.
- Ctrl+F searches chapter titles. Try “Islands” and submit to reach page
  2,049. Ctrl+G accepts one-based page numbers. Ctrl+N opens the note
  editor. Ctrl+Z and Ctrl+Y undo and redo edits.
- Ctrl+O and Ctrl+S open a virtual chooser. Press Enter twice to select
  and confirm Atlas.pdf. Ctrl+W offers Save, Discard and Cancel. Escape
  dismisses panels. Ctrl+Q quits directly.
- `lake exe demo-pdf --headless` compares the placeholder with the completed
  first page. [scripts/x11-pdf.sh](../../scripts/x11-pdf.sh) also runs the
  viewer under private Xvfb and checks title changes after find, cancel,
  open, selection, confirmation, page turn and save, then checks clean exit.

## Requirement checklist

The short names identify checks in [`apps.pdfShell`](../../Tests/Apps/PdfShell.lean). Other suite names
link to the toolkit's own tests. All suites named here passed on macOS on 2026-12-24, and so did
`demo-pdf --headless`. The X11 script needs Linux. It is part of `scripts/gate.sh` and was not run
again for this check. `scales` is newer and has only run on Linux.

| Requirement | Evidence | Scope and migration work |
|---|---|---|
| R-PDF-1 · Page images | `replay` and `navigation` check the worker result, placeholder replacement and rejection of an old image. | **Partly what safe-pdf needs.** [`TiledCanvas`](../../LeanGtk/Widgets/TiledCanvas.lean) shows one page at a time. Scrolling through all pages and two pages side by side are the application's work. |
| R-PDF-2 · Deep zoom | `zooming` and `replay` check 512 px tiles at 16× and resident bytes. [`widgets.tileCache`](../../Tests/Widgets/TileCache.lean) checks eviction and malformed replies. | safe-pdf's worker renders whole pages (`Protocol.lean:1216`), at most 10 million pixels each. Tiles need a new worker request, or cut the page image into tiles. The 16 MiB budget of the sample covers only retained tiles; safe-pdf uses 96 MiB. |
| R-PDF-3 · Page overlays | `marks` checks note hits after zoom and pan. [`widgets.contentOverlay`](../../Tests/Widgets/ContentOverlay.lean) checks clipping, ink and fractional alignment. | Replace the example marks with page-local annotation data. |
| R-PDF-4 · Sidebar | `navigation` and `replay` exercise selection, bounds and the thumbnail list. [`widgets.lazy`](../../Tests/Widgets/Lazy.lean) compares virtual and eager pixels. | Rows of a lazy list have one height. safe-pdf's thumbnails follow the shape of each page, so centre them in equal rows. The sample has a flat outline and one mock attachment. |
| R-PDF-5 · Commands | `menus`, `nativeMenu` and `replay` check 42 commands, contextual actions, platform chords, enablement and toolbar overflow. | [`Menu.Item`](../../LeanGtk/Widgets/Menu.lean) has no check mark, radio group or submenu. safe-pdf uses all three (`Viewer.lean:5174`). |
| R-PDF-6 · Find and navigation | `search` checks chapter matching, page validation and the hint. [`widgets.windowChrome`](../../Tests/Widgets/WindowChrome.lean) checks tooltips. | Supply page-text search and hit rectangles. A `TextField` has no handler for Enter; the sample reads the key from `Sub.activated`. |
| R-PDF-7 · Dialogs | `dialogs` checks open and save grants, obsolete tickets and three-way actions. The X11 script drives the chooser. | On X11 `Cmd.openDialog` shows the dialog of the desktop portal under `Driver.runWithPortals`. The port does not use it yet: it draws `FileChooser` and lists folders through an effect of its own. On macOS the driver opens a native panel if `Mac.Service.Config.panel` is set ([`mac.transfers`](../../Tests/Mac/Transfers.lean)). The host must authorize each read or write. |
| R-PDF-8 · Clipboard | `copyOnly` checks that offering a link emits no work, synthetic input is ignored and an explicit copy produces a token-bound write. | Still what safe-pdf does with document links. |
| R-PDF-9 · Full screen and HiDPI | `embedded` checks the coordinated window's body clip. `scales` checks the page at scale 1, 3/2 and 2 and through a change. [`app.windows`](../../Tests/App/Windows.lean) exercises the protected strip on resize and during transitions. | `Sub.scale` tells the program the scale of its window, see [below](#the-scale-of-the-screen). Two monitors with different scales were not tried by hand. Full screen works on X11 and Windows, not on macOS. |
| R-PDF-10 · Effects | `embedded` observes the initial render operation. [`app.embed`](../../Tests/App/Embed.lean) checks ordering, rejection, backpressure, completion and continuation. | No driver of this toolkit runs an `Embed` session, so safe-pdf would have to bring its own window. See [the two ways](#choose-how-to-host-it). |
| R-PDF-11 · Linux and macOS | The X11 script exercises Linux. `nativeMenu` checks the menu snapshot and Command shortcuts. `embedded` checks dark appearance. | These Mac checks are model tests. No run of this viewer in a macOS window is recorded. safe-pdf now also ships for Windows, which no requirement covers. |
| R-PDF-12 · Editing | `notes` checks undo, redo and branching history. [`widgets.textfield`](../../Tests/Widgets/TextField.lean) exercises selection, caret and gated clipboard editing. | The demo edits one single-line note in a popover. safe-pdf's notes have several lines (`Viewer.lean:2170`): use [`TextEditor.editable`](../../LeanGtk/Widgets/TextEditor.lean). Persist text, page, geometry and history in the host. |

### The scale of the screen

`TiledCanvas.Layout.scale` must be the scale of the window. Subscribe with `.scale Msg.scale` and give
the value to the canvas, as the sample does:

```lean
subscriptions := fun _ => [.windowEvents Msg.window, .activated Msg.gesture, .scale Msg.scale]
-- in update
| .scale scale => applyPlan m (m.canvas.update {l with scale})
```

The scale comes with the first view of the window and again after every change. With several windows,
`.inWindow key (.scale f)` says which one it is.

`scales` checks it headless at 1, 3/2 and 2, at the start and through a change while the sample runs.
The program is started without the scale. The image of the first page then has 195×244, 293×366 and
390×488 pixels, which is the same logical size each time.

* The view comes before the message. So the first view, and the first one after a change, still has the
  tiles for the old scale, until the worker has answered.
* If one input has a new size and a new scale, as on macOS, Windows and Wayland, `.resized` comes first
  and the scale after it.
* On X11 a move to a monitor with another scale keeps the size in device pixels. The logical size
  changes, and `.resized` tells it before the scale.

## What the client has now that this toolkit does not

Ordered by how much each one blocks a move. "App" means that safe-pdf can build it on 1.0.

| safe-pdf has | In lean-gtk 1.0 | Consequence |
|---|---|---|
| **Windows** version with a confined worker (`.github/workflows/windows.yml`) | After 1.0.0-rc1 there is a [Windows driver](../windows.md) with one window, file dialogs, full screen, the title and accessibility. Coast atlas runs on it. The worker stays safe-pdf's own. | The viewer could move as on Linux. Nobody has tried it with safe-pdf. |
| **macOS window**: title with the document's name (`DocumentWindowController.swift:136`), full screen, pinch zoom, files opened from Finder (`AppDelegate.swift:51`) | Since 1.0.0-rc1 the title, the size limits and full screen follow the view, and `Mac.Service.Config.opened` gives the files opened from Finder. `.onMagnify` gives a view the pinch, and the PDF sample zooms about the pointer with it. Nobody has tried it by hand yet. | None known. |
| **Sharp pages** on every screen | `Sub.scale` tells the program the scale, see [above](#the-scale-of-the-screen). | Subscribe, and make the page images at that scale. |
| **Input methods** in notes and text boxes, from Tk and AppKit | IBus on X11, only in [public single-line fields](../safety.md#input-method-grant), IMM32 on Windows, and the input methods of macOS. The last two serve every public editor; nobody has tried those of macOS by hand. | On X11, notes with several lines cannot be typed through an input method. |
| Text in any script through system fonts | The bundled fonts, plus the `.ttf` files of [one folder](../safety.md#optional-font-directory). Page content is not affected, because safe-pdf renders it. | File names, outline titles and notes in other scripts need a font folder. |
| Pointer shapes: I-beam, hand, crosshair (`Toolbar.lean:596`) | Since 1.0.0-rc1 `.pointer` and `.pointerAt` choose the shape. X11, Windows and macOS show it. | Name the shape in the page view with `.pointerAt`. |
| Zoom at the pointer with Ctrl and the wheel (`Viewer.lean:1859`) | A wheel message has neither the modifier keys nor a position. | App, about the centre of the window: follow Ctrl with `Sub.rawKeys`. |
| Scrolling through all pages, two-page view | `TiledCanvas` shows one page. | App, with a custom view. |
| Check marks, radio groups and submenus in menus | Missing | App: write the mark into the title. |
| Icon of the window | `Driver.Config.icons` on X11, since 1.0.0-rc1. | None on X11. On macOS the bundle names the icon, on Windows [win-program.py](../../scripts/win-program.py) adds it. |
| Window sized for the first page and centred, start size from the screen (`Viewer.lean:6928`) | `WindowOptions.initial` applies only when a window opens. `Driver.Mac.room` and `Driver.Win.room` tell the room on the main screen, since 1.0.0-rc1. X11 and Wayland tell nothing. | Ask for the room before `run` on macOS and Windows. The window cannot follow a page that is opened later. |
| Packages: Linux archive, macOS bundle, Windows archive | None. Lake builds the programs for Linux and Windows and [a script](../../scripts/macos-lean.sh) the Mac program. | App: keep safe-pdf's packaging. Tcl/Tk drops out of it. |

Not a loss:

* **The confined worker** has nothing to do with the toolkit. It stays as it is.
* **Command line and environment** (`SAFEPDF_VIEWER_GEOMETRY` and others) stay in safe-pdf's `main`.
* **Accessibility.** On Linux [AT-SPI](../safety.md#at-spi-application-grant) would be new, but one
  program can have only one of AT-SPI, portals and IBus. On macOS the driver publishes the controls if
  `Mac.Service.Config.accessibility` is on. VoiceOver cannot read page content in either version.

Known limits of 1.0 that this viewer meets are in [safety.md](../safety.md#known-limits-of-10): text that
wraps in a stack is cut to one line (the note about external links, tooltips and warnings), and a
`TextField` in a stack is only as wide as its text (find bar and page field).

## Choose how to host it

| | `Driver.run` with an effect handler | `Embed` |
|---|---|---|
| Window and event loop | the toolkit's drivers | safe-pdf's own, for each platform |
| safe-pdf's monitor sees | the application's effects | every operation, also clipboard and dialogs |
| Theorems about the GUI | `host_footprint` and `window_runtime_footprint` of this toolkit; the driver is trusted `IO` code | safe-pdf's, over its own list of operations |

`Driver.run` is the practical way. `Embed` is closer to R-PDF-10, but this toolkit has no window for it.
In both cases `tclStream_safe` loses its subject, since no Tcl is left, and `Op.tcl`, `Op.tclScript` and
`Op.photoPut` go away. The statements about files stay as long as every read and write remains an `Op`.

**Effects must not wait.** `Driver.run` calls the handler between frames, so a handler that waits for the
worker stops the window. Let it send the request and return `.later`. A thread of the host that reads
the worker's pipe then gives the result under the id of the effect, and the loop wakes up for it. So
there is no timer, and no wake-up while the worker is busy:

```lean
let late ← Driver.Late.new
-- in the thread that reads the pipe, for the request with this id:
--   discard (late.answer id (some reply))
let stats ← Driver.run program cfg (late := some ⟨late,fun id effect => do
  sendToWorker id effect
  return .later⟩)
```

`.now reply` answers at once, as the ordinary handler does. A request that will never have a result
still needs `late.answer id none`: at most `Limits.eventQueue` effects may wait. A `Late` serves one run.
This works on X11, Windows and macOS (`Driver.run`, `Driver.Win.run`, `Driver.Mac.run`). A host with its own monad fills
`Jobs.Ops.defer` and `Jobs.Ops.arrived` instead, and wakes the loop itself after it has queued an answer: on
X11 through `XHost.Ops.bell` (`Driver.bell` makes one from a socket pair), on Windows with
`Driver.Win.wake` and on macOS with `Driver.Mac.wake`, which any thread may call. `Driver.Win.operations` and
`Driver.Mac.operations` have the native operations of these loops. So nothing needs to ask for results every
15 ms any more, as safe-pdf's viewer does today. `Cmd.task` runs pure functions only and cannot talk to a process.

## Connect the document provider

1. Start with the Linux viewer. Move `Menu`, `Toolbar`, `Sidebar`, `View`, `Select`, `Marks` and `Bubble`
   first: they hold rules, not windows. `Viewer.lean` keeps its state in a reference and changes widgets
   one by one, so it has to be rewritten as `Model`, `update` and `view`.
2. Start from `PdfShell.program fonts`. For `Embed`, follow the [embedding guide](../embedding.md)
   to pass the initial model **and** startup commands to `Embed.start`.
   The desktop demo uses `PdfShell.background` to schedule mock renders as
   tasks. Keep the original `Cmd.app` requests for safe-pdf's reference
   monitor so it can inspect each render operation.
3. Interpret each `.app id (.render job)` once. Use the job's page,
   tile column and row, exact density and requested dimensions. Edge tiles
   can be smaller than 512 px. Compute sampling positions from the
   absolute tile origin to avoid seams. Return the original job with the
   image in a message. Extend the reply type for failures
   and cancellations before connecting a fallible renderer.
4. Dispatch the jobs returned by **both** `TiledCanvas.State.update` and
   `TiledCanvas.State.receive`. A completion can free capacity for the next
   visible tile. Keep one cache per document lifetime and discard stale
   callbacks when switching documents. Retain only the latest session
   and drain continuations before admitting fresh input.
5. Derive overlay placement from `ContentOverlay.placement` with the
   canvas state and its actual laid-out frame. Use the same placement for
   drawing and hit testing. Bound each mark's device clip to its ink,
   including stroke width. A page-sized clip around a short underline
   makes the reference renderer evaluate the stroke across the page.
6. For macOS, `scripts/macos-lean.sh --driver` compiles one file and fails to link a program with modules
   of its own. The other form of the script takes them:
   [Link a macOS program with modules](nes-lean.md#link-a-macos-program-with-modules).

## Preserve the host's authority

Feed `.native` only from trusted input. Keep file and clipboard decisions
in the host. Check the activation deadline again at the point of external
action. A chooser's `Grant` records a path and dialog request. Resolve the
path, enforce allowed roots and overwrite policy, and return a typed result
through the monitored operation. The [embedding proofs](../embedding.md#what-c-0-covers)
cover the toolkit's output boundary. The safe-pdf interpreter and its
security proofs remain part of the consumer integration.

For coordinated windows, set a trusted `applicationName` independent of
the document title. `Runtime.publishWindow` protects the identity strip
when full screen is requested. safe-pdf's strip also names the file and its path
(`Viewer.lean:4119`); the toolkit's shows only the application's name. A host using `Embed.start` directly must
reserve and protect that region in its own paint and input paths. It must also forward
appearance and density changes, and update the canvas scale when the
backing density changes. For AppKit, select `mac := true` in
`PdfShell.program`, publish [the native menu](../../LeanGtk/Backend/Mac/Menu.lean)
from `PdfShell.commands` after a committed frame, and resolve selections
against the installed revision. A menu tag alone conveys no activation.
