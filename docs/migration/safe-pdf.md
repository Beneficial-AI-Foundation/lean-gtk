# Migrating safe-pdf to lean-gtk

[Coast atlas](../../LeanGtk/App/PdfShell.lean) is a viewer for 4,096
generated pages. Use its navigation, tile requests and overlays as a starting
point. Keep PDF parsing, rendering, grant validation and file access in
safe-pdf's monitored effect layer. The [demo](../../apps/PdfShellDemo.lean)
needs no PDF files and never persists edits.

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

Run `lake exe tests`. The short names below identify checks in
[`apps.pdfShell`](../../Tests/Apps/PdfShell.lean). Additional suite names
link to the underlying toolkit tests. The [wave 85 ledger](../../progress.md)
records 258 passing suites, both demo runs and the compiled
[Plan §5.8 examples](../../Tests/Api/PlanExamples.lean).

| Requirement | Passing evidence | Scope and migration work |
|---|---|---|
| R-PDF-1 · Page images | `replay` and `navigation` check the worker result, placeholder replacement and stale generation rejection. | Replace the mock RGBA provider and preserve the request identity on completion. |
| R-PDF-2 · Deep zoom | `zooming` and `replay` check 512 px tiles at 16× and resident bytes. [`widgets.tileCache`](../../Tests/Widgets/TileCache.lean) checks eviction and malformed replies. | The 16 MiB budget covers retained tile pixels. Account separately for workers and document storage. |
| R-PDF-3 · Page overlays | `marks` checks note hits after zoom and pan. [`widgets.contentOverlay`](../../Tests/Widgets/ContentOverlay.lean) checks clipping, ink and fractional alignment. | Replace example bands, highlights, ink, note and chapter hit with page-local annotation data. |
| R-PDF-4 · Sidebar | `navigation` and `replay` exercise selection, bounds and the thumbnail list. [`widgets.lazy`](../../Tests/Widgets/Lazy.lean) compares virtual and eager pixels. | The sample has a flat chapter outline, one mock attachment and a marks toggle. Bind the document hierarchy, attachment permissions and layer visibility. |
| R-PDF-5 · Commands | `menus`, `nativeMenu` and `replay` check 42 commands, contextual actions, platform chords, enablement and toolbar overflow. | Derive menu and shortcut snapshots together after a model change. |
| R-PDF-6 · Find and navigation | `search` checks chapter matching, page validation and hint state. [`widgets.windowChrome`](../../Tests/Widgets/WindowChrome.lean) checks tooltip behavior. | The viewer displays status and in-window panels. Supply page-text search and hit rectangles for a real PDF. |
| R-PDF-7 · Dialogs | `dialogs` checks open and save grants, obsolete tickets and three-way actions. The X11 script drives the chooser. | Virtual selections carry provenance. The host must authorize each read or write. |
| R-PDF-8 · Clipboard | `copyOnly` checks that offering a link emits no work, synthetic input is ignored and an explicit copy produces a token-bound write. | The sample offers a page URI for copying and never opens it. |
| R-PDF-9 · Full screen and HiDPI | `embedded` checks the coordinated window's body clip. `zooming` checks 3/2 scale. [`app.windows`](../../Tests/App/Windows.lean) exercises protected identity on resize and during transitions. | The embedded host owns its identity strip. Live monitor changes remain untested in this demo. |
| R-PDF-10 · Effects | `embedded` observes the initial render operation. [`app.embed`](../../Tests/App/Embed.lean) checks ordering, rejection, backpressure, completion and continuation. | Map the operations into safe-pdf's interpreter and verify its capability policy there. |
| R-PDF-11 · Linux and macOS | The X11 script exercises Linux. `nativeMenu` checks AppKit snapshot publication and Command shortcuts. `embedded` checks dark appearance. | The Mac checks are portable model tests. A native macOS run of this viewer remains outstanding. |
| R-PDF-12 · Editing | `notes` checks undo, redo and branching history. [`widgets.textfield`](../../Tests/Widgets/TextField.lean) exercises selection, caret and gated clipboard editing. | The demo has one document-wide, single-line note in a canvas popover. Persist each annotation's text, page, geometry and edit history in the host. |

## Connect the document provider

1. Start from `PdfShell.program fonts`. Follow the [embedding guide](../embedding.md)
   to pass the initial model **and** startup commands to `Embed.start`.
   The desktop demo uses `PdfShell.background` to schedule mock renders as
   tasks. Keep the original `Cmd.app` requests for safe-pdf's reference
   monitor so it can inspect each render operation.
2. Interpret each `.app id (.render job)` once. Use the job's page,
   tile column and row, exact density and requested dimensions. Edge tiles
   can be smaller than 512 px. Compute sampling positions from the
   absolute tile origin to avoid seams. Return the original job with the
   image via `.effectDone id reply`. Extend the reply type for failures
   and cancellations before connecting a fallible renderer.
3. Dispatch the jobs returned by **both** `TiledCanvas.State.update` and
   `TiledCanvas.State.receive`. A completion can free capacity for the next
   visible tile. Keep one cache per document lifetime and discard stale
   callbacks when switching documents. Retain only the latest session
   and drain continuations before admitting fresh input.
4. Derive overlay placement from `ContentOverlay.placement` with the
   canvas state and its actual laid-out frame. Use the same placement for
   drawing and hit testing. Bound each mark's device clip to its ink,
   including stroke width. A page-sized clip around a short underline
   makes the reference renderer evaluate the stroke across the page.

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
when full screen is requested. A host using `Embed.start` directly must
reserve and protect that region in its own paint and input paths. Forward
appearance and density changes, and update the canvas scale when the
backing density changes. For AppKit, select `mac := true` in
`PdfShell.program`, publish [the native menu](../../LeanGtk/Backend/Mac/Menu.lean)
from `PdfShell.commands` after a committed frame, and resolve selections
against the installed revision. A menu tag alone conveys no activation.
