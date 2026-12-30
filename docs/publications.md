# Publications, the routing tree and the secure gate

This is the inventory for row 6a of the [verification plan, §6](../review/PLAN.md). It lists every write to the
state that input is routed against and to the secure gate. It separates four events that are easy to confuse:
publication, submission, acknowledgment and display. It then proposes the witness and the statements for rows
6a.init to 6c.press.

It was read from commit `41e614a`. **Nothing here is a new proof.** A theorem is called proved only if it has a
name in [LeanGtk/Spec](../LeanGtk/Spec) or in the named module. The Lean blocks in §5 are sketches. They have not been elaborated.

The main results:

* One private function installs a tree: `installFrame` in [App/Runtime](../LeanGtk/App/Runtime.lean). One function
  removes it: `shutdown` in the same file. No other write found changes which tree is installed.
* The gate is **not** one `SecureAction.run` over all samples of a window. Three places reset it to `{}`. The
  statement in the plan needs reset events (§5.3).
* The stored scale and constraints of a window are not those of its last publication while a change is staged, or after
  some failures. The witness must carry its own copies (§5.1).
* No backend receives an acknowledgment that a certain tree is visible. The theorems can only speak about the
  tree that the toolkit published (§3).
* The rows need files that they do not own: `App/Route` and `App/Host` for 6a.step, and `App/Runtime` for 6a.init (§6).

## 1 · Terms

| Term | Meaning here | Evidence in the code |
|---|---|---|
| Staged | A new scale, size or tree that input does not use yet | `Runtime.State.beforeScale`, `tree`, `dirty`, `stagedDrag`; `previous` in three native backends |
| Published | `installFrame` ran: root, session, scope and front were replaced in one pure step | `Publication.published`, `HostOutput.published`, an element of `Windows.Output.frames` |
| Submitted | A backend handed the pixels to the display system | Differs per backend, §3 |
| Acknowledged | The display system answered something | Differs per backend. Never "this tree is visible" |
| Displayed | Light on the screen, not covered by another window | Never observed. Trust boundary |

## 2 · The writes

The state is `Route.State` in [App/Route](../LeanGtk/App/Route.lean), stored at `host.route` of a
`Runtime.State`. The fields that matter are `root`, `session`, `gate` and `pointer`.
**Layout** is not stored separately: `root` is the positioned tree (`LaidOut`), and `front` holds the pixels.
**Scale** and constraints are in `Runtime.State.cfg.context`.

### 2.1 Tree and lifecycle session

| Definition | Trigger | On failure | Effect on the tree |
|---|---|---|---|
| `Route.State.initial`, `Route.State.empty` | A new window or a closed route | Cannot fail | None installed |
| `Windows.fresh`, used by `openAll` and `arrange` | First launch, a later window, a reopened key | A bad declaration keeps the old roster and windows | None installed, empty session, gate `{}` |
| `Route.present` | Only through `Host.present` | Cannot fail. A focus or editor error is reported, and the tree is installed anyway | **Installs.** `Lifecycle.step` runs once with the new source |
| `Host.present` | Only through `installFrame` | As above. Messages that do not fit are returned in `retry` | **Installs** |
| `installFrame` (private) | `publish` or `fullScreen`, after a complete successful render | Cannot fail | **Installs**, clears `beforeScale` and `dirty`, sets `front`, `tree`, `title` and `published` |
| `Route.close`, `Host.close` | `Runtime.shutdown` | Cannot fail | **Invalidates**: root `none`, session stepped with `none` |
| `Runtime.shutdown` | `publish` when `closing` or `closed`; `Windows.Posting.remove` | Cannot fail | **Invalidates**, also clears `front` and `tree`. The window may stay stored for departure callbacks, but it is not live |
| `failedFrame` (private) | An error from `render` or `fullScreen` | This is the failure path | **Preserves** root, session and gate. Clears `route.scrollTo`, transitions and animation tracks |
| `Runtime.State.keepView`, `rollbackScale` | A failed frame or a refused declaration (`Windows.Posting.show`) | Cannot fail | **Preserves.** Restores `cfg.context` from `beforeScale` |
| `publish`, waiting branch | Messages are still queued or in `retry` | Not a failure | **Preserves**, no publication |
| `publish`, quiet branch | Not dirty and not forced | Not a failure | **Preserves**. Only `applyFocus` runs |
| `Route.deliver`, `batch`, `native`, `cancelPointer` | Native input | A rejected event is reported | **Preserves.** They write `session` back with the same value |
| `Route.requestFocus`, `focusAt`, `State.arm`, `setField`, `pasted` | Focus, drag, field and paste work | Error is reported | **Preserves** |
| `Route.rescale`, `Host.rescale` | `installFrame`, if `beforeScale` is `some` | Cannot fail | **Preserves** the old root for one moment. `Host.present` replaces it in the same pure step. Grab, contest and transfer end |
| `Input.select` (private) in [App/Fast/Input](../LeanGtk/App/Fast/Input.lean) | A reduced pointer batch | Falls back to ordinary routing | **Preserves.** It writes the old root explicitly |
| `Runtime.State.repairScroll` | Preparing a frame | Error goes to `failedFrame` | Writes `root` in a **scratch** route that is never stored |
| `WindowAnimation.State.project` in [App/Animation](../LeanGtk/App/Animation.lean) | Preparing an animated frame | Error goes to `failedFrame` | Writes `layout.root` of a frame value, not of a window |

`Runtime.update` takes the route from the incoming host state and does not change root, session or gate. Scrolling, animation
and local widget state change only the staged `tree` and other staged fields. They reach the root through the next `installFrame`.

`fullScreen` (private) lays out with a smaller area below the trusted bar and installs `guardRoot chrome …`. It passes the
**original** state to `installFrame`, so the constraints of that layout are not stored in `cfg.context`.

### 2.2 Scale and constraints

| Definition | Trigger | Effect |
|---|---|---|
| `Runtime.window` | `.resized`, `.exposed`, `.mapped` | A resize writes `cfg.context.constraints` and `cfg.target` **at once**, before any publication |
| `Runtime.update` | `HostInput.scale`, environment and control changes | Stages `cfg.context`, and keeps the first old context in `beforeScale` |
| `rollbackScale` | Failed frame, refused declaration, shutdown | Restores `cfg.context`, but only if `beforeScale` is `some` |
| `accept` and `commit` (private) in [Mac](../LeanGtk/Backend/Mac/Backend.lean) and [Win](../LeanGtk/Backend/Win/Backend.lean) | Native resize or density change | Stage the new context and put **the new context** in `beforeScale` (ratio 1). The old one is in the backend field `previous`. `commit` restores it after an unpublished, drained budget |
| `resize` and `commit` (private) in [Wayland](../LeanGtk/Backend/Wayland/Backend.lean) | Configure or preferred scale | Same pattern |
| `State.stage` in [X11/Multi](../LeanGtk/Backend/X11/Multi.lean) | `.metadata` action after a publication | Copies the published scale to the wire state. Does not change the runtime |

### 2.3 The gate

`Host.routing` sets `observe := SecureAction.observe` and `permit := SecureAction.permit`. A node is secure if
`NodeId.secureDefault` or the configured predicate says so.

| Definition | Trigger | Effect on the gate |
|---|---|---|
| `Route.track` (private) | The **only** call of `cfg.observe` | One sample at `activation.now`. **No sample if there is no root** |
| `Route.pointer` | Every pointer event, including buttons, scrolling and `.leave` | Calls `track` **before** the event is dispatched, so a press is observed before it is judged |
| `Route.present` | Every publication | One sample with the **new** root and session at the stored pointer |
| `Route.lose` (private) | Raw events that reset input, and `Route.close` | One sample with no point, which ends the dwell |
| `Route.close` | Shutdown | Keeps the resulting gate. A window that never had a root keeps its gate unchanged |
| `Host.rescale` | A published scale change | **Reset** to `{}`. `Host.present` observes right after it |
| `Input.select` | A reduced batch | **Reset** to `{}` |
| `Runtime.Latency.interrupt` in [App/Fast/Latency](../LeanGtk/App/Fast/Latency.lean) | X11 `Taken.start` after skipped samples; Mac `State.interrupted` after merged input; `Latency.step` | **Reset** to `{}` |
| `Route.allowed` | A button press | Reads the gate with `permit`. No write |

These do **not** produce a sample: key and text events, pinches, clock inputs, paste answers, retries, timers, task and effect results.

A reset also sets `last := 0`. That is safe, because a reset gate has no dwell.

### 2.4 Fast paths that production uses

`Runtime.Input.step`, `Runtime.Input.stepAccessible` and `Runtime.Latency.step` are called **only from tests** at this commit
([Tests/App/Latency](../Tests/App/Latency.lean), [Tests/App/IncrementalInput](../Tests/App/IncrementalInput.lean),
[Tests/Core/Sharing](../Tests/Core/Sharing.lean)). Production uses these parts:

| Backend | What is reduced | Protection of the dwell |
|---|---|---|
| X11, `State.permits` and `State.choose` in `Multi` | Moves that a later move supersedes, if latching is on | `Latency.allowed .hover`: not with a secure or otherwise sensitive target. Then also `interrupt` if a sample was skipped |
| macOS, [Mac/Merge](../LeanGtk/Backend/Mac/Merge.lean) and [Mac/Loop](../LeanGtk/Backend/Mac/Loop.lean) | Waiting moves, precise scrolling, changing pinches. On by default (`Config.mergeInput`) | **Not** conditioned on secure targets. `State.receiver` (private) calls `State.interrupted`, so the delay starts anew |
| Wayland, `pointer` (private) in `Backend` | No reduction after decoding. One pointer group is routed by `Route.batch`, all at one clock value | Every event is a sample, but this path does not go through `Runtime.stepWith` |
| Win32, embedding, headless | No reduction in our code. The system or the host may combine moves before we see them | None. Nobody can see what was combined |

### 2.5 Drivers that write runtime state outside `stepWith`

A theorem about `Runtime.History.Run` or `Windows.History.Run` does not cover these by itself. `Runtime.Native.Run` in
[App/NativeHistory](../LeanGtk/App/NativeHistory.lean) does: it is a run of real budgets that may have such a write between two
of them. Row 6.native proves that every run of the three production loops is one (§4, "The native drivers").

| Place | Write | Tree, session, gate |
|---|---|---|
| Mac `accept`, `commit` | Context, target, `beforeScale`; `cfg.host.routing` for the menu | Unchanged |
| Mac `choose` (private) | Queued menu message, activation ledger | Unchanged |
| Mac `State.interrupted` | Gate | Gate reset |
| Win `accept`, `commit` | Context, target, `beforeScale` | Unchanged |
| Wayland `resize`, `commit` | Context, target, `beforeScale` | Unchanged |
| Wayland `pointer` | Routes a group, then `Runtime.update`, `publish` and `finish` | As in §2.1 and §2.3, with several samples in one budget |
| X11 `Taken.start` | Gate | Gate reset. This **is** in the history, as `Change.interrupt` |

[App/Embed](../LeanGtk/App/Embed.lean) and [Backend/Headless](../LeanGtk/Backend/Headless.lean) have no writes of their own.

## 3 · Publication, submission, acknowledgment, display

| Backend | Submission | What comes back, and exactly what it says | Where it can differ from the published tree |
|---|---|---|---|
| X11 | Damage is sent with `PutImage` or shared memory. No damage sends nothing. Queued uploads are dropped when the connection stops | A finished write: the socket took the bytes. A shared memory completion: the server finished **reading the segment** | Requests may still be queued. Another window may cover this one |
| X11 with the Present extension | As above. Present is used **only for `NotifyMSC` pacing**, never for `PresentPixmap` | `CompleteNotify`: a refresh happened for this window and serial. The request is sent **before** the pixels (`State.arm`) | It does not say that the frame was shown |
| Wayland | `Session.flush` attaches and commits if a buffer is free and no callback is pending. `Session.enqueue` keeps only the **newest** waiting image | Frame callback `done`: a good time to draw again. Buffer release: the buffer can be reused | A published tree may never be submitted. For a hidden window the wait has no bound |
| Win32 | `present` in [lgtk_win.c](../c/win/lgtk_win.c) copies to a bitmap and calls `BitBlt` | Return 0: the copy was made and drawing was **tried**. If `BitBlt` fails, it invalidates the window, returns 0, and `WM_PAINT` draws later | `readback` compares the bitmap, not the screen |
| AppKit | [lgtk_appkit.m](../c/macos/lgtk_appkit.m) sets the layer contents on the main thread | Return: the layer was assigned. Not the render server, not the scanout. `lgtk_mac_surface_busy`: the surface is still in use | See below |
| Embedding | The host gets `Batch.present` and draws it | **Nothing.** `Embed.Input.acknowledge` retires an effect, not a frame | The host may draw late or never |
| Headless | `Machine.surface` reads the front | The publication is the display by definition | Nothing physical exists |

**macOS since phase 26.** `Frame.due` skips the call if a frame has no damage and a frame was shown before. `Stats.unchanged`
counts it. The tree, session, menu and accessibility snapshot of that publication are still installed (`mac_present_due`, `mac_present_same`).
So the pixels are the same, but **the trees may differ**. For example, a button is replaced by one with a new lifetime and
the same look, or a transparent layer appears. Routing and the gate use the new tree.
See the [macOS frame plan](macos-frames-plan.md).

On macOS and Win32 an image with width or height 0 is published without any present operation.

**On every backend** the user may press while the old picture is still visible, and the event may then be routed against the new tree.
The dwell reduces this risk for secure buttons only. The start of the dwell is the publication time, not the display time.

## 4 · What is proved and what is open

### Proved

| Subject | Names |
|---|---|
| A hit is geometrically inside and topmost, for any tree | `hit_geometry`, `hit_topmost`, `animated_hit`, `layer_hits` |
| One publication installs the tree it rendered | `publish_snapshot`, `step_snapshot`, `publishWindow_frame` and `WindowFrame` in `App/Runtime`; `window_runtime_frame` |
| `present` and `close`, one call | `routing_present`, `present_root`, `present_registration`, `modal_present`, `modal_focus` |
| Session is unchanged by a pointer batch or cancellation | `routing_order`, `cancelPointer_state` |
| Root and session are unchanged by a focus request | `requestFocus_root`, `requestFocus_registration` |
| A failed frame keeps context, front and queue | `publish_failed`, `publishWindow_failed`. They **do not mention** root, session or gate |
| The owner of a grab is in the installed tree | `State.Anchored` with `native_anchored`, `present_anchored`, `rescale_anchored`, `close_anchored`, `pasted_anchored`, `update_anchored`, `publish_anchored`, `publishWindow_anchored` |
| A grab ends if its owner is gone | `dispatch_repair`, `dispatch_pairing`, `routing_grab` |
| The gate, for a given list of samples | `secure_press`, `secure_replacement`; `alert_secure`, which **assumes** `s.gate = SecureAction.run xs` |
| Reduced input | `incremental_input`, `incremental_guard`, `latency_exact`, `latency_loop_exact`, `latency_loop_pointer` |
| Real run relations | `Windows.History.Run` in [App/History](../LeanGtk/App/History.lean), `Runtime.History.Run` in [App/SingleHistory](../LeanGtk/App/SingleHistory.lean), `embed_history` in [App/EmbedHistory](../LeanGtk/App/EmbedHistory.lean), and the backend histories |
| Which lifetime a stored window has | `Born`, `Selected.stored`, `Selected.departure`, `Selected.failed_paint`, `publication_history` in [App/HistoryOwners](../LeanGtk/App/HistoryOwners.lean) |

### Closed since this inventory was written

Rows 6a.init to 6c.press are proved, in `Spec/Security/PresentedInput.lean`:

* The root, scale and session of each stored window are those of its last successful publication, over whole runs.
* A fresh hit finds the front target of that tree.
* The gate is the replay of the expected samples and resets (`gate_from_presentations`, `gate_from_presentations_hosts`, `gate_fast_paths`).
* A press on a protected target has an uninterrupted rest behind it (`secure_press_reachable`, `secure_press_reachable_single`), and valid presses pass (`secure_press_exact`).

Row 6b.grab is proved, in `Spec/Security/PresentedGrab.lean` and `Spec/Security/PresentedInput.lean`. The list of what every
entry gave to the targets of the pointer is `Runtime.History.Trace` and `Windows.History.Trace` in
[App/Deliveries](../LeanGtk/App/Deliveries.lean):

* Over whole runs, each window lifetime has one trace of presses, observations, releases and cancellations. It ends with the
  grab that the router stores (`grab_trace`, `grab_trace_single`).
* While the holder is in the tree, it alone gets moves, scrolls and the release, wherever the pointer is (`grab_continues`).
* Only a press that hits a view starts a grab (`grab_begins`).
* The holder gets exactly one cancellation if it cannot stay, by the table below (`grab_ends`). Nothing else ends a grab
  (`grab_quiet`).
* The handlers of the holder are told each delivery (`grab_heard`), and every message of a pointer event has a known source
  (`grab_speakers`). A click works (`grab_click`).
* What a protected button sends on release comes from a press that had its rest (`secure_release_reachable`,
  `secure_release_reachable_single`).
* At that release the press was less than `Limits.secureHold` old, and no view published since the press had another layer over
  any part of the button or another text in it (`secure_hold_reachable`, `secure_hold_reachable_single`, `scoped_secure_hold_reachable`,
  `native_secure_hold`). It sends the message of the press (`secure_click_message`).

| What happens during a grab | What the holder gets |
|---|---|
| Its view disappears, or another lifetime takes its place | One cancellation, with the next published view |
| It or a view around it is disabled, hidden or fully transparent, or it is clipped away | The same |
| A `Sheet` opens. It disables everything behind it | The same |
| The policy of protected actions no longer approves it | The same |
| The scale changes | One cancellation, with the view at the new scale |
| The window ends, or loses the focus or its display | One cancellation at once |
| Another view covers any part of it, and it is **protected** | One cancellation, with the next published view, also if the cover takes no input |
| **Another view only covers it**, and it is not protected | **Nothing. The grab stays.** The release goes to the holder. It is no tap if the cover takes input |
| It is **protected**, and the press lasted `Limits.secureHold` (10 s) | One cancellation, with the next clock reading |
| A view fails or is refused, a turn is idle, the focus moves or is repaired | Nothing. The grab stays |
| The pointer leaves the window | The holder sees it. The grab stays |

The covered button that is not protected is the one row that a reader may not expect. The smallest example is a button, a press on it, and then a second
view of the same size on top of it in a `ZStack`. The tests in `Tests/App/Frames.lean` run it. A modal view that wants a
cancellation of such a button must disable what is behind it, as `Sheet` does. A click is not possible through a cover that takes input, because a
tap also needs the holder to be the front view for input at the place of the release. A layer without a handler does not
prevent it (§8).

The loss of a pointing device is not in these runs. Only the Wayland backend reports one, through `Route.cancelPointer`. There it
ends the grab with one cancellation (`Spec.native_device_loss`), and the rest on a protected button is gone.

Two things are told besides the trace: a completed drag of text goes to the drop target, and subscriptions hear every event.

Row 6a.exists is proved for one window, in `Spec/Security/PresentedInput.lean`:

* The first budget publishes a view if the first scene can be laid out and painted, fits the surface, has distinct and
  registered identities and readable settings, and no command comes first (`first_view_exists`).
* Such programs exist without any assumption about layout and paint (`area_view_exists`). The family is every program that
  starts without commands and shows a plain area first (`Node.Area`): a spacer of any size, look, key and handlers. Fonts,
  constraints, scale, clip and policies are free. A hit finds the area wherever it is eligible.

Text, images and nested views are covered by the first statement only. That their layout succeeds depends on the font, and
is tested. The first view of a window set and the full screen view have no such statement.

The rest is counted on the input clock of the window. [embedding.md](embedding.md) requires a fresh reading before each pointer event.

### The native drivers

Row 6.native is proved in `Spec/Security/PresentedNative.lean`. The statements `native_…` hold for every `Runtime.Native.Run`:

* Root, session and published scale are those of the last successful publication (`native_publication`), and a new hit is one in
  that tree (`native_fresh_hit`).
* The gate is the replay of the expected samples and resets (`native_gate`).
* A protected press has rested for the whole delay (`native_secure_press`), and a grab has the guarantees of row 6b.grab
  (`native_grab`).

`wayland_native`, `win_native` and `mac_native` say that every initialized run of the production loop is such a run, with the
policy of the application. So there is one proof of each claim and not three. What differs:

| | Wayland | Win32 | macOS |
|---|---|---|---|
| Unit of input | A pointer group. All its events have **one** time and each is a sample | One record | One record, or several merged ones |
| Samples that we skip | None | None | Merged moves, precise scrolls and changing pinches. The monitor starts anew (`mac_merge_restarts`) |
| Loss of the pointing device | Ends the grab and the rest | Not reported to us | Not reported to us |
| Clock before input | Read after `recv`, and given to the backend before the bytes (`wayland_clock`) | Read after the wait, and given before the record (`win_clock`) | The same as Win32 (`mac_clock`). A record that was read ahead gets the later reading of its own wait |

So each production loop does what [embedding.md](embedding.md) asks from a host: between two inputs there is always a new
reading (`Timely`). What the drivers **assume** and nobody proves:

* The time of a sample is the time at which the loop **read** the event. How long the event had waited in the socket or in the
  queue of the system is unknown.
  * If the move waited, the counted rest is shorter than the real one. A press may be refused that should pass.
  * If the press waited, the counted rest is **longer** than the real one. All four drivers correct this with the stamps of
    the display (next section).
* The system may have joined moves before we see them (`WM_MOUSEMOVE`, AppKit). Such a skip cannot be seen, so it is **not** a reset.
  A compositor may do the same.

### A press that waited

**The defect.** The loop reads a move onto a protected button at 0 ms. The user presses at 10 ms, but the program is busy until 600 ms.
The loop reads the press then, and the button took it after a rest of 10 ms. `x11.latencyLoop`, `wayland.loop`, `win.loop` and `mac.loop` have this as a test.

**What we know.** The display says with a stamp when it made an event. That clock has an unknown origin, 32 bits of milliseconds, and
need not run at our speed. So a stamp is never a time of ours, and only a **difference of two stamps** is used. For an event with
stamp `e` that was read at our time `r`, `r - e` is the unknown difference of the origins plus the time that the event waited.
The least `r - e` of the last seconds belongs to the quickest event. What an event has more than that is its **lag**.

**The rule.** `SecureAction.Arrival` keeps the least value. A press counts as made at `r - lag`. If the rest was long enough at `r` but
not at `r - lag`, the press is **late**. Then the driver interrupts the monitor of this window (`Latency.interrupt`, the reset that
skipped samples already use) and delivers the press. The router then refuses it as it refuses every press without a rest. So:

* The condition is only **added**. `permit`, `Route`, `Runtime` and all statements about them stay as they were. A stamp can never
  make a press pass that did not pass before.
* A press that is not late changes nothing, and no other event is ever judged.
* After a late press the rest begins anew when it was read. The user presses again half a second later.

**The two beginnings of a rest.** One rule covers both, because it moves the press and not the beginning:

| The rest begins with | What the rule gives |
|---|---|
| An event with a stamp | If that event was read at the start of the rest, the two stamps are at least the delay apart. The clock of the display alone shows the rest |
| A publication, a reset, or an event without a stamp | For every remembered event `x` before the press: the press was made at least the delay after the start, if `x` had not waited. If it had, the error is at most the time that `x` waited |

The second line answers "whatever was already waiting when the program published". Such a press was made before the publication, so its
lag is at least the time since then, minus the wait of the quickest event. We do not need to know if the socket was empty.

**Bad stamps.** Every case falls back to the old rule or refuses:

| Case | What happens |
|---|---|
| No stamp (Wayland `enter` and `leave`, a message that Win32 was sent and not posted, an AppKit event with the time 0, a host that has none) | Not heard. The old rule alone |
| Wrap after 49.7 days | All differences are modulo 2³². Our clock counts the time in between, so an idle day does no harm |
| The clock is set back, or runs slower than ours (a remote X server) | Presses look late and are refused. What was heard is forgotten after two stretches of 10.5 s **of the display's time**, so the button works again after at most about 21 s of use |
| The clock is set forward, or runs faster | The least value follows at once. Later events seem to have waited less |
| The clock stands still | 64 equal stamps in a row mean that it says nothing. Then only the last event counts, so the old rule holds and the button can be used |
| A stamp in the future | The press is not late, and the old rule still counts from our clock |
| A synthetic event of another client (`SendEvent`) | It can choose its stamp, but the X11 translator drops it before the monitor. Wayland has no such event |
| XTEST, `zwlr_virtual_pointer` | The server stamps these. Whoever may use them can move the pointer and wait anyway |
| `PostMessage`, `SendInput` | Windows stamps the first when it is posted. With the second a program can choose the time. It can also move the pointer and wait |
| The Mac sleeps | `NSEvent.timestamp` stops during sleep and our clock goes on (as documented by Apple, not tried here). So presses look late as if the display's clock had been set back, for up to about 21 s of use. On Windows both clocks go on |

The forgetting is counted in the time of the **display**. If our clock counted it, a program that is busy for 21 s would forget
exactly when it matters.

**What is proved.** `Punctual` says that a history has no late press, by the rule above. `RestedThrough` is `Rested` with one more
part: `MadeAfter`, the same rest in the time of the display, for whatever real times fit the stamps.

* `press_made`: in every run of a set of windows whose history is `Punctual`, every press that a protected target got has
  `RestedThrough`.
* `press_made_reachable`: every run of the X11 loop has such a history, ordinary, restricted, scoped, and also within a turn.
* `native_press_made` and `wayland_made`: the same for `Runtime.Native.Run` and for every run of the Wayland loop. A press in the
  middle of a pointer frame is covered.
* `win_made`: the same for every run of the Win32 loop. The stamps in it are those of the records.
* `mac_made`: the same for every run of the AppKit loop. A record that stands for several has the stamp of the last one.
  `mac_late_marks`: only a press with a time can be late, and only such a press or a merge starts the rest anew.
* `press_prompt`: presses that did not wait still pass.

**Where the stamp is.** X11 and Wayland put it into the event (`gestureTimeMs`). There the router also measures a tap by it. On Win32
the event has always been without one, and so it stays: taps are measured by our clock as before. macOS does the same. The stamp goes beside the event, only to the
monitor (`SecureAction.dated`, `Runtime.Native.Entry.stamp`).

The proofs need that no input of the display waits **inside** the program between two budgets. This is `Run.calm`.

**What stays open:**

1. The first stamped event that a program ever reads has nothing to be compared with. On Wayland this is a press after an `enter`, with
   no motion before in the whole run. On X11 an `EnterNotify` has a stamp.
2. If **every** event of the last 10 seconds waited, the quickest wait is not seen. The error is that wait.
3. That the shims of Win32 and AppKit pass on the right time is C code. Only CI compiles the AppKit shim, and no test makes
   a real press wait there.
4. A press is judged in whole milliseconds. So it can be refused if it comes less than 1 ms after the delay.

### Open

1. Physical display. This stays a trust boundary.
2. The time that a press waits on macOS and Win32, and the rest of "What stays open" above.

## 5 · Proposed witness and statements

### 5.1 The witness

```lean
/-- What the last successful publication of one window lifetime installed. -/
structure Shown (μ : Type) (lim : Limits) where
  root : LaidOut μ lim
  scale : Scale
  constraints : Constraints
  session : Lifecycle.Session μ

/-- Built from the entries of a run. It must not be read from the final state. -/
inductive Last (o : WindowRoster.Owner) :
    List (Windows.History.Entry σ μ ε ρ lim) → Option (Shown μ lim) → Prop
  -- launch, or the window is not born yet      : none
  -- the entry publishes a frame for `o`        : some, with the values of its `WindowFrame`
  -- `o` is removed or shut down                : none
  -- every other entry                          : the previous value
```

* **`Option` is necessary.** Before the first frame, and if the first render fails, an open window has no tree.
* **The key is the full `WindowRoster.Owner`** (key and birth), not the `WindowKey`. A key can be reused.
* **`scale` and `constraints` come from `WindowFrame.drawn.cfg.context`.** `session` is
  `(Lifecycle.step before (some root.source)).1`, where `before` is the session just before this publication.
* **A frame number already exists** in the running code: `Lifecycle.Session.frame` grows by one for each publication and for a close.
  The accessibility code on macOS uses it. A second number is not needed.
* `Windows.Output.frames` contains no tree and no scale. So the entry must be connected to its
  `WindowFrame`. Reading the tree from the stored root would make the theorem circular.
* `window_runtime_frame` is not enough as this connection. Its `Spec.WindowFrames` says that *some* window state was drawn. It does not
  say that this state came from the prior window of the entry. `App/Publication` also cannot import `Spec`. Use
  `publishWindow_frame` and the real posting (`Selected`, `publication_history`) directly.
* `Runtime.History.Entry` needs the same relation for one window. Its evidence is `step_snapshot`, which already has the session.

### 5.2 `route_last_publication`

```lean
def route_last_publication : Prop :=
  ∀ … (run : Windows.History.Run profile p cfg mode serialize m entries) o w,
    m.state.windows[o]? = some w →
    ∃ last, Last o entries last ∧
      w.host.route.root = last.map (·.root) ∧
      ∀ shown, last = some shown → w.host.route.session = shown.session
```

Also needed: `Last` is functional (one value for each run and owner), a version for `Runtime.History.Run`, and its transfer to embedding
through `embed_history`. The native drivers need their own rows in the coverage table.

**Wordings that are false:**

| Statement | Smallest counterexample |
|---|---|
| Every open window has a last tree | A new window whose first render fails |
| Every stored window has a last tree | A closed window that is kept for a departure callback |
| Published scale = `cfg.context.scale` | A scale input whose budget ends with messages still queued |
| Published scale = `(beforeScale.getD cfg.context).scale` | The same on macOS, Win32 or Wayland, where `beforeScale` holds the **new** context |
| Published constraints = `cfg.context.constraints` | A resize followed by a failed render on X11. Also every full-screen window |
| On macOS, an entry for each record of the shim | Three moves in one wait are one entry, with a restart before it |
| Each Wayland event has its own time | Enter and press in one group have the same one, so the press is refused |
| Published tree = displayed tree | Wayland replaces a waiting image before it is submitted |
| Equal pixels mean equal trees | macOS, §3 |

The plan asks to associate scale and layout with the lifetime. The witness does this. The equation with the *stored* scale
holds only if nothing is staged and no failed resize came after the publication, so it must be a separate statement with that condition.

### 5.3 `gate_from_presentations`

```lean
inductive Observation (μ : Type) (lim : Limits) where
  | sample (x : SecureAction.Sample μ lim)
  | reset

def replay (xs : List (Observation μ lim)) : SecureAction.State :=
  xs.foldl (fun s x => match x with
    | .sample x => SecureAction.observe s x.ctx x.time x.point
    | .reset => {}) {}

def gate_from_presentations : Prop :=
  ∀ … (run : Windows.History.Run profile p cfg mode serialize m entries) o w,
    m.state.windows[o]? = some w →
    w.host.route.gate = replay (observations entries o)
```

`observations` must be defined from inputs, publications and lifecycle, and must not mention a stored gate:

| Event | Observations |
|---|---|
| Accepted pointer event, with a tree | One sample: last tree and session, clock of the budget, new position or `none` for `.leave` |
| Accepted event that resets input, with a tree | One sample with no point |
| Publication without a scale change | One sample: new tree and session, stored pointer |
| Publication with a scale change | `reset`, then one sample at the scaled pointer |
| Shutdown, with a tree | One sample with no point |
| `Change.interrupt` | `reset` |
| Any pointer event or reset without a tree | Nothing |

"Accepted" means after `Validator.run`, which can add synthetic events. Each of them is also a sample.

**`gate = SecureAction.run samples` is false.** Counterexample: the pointer rests on a button, and a published scale change leaves it
on the same button. `Host.rescale` resets the gate, so the dwell starts at that publication. A replay without `reset` keeps the
old start time. The gate follows **every** eligible target, not only secure ones, so an ordinary button is enough. An equal and
useful form is `run` over the samples **after the last reset**. It lets `secure_press` be applied without change.

### 5.4 `secure_press_reachable`

```lean
def secure_press_reachable : Prop :=
  -- For a reachable machine and a button press on a secure target of window `o`
  -- that `Route.allowed` accepts, with `xs` the samples of `o` after its last reset,
  -- including the sample of this press:
  ∃ owner pre first rest, target.id = owner.id ∧ xs = pre ++ first :: rest ∧
    first.time + lim.secureDelay ≤ now ∧
    ∀ x ∈ first :: rest, Spec.SecureAt x owner ∧ first.time ≤ x.time ∧ x.time ≤ now ∧
      -- the tree of each sample is a publication of this lifetime
      ∃ before shown, before <+: entries ∧ Last o before (some shown) ∧
        x.ctx.root = shown.root ∧ x.ctx.session = shown.session
```

What the statement must say honestly:

* **It is about the press.** `permit` runs on button down. The message of the button comes on button up and is guarded by
  the stored approval. A second statement can connect the message to its approved press.
* **"Uninterrupted" means at every observed sample.** On macOS merged positions are not observed, and for that reason the gate is reset.
* **Time is the input clock, not real time.** Samples use `activation.now`. Counterexample for real time: an embedding host sends a move at
  real time 600 ms without a new clock input, while the last clock was 0. It then sends clock 610 ms and a press. The press is permitted after
  a real rest of 10 ms. The [embedding guide](embedding.md) must require a clock input before each pointer input, or the claim must exclude this.
* **The delay must be positive.** With `lim.secureDelay = 0` the claim is empty. `Limits.WellFormed` excludes it.
* **It does not say that the button was visible on the screen** (§3).
* **It needs an example that succeeds**, so that it is not vacuous. Keyboard and accessibility cannot activate a secure button:
  `Route.keys` excludes it and `A11y` offers no `activate` for it. So the example must be a pointer press.

### 5.5 Acceptance traces with a disagreement

Row 6c.test must record these cases. In each one toolkit publication and display disagree:

1. Wayland: two publications while one frame callback is pending. The first is never submitted.
2. macOS: a publication with a new lifetime and equal pixels. It is counted in `Stats.unchanged`.
3. X11: the display connection stops after a publication and before its upload.
4. Win32: `BitBlt` fails and `present` returns 0.

## 6 · Which rows can go together

| Group | Rows | Why |
|---|---|---|
| **A**, one worker | 6a.init, 6a.step, 6a.run, 6b | One induction. The invariant of 6a.init has no use before the step cases exist. 6b applies `hit_geometry` and `hit_topmost`, which hold for every tree, to the witnessed one |
| **B**, one worker, after A | 6c, 6c.gate, 6c.press | One definition, one induction and one use of `secure_press`. A separate 6c would fix `observations` before anybody has tried to prove it |
| **C**, separate, after A | 6b.grab | Another kind of proof: continuity or cancellation of a recipient. It starts from `State.Anchored`, `dispatch_repair` and `routing_present` |
| **D**, separate | 6c.test | Tests only. Someone who did not write the proofs should write it. The traces can be prepared during B |
| **E**, alone | 6.exit | Shared documents and the ledger |

This is five tasks instead of ten, and B and C can run at the same time.

**The `Owns` column must change first.** Group A needs `App/Route` (a public preservation theorem from `Tame`), `App/Host`, and
`App/Runtime` (the session in `WindowFrame`, and root, session and gate in the failure theorems). Today 6b.grab owns `App/Route`, so A and C
must not run at the same time. B should own `App/Publication` and `Security/PresentedInput`. C then needs its own specification group,
because two tasks never share a group file.

**What a merge must not lose:**

* 6a.step names failures, scrolling, animation, scale rollback, local state, retries and incremental paths. The report of A must name one lemma for each.
* The dependency of 6a.run on 3a.x is met: 3a.x is done.
* 6c.press depends on 6b.grab in the ledger. The press itself does not need it. Only the later message does.
  Keep the dependency if the final claim includes the message.
* **The native drivers were in no row.** Row 6.native now covers the Wayland pointer path, the staging on macOS, Win32 and
  Wayland, and the reset after merged input on macOS (§4).

If group A turns out to be too large, split it between the single-window runtime and the window set. Do not split it between
initialization and step.

## 7 · How to check this inventory again

Run from the root of the repository. Ignore `LeanGtk/Proofs` and `LeanGtk/Spec`. The searches look for record updates, not only
for calls of named functions.

```sh
# Every tree, gate and observer
grep -rnE --include=*.lean '\broot :=|\broot, |SecureAction|\.observe\b|\bgate\b' LeanGtk

# Record updates of the relevant fields in the application layer
grep -nE '\bwith\b.*(root|gate|session|pointer|route|scale|layout|host)|\b(root|gate|session|route|host\.route|scale|layout|frame|shown|viewport) := ' \
  LeanGtk/App/{Route,Runtime,Host,Windows,Embed,WindowRoster,Animation,ScrollMotion,Frame}.lean LeanGtk/App/Fast/*.lean

# Callers of the installing, closing and resetting functions
grep -rnE --include=*.lean 'Route\.(present|close|refresh|State\.initial)|Host\.(present|refresh|close|relayout)|\.gate\b|route\.root|route\.session|\.interrupt\b' LeanGtk apps Tests

# Writes by drivers to the runtime state
grep -rnE --include=*.lean 'beforeScale|rollbackScale|cfg\.context|cfg\.target|host\.route|runtime\.(host|focus|dirty|cfg)|runtime :=|\.closing :=|closed := |with cfg|state\.windows :=|windows\.modify|previous :=' LeanGtk | grep -E ':=|modify'

# Writes to the window map
grep -nE 'host := |host\.|windows := |windows\.(modify|insert|erase|filter|map)|\.insert |\.erase' LeanGtk/App/Windows.lean

# Production callers of the fast paths
grep -rnE --include=*.lean 'Input\.(step|dispatch|stepAccessible)\b|Latency\.(step|allowed|interrupt)\b' LeanGtk apps Tests
```

A text search cannot find a write through a whole-record value, such as `runtime := some rt`. For these, the callers were read by hand.
The induction of group A is the real check: a missed write in a covered transition makes it fail.

## 8 · Runs in which the publication and the display disagree

Row 6c.test. These are the cases of §5.5 and those found while testing. Each named test runs both sides: a protected press one
nanosecond (macOS: one millisecond) before the end of the rest, and one at its end. In every case the rest counts from the
**publication**. So a press can be accepted on a button that nobody has seen for the whole rest, or at all.

| Case | What the toolkit does | What the display has | Test |
|---|---|---|---|
| Delayed frame: messages are still queued | The old tree stays. A press belongs to the button that is shown. The rest of the new one starts with its publication | The old picture. **No disagreement** | `app.frames`, "a press during a delayed frame belongs to the shown button" |
| Failed redraw | Tree, message, rest and held press stay. In a set of windows, the others go on | The old picture. **No disagreement** | `app.frames`, "a failed redraw …" and "a view that cannot be made …"; `app.windowRuntime` |
| Wayland: the frame callback is late, or never comes | Trees go on being published, and the newest picture waits. A press is accepted after the rest | The last picture that was committed. With the next callback only the newest one is sent | `wayland.loop`, "a published button whose picture waits" |
| X11: the output waits, or the connection stops before the upload | The tree is installed before the picture is sent | The old picture | `x11.latencyLoop`, "a tree whose picture is never sent" |
| X11: the server refuses a picture in shared memory | The tree stays. All windows are painted again once the refusal is read. The rest does not start again | The old pixels until the repair | `x11.shmLoop`, "a refused picture …" |
| X11: the server refuses an ordinary `PutImage` | The error ends the connection. No later press is routed | The old picture, then nothing | `x11.shmLoop`, "an unrelated error still closes" |
| macOS: a new lifetime with equal pixels | The new tree is installed and the rest starts again. No picture is handed over, and `Stats.unchanged` counts it | The same pixels. The user cannot see that the button is another one | `mac.loop`, "a secure view that is replaced by one with the same picture" |
| Win32: `BitBlt` fails | `present` returns 0, and the window is invalidated | The old picture until `WM_PAINT` | **None.** It needs Windows and a desktop that is not displayed. Read in the C source only |

H-8 speaks of the published tree, so none of these runs contradicts it. A rest that counts from the display would need an
acknowledgment that §3 shows no backend gives.

### Covers and long presses

Three rules hold for a **protected** button only (a `secureDefault` one, or one that `routing.secure` names). Other buttons keep the
behaviour of §4: a press has no time limit, and only a cover that takes input prevents the click.

* **A cover refuses the press and ends the hold.** A layer covers the button if it is painted later and its visible frame meets the
  visible frame of the button, wherever the pointer is and whether the layer takes input or not (`SecureAction.Uncovered`). The hold
  does not come back when the cover goes away. The content of the button is no cover, and its pressed and focused look is none
  either. A layer that is hidden, has opacity 0, is clipped away there or only touches the edge is none.
  *Harmless cases that are refused too:* a badge that overlaps a corner of the button, a sticky header or a tooltip over a part of
  it, and an invisible container or `Spacer` that is painted later, because a frame counts and not its pixels. Put a badge **inside**
  the button. Tests: `app.frames`, "so does one over the edge of the button"; `event.secureAction`, "what covers a part …".
* **The picture counts too, for the rest, the press and the hold** (`SecureAction.Pictured`, `secure_unpainted`, `screen_composed`). The
  button and all views around it must be fully opaque, and nothing that is painted later may touch its visible frame:
  no text whose ink leaves its own frame, no view that is just entering or leaving, no bar of a full screen. There is no tolerance.
  - *A view that leaves over the button* counts until it is gone, with what it still paints. Then the full rest begins.
  - *A button in a view that is just entering* counts as not shown until the transition is over, also if it only slides. Then the full
    rest begins.
  - *A button that is always translucent*, or in a translucent view, **can never be pressed**.
  - *A layout animation* (`.animation` on a view that moves or grows) is no transition. The button keeps its identity, so the rest and
    the hold go on, and it can be pressed while it moves under the pointer and afterwards.
  - *Its own looks* never count: focus ring, hover and pressed colours and their animation.
  - *Neighbours:* the borders and focus rings of the stock widgets stay inside their own frames, and there are no shadows. So a widget may
    even touch the button. Only the ink of a text leaves its frame: an overhanging "j" by less than a pixel, the accents of "Ế" by less than
    4 pixels in the stock fonts. 8 pixels, the usual spacing of stacks, are enough. Text with many stacked accents has no such limit.
  A drawing of an entering view is judged by the box around each of its commands, so it can block the button without need, never the reverse.
  *Cost,* measured in compiled code on 2026-12-30 on an 8-core aarch64 machine under load: nothing measurable for a pointer move if the views painted later stay
  away from the button. If their common box meets it, a move costs up to twice as much, also over a button that is not protected: 229 µs
  instead of 130 µs with 1,000 views, 2.5 ms instead of 1.3 ms with 10,000. A publication during a hold costs under 0.3 % more.
  Tests: `painted` and `good` in `Tests/Kit/HeldButton.lean` on every loop; `widgets.modal` for an alert that fades in, for the
  distance and for every button of the programs in `apps/`.
* **A press lasts less than `Limits.secureHold`, 10 seconds.** At the limit the clock cancels it, and the release sends nothing. The time
  counts on the input clock of the window, from the reading that came before the press. The limit is a deadline of the window
  (`Route.deadline`), so a waiting loop wakes up and draws the button as not pressed. If the program was busy, then the reading
  before the release cancels first. Test: `app.frames`, "at the limit it is none".
* **The stamps of the display count too** (`secure_stamps_short`). A program that was stuck reads a long press and its release together, so by
  our clock nearly no time passed. If both have a stamp and these are `Limits.secureHold` or more apart, the release is a
  cancellation. The stamps count whole milliseconds and wrap after 2³², about 49.7 days. If the release has the earlier stamp, the clock of the display went back.
  Then, and if a stamp is missing, only our own clock counts. X11 and Wayland give both stamps to
  the router. On Windows and macOS the events have none, so the driver remembers the stamp of the last press of each button. Just before a
  release that comes too late it marks the hold (`Runtime.Native.spend`), and the router cancels it (`native_stamps_short`, `win_made`, `mac_made`).
  On X11 and Wayland no press is ever marked (`secure_press_kept`, `scoped_secure_press_kept`). Not proved for whole runs on Windows and macOS: that
  the driver marks no other press. If it did, a good click would be lost. The stories test this.
  Tests: `app.frames`, "the stamps of a protected press …", and the stories of `Tests/Kit/HeldButton.lean` on every loop.
* **The click sends the message of the press** (`secure_click_message`, `secure_message_kept`, `secure_click_counts`). If the program
  gives the button another message while it is held, the new one counts from the next press. What was kept is gone when the hold ends
  (`secure_press_kept`).
* **Another visible text ends the hold** (`secure_change_ends`). "Pay 5" that becomes "Pay 5000" under the finger sends nothing. Compared
  are the texts that are drawn in the button, in order, and its names for screen readers. A password counts as its bullets. The
  pressed look is no change. *Harmless cases that are refused too:* a countdown or a clock **inside** the button cancels every press that
  meets a tick, so put it beside the button. *Not compared:* texts beside the button, pictures, colours, and what a `Canvas` draws.
  A button that gets another meaning in one of these ways needs a new key.
* **Use the button's own action, not a gesture.** Another text ends a gesture (`onGesture`) and a drag of the button too, also between the
  two taps of a double tap. The program may hear that the gesture was cancelled, never that it succeeded. But if the text stays
  the same, a gesture and a drag send what the view says **now**, not at the press. A host with its own `routing.handler` decides
  itself what a release says. Tests: `app.frames`, "the message of a protected press …" and "a gesture on a protected button …".
* A press that came too early never becomes a click, however long it is held.
