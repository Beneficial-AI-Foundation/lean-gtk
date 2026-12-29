# How an activation reaches a handoff

Source audit for [review priority 3](../review/PLAN.md#3-authorization-history) at
`ebb9bd7`. The tables name **proof obligations**. Only results explicitly marked
as existing are evidence today. None of the tables establishes executable safety.

## Why the old run relation is insufficient

Take a [Windows.Run](../LeanGtk/App/Windows.lean) witness for a machine `m`
with a live owner `o` and `m.state.windows[o]? = some w`. A first greeting
window before any input suffices. Form the following values mathematically.

1. Let `a = w.host.route.activation`. Evaluate `a.choose .mouse` to obtain
   `(b, some token)`. This public operation on [Activation.State](../LeanGtk/App/Activation.lean)
   increments `issued`, records the old serial at `a.now` and leaves time unchanged.
   Thus `b.accepts lim token = true`, including for a zero-length window.
2. Set `w' = {w with host.route.activation := b}`. Set
   `next = {m with state.windows := m.state.windows.insert o w'}`.
   Leave the token out of the application model. No menu or pointer event occurred.
3. Apply `Windows.Run.host` to the original witness. Model, declarations,
   configuration scale and `Machine.waiting` are definitionally unchanged.
   The latter reads only `pending ++ staged.reverse`. The clipboard equality
   holds by reflexivity on the left of the disjunction. The same message,
   receipt and slot histories now witness a run with the extra record.
   In a fresh window this even places issuance ahead of the global serial.

The same construction can replace a presented route's root with `none`.
These are counterexamples to inferring history from that relation, not reports
of application code mutating the running host. Private token constructors do
not prevent the construction. A negative control should accept the first
example under the old rule and reject it as a host-only step of the new
relation. An actual qualifying input may of course change the ledger.

## What to record

Fix the program, mode, limits, configuration, serialization flag and, where
applicable, profile at startup. Index a logical history by the full
`WindowRoster.Owner` (key and generation). Retain retired histories for
witnesses and pending departure callbacks. Record the actual source of a
validated event separately from its receipt, successful decision, transfer
start and observable result. Do not log payloads at runtime.

Derive each transition from the exact function call, including its arguments
and result. Failure paths must account for the last committed state, any
earlier outputs and the real termination or recovery action. A failed call
returning only an error supplies no replacement state. Prove projection of
ordinary window turns to `Windows.Run.start`, `.step` and `.resume`. Use
`.host` only after proving its equalities for a specific intervening operation.
A policy refusal can change the transcript, so establish a separate restricted
relation where projection would require an equality that is false.

## Shared-model window machine

Sites in [App/Windows.lean](../LeanGtk/App/Windows.lean), in execution order.
The middle column proposes local lemma names, all pending.

| Site | Required lemma | What must follow from the call |
|---|---|---|
| `start`, `openAll`, `fresh` | `windows_initial_history` | Initialize empty owner histories at tick zero and the global serial. Cover the first resume and initial commands. Existing `start_ok` gives an intermediate machine with no accepted token. |
| `step`, `accept`, `target` | `admit_history` | Reject busy or stale addressed work. Native, service, task/effect completion, acknowledgment, paste and scale install input for later processing. Admission itself mints nothing. Existing `step_ok` and `accept_addressed` expose the split. |
| `assistReply`, `assist` | `assist_history` | Lifetime, expected description and action checks lead to no change, a retry or a focus/dirty edit only. |
| Other `accept` branches | `broadcast_history` | Clock updates the global scheduler and queues per-owner clocks before callback retry. Appearance changes environment and queues notifications. Reopen, pump and quit change control state only. Preserve all window ledgers until served. |
| `resume`, `advanceWith`, `serve`, `Machine.single` | `reserve_history` | At each actual drain reserve the current global serial before dispatch. Missing owners and empty work issue nothing. Existing `Activation.State.reserve_accepts` preserves acceptance. |
| `drain`, `capture`, `absorb` | `drain_history` | Use the selected window's actual validated inputs. Replace that window, set the global serial to its resulting issued count and retain the suffix, retry or pump at the right owner. Prove the global bound for every stored window including departure state. |
| `commandWork`, `issueOne`, `retired`, `issueAll`, `flush`, `place` | `issue_history` | Preserve records of issuance. Track accepted, refused and blocked commands in order. Associate the original owner, token, operation and payload with either output or slot. Include retired effects and quit. Existing `window_runtime_authority` concerns local decisions. |
| `nextDelta`, `arrange`, `candidate`, `decide` | `reconcile_history` | Reuse only identical owners. A new generation starts from `initial.tick lim s.global.clock.now`. Account for declaration failure using the surviving old slots. |
| `Posting.remove`, `Posting.show`, `repaint`, `publishWith` | `publication_history` | Account for shutdown, temporarily retained departures, unchanged views, failed repaint and successful presentation ticks. Retire authority on loss of liveness even if the stored ledger survives. Include subscription registration, newly queued work and the last close's second command flush. |
| `finish`, `point`, `ask` | `output_history` | Preserve authority through scheduling and cursor changes. Attribute field ticket selection to its owner even when the clipboard slot is outside output records. |
| `Machine.completeClipboard`, `completePaste` | `completion_history` | Release the matching slot only when idle. Reconcile suppression, stale owner, stopping, ordinary retry and ticketed paste without minting. Preserve the waiting command suffix. |
| `Machine.fileTargets`, `fileDrop` | `drop_history` | Existing `Machine.fileDrop_queued` gives state equality and a retry. Also show unchanged waiting commands and slot for projection. |
| `Restricted.start/step/resume`, `checkedFlush`, `issue`, `checkedAsk`, `redact`, session completions | `restricted_history` | Carry the same profile through both flush sites, field tickets and completion. Refusal or redaction cannot introduce a grant. Preserve the source privately before redaction. |

## X11 driver transitions

[XHost.run and turn](../LeanGtk/Backend/X11/Host.lean) drive
[Multi](../LeanGtk/Backend/X11/Multi.lean) even for one Hello window.
Use existing `Multi.Turns` for arbitrary successful prefixes after startup.
Its output list flattens window reports. Keep a companion witness for each
actual input and full output, including internal actions with no report.
Existing `step_moves` covers waiting-input order. It cannot identify every
internal handoff.

| Site | Required lemma | Transition to account for |
|---|---|---|
| `start`, `startWithInputMethod`, `share`, `pace`, `latch` | `multi_callbacks_fixed` | Establish and preserve the installed launch, advance and resume functions, program and mode. Include the IBus connection failure fallback. No application ledger exists before launch. |
| `step`, `State.accept`, `read`, `events`, `refresh`, `filter` | `multi_admission_history` | Show which wire, service, clock and IBus inputs wait. Queuing, held keys, retry, stale owners and bypass must not independently mint. Account separately for stop. |
| `State.turn` launch, `config`, `commit` | `multi_launch_history` | Initialize exactly once through the installed `Windows.start` with serialization. Capture its first outputs. Commit the returned machine or account for shutdown slot clearing. |
| `State.run`, `deliver` | `multi_budget_history` | Project busy resume, tick, IBus drain, scale and ordinary delivery to the installed functions. Include no-event and stale-scale branches. |
| `State.ordinary`, `take`, `choose`, `Taken.start` | `multi_taken_history` | Exclude skipped samples and stale recipients. Existing `Runtime.Latency.interrupt` resets the dwell gate only. Account for generated disconnect on empty input. |
| `State.observe`, `timed`, `arm`, `hear`, `relink` | `multi_drive_history` | Show that setting `Machine.drive` changes no ledger. Apply the actual clock through the later input budget. Keep pacer state separate. |
| `State.dropDrive` | `multi_drop_history` | Only completed checked XDND delivery may install the machine returned by `fileDrop`. Repair and refusal do not deliver. |
| `State.clipboard`, `beginSelection` | `multi_selection_history` | Recheck liveness and tick a copy of the source ledger at `now - epoch`. Distinguish a successful claim or conversion from refusal and waiting for wire cleanup. The legacy uncredentialed read has no mint requirement. |
| `finishSelection`, `State.clipboard`, `commit` | `multi_reply_history` | Match owner, tag and channel, or handle immediate submission failure. Apply the exact completion before resume. A prepended denied receipt is backend output, absent from the raw resume transcript. |
| `State.stop`, `commit` on exit, `finish` | `multi_shutdown_history` | Show exactly when the slot is discarded, the wire is disconnected or closed and a runtime remains. No new ledger on error. |
| `State.turn` loop, `external`, `output` | `multi_turn_history` | Compose the preceding lemmas over the actual bounded loop. Prove remaining work preserves the machine, including stage, fill, attach, pacing, cursor, settings, display, selection and drop writes. Relate stripped frames, plan and exit to full reports. |

### From a receipt to the first byte

The following results are checked for the X11 desktop service path. The
display socket uses a different writer, including for X11 selection
requests. A handoff to `submitSelection` establishes no fresh deadline
at the display socket.

* [`service_source_history`](../LeanGtk/Backend/X11/SourceHistory.lean)
  starts with the desktop and portal service initialization and follows a
  finite host prefix to a live service. The service can have collected the
  display batch or still be waiting to do so. The witness retains the
  installed window history and ordered records for that connection.
* [`Evidence.pump_handoff`](../LeanGtk/Backend/X11/HandoffHistory.lean)
  distinguishes session startup, protocol replies, allowlisted controls
  and protected singleton messages. `Handoff.application_pending` uses
  the generating application update and pending flag together. A protocol
  reply can retain an old flag. The resulting `Emission` links the exact
  FIFO submission and owner generation to the later check, operation,
  prepared payload, wire bytes and tracked reply serial.
* [`service_offset_history`](../LeanGtk/Driver/WriteHistory.lean) applies
  to each scheduled service write, including one followed by an error.
  `Emission.authorized_at` recovers the exact buffer and a
  [`PermitAt`](../LeanGtk/Backend/X11/HandoffHistory.lean) witness for a
  successful first-byte decision. The latter includes a settled machine,
  the live owner, the same prepared request and a validated mint in that
  machine’s input history. The ledger advances to at least the maximum
  of the display clock and the attempt time relative to the display epoch.
  The deadline includes its final instant. `Emission.approval_expires`
  shows why even an unchanged display snapshot needs a new check.
* `Emission.progress_plan` reconstructs each earlier scheduled write and
  cursor from the same frame. A reported count of zero preserves the
  pump. At offset zero the next attempt still requires a sample. A
  positive offset equals the accumulated counts for that frame and
  selects its remaining bytes without a new permit. The checked word
  conversion cannot turn a continuation into a new start.

The [production operations](../LeanGtk/Driver/Run.lean) bind service
writes to [`Socket.writeChecked`](../LeanGtk/Driver/Posix.lean).
`operations_service_write` and `Socket.writeChecked_zero` identify the
Lean IO action. After checking that the locked descriptor is open, that
action reads the clock again and uses this sample, independently of the
earlier scheduling time. A denial raises an error before the send.
`Socket.writeChecked_resume` passes the original buffer and positive
cursor to the sender under the same lock.

The OS may suspend the process between the check and the native send.
No bound on that gap or on delivery time follows. The clock, lock,
descriptor handling, native send and accuracy of the returned counts
remain trusted. The history accepts external replies, so an acknowledgment
alone proves neither a previous permit nor peer receipt.
[Private socket tests](../Tests/Driver/Posix.lean) exercise refusal under
backpressure and continuation after a partial send on POSIX platforms.
The Windows shim refuses this socket-pair API.

## Single-window runtime and adapters

| Site | Required lemma | Specific obligation |
|---|---|---|
| [Runtime](../LeanGtk/App/Runtime.lean) `startWith`, `startOwned`, `stepWith` and ordinary/local wrappers | `single_initial_history` | Begin with the actual model and command source. Include the first pump, and retain only the actual deferred suffix and continuation on retries. |
| `State.dispatchHost`, `heed`, `receiveInput` | `single_input_history` | Drag arming and scale-to-resize retry preserve authority. Apply existing [Host.input_activation](../LeanGtk/App/Host.lean) to the adjusted host and input. Native input uses validator output and a clock tick. Task, effect, acknowledgment, appearance, paste, retry and pump cannot mint. |
| `update`, `publish`, `publishWindow`, `finish` | `single_publication_history` | Preserve the post-input ledger through message drain, command issue, focus and scale repair, blocked publication, `keepView`, failed frame and shutdown. [Route.present](../LeanGtk/App/Route.lean) ticks at the host clock. `Route.close` keeps the ledger, so a live-owner check is still required. |
| [Headless](../LeanGtk/Backend/Headless.lean) and `Headless.Multi` | `headless_history` | Relate each `start`, `send`, `settle`, paste answer and fullscreen callback to its respective single or window budget. Account for continuation exhaustion. Scripted input does not witness physical origin. |
| [Embed](../LeanGtk/App/Embed.lean) `start`, `Session.select`, `step`, `pack` | `embed_history` | Start from the host-supplied model and commands. Respect resume exclusivity. A legacy clipboard reply is an arbitrary message retry. Ticketed paste is separate. Neither proves a host grant. |
| [X11.Backend](../LeanGtk/Backend/X11/Backend.lean) `start`, `step`, `nextInput`, `commit` | `single_x11_history` | Cover discovery, launch, queued events, disconnect and retries separately from Multi. |
| [Mac.Backend](../LeanGtk/Backend/Mac/Backend.lean) `start`, `accept`, `step`, `commit`, `restore` | `mac_history` | Cover decoded records, focus and accessibility actions, About, magnification, fullscreen, appearance, resize rollback, pending events and clock origin. Include `tell`, `give`, `leave`, `write`, `deliver`, `paste` and direct advances. |
| Mac `accept` menu branch, `late` and `choose` | `menu_history` | Check installed service, revision and row. Successful choice uses the ledger ticked at the host clock and installs the returned activation before enqueuing the message. After #62 use `menu_choice_late` and `mac_menu_delivered`. For a retained revision match the enabled row to the current group, key, title and hint, then use the current message. Reject missing or mismatched rows. Compose `menu_choice` and `menu_activation_trace` with the loop that delivers the record. Keep mouse/key causes separate from ordinary input and exclude other causes from minting. |
| [Win.Backend](../LeanGtk/Backend/Win/Backend.lean) `start`, `accept`, `step`, `commit` | `win_history` | Account for decoder state, queued events, staged geometry, rollback and epoch. Cover `deliver`, IME `write`, UI Automation `resume` and `focus`. No grant from a message or focus change. |
| [Mac.Loop](../LeanGtk/Backend/Mac/Loop.lean) and [Win.Loop](../LeanGtk/Backend/Win/Loop.lean) | `mac_transfer_history`, `win_transfer_history` | Connect `State.install`, `planned`, `plan` and callbacks to the actual backend. Include drops, dialogs, cancellation, stale completion and lost service. Derive authority at `transferClock` or `permission` and distinguish native execution. |
| [Wayland.Backend](../LeanGtk/Backend/Wayland/Backend.lean) `start`, `step`, `accept`, `inspect`, `receive`, `resize`, `commit` | `wayland_history` | Discovery precedes launch. Cover staged geometry and rollback, config confirmation, `proceed`, `keymap`, `served`, epoch shifts, descriptor loss and `lose`. |
| Wayland `deliver`, `pointer`, `repeated` | `wayland_batch_history` | Grouped samples use `Route.batch` directly. Cancellation uses `Route.cancelPointer` with reconstructed repairs. Prove replay over the validated sequence even though this path bypasses `Runtime.receiveInput`. Repeated keys confer no fresh activation. |
| Wayland `serve`, `Clips.take`, `pasted`, `reply`, `State.turn` | `wayland_transfer_history` | Include the #55 clipboard path. Check the ticked ledger at copy admission, then track deferred transfers and distinguish callbacks from field tickets. Cover malformed replies and closure. Existing `wayland_copy_gate`, `wayland_paste_checked` and `wayland_paste_ticket` supply local facts. |
| [Wayland.Loop](../LeanGtk/Backend/Wayland/Loop.lean) `start`, `State.install`, `follow` | `wayland_loop_history` | Relate `step`, `serve`, `paste`, `again` and `take` to backend calls. Track descriptor and transfer identity through short reads, partial writes, expiry, disconnection and disposal. |

## Exit evidence still required

Derive `live_ledger_replay`, `serial_unique_across_windows` and
`handoff_has_mint` without a supplied replay hypothesis. Exercise two
interleaved windows, a reservation gap, close and reopen of the same key,
backward clock samples, exact deadline and the next tick, delayed replies,
expired retries, partial writes and the separate menu path. Pair a denial
with a successful handoff on each supported path. A modeled gesture does
not establish physical origin or consent to a particular operation.

## Current proof coverage after wave 26

The initialized window run now supplies the replay equality in
`live_ledger_replay`. The proof uses the event's position in both validator
output and the application report. `serial_unique_across_windows` compares
arbitrary prefixes of one run, including expired mints and retired owners.
`Run.release_checked` recovers the issuing command for a privileged report or
a newly occupied slot. `Iteration.multi_iteration_history` and
`Iteration.multi_iteration_failure` relate one X11 iteration to runtime stages.
Composing the loop and relating each backend handoff to its mint remain open.

Wave 27 adds `Iteration.multi_step_history` for one bounded turn and
`step_error_iff` for the exact error, including guards and remaining fuel.
`multi_prefix_history` covers the broader admitted prefixes. In the portal,
`first_byte_validated` derives a matching mint from an initialized run and
the pure check. `expired_first_byte` rules out a late retry of that request.
The service queue and transport still need to connect this check to a write.
The `app.activationHistory` suite exercises a reservation gap, replacement,
clock rollback and expiry with a run proof at each prefix.

Wave 28 connects initialized multi-window X11 starts to finite scheduler
runs through `Iteration.multi_host_history`. `Path.running` recovers the
window history once a runtime exists. `State.sent_queue` and
`portals_selected_aligned` preserve the order of captured portal records,
even with inserted denials. A complete ordinary batch can collect records
with no display bytes. Proving that the driver advances or exits after
collection requires the control flow in `Host.turn`.
For a single window, `Runtime.History.step_position` identifies the native
input and validator event position. `step_actions` accounts for publication
and shutdown. Initialization and cross-step command provenance remain open.

### X11 host dispatch review, wave 29

The host uses `Batch.write` for every display batch. The first check is
`State.sent` on the submitted count. Invalid counts, timeouts and stalls
propagate through `Ops.checked`. Short writes keep the output and cursor.
A completed ordinary batch makes the reports available to `commands` and
collects service records even for an empty display payload. Exit goes
through farewell. Otherwise `Batch.advance` uses the next input and fresh
clock after exchange. `Batch.Driven.history` separates completed outputs
from the pending occurrence. It quantifies over exchange results and does
not prove the IO interpreter follows the supplied continuation.

The change adds no grant. Restricted startup still checks the policy and
rejects a portal grant before display discovery. It uses bundled fonts,
no shared memory and no service peer. The display-only greeting runs with
the infrastructure grants. `Tests/App/Capabilities.lean` exercises that
path and the rejected configurations. Report selection, unserved
receipts, unsolicited input, removed owners, memory release and peer
cleanup keep their existing order. The guard now also mutates the
short-write branch to detect premature completion.

`portals_permit_validated` uses the permission sample, which can be later
than the scheduling sample. Stale owners and expired retries cannot pass
the protected check. Queue origin and native send timing remain separate.
In a single window, `step_privileged` and `retry_guarded` identify commands
and approvals or refusals. A missing continuation still permits deferred
commands, so subsequent inputs must preserve the command suffix.

### Queue, portal and single-window evidence, wave 30

`State.serviceStep_consumed` identifies the submitted head and snapshot for
a surviving service under `State.Scheduled`. The driver must establish this
schedule because an arbitrary call to `serviceStep` could supply a different
input. `Connection.first_byte` identifies the accepted portal job, exact
prepared request and singleton method at dispatch, then the live owner,
same request and validated mint at the pure byte-zero check. Control
calls, actual pump framing and the link between these histories remain open.

`Runtime.History.Run.receipt_history` derives the single-window mint at the
issuing prefix. `receipt_position` locates the command in the concatenation
of initial and subsequently created commands, accounting for the remaining
retry suffix. Backend-specific transitions still need their own refinements.

### Service reply review, wave 31

`serviceTurn` selects work once. `serviceIO` can supply only the corresponding
reply type. For a submission it supplies entropy when requested. A blocked
read changes nothing, an empty read signals EOF, and transport errors retire
the service. A close failure can add a diagnostic without restoring it.
`serviceDecision_iff` and `serviceTurn_change` link those responses to
scheduled transitions. The caller still supplies IO results.

Restricted startup has no portal peer. In desktop mode, `serviceIO` passes
the selected bytes, offset and `s.permit x out` to the checked write. The
concrete POSIX operation rejects an expired start under the descriptor lock
and allows an authorized start. The private portal test exercises both.
A guard mutation replaces that permit with unconditional approval.
`Reachable.fresh_write` derives offset zero even for handshake bytes.
`pending_step` preserves batch identity until completion. The pump consumes
acknowledgment counts from the transport. No proof here bounds scheduling
between the clock sample and native send.

`config_controls` and `Connection.observed_method` distinguish typed control
traffic from protected portal calls, including dismissal on farewell.
Serialization and the link from the surrounding exchange to the initialized
driver remain open.

### Exchange and selection review, wave 32

The private X11 turn carries `Batch.Reached` from startup. On each return
it records the checked retry or the successful advance. The display, IME,
job reply and cleanup branches retain the service. The bus branch uses
the actual state after wake-up, invokes the selected operation and preserves
its service result through the subsequent display read. `ServiceExchange.queue`
tracks the queue across this step. `Batch.Reached.retired` rules out revival.
The startup grants and permit checks are unchanged. A private portal
exercises both expiry and fresh activation. A new control skips the bus
branch and must trigger source review.

`SlotTransfer.path_privileged` links an X11 privileged selection submission
to its retained slot, checked command, exact bytes and unexpired gesture.
`path_write_cleanup` observes clearing before a resume can refill the slot.
These checks precede the display socket write.

`Batch.call` in the D-Bus pump proves that a singleton call without a reply
prefix produces decodable bytes with the matching headers, serial and body.
At shutdown an unstarted batch is dropped. A partial batch precedes the
farewell bytes only when a live name exists, farewell commands are present
and serialization succeeds. Otherwise the connection can end without
finishing that batch. No subsequent request can reuse that connection
through the retired service.

### Source and registration evidence, wave 33

`Source.service_source_history` starts with the actual desktop portal and X11
launches. At a live service boundary it recovers ordered pump inputs and the
window transcript. `Evidence.origin` locates consumed and pending receipts
among captured records. `Evidence.application` identifies the submitting
state, queue head, application callback and succeeding pump calls. The
remaining link must locate a wire method at the correct occurrence in
this sequence, including repeated identical inputs.

`Reachable.registered_induction` starts the service at Hello registration
and keeps its caller identity. `Feeding.bytes` accounts for session replies
even on ignored events. A pending job alone cannot identify a write.

Headless scripts in a fixed mode project to initialized runs. For callers
that switch modes, `send_aligned`, `Multi.send_fragment` and
`Multi.follow_deltas` describe the individual calls. The drain proofs
include rejection and exhaustion. Scripted input has no physical provenance.

### Batch position and embedding, wave 34

`Evidence.write_frame` and `FrameAt.unique` locate the generating step for
the scheduled buffer, even after zero acknowledgments or identical earlier
batches. `Evidence.connection` maps the exact pump input sequence to portal
callbacks after registration. `Positions` retains the schedule and commit
for each callback. A protected method still needs to be identified at
that position and linked to the actual write permit.

`Embed.embed_history` and `Embed.embed_handoff` use the host's initial
model and commands and include rejected calls. A legacy clipboard reply
is a retry. A ticketed reply uses the paste path. Neither mints authority,
although existing valid authority can still be used. The host supplies
input provenance and must recheck delayed operations.

### Protected batches and single-window X11, wave 35

`Evidence.portal_write` classifies a scheduled batch by the event that
generated it. A protected singleton retains its checked request, bytes
and callback. `MethodBatch.retry` identifies the same request on a
successful later recheck. `Adapter.pending_step` derives the emit event
and the serial installed by the callback. These pieces still need to be
joined to the originating submission and current permit at the write.

`single_x11_history` accounts for discovery and the ordered reports of
the separate single-window backend. `single_x11_handoff` identifies the
original command and validated token at the producing budget. A later
budget in the same turn can expire it before a caller receives the report.

### Pump handoff and platform inputs, wave 36

`Evidence.pump_handoff` recovers a protected method's accepted submission,
FIFO release, prepared payload, singleton wire method and tracked serial.
`Emission.cursor` locates each retry in the same frame. Scheduling alone
does not establish that the native transport accepted the operation.

Mac `Admitted.delta` accounts for every accepted input. Resolved menu
handlers sample the clock even when no token is issued. `Admitted.choice`
recovers the handler and cause, and `late_rows` relates the retained and
current rows. Win `Ready.start` and `Ready.step` establish initial and
per-operation replay with the actual staged geometry, focus and buffered
decoder output. Whole-run and transfer evidence still needs composition.

### Checked socket write review, wave 37

`operations_service_write` identifies the concrete operation that receives
the service permit. `Socket.writeChecked_zero` exposes the IO action under
the descriptor lock. Every zero attempt samples the clock again. Approval
selects the same bytes, refusal throws before sending. A positive offset
must fit the buffer and the native word. `Emission.cursor_plan` connects
that offset to the original protected frame. `Emission.word_bound` shows
that the existing 16 MiB bound fits even a 32-bit offset. The guard now
checks both the permit and the conversion limit. These equations do not
prove clock accuracy, mutual exclusion, syscall behavior or a bound on
the time between the sample and send.

On macOS, `mac_initial` and `State.Turn.progress` cover startup, direct
callbacks and restoration. On Windows, `Execution.handoff` links an
authorized report to the actual decoded input and deadline. It still
takes the permission and authorization results as premises. The Windows
loop must derive both from the selected action.

### Transfer evidence, wave 38

The private POSIX pair in `driver.posix` reaches actual backpressure and a
partial send. It checks refusal on both sides of draining, compares the
continued suffix byte for byte and rejects a new frame without permission.
Temporary unchecked-retry and shifted-offset mutations both failed. The
Windows branch checks the unsupported local-pair result.

`mac_history` and `mac_handoff` recover command and activation positions,
including the exact menu callback. `Calls.transfer_authorized` accounts for
the worker sample. Windows `plan_copy` and `plan_dialog` recover the receipt
and authorization checks from selected actions. `Queue.handoff` links a queue
with known origin to the validated gesture. Origin preservation across the
actual transfer loop remains open.

### Platform transfer progress, wave 39

On macOS, `Dispatch.plan_submit` recovers the issuing receipt and
sampled clock. `Protected.abi` identifies the arguments to the native
operation. A busy or expired panel can queue a failure callback, while an
expired copy records a refusal. On Windows, `Current.perform` preserves
the installed session and report across continuing scheduler turns.
The transfer queue must empty before another backend operation.
The remaining proofs need to derive the handoff result at each observed
action from startup, including actions whose native calls later fail.

### Observations on initialized paths, wave 40

`portal_handoff_has_mint` uses a scheduled zero-offset write, pending
flag, decoded method call and successful permit. `Emission.observed_start`
shows why a permitted protected start has this form. Ignored protocol
traffic can keep a pending flag, but a protocol call of this kind would
require an unregistered session. The proof recovers the original job,
command, checked payload, reply serial, live owner and validated mint.

On Windows, `Executed.iff_trace` projects observations to the original
host result and state, including errors. `Trace.copy` and `Trace.dialog`
cover each observed occurrence. On macOS, `mac_transfer_history` links
each planned protected packet to an initialized queue and authorization.
Actual main-thread timing remains outside these Lean results.

### Public handoff guarantees, wave 41

The checked C-0 and C-1 statements are
[`handoff_has_mint`, `portal_handoff_coverage` and `clipboard_handoff_prefix`](../LeanGtk/Spec/Security/ActivationHistory.lean).
They include expiry, refused claims, retained owner generations and
attempts before a later failure. In the separate macOS driver,
`Trace.protected_abi` identifies the actual callback arguments and
`Trace.service_loss` includes host errors. Pending panel origin over
intervening turns still needs a proof. The Wayland input lemmas
`group_mint` and `repeat_suffix` distinguish real pointer gestures
already in the queue from a repeat that cannot itself mint.

### Single-window and panel evidence, wave 42

`single_receipt_history` and `single_token_history` cover initialized
single-window runs. `single_key_witness` compares a press and a repeat
from the same idle input opportunity. `embedded_handoff_history` and
`single_x11_handoff_history` recover the original command position at
handoff. Mac `Pending.control_origin` and `Pending.unique` recover the
original submission across unrelated turns. Wayland `Discovery.arrival`
and `Launched.initialized` reach first configure with an empty ledger.
Post-configure transitions still need composition.

### Worker callbacks and Wayland commits, wave 43

The public Windows and Mac transfer statements cover the worker attempts
and their observation wrappers. Failed attempts retain the exact arguments.
The Wayland `Committed.advance` proof uses `Runtime.step_stream`. A scale
change can reproject stream coordinates and shutdown resets the stream.
Both transformations matter when linking a subsequent validator event to
its input history.

### Menu and Wayland delivery, wave 44

`mac_menu_activation_history` locates the mint in a specific input budget.
`mac_menu_admission` distinguishes activated handlers and mouse or key causes
from other handlers and refusals. `mac_menu_delivery_history` checks late
choices against the current enabled row and bounds retained older revisions.
On Wayland, `Running.invoke` projects each public operation. `Budget.position`
distinguishes duplicate events. These individual operations still need
induction across a complete run.

### Acceptance traces and Wayland runs, wave 45

The activation fixture substitutes a sibling ledger with matching clock and
counter. The command decision changes and the host relation excludes the
edit. Portal fixtures cover delayed and duplicate replies, owner replacement,
zero and partial writes and a fresh connection. The menu fixture distinguishes
mouse, menu key and ordinary key issuance and checks eviction and refusal.

Wayland `Execution.record` and `Execution.handoff` link a privileged report to
the original validated event and expiry at a later sample. The clipboard
service and descriptor loop still need to supply the actual selection and
handoff evidence.

### Wayland service, wave 46

`Execution.copy_decision` and `Execution.applied_position` recover a copy
receipt and its validated token at actual admission. `Served.copies`
distinguishes a source replacement from a new selection request and
preserves the order of the payloads. This does not show when another
client reads a previously offered selection.

### Wayland callbacks and reader order, wave 47

`loop_start_history` and `Linked.advance` relate installation and the five
callback forms to actual backend execution. `ReaderLog.order` places
completed and pending readers in order among the emitted records.
`Execution.delivery` recovers the field ticket or callback and the
validated bytes for a visible paste. Matching each occurrence through
the descriptor loop and proving transport behavior remain open.

### Wayland deferred transfer, wave 48

`Execution.sink` identifies the last successful offer even when copies
repeat the same payload. `Sink.authorized` recovers the receipt and its
deadline at the offer. A different client can request the data later.
The first write still needs a fresh deadline check at offset zero.
`Execution.paste_handoff` identifies the reader even for failed replies.
`State.sent_exact` covers socket cursor progress and `plan_write` covers
the pipe chunk. The loop rejects a count above the offered 64 KiB cap
even if the total payload could accommodate it. These proofs model
reported counts and do not establish the behavior of native descriptors.

### Wayland first write, wave 49

The loop now copies the offer grant into the opened sink. At offset
zero, including after a zero count, it requires a grant and compares
the monotonic planning sample to its inclusive deadline. Once a prefix
has been written the same sink may finish under the pipe timeout.
`plan_write` proves the check on the actual planned action. A delay
between that sample and the native write remains possible.

`wayland_privileged_history`, `wayland_offer_history` and
`wayland_source_history` trace the original approval to a deferred
descriptor. `wayland_paste_history` covers the separate read path.
Connecting the grant on each scheduled sink to its original approval
through all intervening calls remains open.

### Wayland scheduler and stored grants, wave 50

`History.follow` projects the initialized desk history into actual backend
calls. `Follow.failed` distinguishes response checks, failed calls and
failed installation. `History.cleanup_prefix` accounts for logical
descriptors at abort. It assumes the native adapter carries out cleanup.
`Execution.sink_grant` and `GrantOrigin.receipt` recover the original
validated gesture and deadline for the stored grant at descriptor
handoff. The next obligation is to follow that grant through the open
sink table to the scheduled write.

### Wayland scheduled writes, wave 51

From an initialized loop history and the actual scheduled action,
`History.write_authorized` traces a sink write back to the original
receipt and validated gesture. A positive offset requires an earlier
timely start and a positive acknowledgement. `WritePath.bytes` shows
that the acknowledged chunks form the approved prefix in order.
`History.write_response` covers reported progress and rejection.
The proofs stop at the modeled write action and its reported result.

### Wayland interpreter, wave 52

`History.perform_write` and `History.perform_read` expose the requested
adapter operations, preserving the clock sample order.
`History.cleanup_endpoint` and `History.disposal` cover requested cleanup.
Read and paste results still allow the no-reader branch. Establishing
reader identity across the entire pipe lifetime remains open, as does
review of the native driver's reference lifecycle.

### Wayland receive offsets, wave 53

`Session.Run.receive_source` identifies the successful read that produced
a surviving receive offset or traces it to the starting buffer. Graceful
finish preserves those offsets. Clearing the buffer drops them.
`ReadDelta.installed` and `ReadDelta.reply` track attachment offsets,
pipe keys, acknowledgements and abandonment at the scheduler. The
remaining step is to identify the backend reader at each new attachment
and preserve it until retirement.

### Wayland reader installation, wave 54

`Call.pipes` connects a fresh head to exactly one receive offset.
Retaining a reader does not request another pipe. A paste result can
immediately promote a waiting request, even after a failed transfer.
`Execution.receive_head` recovers that reader's insertion history.
The loop still needs to follow this identity from installation to
retirement.

### Wayland pipe identity, wave 55

`History.read_owner` and `History.paste_path` connect observed pipe reads
and paste completions to the tracked reader in an initialized loop.
`ReadPath.origin` locates the fresh key and offset. `ReadPath.started`
identifies the positive socket acknowledgement. `ReadDelta.retirement`
distinguishes a retained reader from abandonment or replacement, even
for equal callback values. These are scheduler observations.

### Wayland public statements, wave 56

The [loop guarantees](../LeanGtk/Spec/Security/ActivationHistory.lean)
start at initialization and expose observed read, paste, write, progress
and cleanup actions. They identify the arguments requested from the
interpreter. They leave execution of the native operations, time after
the planning sample, actual descriptor ownership and peer behavior
outside the proof.
