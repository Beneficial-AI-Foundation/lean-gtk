# How an activation reaches a handoff

This audit maps [§3 of the verification plan](../review/PLAN.md#3-authorization-history)
to the [public statements](../LeanGtk/Spec/Security/ActivationHistory.lean)
and their [proofs](../LeanGtk/Proofs/Security/ActivationHistory.lean).
**3a and 3b cover the initialized window machine. 3c covers the first byte of
a protected write at the three boundaries** listed [below](#write-obligations),
within the limits given there and in the
[audit of 2026-12-29](#audit-of-the-first-byte-2026-12-29). A gesture here means an event accepted by the
specified validator or menu path. Physical origin, user intent, consent to the
particular operation, delivery and success in another process are separate questions.

## 3a · What a history can change

[Windows.History.Run](../LeanGtk/App/History.lean) fixes the program,
configuration, mode, optional profile and clipboard serialization choice.
It starts at the actual successful launch, including its first budget.
Each step or resume retains both machines and the complete report. A rejected
input, failed completion or ignored drop leaves the last machine intact.
A failed launch supplies no machine. These are logical witnesses, with no
runtime logging of sensitive inputs or payloads.

`window_host_counterexample` explains why [Windows.Run.host](../LeanGtk/App/Windows.lean)
alone cannot support this proof. Take a stored window in an ordinary run,
call its ledger's `choose .mouse` and replace only that ledger with the result.
The new token is immediately acceptable even with a zero-length activation
window. The model, declarations, scale, waiting commands
(`pending ++ staged.reverse`) and clipboard slot still agree. The old rule
therefore admits the same transcript without a gesture. This is a defect in
using that relation to infer provenance. The new `Between.keeps`
(`window_host_ledgers`) rules out this replacement by preserving the ledger
map, global serial, clock and roster on every host-only change.

`window_history_projection` projects ordinary runs to the old relation with
processed messages, records and newly occupied slots. Restricted budgets
have their own actual decisions and redactions. A machine history alone
permits arbitrary callback arguments. The backend proof must still establish
which callbacks occurred, and in what order.

| Machine update site | Preservation evidence |
|---|---|
| Launch, `openAll`, first commands, initial retirement | [windows_initial_history](../LeanGtk/App/HistoryReplay.lean) starts from the seed and includes the initial resume for both profiles. |
| `accept`, `target`, assistance and retry, addressed service, task and native inputs, broadcast, reopen, quit | [admit_history, assist_history, clock_history, appearance_history, admission_stage](../LeanGtk/App/HistoryAdmission.lean) separate queue edits and scheduler advance from serving work. Busy and stale inputs cannot create an activation. |
| `advanceWith`, `serve`, `Machine.single`, drain, capture and absorb | [stage_actions, stage_ledgers, stage_input_valid, stage_provenance, stage_mint](../LeanGtk/App/HistoryInput.lean) account for the selected owner, reservation, validated events, restricted cut and paste handling and deferred suffix. |
| `commandWork`, `issueOne`, `issueAll`, retirement, placement, `flush` and `checkedFlush` | [Issued.ledgers, Issued.authority, Run.release_checked](../LeanGtk/App/HistoryIssue.lean) cover blocks, refusals, records and serialized slot acquisition. Check the original request before redaction. |
| `nextDelta`, `arrange`, `candidate`, `decide`, `Posting.remove`, `Posting.show`, repaint | [Selected.posted_history, Selected.posted_born, publication_history](../LeanGtk/App/HistoryOwners.lean) account for retained owners and departures, fresh generation, failed reconciliation, successful tick and failed paint. |
| `publishWith`, scheduling, cursor, field tickets, last close and second command flush | [publication_ledgers, publication_clocks](../LeanGtk/App/HistoryOwners.lean), [resume_effect, BudgetEffect.progress](../LeanGtk/App/HistoryReplay.lean) and [proceed_release](../LeanGtk/App/HistoryIssue.lean) compose through the final result. |
| Host clipboard completion, ticketed paste and completed file drop | [Between.keeps](../LeanGtk/App/History.lean) uses `completeClipboard_ok`, `completePaste_ok` and `Machine.fileDrop_queued`. A callback can queue work without granting authority. |
| Host drive assignment, latency interrupt, shutdown slot discard | The remaining three `Between` constructors set the drive, apply `Runtime.Latency.interrupt` to one window or clear the slot. The same lemma covers every stored owner. |

## 3b · Prefix and lifetime invariants

* [Run.fresh](../LeanGtk/App/HistoryFresh.lean) tracks generation, global
  serial and clock progression. A new generation starts from the initial
  ledger ticked to the global clock. Reserving the global counter before
  serving a window can skip serials issued elsewhere. A reservation mints
  nothing. Rollback cannot lower a stored clock or resurrect an expired token.
* `window_history_prefix` and `live_ledger_replay` use
  [Run.ledger_eq and Run.accepts_iff_validated](../LeanGtk/App/HistoryLedger.lean).
  Every stored ledger, including a retained departure, equals replay for the
  full owner (key and birth generation). Acceptance requires a matching mint
  with `issuedAt ≤ ledger.now ≤ issuedAt + lim.activationWindow`. The witness
  identifies the raw input, immediate or resumed call, and same event index
  in validator output and the report. Repairs alone confer no authority.
* [Run.issued_event and Run.unique_prefix](../LeanGtk/App/HistoryUnique.lean)
  give `serial_unique_across_windows`. Every mint is below the global bound.
  Equal serials in two prefixes of **one run** identify the same lifetime,
  token, time, call and event position, even after removal and key reuse.
  `window_mint_scope` characterizes acceptance by a stored ledger. The default restricted launch on X11 has
  the same results in [ScopedLedger](../LeanGtk/Spec/Security/ScopedLedger.lean). A handoff
  still needs liveness and the applicable policy checks.
* [Portal history](../LeanGtk/Backend/Portal/History.lean) translates the
  [app trace](../LeanGtk/App/ActivationReplay.lean) to dispatch replay via
  `replay_translate`, `replay_recover` and `mint_iff`. The backend derives
  `live_replay`, `live_recheck`, `first_byte_validated` and `expired_first_byte`.
  The caller of `handoff_has_mint` supplies no ledger equality. Local results
  such as `window_runtime_authority`, `portal_emit` and `portal_first_byte`
  need this extra history argument or the corresponding stronger derivation
  to establish provenance.

## 3c · X11 display and desktop service

[XHost](../LeanGtk/Backend/X11/Host.lean) uses [Multi](../LeanGtk/Backend/X11/Multi.lean)
even for one Hello window. The [Multi history proofs](../LeanGtk/Backend/X11/History.lean)
retain each actual iteration. Flattening reports would lose internal actions
such as clipboard handoffs.

| X11 update site | Proof connecting the site to machine history |
|---|---|
| Ordinary, IBus or restricted start and share, pace, latch switches | `multi_callbacks_fixed`, `Opened.host`. Failed IBus connection can use the ordinary start. No app ledger exists during discovery. |
| Admission, read and queued events, settings, filter, held and bypassed keys, deferred work | `multi_admission_history`, `multi_sample_history`, `multi_deferred_history`, `enter_history` |
| Launch, configuration, commit, shutdown, stop and exit cleanup | `multi_launch_history`, `multi_commit_history`, `multi_stop_history`, `Installation.multi_finish_history` |
| Observe, timed, arm, hear, relink, ordinary take, choice, skip, latency interrupt and disconnect | `multi_drive_history`, `multi_taken_history`, `OrdinaryAt.history` |
| Budget, busy resume, retry, delivery, tick, scale and input method work | `multi_budget_history`, `multi_resume_history`, `multi_delivery_history`, `retry_history`, `resume_failure_history`, `retry_failure_history` |
| XDND completion, denial, repair and wire drive | `multi_drop_history`, `denied_history`, `multi_drop_write_history` |
| Clipboard submission, tag and channel matching, immediate failure, completion, denied receipt and cleanup | `multi_selection_history`, `SlotTransfer.multi_finish_history`, `multi_reply_history`, `multi_reply_failure` |
| Remaining writes, scheduling, stripped output, loop and failed prefixes | `multi_iteration_history`, `multi_loop_history`, `multi_prefix_history`, `multi_turn_history`, `multi_step_history`, `multi_execution_history`, `multi_host_history` and `Iteration.Path.member` |

### Protected handoffs

The **clipboard** conjunct of `handoff_has_mint` starts at a successful
privileged slot submission inside an initialized installation execution.
It recovers the originating command, owner, actual checked receipt, exact
UTF-8 claim, live generation and validated mint at the ticked time
`state.now - state.epoch`. `clipboard_handoff_prefix` additionally covers
refusals and earlier iterations before failure. Its prefix relation relaxes
the outer fuel bound while retaining real iteration calls. This checks
submission to the selection state machine. The legacy uncredentialed read
is outside the privileged-write implication.

The **portal** conjunct covers the ordinary desktop path with default limits,
[runWithPortals](../LeanGtk/Driver/Run.lean) and fixed `Loop.portals` hooks.
It does not cover arbitrary bus handlers or application effects.
[ObservedStart](../LeanGtk/Backend/X11/AuthorizedHistory.lean) requires a
scheduled pending method at offset zero and a positive permit at the supplied
sample. It describes authorization to start, without asserting native success.

1. [service_source_history](../LeanGtk/Backend/X11/SourceHistory.lean)
   recovers the initialized history at either service boundary, before or
   after collection, with ordered source records for that connection.
2. [Evidence.pump_handoff](../LeanGtk/Backend/X11/HandoffHistory.lean)
   distinguishes startup, protocol replies, allowlisted control calls and
   protected methods. A protocol reply can retain an earlier pending flag.
   The protected witness identifies the FIFO submission, original guarded
   command, owner, operation, prepared payload, serialized bytes, method
   headers, body and tracked reply serial. The check uses a settled display
   and a fresh sample relative to its epoch. Later samples past the inclusive
   deadline are denied.
3. `portal_handoff_coverage` and [service_offset_history](../LeanGtk/Driver/WriteHistory.lean)
   classify scheduled writes including errors. Zero progress at zero requires
   another check. A positive cursor equals accumulated reported counts for
   the same frame and selects its remaining bytes. Word conversion preserves
   the cursor. An error retires the service even on close failure. By
   `retired_boundary` and `portal_restart`, a new connection starts empty.
4. `operations_service_report` and [Socket.writeReported_zero and Socket.writeReported_resume](../LeanGtk/Driver/Posix.lean)
   identify the Lean IO actions. The open descriptor is locked, the zero
   offset path samples again independently of scheduling time and denial
   throws before sending. The positive path retains the buffer and offset.
   Suspension between sample and send has no proved upper bound.

## 3c · Single-window and platform paths

[Runtime.History.Run](../LeanGtk/App/SingleHistory.lean) starts from the
actual initial model and commands. `single_initial_history`,
`single_token_history`, `single_receipt_history` and `single_retry_history`
cover both modes, command order, deferred suffixes, input dispatch, clock,
publication and shutdown. `Run.aligned`, `Run.ordered`, `Run.receipt_position`
and `Run.valid_until` distinguish a grant from a later command and its
deadline. `single_key_witness` supplies a positive example.

| Host updates | Evidence and scope |
|---|---|
| [Headless](../LeanGtk/Backend/HeadlessHistory.lean) start, send, settle, exhaustion, answer, fullscreen and replay | `Calls.history`, `headless_write_history`, `headless_exhaustion_history`. Multi uses `headless_history`, `send_history`, `answer_history`, `fullScreen_history`, `replay_history`, `send_failed`. Inputs are scripted. |
| [Embed](../LeanGtk/App/EmbedHistory.lean) select, step, pack and continuation | `embed_history`, `response_authority`, `embedded_handoff_history` use host-supplied initialization. Legacy message replies and ticketed paste responses confer no fresh activation. External handlers are trusted separately. |
| [X11 single](../LeanGtk/Backend/X11/SingleHistory.lean) discovery, launch, queued input, retry, disconnect, commit | `single_x11_history` and `single_x11_handoff_history` reach the backend report. The desktop uses Multi. |
| [Win32 backend](../LeanGtk/Backend/Win/History.lean) decode, accept, delivery, IME, accessibility resume and focus, geometry, rollback and commit | `Execution.record`, `Execution.failure`, `Execution.handoff`, `Execution.genuine` recover initialized commands and validated events. |
| [AppKit backend](../LeanGtk/Backend/Mac/History.lean) decode, menu, focus, services, accessibility, direct advances, pending events, restore and commit | `mac_initial`, `Calls.path`, `mac_history`, `mac_handoff`, `Calls.transfer_authorized` account for both ordinary and menu origins. |
| [Windows](../LeanGtk/Backend/Win/TransferHistory.lean) and [macOS](../LeanGtk/Backend/Mac/TransferHistory.lean) install, queue, plan, transfer, callbacks, dismissal and service loss | `Steps.current` and respectively `Current.perform` and `Reachable.perform_next` support `win_transfer_history`, `mac_transfer_history`, `win_transfer_execution`, `mac_transfer_execution`. They track whole copy or dialog submissions with payload and deadline, including exceptions. `mac_panel_history` and `mac_transfer_controls` distinguish pending serial and mode from control actions. |
| [Wayland backend](../LeanGtk/Backend/Wayland/History.lean) discovery, accept, resize, commit, rollback, epoch, keymap, disconnect and direct pointer delivery | `Execution.record`, `Execution.failure`, `Execution.genuine`, `Execution.handoff` and `wayland_privileged_history` cover grouped validation through `Route.batch` outside the normal runtime input path. Repeat and cancellation repairs supply no fresh gesture. |
| [Wayland transfers](../LeanGtk/Backend/Wayland/TransferHistory.lean) service, offer, replacement, receive, reply and paste | `wayland_offer_history`, `wayland_source_history`, `wayland_paste_history`, `Execution.sink_grant`, `Execution.receive_head` track the originating receipt even when content or callback values repeat. `wayland_paste_key` leads the receipt of a field paste to its key press. |
| [Wayland loop](../LeanGtk/Backend/Wayland/LoopHistory.lean) install, follow, take, read, paste, write, timeout, error and disposal | `wayland_loop_history`, `wayland_loop_read`, `wayland_loop_paste`, `wayland_loop_write`, `wayland_loop_progress`, `wayland_loop_cleanup` relate initialized plans, interpreter arguments and `Desk.Gives` responses. |

**Menu cause.** `mac_menu_activation_history`, `mac_menu_admission` and
`mac_menu_delivery_history` cover the separate [menu path](../LeanGtk/Spec/Security/MenuActivation.lean).
The enabled activated handler can receive a token for a mouse or key cause.
A retained revision must resolve the row against the current group, key,
title and hint. Delivery uses the current handler. Missing, evicted or
mismatched rows, plain messages and other causes cannot supply a new token.

**Native timing.** Windows and macOS observation proofs use state-and-error
drivers. Their execution equivalences cover the instrumented Lean loop.
The [Win32](../LeanGtk/Driver/Win.lean) and [macOS](../LeanGtk/Driver/Mac.lean)
IO bindings and native calls require separate review. Neither path exposes
a partial-copy cursor. [Win32](../c/win/lgtk_win.c) checks once before clearing
and setting clipboard data and before dialog creation. Setup can delay
showing the dialog. [AppKit](../c/macos/lgtk_appkit.m) checks around
pasteboard replacement and panel setup. Expiry after a clear may leave an
empty clipboard. Scheduling, time spent in system APIs and the accuracy
of native clocks are outside Lean.

**Wayland payload.** [Loop.State.plan](../LeanGtk/Backend/Wayland/Loop.lean)
requires the original grant on `.sinkWrite`. At offset zero every attempt
checks `max s.time sample ≤ grant.deadline`. A positive offset has a
`StartedWrite` witness and a reconstructed prefix of acknowledged bytes.
Reader keys, handoff to the pipe and retirement are tracked separately.
The [driver](../LeanGtk/Driver/Wayland.lean) can be suspended after the
sample. [Native descriptor management](../c/lgtk_wl_lean.c), counts and
peer behavior remain trusted.

## Write obligations

An earlier audit found three places where the results stopped short of the first write. Each one now has
public statements over initialized runs of the production loop.

1. **Messages to the desktop service** (`portal_write_history`, `portal_write_refused`,
   `portal_write_permitted`). [DesktopRun](../LeanGtk/Backend/X11/AuthorizedHistory.lean) starts where
   `XHost.run` opens the display and the D-Bus connection, and follows any number of returning turns.
   * A cursor past the first byte of a protected message, and every report that moves it there or
     completes the message, has an `ApprovedStart`: an earlier or the present write on the same
     connection that took more than zero bytes of the same message. It has the same serial, window,
     receipt and token, a validated gesture of that window, and its own sample of the clock no later
     than the deadline of the token. If a turn keeps the
     connection and leaves the buffer anywhere but at the first byte, there was such a start too.
   * During the run counts come only from `checkedReport`. A host without this operation cannot begin a
     message, and the loop does not use the count-only `serviceIO`. Without a permitted sample no count
     can be taken, not even zero.
   * On the last turn `farewell` writes with the plain writer and without a check. Its bytes hold the
     rest of a message that was started, and then control calls. A message that is not begun is dropped.
   * A refusal ends the connection for the rest of the run. The program is told, if its queue has room.
     A new connection starts at the first byte of its own handshake, without a job.
   * A sample is permitted exactly if the application has settled, the window is live and the token is
     accepted. Every count that fits is then acceptable, and a started message is finished also after
     the deadline. That needs room for the messages to the program. `portal_write_permitted` proves that
     every loop state of a run (`Held`) has it, so nothing is assumed about them.

   Outside the statements: the native send, the truth of the counts that it returns, the time between
   the sample and the send, and what the bus and the service do with the bytes. `Socket.writeReported`
   takes the sample and sends under one lock, by definition in Lean.
2. **X11 selection ownership request** (`x11_claim_write_history`, `x11_claim_refusal_history`,
   `x11_claim_slot_history`, `x11_claims_marked`, and for the default restricted launch
   `scoped_claim_write_history`, `scoped_claim_refusal_history` and `scoped_claim_slot_history`). A
   batch without a mark holds no such request. A batch that is marked with a claim ends with that request. A write whose reported count stops before it
   is plain and is offered only bytes before the request, and every other write comes from the guarded writer, which samples the clock at every attempt at
   the first byte, also after a wait for the timestamp of the server and after a write of zero bytes. A
   started request belongs to an approved report of an earlier turn on the same batch. A denied request is
   replaced by NoOperation of the same length, so the sequence numbers stay in step, and the command
   gets a refusal while it still waits. A command keeps its slot, so a later one cannot use its frame.
   The statements do not say when the bytes reach the server or what it does with them. If the
   connection is lost, that ends the transaction instead of the refusal. Requests of other clients to
   read from an established owner are a separate policy.
3. **Wayland selection ownership request** (`wayland_selection_write`, `wayland_selection_bytes`,
   `wayland_selection_denied`, `wayland_selection_permitted`, `wayland_claims_marked`). The loop checks the grant of the copy at
   the first byte of its `set_selection` request at every attempt, and a started request is finished. A
   denied request is left out whole and all other bytes go on in order. A call of the backend records
   exactly as many claims as it makes `set_selection` requests, and the start makes none. Three limits remain:
   * That count is of the typed requests of the clipboard session. That the packets of the other modules
     go to their own objects, and so are no `set_selection` in bytes, is by reading.
   * If a descriptor were attached to a byte inside the refused request, the run ends with an error
     and nothing of the request is offered. This fails closed. That it cannot happen is not proved.
   * The backend ends the source when it is told of the denial. `wayland_selection_denied` proves what
     that step does once the rest has been sent and the work of the turn is done. That the loop gets
     there after every denial is tested in [Wayland loop](../Tests/Wayland/Loop.lean), and not proved.

   The native send, its counts and the compositor stay outside here too.

These results concern the relation between a checked start and the writes after it, or between a queued
operation and the later start of its protocol frame. The scheduling delay after a check is separate, and
has no proved bound.

## Audit of the first byte, 2026-12-29

An independent check of the three paths, by someone who wrote none of the code or proofs. **It found no run that
sends the first byte of a protected request without a live permission.** It found one gap in the X11
statements that only tests closed, one launch with fewer statements than the others, and one assumption
that was not proved. All three are closed since then, by the author of the audit. Each place below says how.

### Every writer

Read from the code. The C functions behind these calls pass the bytes to one `send` or `sendmsg` and
keep nothing for later.

| Connection | Call | Why it cannot begin a protected request |
|---|---|---|
| X11 display | `offered` in [Host](../LeanGtk/Backend/X11/Host.lean), plain writer, no claim in the batch | `iteration` marks every packet of the selection queue that sets an owner (`Submitted.sets_iff`). Only `SelectionWire` builds that request. A batch without a mark has none from any queue (`x11_claims_marked`) |
| X11 display | `displayCall` before a claim, plain writer or shared memory handover, also after a failed handover | It is given only the bytes that `Output.offer` cuts off at the claim (`x11_claim_write_history`, `scoped_claim_write_history`) |
| X11 display | `transmit` at the claim, `claimReport` | The guarded writer: clock, check and send under one lock |
| X11 display | INCR pieces and replies to other clients | Same selection queue. They answer for an owner that is already established |
| D-Bus, portal | `serviceCall`, `checkedReport` | The only write during a run, from the handshake on. Clock, check and send under one lock |
| D-Bus, portal | `farewell`, plain writer | `Pump.parting` drops a message that has not begun, and adds only control calls (`portal_write_history`) |
| D-Bus, IBus | `inputTurn`, plain writer | A connection of its own, which exists only without a desktop service. It has no portal calls |
| D-Bus, accessibility and settings | `runWithBus` | Fixed calls of the toolkit without a program command. Hooks that a host passes here itself are trusted |
| Wayland | `perform`, `send` in [Wayland loop](../LeanGtk/Backend/Wayland/Loop.lean) | The only write to the display socket, also at the start. `plan` samples the clock first and checks a claim in the segment |
| Wayland | `sinkWrite` | Goes to the pipe of a reader, not to the display. It has its own check |

A lost connection is never reused: a new one starts with its own handshake. Closing writes nothing.

### What the statements say about the code that runs

* `Turn` in `XHost.run` carries `Batch.Reached`, and `WriteReport` and `ClaimReport` carry the sample. So
  the types force the history of a turn, and `operations_service_report` and `operations_claim` tie the
  two reports to the socket. That the first batch of `XHost.run` is the one in `Opened` and `DesktopRun` is
  by reading. No theorem says it.
* `portal_write_history` speaks about calls that are pending and decode as one method call.
  `portal_handoff_coverage` shows that nothing falls between this and the harmless kinds.
* Wayland statements follow `State.plan` and its answers. The driver performs exactly these plans.
* The statements are not empty: the permitted cases have theorems (`portal_write_permitted`,
  `wayland_selection_permitted`, the last part of `x11_claim_write_history`), and the loop tests have such runs. All eleven depend only on `propext`,
  `Classical.choice` and `Quot.sound`.

**Gap 1, closed.** The X11 statements bounded the *count* of a write before the claim, not the bytes that
were offered. With `Output.piece` changed to run past the claim, all proofs still checked. Only three
tests and the list in `scripts/test-capability-coverage.py` noticed it. Now `displayCall` gives the writer a copy that ends at or before the claim.
`x11_claim_write_history` and `scoped_claim_write_history` say so, and the same change breaks the proof of
`Output.piece_before`. `x11_claims_marked` adds that a batch without a mark holds no ownership request, for
every launch, and `wayland_claims_marked` says the same of Wayland requests. For X11 the ordinary queue also
refuses such a request with an error, where before only reading showed that none gets there.

**Gap 2, closed.** `scoped_claim_refusal_history` and `scoped_claim_slot_history` state for the default
restricted launch what a refusal sends and reports, and that a command keeps its slot.

### Removed checks

Each change was made in a copy, and the unchanged copy passed all 13 suites that were run.

| Change | Result |
|---|---|
| X11: permit every claim, or judge it at the time before the wait | `x11.claim-loop` and `x11.multi` fail |
| X11: do not mark the ownership request | both fail, and `Multi` no longer checks |
| X11: do not stop before the claim | `x11.claim-loop` fails. Since gap 1 is closed `Multi` no longer checks either |
| X11: do not tell the backend of a refusal | `x11.claim-loop` fails |
| X11: do not look the window up in the roster | nothing fails: a closed window has no ledger either, and the test with a closed window still refuses |
| Portal: permit every message, or judge it at the time before the wait | `x11.portal-loop`, `driver.portal`, `portal.dialog-loop` fail |
| Portal: do not wait for the application to settle, or send an unstarted message at the end | `portal.dialog-loop` fails. For the second, `Pump` no longer checks |
| Portal: go on after the peer is lost | `x11.portal-loop` fails |
| Portal: do not compare the active kind of request | nothing fails. It is a second check, and `portal_write_history` states it |
| Socket: send without a permission, in either writer | `driver.posix` fails |
| Wayland: no check, or none when a segment begins with the request | `wayland.loop` fails |
| Wayland: keep the source after a denial, or do not tell the backend | `wayland.loop` fails |
| Wayland: accept a claim without a grant | nothing fails: `ClaimOrigin` proves that there is one |
| Wayland: use the grant of the latest copy, not of the request | `Loop` no longer checks. With that check left out of the way, `wayland.loop` fails in "two copies with two deadlines" (added after the audit) |

### Limits, and what to do about them

* **Wayland, a descriptor inside a refused request ends the run.** Acceptable. Nothing of the request is
  sent. By reading it cannot happen, because descriptors belong to the first byte of other requests.
* **Wayland, the end of the source after a denial is tested, not proved.** Acceptable. No request can start
  through this. At worst a later copy with the same input is lost, and it is counted.
* **Portal, room for messages. Closed.** `Batch.Reached.room` is the induction over a run, and
  `portal_write_permitted` no longer assumes the room for a loop state of the run.
* A started request is finished *as long as the connection goes on*. A stall, a lost peer or the end of
  the program can cut it. `farewell` tries four times only.
* The permission is judged on the state that the loop has. A close request that is still unread, or
  not yet carried out, does not count.
* The clocks do not count time in which the computer sleeps, so a permission can outlast it.
* The time between the sample and the native send has no bound, and neither native counts nor what the
  peer does with the bytes are covered.

### Acceptance of §3, point by point

| Point | Evidence | Met |
|---|---|---|
| Two windows with interleaved gestures | `interleave` in [Activation history](../Tests/App/ActivationHistory.lean) | yes |
| Close and reopen with the same key | `replace`, same file | yes |
| Clock forward and back | `expiry`, same file. "A clock that goes back" in the [Wayland loop](../Tests/Wayland/Loop.lean) | yes |
| Delayed portal reply | [Portal loop](../Tests/X11/PortalLoop.lean), [dialog loop](../Tests/Portal/DialogLoop.lean) and [Private portal](../Tests/Portal/Live.lean) (opt-in, not run in this audit) | yes |
| Retry after expiry | Portal loop, [claim loop](../Tests/X11/ClaimLoop.lean), Wayland loop and [Posix](../Tests/Driver/Posix.lean) | yes |
| Menu path | [Menu](../Tests/Mac/Menu.lean), simulated, and `menu_activation_trace` | yes |
| Positive trace with a real reservation gap | `interleave` finds the skipped serial in the ledger of the first window | yes |
| Changing only a ledger is no host transition | `window_host_ledgers`, and `tampered` as negative control | yes |
| Origin and consent stay separate | Stated at the top of this page | yes |
| §3c: check at offset zero, finish a started frame, sample the clock | The statements above | yes |
| §3c: a successful run as well as a refusal | Permitted theorems for portal and Wayland. The last part of `x11_claim_write_history` permits a request in time. Timely runs in all three loop tests | yes |
| §3c: results for the single window and the menu | `single_token_history`, `win_transfer_history`, `mac_transfer_history` | yes |

### macOS and Windows

Neither has a stream with a first byte. The equivalent is one native call: `take_text` on Windows checks
the deadline before `EmptyClipboard`. macOS checks before `clearContents` and again before `setString`, so an
expiry between them leaves an empty clipboard. The Lean side is proved up to the binding
(`win_transfer_history`, `mac_transfer_history`). The C code is reviewed, not proved. Scoped launches
there belong to rows that are still open in phase 2.

## Acceptance evidence

* [Activation history](../Tests/App/ActivationHistory.lean) constructs real
  prefixes with interleaved A, B, A issuance, a reservation gap, sibling
  rejection, close and reopen under the same key, inclusive expiry,
  rollback and ledger-only substitution. The old-rule counterexample and
  new host preservation result give the logical negative control.
* [Portal dispatch](../Tests/Portal/Dispatch.lean), [driver retry](../Tests/Driver/Portal.lean)
  and [POSIX socket pair](../Tests/Driver/Posix.lean) cover delays, refusal,
  zero and partial counts, backpressure and continuation. The socket pair
  is POSIX-specific, and also checks that a lost peer is never a count.
  [The X11 loop with a scripted service](../Tests/X11/PortalLoop.lean) runs the whole host against a
  simulated clock: expiry between attempts without a byte, expiry between the choice and the write,
  partial and complete writes, the deadline of another command, a closed window, a lost peer, a new
  connection and a host that only counts, each beside a permitted run. [Private portal](../Tests/Portal/Live.lean) runs
  `runWithPortals` against a controlled peer with delayed return, three
  expirations and fresh activation. It requires the isolated Xvfb harness
  and opt-in environment. A default suite pass alone does not run it.
* [Menu](../Tests/Mac/Menu.lean), [Mac transfers](../Tests/Mac/Transfers.lean),
  [Win clipboard](../Tests/Win/Clipboard.lean), [Win dialogs](../Tests/Win/Dialog.lean)
  and [Wayland loop](../Tests/Wayland/Loop.lean) exercise simulated platform
  transitions. These tests complement the proofs. Native execution requires
  platform-specific evidence.
