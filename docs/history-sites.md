# How an activation reaches a handoff

This audit maps [§3 of the verification plan](../review/PLAN.md#3-authorization-history)
to the [public statements](../LeanGtk/Spec/Security/ActivationHistory.lean)
and their [proofs](../LeanGtk/Proofs/Security/ActivationHistory.lean).
**3a and 3b cover the initialized window machine. 3c covers the first byte of
a protected write at the three boundaries** listed [below](#write-obligations),
within the limits given there. A gesture here means an event accepted by the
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
  `window_mint_scope` characterizes acceptance by a stored ledger. A handoff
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
| [Wayland transfers](../LeanGtk/Backend/Wayland/TransferHistory.lean) service, offer, replacement, receive, reply and paste | `wayland_offer_history`, `wayland_source_history`, `wayland_paste_history`, `Execution.sink_grant`, `Execution.receive_head` track the originating receipt even when content or callback values repeat. |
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

The audit found three places where earlier results stopped short of the first write. Each one now has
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
     the deadline. This assumes that the loop holds no more messages for the program than its limit.
     The loop checks the limit where it adds messages, but that this holds in every run is not proved.

   Outside the statements: the native send, the truth of the counts that it returns, the time between
   the sample and the send, and what the bus and the service do with the bytes. `Socket.writeReported`
   takes the sample and sends under one lock, by definition in Lean.
2. **X11 selection ownership request** (`x11_claim_write_history`, `x11_claim_refusal_history`,
   `x11_claim_slot_history`). A batch that sets the owner of the clipboard ends with that request. A
   write stops before it or comes from the guarded writer, which samples the clock at every attempt at
   the first byte, also after a wait for the timestamp of the server and after a write of zero bytes. A
   started request belongs to an approved report of an earlier turn on the same batch. A denied request is
   replaced by NoOperation of the same length, so the sequence numbers stay in step, and the command
   gets a refusal while it still waits. A command keeps its slot, so a later one cannot use its frame.
   The statements do not say when the bytes reach the server or what it does with them. If the
   connection is lost, that ends the transaction instead of the refusal. Requests of other clients to
   read from an established owner are a separate policy.
3. **Wayland selection ownership request** (`wayland_selection_write`, `wayland_selection_bytes`,
   `wayland_selection_denied`, `wayland_selection_permitted`). The loop checks the grant of the copy at
   the first byte of its `set_selection` request at every attempt, and a started request is finished. A
   denied request is left out whole and all other bytes go on in order. Two limits remain:
   * If a descriptor were attached to a byte inside the refused request, the run ends with an error
     and nothing of the request is offered. This fails closed. That it cannot happen is not proved.
   * The backend ends the source when it is told of the denial. `wayland_selection_denied` proves what
     that step does once the rest has been sent and the work of the turn is done. That the loop gets
     there after every denial is tested in [Wayland loop](../Tests/Wayland/Loop.lean), and not proved.

   The native send, its counts and the compositor stay outside here too.

These results concern the relation between a checked start and the writes after it, or between a queued
operation and the later start of its protocol frame. The scheduling delay after a check is separate, and
has no proved bound.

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
