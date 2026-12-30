# Restricted application audit at 165f9e7

Static review of [§1 and its proof contract](../review/PLAN.md#1-application-capabilities).
This review reads the statements, proofs, driver and controls at that revision.
It did not run the gate. Later fixes need their own verification evidence.

**The restricted Hello claim is supported at the pure X11 submission boundary.**
The proof starts at the production initializer and distinguishes a submitted
transaction from a received event. The general profile claim has a coverage
gap for automatic file-drop operations. A separate lower-level API can accept
an unsolicited paste answer after denying the request. Neither issue supplies
a clipboard conversion path in the restricted Hello executable.

## Findings to resolve

| Finding | Evidence and consequence | Acceptance check |
|---|---|---|
| Automatic file drops need a reachable invariant | [Multi](../LeanGtk/Backend/X11/Multi.lean) lines 189–192, 449–454 and 527–539 check `acceptsDrops` before advertising handlers and delivering a drop. [XdndWire](../LeanGtk/Backend/X11/XdndWire.lean) has independent wanted, posted, transfer and cleanup state. Its conversion uses XdndSelection and text/uri-list. Neither `AuthorizedReport` nor `SubmissionAllowed` observes those operations. A regression omitting the guard could preserve both predicates. | Prove that a profile lacking drag/drop cannot advertise, start conversion or enqueue a file delivery, including after refresh, reopen and retry. Exercise an actual handler under denied and granted profiles and show that removing the guard fails the control. Distinguish unsolicited protocol input and negative replies from application work. |
| Denied field ticket can remain answerable through the window API | [Route](../LeanGtk/App/Route.lean) lines 1112–1128 set `pasting`. [Windows](../LeanGtk/App/Windows.lean) lines 783–793 clear `Machine.pastes` on denial while retaining the route. `Restricted.step` delegates to `accept`, whose line 632 admits `.pasted` by live owner alone. [Host.pasted](../LeanGtk/App/Host.lean) and `Route.pasted` then check ticket, field, composition and size without consulting the profile. | With no field grant, focus an ordinary editable field, press Ctrl+V and observe its denial. Keep focus and supply the matching ticket with synthetic text to `Restricted.step`. Require rejection or no edit and no callback. Guard the completion entry and check slot-based completion separately. The restricted X11 input type has no direct `.pasted` case. This is a source-level counterexample candidate for a caller controlling window inputs, pending a regression test. |
| Field cut has an independent local effect | `Route.fieldAnswer` lines 1131–1138 builds the edited field and change emission before the generated write reaches policy. A denied copy cannot create a transfer. A denied cut can still change the document. | Add a selected-text Ctrl+X test under a profile lacking write. Decide and document the local editing semantics. If rejection must preserve text, gate the cut before editing. Keep this separate from the proved absence of host writes. |
| Acceptance fixture placement | [Tests/App/Capabilities](../Tests/App/Capabilities.lean) uses two generations of the main owner in `slots` and `batches`. Those alone do not exercise simultaneous windows. The actual two-window input and denial pair is in [Tests/X11/Multi](../Tests/X11/Multi.lean) lines 281–337 and is invoked by its suite. | Retain the wire fixture. Add a simultaneous two-owner case in the requested app suite, or explicitly record the cross-suite split for §1 acceptance. |
| New backend work can escape the current classifier mutation | [The mutation guard](../scripts/test-capability-coverage.py) compiles the current request classifier with and without one new request. It cannot detect an automatic operation added entirely inside a transport loop, or incorrect mapping of a constructor to an existing class. | Keep the constructor control and semantic cases. Require review of automatic operations and new handoff sites alongside packet and driver changes. |

## Request paths and guarantees

Paths below refer to the application boundary of the shared window runtime.
The grant list is an upper bound. A granted command can fail a later runtime,
activation, lifetime, backend or server check.

| Producer and request | Guard and consumer | Refusal and evidence |
|---|---|---|
| Program init, updates, delayed messages, task and effect callbacks | [Windows](../LeanGtk/App/Windows.lean) `Restricted.start`, `serve`, `drain`, `absorb`, `checkedFlush` and `issue` classify before `issueOne`. Both the ordinary budget and last-close flush in `publishWith` receive the checked function. | Missing grant consumes the item once with owner, empty announcement placeholder and fixed class reason. Blocking keeps the item and entire ordered suffix. `restricted_stage_order` and `restricted_queue_order` cover the two stages. No eventual drain follows without completed work. |
| App effect, task, cancellation | [Host](../LeanGtk/Backend/X11/Host.lean) `commands` and `carry` iterate records and the cancellation array. The concrete restricted executable uses Empty effects. `Restricted.release` strips unauthorized cancellations. | `profile_cancellations` covers even a foreign machine. `AuthorizedReport` additionally excludes launch records and the task projection without a grant. Registry cleanup and worker execution remain driver behavior. |
| Scheduling, display, pointer, shutdown | [Profile](../LeanGtk/App/Restricted.lean) requires all three infrastructure grants. `Capability.windows` includes publication, creation, removal, pointer changes, frame scheduling, wakeups and exit. | Incompatible profile creation fails. `HandoffAllowed` and `ReportAllowed` cover automatic output channels. Display contents, timing and number of frames remain observable. |
| URI, notifications including removal, dialog, announcement, internal text drag | [CapabilityPolicy](../LeanGtk/App/CapabilityPolicy.lean) and [Capabilities](../LeanGtk/App/Capabilities.lean) classify commands and decisions including privileged variants. `Runtime.stageDrags` consumes issued drag requests. | Restricted native startup rejects grants for URI, notifications, dialog, announcement and app effects. Drag/drop has its own grant. File-drop advertisement requires the extra check above. |
| App read, authorized write, automatic field copy/cut | `Windows.drain` stages `incoming.writes` ahead of update commands. `place` routes accepted transfers to the serialized slot. `Multi.State.submit` rechecks the **request**, then `beginSelection` checks the live generation and current activation ledger. | Missing grant yields a fixed refusal before placement. Activation or transfer failure can still deny a granted operation. `selection_observation` links success to the exact checked claim or UTF-8 read with the same owner, tag and installed session. |
| Automatic field paste | `queuePaste` keeps the newest ticket per owner. `checkedAsk` waits for command processing, then checks field permission independently of ordinary reads. `Receipt.paste` carries a placeholder command. | `restricted_paste_denied` consumes live queued tickets with one refusal each, retaining the transfer slot. The separate lower-level answer issue above concerns the editor's route. |
| Incoming selection events, peer requests, ownership changes and replies | X11 receives display traffic even without clipboard grants. The slot transition is distinct from `selectionWrite`, peer handling, settings discovery and XDND. | `Submission` detects the slot turn with an outstanding transfer. A local paste can finish immediately while occupying the completion slot. Absence of conversion observed by a peer alone cannot exclude that case. |

## Reachability and coverage boundaries

* **C-2.** [Hello](../LeanGtk/App/Hello.lean) is shared by both executables.
  [hello_no_commands](../LeanGtk/Spec/Privacy/Hello.lean) quantifies over every
  update, including arbitrary update functions, plus initialization,
  subscriptions and effect replies. `commands_closed` supplies the generic
  command inventory. Neither proves absence of automatic field requests.
* **C-0.** [The specifications](../LeanGtk/Spec/Privacy/Capabilities.lean)
  and [proofs](../LeanGtk/Proofs/Privacy/Capabilities.lean) establish
  `profile_start_allowed`, `profile_resume_allowed` and
  `x11_profile_start_allowed`. The continuation lemma assumes a permitted
  incoming slot. `profile_handoff_allowed` discharges that premise from
  startup with no runtime, fixes all three closures via `Configured`, and
  carries slot authority across arbitrary finite `Turns`. `ProfileInitial`
  includes the host's sharing-off, pacing and latching switches. Every
  reachable endpoint can be a prefix of a longer run. For every next input
  `ProfileAttempt` covers all admitted prefixes and successful iterations,
  including those before a later error. An error yields no completed trace.
  This says nothing about rollback of IO already performed by the host.
  `launch_handoff_allowed` proves the same for `startProfile` with every
  `access`, so also for the default launch with a grant for each transfer.
  There a transfer that starts is seen from the state (`TransferAllowed`),
  not from the scheduler branch, because a scoped transfer has its own.
* **C-5.** `hello_launch_no_clipboard`, for every `access`, and
  `hello_no_clipboard`, for `.classOnly`, exclude read callbacks, field tickets and
  write claims as **accepted decisions** in reports and the serialized slot.
  Even an arbitrary supplied receipt cannot pass the active submission guard.
  [selection_observation](../LeanGtk/Spec/Privacy/SelectionObservation.lean)
  proves both directions for a successful real iteration. The wire changes
  from available to occupied. A check only at turn endpoints could miss
  submission and completion in one turn. This does not prove arbitrary
  encoded byte streams free of particular opcodes or cover all process IO.
* **Other entry points.** `Capability.host` inventories single-window
  `HostOutput` including independent arrays. The run theorem uses
  `Windows.Output` and `X11.Multi`. `multi_display_footprint` constrains
  outer fields and Empty effects. The ordinary `window_runtime_footprint`
  does not establish restricted behavior. Embedding, headless, ordinary X11,
  Wayland including #55, AppKit and Win32 do not acquire this profile by
  using the shared library.

## Driver and controls

[RestrictedHello](../apps/RestrictedHello.lean) passes the three-grant
profile and disables shared memory. [Driver.runRestricted](../LeanGtk/Driver/Run.lean)
checks Linux before selecting X11, supplies no late channel and removes
the reservation function. [XHost.connectRestricted](../LeanGtk/Backend/X11/Host.lean)
checks grants, shared memory and font directory before `withDisplay`.
It runs `Multi.startProfile` in ordinary mode with no optional bus. With the default
`access` that is `Multi.startScoped`, where every clipboard transfer needs its own grant;
with `.classOnly` it is `Multi.startRestricted`. `restricted-hello` uses the default.
`Multi.start` constructs discovery bytes before restricted closures replace
the ordinary closures. No application runs in that interval. `Host.turn`
writes display output, executes permitted records and loops via `Multi.step`.
No fallback to ordinary startup appears in this path. [DemoHello](../apps/DemoHello.lean)
continues to use the ordinary driver.

[The platform inventory](../LeanGtk/Backend/PlatformCapabilities.lean)
separates defaults, options, supplied resources and unavailable operations.
It is descriptive. The restricted launcher still trusts display and
authority discovery, bundled font loading, X11 settings and native cleanup.
[Driver.readAuthority](../LeanGtk/Driver/Display.lean) can read an explicit
or environment-selected path, which a `native` grant can pin (row 9b). A byte cap cannot restrict device type.
Arbitrary host code, compiler/runtime, native calls, X server, file and
descriptor confinement and camera access remain §9 assumptions or work.
The [ordinary native inventory](native-calls.md) needs independent artifact
evidence for the restricted binary.

| Control read at this revision | What it establishes if green |
|---|---|
| `hello_launch_witness` (every `access`), `hello_startup_witness` (`.classOnly`) | A real 12-byte anonymous setup and first pump for supplied fonts and switch values. Its 320×240 config precedes a server response. It does not render the executable's 300×196 window. |
| `app.capabilities` | Constructor mapping and deny-by-default checks, legacy read, missing grants, unsupported targets, startup rendering, blocked retry with wrong-generation refusal, exact denial count, real button press/release, changed greeting text in the view, changed surface and graceful close. |
| `Tests/X11/Multi.restrictedFields` and `allowedField` | First-window read before publication and second-window Ctrl+V denied, empty slot, no selection packet and continuing edit/repaint. Granting field paste alone starts a real backend transaction. The packet test also recognizes atom discovery, so this positive case alone does not establish completed conversion. |
| [Private peer](../scripts/test-restricted-hello.py), [launcher](../scripts/x11-clipboard.sh) | The observer owns PRIMARY and CLIPBOARD before startup and through exit. A distinct connection forces SelectionRequest and SelectionClear on both before and after the runs. It compares two stable 300×196 frames byte-for-byte with ordinary Hello and sends WM_DELETE_WINDOW. Rejected server requests, local results and unrelated selections lie outside this observation. |
| [Gate](../scripts/gate.sh) | Invokes the constructor mutation, suites and X11 integration. Confirm that the Linux job actually ran the peer and its controls before citing executable evidence. |

Retain the partial C-0 and C-5 verdicts. Report the proved application
boundary, static driver review and live peer evidence separately.
