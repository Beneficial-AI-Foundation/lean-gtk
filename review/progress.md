# Verification campaign progress ledger

Maintained by Codex with next-wave. Only the orchestrator edits this file.

Parallel limit: 3
Loop scope: phases 1–10
Usage gate: 95%
Design document: review/PLAN.md

## How to read this file

IDs retain review priorities. Needs lists completed prerequisites. Owns uses LeanGtk-relative module paths, except repository paths such as Tests, apps and docs. Category/group owns both Spec and Proofs. Par is new (new files and single-file checks), wt (isolated worktree), or solo (integration). Status is todo, doing (date), done (date), blocked (reason) or split (children). Split again before dispatch if scope exceeds one substantial obligation or six files.

Every row inherits the common proof contract and integration checklist in PLAN.md. Prove real initialization and preservation through arbitrary finite runs, including failure, retry, cancellation and shutdown. Separate requests, decisions, handoffs and external observations. Include usable and denied paths. Preserve legacy behavior. Each reader row includes §8 Method and Acceptance, including product/offset/native size bounds before allocation, advancement, exact consumption, partial input and termination where applicable.

Every wave requires review of umbrella, suite and API changes, lake build, lake build tests Tests, lake env lean review/Boundary.lean, python3 -I scripts/make_specs_csv.py, scripts/check-specs.sh, python3 -I scripts/check-property-map.py, scripts/check-api.sh, python3 -I scripts/gen-api-docs.py --check and scripts/gate.sh. Use private Xvfb and Pulse, run sanitizers and matching CI for native work. Record failures, skipped platforms, smallest counterexample, revision, commands and next steps. No exit before green checks and reproducible evidence.

## Current wave
(empty)

## Branches and PRs
All ten milestones use the same draft. Continue pushing verified waves to this branch. Check each milestone independently and mark the PR ready only after all ten exits, the independent audit and required CI pass.

| Phases | Branch | Base | PR | State |
|---|---|---|---|---|
| 1–10 | verification-1-capabilities | main | [#58](https://github.com/Beneficial-AI-Foundation/lean-gtk/pull/58) | draft |

## Phase 1 — Application capabilities

[Requirement 1](PLAN.md#1-application-capabilities). Exit requires all targets and the following acceptance criterion.

In `Tests/App/Capabilities.lean` cover every constructor, startup, field paste,
a blocked queue followed by retry and a second window. Force a disallowed request and check both
the refusal and the absence of backend work. A real X11 peer on a private display must see normal
Hello frames without any clipboard conversion. Adding a new request constructor must force review.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 1a | Classify every Cmd, Request (including paste placeholder), HostOutput, Windows.Output and slot exhaustively. Default deny, separate effects/tasks/scheduling/display and each external channel | — | App/Capabilities | new | done (2026-12-28) |
| 1a.platform | Classify startup, display setup, shared memory, fonts, settings, IME, accessibility, audio and cleanup by backend with explicit unavailability | 1a | Backend/PlatformCapabilities | new | done (2026-12-28) |
| 1a.test | Exercise every constructor, normal rendering and pure read denial, check new constructors break compilation | 1a | Tests/App/Capabilities | new | done (2026-12-28) |
| 1c | Share real greeting and button with executable and prove all updates emit no commands | — | App/Hello,apps/DemoHello.lean,Privacy/Hello | wt | done (2026-12-28) |
| 1b | Enforce fixed external policy on Windows.start/step/resume before handoff, bounded refusal once, preserve owner and order | 1a | App/Restricted,App/Windows,App/Capabilities,App/CapabilityPolicy | wt | done (2026-12-28) |
| 1b.test | Retain rendered startup, redacted denial, blocked reads, retry, no repeat plus missing mandatory grants and unsupported platform | 1b | Tests/App/Capabilities | wt | done (2026-12-28) |
| 1b.auto | Cover automatic paste, delayed work, feedback and retry. Prove suffix preservation | 1b | App/Restricted,App/Windows,Privacy/RestrictedQueue | wt | done (2026-12-28) |
| 1b.x | Check Multi.start/step including selection slot before wire construction. Separate unsolicited incoming events | 1b.auto, 1a.platform | Backend/X11/Multi,Backend/X11/Restricted,App/Windows | wt | done (2026-12-28) |
| 1b.driver | Opt-in Linux X11 launch, deny unsupported profiles before dispatch, keep legacy behavior | 1b.x, 1c | Driver/Run,Driver/App,Backend/X11/Host,App/Hello,apps/RestrictedHello.lean | wt | done (2026-12-28) |
| 1b.init | Prove startup handoffs allowed including first frame and initial requests | 1b.x | Privacy/Capabilities,App/Windows,Backend/X11/Restricted | wt | done (2026-12-28) |
| 1b.step | Prove local preservation for every restricted step including failures and retry | 1b.init | Privacy/Capabilities,Backend/X11/Multi,Backend/X11/Restricted,App/Windows | wt | done (2026-12-28) |
| 1b.run | Derive profile_handoff_allowed over arbitrary finite runs | 1b.step | Privacy/Capabilities,Backend/X11/Restricted | wt | done (2026-12-28) |
| 1c.run | Prove hello_no_clipboard excluding claims, reads and automatic conversions | 1b.run, 1b.observe, 1c | Privacy/Capabilities,Backend/X11/Restricted | wt | done (2026-12-28) |
| 1c.test | Start, render, press/release, alternate frame, close. Deny pre-frame read and later field paste without backend work, retry blocked queue and use second window | 1a.test, 1b.driver | Tests/App/Capabilities,Tests/X11/Multi | wt | done (2026-12-28) |
| 1c.peer | Observe actual Hello frames and no conversions on private X11 with positive peer control | 1b.driver | scripts/x11-clipboard.sh,scripts/test-restricted-hello.py,Tests/Backend/HelloPeer | wt | done (2026-12-28) |
| 10a | Implement versioned reviewed registry and schema validation per §10a including five evidence categories and explicit unknown | — | docs/security-claims.json,scripts/check-claims.py | new | done (2026-12-28) |
| 1.c1 | Diagnose macOS sanitizer real_pointer assertion and timeout on 60049ef (job 161778070275). Require passing platform rerun without weakening controls | — | Tests/Backend/AppKit.c | wt | done (2026-12-28) |
| 1b.observe | Prove actual successful selection submission in an iteration implies Submission and vice versa, including the changed wire state | 1b.step | Backend/X11/Multi,Backend/X11/SelectionWire,Privacy/SelectionObservation | wt | done (2026-12-28) |
| 1.audit | Independently challenge capability coverage, theorem scope, peer controls, profile enforcement and nonvacuity | 1c.run, 1c.test, 1b.observe | docs/capability-audit.md | new | done (2026-12-28) |
| 1b.paste | Reject unsolicited .pasted replies without field permission in restricted step and check completion routes. Prove denial before edit or callback | 1.audit | App/Windows,Privacy/Capabilities | wt | done (2026-12-28) |
| 1b.fields | Exercise denied paste and matching synthetic ticket, authorized completion, selected cut refusal and simultaneous owners at app boundary | 1b.paste | Tests/App/Capabilities | wt | done (2026-12-28) |
| 1b.cut | Set and document local edit semantics for denied cut, preserving ordinary behavior and testing the selected text after denial | 1b.fields | App/Route,App/Windows,Spec/Privacy/RestrictedQueue,Tests/App/Capabilities,docs/safety.md | wt | done (2026-12-28) |
| 1b.drop | Prove stage registration and dropDrive conversion and delivery require dragDrop permission, including repair, refusal and incoming traffic | 1.audit | Backend/X11/Multi,Backend/X11/XdndWire | wt | done (2026-12-28) |
| 1b.drop.run | Prove no advertising, conversion start or delivery without grant over initialized finite runs, prefixes, reopen and retry | 1b.drop, 3a.x.init | Backend/X11/Multi,Backend/X11/Resources,Privacy/DropCapabilities | wt | done (2026-12-28) |
| 1b.drop.test | Actual file handler, negative and positive XDND wire traces for advertisement, conversion and delivery. Verify guard removal fails | 1.audit | Tests/X11/Multi,Tests/X11/XdndPeer | wt | done (2026-12-28) |
| 1b.review | Require explicit review of automatic backend work sites and classifier changes alongside packet or driver edits | 1.audit | scripts/test-capability-coverage.py,docs/safety.md | wt | done (2026-12-28) |
| 1.c2 | Verify bounded retry of pinned elan installer following 503 on job 161950653715 and confirm subsequent installation | — | .github/workflows/ci.yml | solo | done (2026-12-28) |
| 1.exit | Integrate registries, update safety, verdicts and report together. Verify targets and acceptance including platform CI, audit evidence and PR checklist | 1.c1, 1.c2, 1a, 1a.platform, 1a.test, 1c, 1b, 1b.test, 1b.auto, 1b.x, 1b.driver, 1b.init, 1b.step, 1b.run, 1b.observe, 1c.run, 1c.test, 1c.peer, 10a, 1.audit, 1b.paste, 1b.fields, 1b.cut, 1b.drop, 1b.drop.run, 1b.drop.test, 1b.review | docs/safety.md,docs/property-map.md,docs/security-claims.json,review/progress.md | solo | todo |

Exit criterion checked: [ ]

### Application capability exit evidence

The Linux gate at `3f13f1d` ran all 52 steps. `app.capabilities` covered every
request and command, the slot, blocked retry, a second live editor, denial
without callback and subsequent usable edits. `x11.multi` checked the wire
requests, including startup and field paste while rendering continued.
The private X11 peer matched two 300×196 frames, observed clean close and
saw no PRIMARY or CLIPBOARD conversion or claim. Both positive peer controls
passed. Strict RestrictedHello scanning reached 17,237 constants with zero
violations. Five missing-case probes and changed-class, handoff and guard
mutations failed as intended.

The [audit](../docs/capability-audit.md) predates the repairs recorded in
waves 12–14. See [safety](../docs/safety.md) for the current profile. The
proofs constrain the pure path. The display can send events. Raw drivers
and deployment still require separate evidence. Host input after a granted
but cancelled transfer is tracked by 2b.cancel. CI run 52364078202 passed
the installer step following the earlier HTTP 503.

## Phase 2 — Authorization history

[Requirement 3](PLAN.md#3-authorization-history). Exit requires all targets and the following acceptance criterion.

Replay two windows interleaving gestures, close and reopen with the same key,
advance and roll back clock samples, delay a portal reply, retry after expiry and exercise the
menu path. Include a positive trace with a real reservation gap. Show that changing only a
ledger cannot be a legal host transition. A qualifying event establishes the modeled gesture,
leaving physical origin and consent to a particular action as separate questions.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 3a | List each host update site and required preservation lemma including routing/ledger counterexample | — | docs/history-sites.md | new | done (2026-12-28) |
| 3a.run | Define actual initialized history for step, budget, time, clipboard, drops, frames, close and replacement indexed by lifetime | 3a, 1a | App/Windows,App/History,App/Activation | wt | done (2026-12-28) |
| 3a.project | Prove projection to Windows.Run where applicable and exclude arbitrary ledger mutation | 3a.run | Security/ActivationHistory,App/History | wt | done (2026-12-28) |
| 3a.x.init | Establish indexed callback, mode, program and empty runtime at both starts, IME fallback, sharing, pacing and latching | 3a.run | Backend/X11/Multi,Backend/X11/History | wt | done (2026-12-28) |
| 3a.x.commit | Prove commit installs exactly returned machine including exit discard and shutdown | 3a.x.init | Backend/X11/Multi,Backend/X11/History | wt | done (2026-12-28) |
| 3a.x.launch | Connect delayed launch to History.Run and first reports, using actual config | 3a.x.commit | Backend/X11/Multi,Backend/X11/History | wt | done (2026-12-28) |
| 3a.x.drive | Refine drive, clock samples, pacing and reconnect to Between | 3a.x.init | Backend/X11/Multi,Backend/X11/History | wt | done (2026-12-28) |
| 3a.x.admit | Refine accept, stop, filter, read and deferred inputs to host stages | 3a.x.drive | Backend/X11/Multi,Backend/X11/History | wt | done (2026-12-28) |
| 3a.x.take | Refine ordinary selection, interruption, skip and disconnect to history | 3a.x.init | Backend/X11/Multi,Backend/X11/History | wt | done (2026-12-28) |
| 3a.x.budget.resume | Prove resume and continuation through commit including busy, rejection and shutdown | 3a.x.take, 3a.x.admit | Backend/X11/Multi,Backend/X11/History | wt | done (2026-12-28) |
| 3a.x.budget.deliver | Connect scale, IME, ordinary and ahead fallback through delivery and commit, deriving OrdinaryAt | 3a.x.take, 3a.x.admit, 3a.x.budget.resume | Backend/X11/InputMethod,Backend/X11/Multi,Backend/X11/History | wt | done (2026-12-28) |
| 3a.x.budget | Connect run, busy resume, tick, scale and IME delivery to History.advance and proceed | 3a.x.take, 3a.x.commit, 3a.x.budget.resume, 3a.x.budget.deliver | Backend/X11/Multi,Backend/X11/History | wt | done (2026-12-28) |
| 3a.x.drop | Refine XDND completion, refusal and repair to actual drop or unchanged history | 3a.x.init | Backend/X11/Multi,Backend/X11/History,Backend/X11/XdndPeer,Backend/X11/XdndWire,Backend/X11/Windows | wt | done (2026-12-28) |
| 3a.x.reply.slot | Prove State.submit and beginSelection use the exact live slot, ledger tick and checked policy or provide refusal evidence | 3a.x.commit, 1b.observe | Backend/X11/Multi,Backend/X11/History | wt | done (2026-12-28) |
| 3a.x.reply.finish | Show delivery and finishSelection create precisely the completion stage, retaining owner and original receipt across suppressed callbacks | 3a.x.commit | Backend/X11/Multi,Backend/X11/History | wt | done (2026-12-28) |
| 3a.x.reply | Refine slot live check, completion, failed submission and denied receipt before resume | 3a.x.commit, 3a.x.reply.slot, 3a.x.reply.finish, 3a.x.budget | Backend/X11/Multi,Backend/X11/History,Backend/X11/Windows | wt | done (2026-12-28) |
| 3a.x.iteration | Compose each successful iteration, preserving installed callbacks and mapping external receipts | 3a.x.launch, 3a.x.admit, 3a.x.budget, 3a.x.drop, 3a.x.reply | Backend/X11/Multi,Backend/X11/History | wt | done (2026-12-28) |
| 3a.x.prefix | Compose bounded loops, arbitrary admitted prefixes before failure and output stripping including attempted histories | 3a.x.iteration | Backend/X11/Multi,Backend/X11/History | wt | done (2026-12-28) |
| 3a.x | Refine real X11 start and transitions to history including retries and shutdown | 3a.run, 3a.x.init, 3a.x.commit, 3a.x.launch, 3a.x.drive, 3a.x.admit, 3a.x.take, 3a.x.budget, 3a.x.drop, 3a.x.reply, 3a.x.iteration, 3a.x.prefix | Backend/X11/Multi,Backend/X11/History | wt | done (2026-12-29) |
| 3b.init | Prove base and replay for reservations, serial freshness and monotone time | 3a.run | App/History | wt | done (2026-12-28) |
| 3b.input | Prove validated pointer and key mint preservation and inclusive expiry | 3b.init | App/HistoryInput,App/ActivationReplay | wt | done (2026-12-28) |
| 3b.stage | Extend serve_actions to restricted staging including denied cut via cutInput_spec | 3b.input, 1b.cut | App/HistoryInput,App/Windows | wt | done (2026-12-28) |
| 3b.admit | Prove admit_history for all accept branches including assist, clock rollback and broadcasts | 3b.input | App/Host,App/Windows,App/HistoryAdmission | wt | done (2026-12-28) |
| 3b.issue | Prove issue_history for both flush paths, block, retire, slot placement and output scheduling | 3b.input | App/Windows,App/HistoryIssue | wt | done (2026-12-28) |
| 3b.owners | Prove fresh ledger, global reservation and exact generation reuse at openAll and reconciliation including failure | 3b.input | App/Windows,App/HistoryOwners | wt | done (2026-12-28) |
| 3b.publish.post | Prove owner and activation preservation through Posting.remove and Posting.show including failed paint | 3b.owners | App/Route,App/Host,App/Runtime,App/Windows,App/HistoryOwners | wt | done (2026-12-28) |
| 3b.publish.fold | Derive pointwise ledger history through repaint folds and retained departures including Born | 3b.publish.post | App/Windows,App/HistoryOwners | wt | done (2026-12-28) |
| 3b.publish | Prove ledger preservation at publication, removal, failed repaint and shutdown including retained departures | 3b.owners, 3b.issue, 3b.publish.post, 3b.publish.fold | App/Windows,App/HistoryOwners,App/HistoryIssue | wt | done (2026-12-28) |
| 3b.delta | Compute exact per-owner actions from each Entry and prove machine effect for actual resume and step in both modes | 3b.admit, 3b.stage, 3b.publish | App/Windows,App/HistoryReplay | wt | done (2026-12-28) |
| 3b.launch | Prove windows_initial_history including first budget and init commands for both modes | 3b.owners, 3b.delta | App/History,App/HistoryReplay | wt | done (2026-12-28) |
| 3b.fresh | Prove global serial lower bound and monotone clock across disjoint generations including host changes and rejected inputs | 3b.launch | App/HistoryFresh,App/HistoryReplay,App/WindowRoster,App/Windows | wt | done (2026-12-28) |
| 3b.windows | Prove cross-window reservation, replacement and all remaining constructor preservation | 3b.input, 3b.stage, 3b.admit, 3b.issue, 3b.owners, 3b.publish, 3b.delta, 3b.launch, 3b.fresh | App/HistoryLedger | wt | done (2026-12-28) |
| 3b.unique | Prove uniqueness of mint position and owner generation across different window histories using prior serial ceiling and validation trace | 3b.fresh | App/HistoryUnique | wt | done (2026-12-28) |
| 3b.run | Prove live_ledger_replay and serial_unique_across_windows for every prefix | 3b.windows, 3b.unique, 3a.project | Security/ActivationHistory | wt | done (2026-12-28) |
| 3b.bridge | Translate App Activation.Trace actions to Portal history and prove advance, replay, mint and acceptance equivalence including reservation gaps and expiry | 3b.input | Backend/Portal/History | wt | done (2026-12-28) |
| 3b.portal | Relate app history to reservation-aware portal replay | 3b.run, 3b.bridge | Backend/Portal/Dispatch,Backend/Portal/History | wt | done (2026-12-28) |
| 3c.finish | Preserve ordered privileged owner and receipt pairs through both ask paths, redaction and release | 3b.issue | App/Windows,App/HistoryIssue | wt | done (2026-12-28) |
| 3c.collect | Prove exact ordered captured records for Service.collect and State.sent, including excess, critical and short display writes | 3c.finish | Backend/X11/Loop,Backend/X11/ServiceHistory | wt | done (2026-12-29) |
| 3c.work | Characterize actual source and snapshot for State.work and permit including stale, blocked and unsettled branches | 3c.collect | Backend/X11/Loop,Backend/X11/ServiceHistory | wt | done (2026-12-29) |
| 3c.queue | Prove serviceStep, failed, next and disconnect retirement preserve queued sources and consume only submitted records | 3c.work | Backend/X11/Loop,Backend/X11/ServiceHistory | wt | done (2026-12-29) |
| 3c.dispatch | Track job origin and matched payload across actual Dispatch transitions, refusals, signals and disconnection | 3b.portal | Backend/Portal/Dispatch,Backend/Portal/History | wt | done (2026-12-29) |
| 3c.control | Prove exhaustive non-pending dispatch command allowlist including version, dismissal, resolution, disconnect and farewell, excluding alternate protected calls | 3c.dispatch | Backend/Portal/Dispatch,Backend/Portal/History | wt | done (2026-12-29) |
| 3c.pump.step | Derive config preservation and exact write, read staging, pump, eof and application branch equations including zero-count retry | 3c.queue | Backend/DBus/Pump,Backend/DBus/PumpHistory | wt | done (2026-12-29) |
| 3c.pump.batch | Prove decideBatch serialization and ordered issued callbacks including response bytes, cancellation, failure and parting offset | 3c.pump.step | Backend/DBus/Pump,Backend/DBus/PumpHistory | wt | done (2026-12-29) |
| 3c.pump.feed | Refine feed to exact session replies, received callbacks, startup and connection retirement | 3c.pump.batch | Backend/DBus/Pump,Backend/DBus/PumpHistory,Backend/DBus/Client,Backend/DBus/Session | wt | done (2026-12-29) |
| 3c.pump.portal | Refine portal config and event sequence to Connection including entropy, tags, issued callbacks and failure | 3c.control, 3c.pump.feed | Backend/X11/PortalHistory,Backend/Portal/PumpHistory,Backend/Portal/Dispatch | wt | done (2026-12-29) |
| 3c.pump.frame | Locate the exact originating startup or feed or application event for observed bytes in a real ordered Calls trace, retaining the write suffix and offset even across repeated identical batches | 3c.source, 3c.pump.feed | Backend/X11/SourceHistory,Backend/X11/FrameHistory | wt | done (2026-12-29) |
| 3c.pump.method | Classify a fresh portal write as session bytes, allowlisted controls or a protected singleton, preserving exact pending payload and serial through callbacks | 3c.pump.portal, 3c.pump.frame | Backend/X11/PortalHistory,Backend/X11/FrameHistory | wt | done (2026-12-29) |
| 3c.pump.emit | Recover actual emit success from protected dispatch application, derive exact tracking serial, singleton tag and serialized payload through issued callbacks | 3c.pump.portal | Backend/Portal/Dispatch,Backend/Portal/PumpHistory | wt | done (2026-12-29) |
| 3c.pump | Relate queued job, serialized frame, offset and pending replies across pump application and transport retries | 3c.dispatch, 3c.pump.portal, 3c.pump.method, 3c.pump.emit | Backend/X11/PortalHistory,Backend/X11/FrameHistory,Backend/X11/HandoffHistory | wt | done (2026-12-29) |
| 3c.offset.driver | Prove the production checked-write decision preserves exact bytes and checks each offset-zero attempt under the lock. Relate suffix to Emission.cursor, distinguish syscall assumptions | 3c.work, 3c.pump | Driver/Posix,Driver/Run,Driver/WriteHistory | wt | done (2026-12-29) |
| 3c.offset.test | Exercise actual checked write on private socket pair with positive send, zero retry denial, partial continuation, invalid offset and fresh refusal | 3c.pump | Tests/Driver/Posix | wt | done (2026-12-29) |
| 3c.offset | Separate fresh permit at offset zero from exact partial framing continuation and document native scheduling gap | 3c.work, 3c.pump, 3c.offset.driver, 3c.offset.test | Driver/WriteHistory,Backend/X11/HandoffHistory,docs/history-sites.md | wt | done (2026-12-29) |
| 3c.batch | Prove short writes retain the batch and completed ordinary batches advance or exit exactly once via actual Host.turn control flow, including empty display bytes | 3c.collect, 3a.x | Backend/X11/Host,Backend/X11/BatchHistory | wt | done (2026-12-29) |
| 3c.schedule | Derive Scheduled at actual serviceTurn branches for all IO responses and entropy, including write, idle, EOF and errors | 3c.queue | Backend/X11/Host,Backend/X11/SourceHistory | wt | done (2026-12-29) |
| 3c.exchange | Track unchanged service or scheduled step through exchange, display reads, job replies, IME, cleanup and retries in Host.turn | 3c.schedule, 3c.batch | Backend/X11/Host,Backend/X11/SourceHistory | wt | done (2026-12-29) |
| 3c.source | Prove queue origin over initialized driver prefixes linking actual records and delayed writes to Released | 3c.queue, 3a.x, 3c.batch, 3c.exchange | Backend/X11/SourceHistory,Backend/X11/BatchHistory | wt | done (2026-12-29) |
| 3c.selection | Connect actual privileged clipboard submission to originating slot and live same-lifetime mint including refusal and cleanup | 3a.x, 3c.finish | Backend/X11/History,Backend/X11/Multi | wt | done (2026-12-29) |
| 3c.retry | Preserve command, operation, owner, payload through queue, refusal, reconnect and retry. Revalidate byte zero and preserve partial framing | 3b.portal, 3a.x, 3c.finish, 3c.source, 3c.offset, 3c.selection | Backend/X11/HandoffHistory,Backend/X11/AuthorizedHistory,Backend/DBus/Session | wt | done (2026-12-29) |
| 3c | Derive handoff_has_mint from observed handoff via window_runtime_authority, portal_emit and portal_first_byte without assumed replay. Include privileged clipboard | 3c.retry | Security/ActivationHistory | wt | done (2026-12-29) |
| 3c.input | Derive exact validated activation delta for receiveInput, dispatchHost and heed, including all non-native inputs | 3b.run | App/Host,App/Runtime,App/SingleHistory | wt | done (2026-12-29) |
| 3c.publish | Prove single update, command issue, publication and finish replay with shutdown, fallback and continuation | 3c.input | App/Runtime,App/SingleHistory | wt | done (2026-12-29) |
| 3c.start | Establish initialized single run and preservation for startWith, startOwned, stepWith and wrappers including suffix and retries | 3c.publish | App/SingleHistory,App/Runtime,App/ActivationReplay,App/HistoryLedger | wt | done (2026-12-29) |
| 3c.headless | Refine Headless and Headless.Multi scripts, settle and exhaustion to runtime histories | 3c.start, 3b.run | Backend/Headless,Backend/HeadlessHistory | wt | done (2026-12-29) |
| 3c.embed | Refine Embed start, select, step, pack and retry to single history including ticketed paste | 3c.start | App/Embed,App/EmbedHistory | wt | done (2026-12-29) |
| 3c.x11 | Refine X11 single-window launch, delivery, retries and disconnect to single history | 3c.start | Backend/X11/Backend,Backend/X11/SingleHistory | wt | done (2026-12-29) |
| 3c.mac.accept | Prove exact admission ledger delta for all accepted inputs, decoded menu success and refusal, queued events, accessibility and geometry | 3c.start | Backend/Mac/Backend,Backend/Mac/History | wt | done (2026-12-29) |
| 3c.mac.commit | Prove Mac runtime initialization, commit and restore, direct advances, interruptions and refusal including command suffix and clocks | 3c.mac.accept | Backend/Mac/Backend,Backend/Mac/History | wt | done (2026-12-29) |
| 3c.mac | Refine Mac backend start, accept, restore, step, commit and direct advances including choice ledger transition | 3c.start, 3c.mac.commit | Backend/Mac/Backend,Backend/Mac/History | wt | done (2026-12-29) |
| 3c.win.step | Derive Windows initial and per-step history links for accept, geometry, continuation, rollback, commit, IME, focus, resume and delivery | 3c.start | Backend/Win/Backend,Backend/Win/History | wt | done (2026-12-29) |
| 3c.win | Refine Windows backend initialization, delivery, completion and direct advances to single history | 3c.start, 3c.win.step | Backend/Win/Backend,Backend/Win/History | wt | done (2026-12-29) |
| 3c.mac.issue | Derive source receipt, checked command, payload and deadline or refusal from actual panel and clipboard actions | 3c.mac | Backend/Mac/Loop,Backend/Mac/Pasteboard,Backend/Mac/TransferHistory | wt | done (2026-12-29) |
| 3c.mac.install | Prove Mac initialized backend and transfer queue origin through install, callbacks, jobs, pending panel, clipboard and cleanup paths | 3c.mac.issue | Backend/Mac/Loop,Backend/Mac/TransferHistory | wt | done (2026-12-29) |
| 3c.mac.transfer | Derive Mac loop transfer provenance at transferClock across install, plan, cancellation and callbacks | 3c.mac, 3c.mac.install | Backend/Mac/Loop,Backend/Mac/TransferHistory | wt | done (2026-12-29) |
| 3c.win.issue | Recover exact receipt, permission, successful authorization, payload and deadline from actual Windows copy and dialog actions, including denial branches | 3c.win | Backend/Win/Loop,Backend/Win/TransferHistory | wt | done (2026-12-29) |
| 3c.win.install | Preserve receipt origin, exact operation prefix, queue phase and backend execution through Windows install, callbacks and job transitions | 3c.win.issue | Backend/Win/Loop,Backend/Win/TransferHistory | wt | done (2026-12-29) |
| 3c.win.transfer | Derive Windows loop transfer provenance at permission including replies, drops, dialogs and service loss | 3c.win, 3c.win.install | Backend/Win/Loop,Backend/Win/TransferHistory | wt | done (2026-12-29) |
| 3c.wl.batch | Replay grouped pointer and key validation including cancellation, repairs and repeat without mint | 3c.input | App/Route,Backend/Wayland/Backend,Backend/Wayland/History | wt | done (2026-12-29) |
| 3c.wl.start | Prove discovery, start, first configure, presentation rollback and clock epoch establish the initial ledger, mode and suffix | 3c.start | Backend/Wayland/Backend,Backend/Wayland/History | wt | done (2026-12-29) |
| 3c.wl.commit | Prove commit, direct step, scale, staged resize and refusal preserve runtime ledger and input stream | 3c.wl.start, 3c.wl.batch | App/Route,App/Host,App/Runtime,Backend/Wayland/Backend,Backend/Wayland/History | wt | done (2026-12-29) |
| 3c.wl.delivery | Relate actual descriptor, display and grouped input selections, cancellation and repeat to validated records, with retry and shutdown | 3c.wl.commit | Backend/Wayland/Backend,Backend/Wayland/History | wt | done (2026-12-29) |
| 3c.wl | Derive Wayland initialization and step history through config changes, rollback, descriptor and epoch changes | 3c.wl.batch, 3c.start, 3c.wl.delivery | Backend/Wayland/Backend,Backend/Wayland/History | wt | done (2026-12-29) |
| 3c.wl.serve | Link every admitted copy to exact source receipt, payload, live ledger and actual validated mint across serve and commit including denial and retirement | 3c.wl | Backend/Wayland/Backend,Backend/Wayland/TransferHistory | wt | done (2026-12-29) |
| 3c.wl.reader | Track active and waiting readers in order across serve, commit, reply and failures, distinguishing fields, callbacks, invalid bytes and disabled services | 3c.wl.serve | Backend/Wayland/Backend,Backend/Wayland/TransferHistory | wt | done (2026-12-29) |
| 3c.wl.transfer | Prove Wayland copy and paste handoffs, field tickets, deferred transfer and malformed reply histories | 3c.wl, 3c.wl.reader | Backend/Wayland/Backend,Backend/Wayland/TransferHistory,Backend/Wayland/Source,Proofs/Security/WaylandClipboard | wt | done (2026-12-29) |
| 3c.wl.install | Establish loop start and installation, link step, serve, paste, again and take to actual backend calls, preserve output and descriptor identity | 3c.wl | Backend/Wayland/Loop,Backend/Wayland/LoopHistory | wt | done (2026-12-29) |
| 3c.wl.transport | Track acknowledged ranges across socket and pipe backpressure, identifier and payload preservation, descriptor disposal, closure and expiry | 3c.wl.install | Backend/Wayland/Loop,Backend/Wayland/LoopHistory,Tests/Wayland/Loop | wt | done (2026-12-29) |
| 3c.wl.follow | Lift remaining planned actions including input, jobs, replies, poll and exceptions through actual follow to initialized history | 3c.wl.transport, 3c.wl.transfer, 3c.wl.deadline | Backend/Wayland/Loop,Backend/Wayland/LoopHistory | wt | todo |
| 3c.wl.deadline | Carry exact approved source authority to deferred sink and enforce inclusive recheck at offset zero, including after zero progress and after source replacement. Test expiry and partial continuation | 3c.wl.transfer, 3c.wl.transport | Backend/Wayland/Backend,Backend/Wayland/Loop,Backend/Wayland/LoopHistory,Backend/Wayland/TransferHistory,Tests/Wayland/Loop | wt | todo |
| 3c.wl.loop | Prove Wayland loop installation and follow, descriptor identity, partial transport, expiry and disposal | 3c.wl.transfer, 3c.wl.follow, 3c.wl.deadline | Backend/Wayland/Loop,Backend/Wayland/LoopHistory,Backend/Wayland/TransferHistory | wt | todo |
| 3c.single.core | Publish distinct initialized single-window receipt and accepted token guarantees including ordered retry suffix and validated issuance, plus embedded and X11 corollaries | 3c.start, 3c.x11, 3c.embed | Security/ActivationHistory | wt | done (2026-12-29) |
| 3c.mac.panel | Prove pending panel serial and mode originate in an actual earlier submission across intervening steps with matching cancellation and delayed completions | 3c.mac.transfer | Backend/Mac/Loop,Backend/Mac/TransferHistory | wt | done (2026-12-29) |
| 3c.single.desktop | Publish Windows and Mac observed ABI provenance including throwing attempts, command position, gesture and worker deadline | 3c.win.transfer, 3c.mac.panel, 3c.single.core | Security/ActivationHistory | wt | done (2026-12-29) |
| 3c.single.wl | Publish Wayland offer and paste provenance through actual service execution, including duplicate receipts, source replacements and malformed deliveries | 3c.wl.transfer, 3c.single.core | Security/ActivationHistory | wt | todo |
| 3c.single | Prove distinct single-window run provenance | 3b.run, 3c.headless, 3c.embed, 3c.x11, 3c.mac, 3c.win, 3c.mac.transfer, 3c.win.transfer, 3c.wl.loop, 3c.single.desktop, 3c.single.wl | App/Runtime,Security/ActivationHistory | wt | todo |
| 3c.menu | Tie actual platform menu causes to menu_activation_trace and issuance through #62 late choice, matching current row, eviction, delivery and refusal | 3c.single.desktop | Backend/Mac/Loop,Security/ActivationHistory | wt | done (2026-12-29) |
| 3b.fixture | Exercise initialized interleaved windows, reservation gap, close and reopen, rollback and inclusive expiry with concrete validation and denial | 3b.run | Tests/App/ActivationHistory | wt | done (2026-12-28) |
| 3c.test | Exercise remaining §3 acceptance traces including delayed replies, retry, partial writes, menus and ledger-only mutation | 3c, 3c.menu, 3b.fixture | Tests/App/ActivationHistory,Tests/Portal/Dispatch,Tests/Mac/Menu | wt | done (2026-12-29) |
| 3.exit | Integrate registries, update safety, verdicts and report together. Verify targets and acceptance including platform CI, audit evidence and PR checklist | 3a, 3a.run, 3a.project, 3a.x, 3b.init, 3b.input, 3b.windows, 3b.run, 3b.portal, 3c.finish, 3c.retry, 3c, 3c.single, 3c.menu, 3c.test | docs/safety.md,docs/property-map.md,docs/security-claims.json,review/progress.md | solo | todo |

Exit criterion checked: [ ]

## Phase 3 — Clipboard permissions

[Requirement 2](PLAN.md#2-clipboard-permissions). Exit requires all targets and the following acceptance criterion.

Extend `Tests/App/FieldClipboard.lean` and `Tests/App/WindowRuntime.lean`.
Exercise synthetic and repeated input, missing grants, changed payload, exact deadline and one
tick later, owner replacement, focus loss, composition, two competing requests, late refusal,
malformed and oversized replies, duplicated completion and revocation. Add a private-display peer
test to `scripts/x11-clipboard.sh` that observes no denied request. Keep the legacy demo passing.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 2a | Define three modes, explicit legacy, private scoped grants and distinct field tickets. Bind operation, generation, channel, recipient, serial, deadline, write bytes and destination | 1a | App/Clipboard,App/Cmd,App/Commands | wt | todo |
| 2b | Reserve, recheck after stalls, consume once at first submission, allow same transport continuation, retire duplicates, expiry, close and refusal | 2a, 3b.run | App/ClipboardPermissions | wt | todo |
| 2b.cancel | Exclude late direct answers after serialized field cancellation or callback misuse. Include valid nonserialized answers and authorized slot cleanup. Preserve the existing class-level results | 1b.fields, 1b.cut | App/Windows,App/ClipboardPermissions,Tests/App/Capabilities,Security/ClipboardPermissions | wt | todo |
| 2b.reply | Revalidate owner, permission, field, ticket and composition. Clear terminal slot on revoke, success and suppressed failure without text leaks | 2b, 2b.cancel | App/ClipboardPermissions | wt | todo |
| 2c.route | Tie native/pasted, receiveInput and issue to grant and fresh repeated field input | 2b.reply | App/Route,App/Runtime,App/Commands | wt | todo |
| 2c.x | Enforce on window slot and begin/finishSelection including backpressure | 2c.route, 1b.x, 3c | App/Windows,Backend/X11/Multi | wt | todo |
| 2c.embed | Require checked ID and validated payload or explicitly refuse unsupported restricted embedding | 2c.route | App/Embed | wt | todo |
| 2c.proof | Prove read_has_grant for every covered read from actual reachable grant or field history | 2c.x, 2c.embed, 3c.single, 2c.Mac, 2c.Win, 2c.Wayland | Security/ClipboardPermissions | new | todo |
| 2c.once | Prove read_at_most_once counting submissions and deliveries per transfer ID | 2c.proof | Security/ClipboardPermissions | wt | todo |
| 2c.deny | Prove read_denied_silent and approved write payload equality. Recheck field_paste_private, field_paste_once and field_copy_secret | 2c.once | Security/ClipboardPermissions | wt | todo |
| 2c.test | Exercise every §2 acceptance case plus unrelated recent key, repeated input and successful paste | 2c.x | Tests/App/FieldClipboard,Tests/App/WindowRuntime | wt | todo |
| 2c.peer | Verify no denied request reaches peer and legacy demo passes | 2c.x | scripts/x11-clipboard.sh | wt | todo |
| 2c.Mac | Follow Mac installation, planning and transfer to completion or prove explicit unsupported refusal. Test valid, stale and revoked paths | 2c.route | Backend/Mac/,Driver/Mac/ | wt | todo |
| 2c.Win | Follow Win installation, planning and transfer to completion or prove explicit unsupported refusal. Test valid, stale and revoked paths | 2c.route | Backend/Win/,Driver/Win/ | wt | todo |
| 2c.Wayland | Follow Wayland installation, planning and transfer to completion or prove explicit unsupported refusal. Test valid, stale and revoked paths | 2c.route | Backend/Wayland/,Driver/Wayland/ | wt | todo |
| 2.exit | Integrate registries, update safety, verdicts and report together. Verify targets and acceptance including platform CI, audit evidence and PR checklist | 2a, 2b, 2b.cancel, 2b.reply, 2c.route, 2c.x, 2c.embed, 2c.proof, 2c.once, 2c.deny, 2c.test, 2c.peer, 2c.Mac, 2c.Win, 2c.Wayland | docs/safety.md,docs/property-map.md,docs/security-claims.json,review/progress.md | solo | todo |

Exit criterion checked: [ ]

## Phase 4 — Frames and input

[Requirement 6](PLAN.md#6-frames-and-input). Exit requires all targets and the following acceptance criterion.

Extend `Tests/Event/SecureAction.lean`, `Tests/App/Route.lean`, `Tests/App/Frames.lean` and
`Tests/App/WindowRuntime.lean`. Cover a tree replacement under a stationary pointer, later
overlay, disappearing target, same key with a new lifetime, held grab, delayed frame, failed
redraw and two windows. Test just before and at the dwell threshold. Record any case in which
toolkit publication and display acknowledgment disagree.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 6a | Inventory every root and gate write, distinguish publication, submission, acknowledgment and physical display | — | docs/publications.md | new | todo |
| 6a.init | Witness last successful tree/layout/scale/session per lifetime at initialization, publish and close | 6a, 3a.run | App/History,App/Publication | wt | todo |
| 6a.step | Prove preservation or invalidation through failures, scroll, animation, scale rollback, local state, retries and incremental paths | 6a.init | App/Publication,App/Runtime | wt | todo |
| 6a.run | Prove route_last_publication across reachable runs | 6a.step, 3a.x | Security/PresentedInput | new | todo |
| 6b | Specialize hit_geometry and hit_topmost to fresh hits on witnessed tree | 6a.run | Security/PresentedInput | wt | todo |
| 6b.grab | Prove original grab continuity or cancellation across focus repair, modal transitions and out-of-bounds travel | 6a.run | App/Route,Security/PresentedInput | wt | todo |
| 6c | Define expected samples independently from lifecycle, input and publications. Preserve samples on fast path/coalescing or force normal route | 6a.init | App/Host,App/Publication | wt | todo |
| 6c.gate | Prove gate_from_presentations including resets | 6c, 6a.run | Security/PresentedInput | wt | todo |
| 6c.press | Derive secure_press_reachable uninterrupted suffix from actual configuration | 6c.gate, 6b, 6b.grab | Security/PresentedInput | wt | todo |
| 6c.test | Exercise all §6 acceptance traces and log acknowledgment discrepancies | 6c.press | Tests/Event/SecureAction,Tests/App/Route,Tests/App/Frames,Tests/App/WindowRuntime | wt | todo |
| 6.exit | Integrate registries, update safety, verdicts and report together. Verify targets and acceptance including platform CI, audit evidence and PR checklist | 6a, 6a.init, 6a.step, 6a.run, 6b, 6b.grab, 6c, 6c.gate, 6c.press, 6c.test | docs/safety.md,docs/property-map.md,docs/security-claims.json,review/progress.md | solo | todo |

Exit criterion checked: [ ]

## Phase 5 — Resource bounds

[Requirement 7](PLAN.md#7-resource-bounds). Exit requires all targets and the following acceptance criterion.

Test at limit minus one, exact limit and limit plus one with small valid
configurations. Exercise a stalled peer, rapid repeated events at the same clock, repeated
close/reopen, partial drains and wide or deep trees. Run `Tests/Core/Stress.lean` via the
gate's 1 MiB stack probe and `scripts/mem-test.sh` where supported. Publish a coverage table
showing any remaining unbounded component before updating S-4, S-6 or S-7.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 7a.inventory | Inventory persistent queues, buffers, caches, trees and traversal ownership, units, admission, suffix, removal, failure retention and current results | — | docs/resource-bounds.md | new | done (2026-12-28) |
| 7a | Prove enqueue cost bound and initial pending input bound against eventQueue | — | Backend/X11/Multi,Stability/WindowBounds | wt | done (2026-12-28) |
| 7a.step | Prove pending input cost preservation on expansion, replacement, normal and shutdown transitions | 7a | Backend/X11/Multi | wt | done (2026-12-28) |
| 7a.run | Derive multi_pending_input_bounded over reachable starts and steps | 7a.step | Stability/WindowBounds | wt | done (2026-12-28) |
| 7b.app | Constrain size and count of app commands, effects, tasks and payloads before retention | 7a.inventory | Core/Limits,App/Restricted | wt | todo |
| 7b.total | Bound total simultaneous window storage with shared object accounting, separating logical bytes and RSS | 7b.app, 7a.run, 7b.Display.proof, 7b.OutputBytes.proof, 7b.PartialWrites.proof, 7b.SharedMemory.proof, 7b.Commands.proof, 7b.Tasks.proof, 7b.Effects.proof, 7b.Ledger.proof | Stability/WindowBounds | wt | todo |
| 7c | Check treeDepth before descent and prove accepted_tree_depth at construction | 7a.inventory | Tree/Depth,Stability/TreeDepth | wt | todo |
| 7c.rec.view | Check descent and prove recursion and fuel bounds for outline, mapped nodes, inherited environments and builder folds per inventory | 7a.inventory | Widgets/Disclosure,View/Map,Tree/Env,Core/Fold | wt | todo |
| 7c.rec.frame | Check descent and prove recursion and fuel bounds for snapshot walks, presentation, paint and transition storage per inventory | 7a.inventory | App/Runtime,Tree/Presentation,Tree/Fast/Paint | wt | todo |
| 7c.rec.raster | Check descent and prove recursion and fuel bounds for raster loops, sample count, flattening, sorting and parallel chunks per inventory | 7a.inventory | Graphics/Fill,Graphics/Flatten,Graphics/Fast/ | wt | todo |
| 7c.rec.text | Check descent and prove recursion and fuel bounds for text units, pieces, clusters and lookup per inventory | 7a.inventory | Text/Edit,Text/Navigate,Text/Fast/Rope | wt | todo |
| 7c.rec.font | Check descent and prove recursion and fuel bounds for composite glyphs, outlines and font table visits per inventory | 7a.inventory | Text/Font/ | wt | todo |
| 7c.rec.image | Check descent and prove recursion and fuel bounds for compression and chunk, row and pixel counts per inventory | 7a.inventory | Graphics/Deflate,Graphics/Inflate,Graphics/Png/ | wt | todo |
| 7c.rec.audio | Check descent and prove recursion and fuel bounds for wave chunks, voice and frame count, Pulse nested values per inventory | 7a.inventory | Audio/,Backend/Pulse/Wire/Value | wt | todo |
| 7c.rec.bus | Check descent and prove recursion and fuel bounds for D-Bus depth and total signature, message and value work per inventory | 7a.inventory | Backend/DBus/Wire/ | wt | todo |
| 7c.rec.display | Check descent and prove recursion and fuel bounds for X11, Wayland and native display parser counts per inventory | 7a.inventory | Backend/X11/Wire,Backend/Wayland/Seat,Backend/Wayland/XkbKeymap | wt | todo |
| 7c.rec | Bound remaining non-tail recursion by measure, convert payload loops and prove fuel adequacy per inventoried site | 7a.inventory, 7c.rec.view, 7c.rec.frame, 7c.rec.raster, 7c.rec.text, 7c.rec.font, 7c.rec.image, 7c.rec.audio, 7c.rec.bus, 7c.rec.display | docs/resource-bounds.md,Tests/Core/Stress | wt | todo |
| 7c.hit | Count hit operations and prove reference equivalence on success and rejection | 7c | Event/HitWork,Stability/HitWork | wt | todo |
| 7c.work | Prove hit_work_bound on success and failure and record mixed-key reconciliation exception | 7c.hit | Stability/HitWork | wt | todo |
| 7c.test | Test §7 small limit triples, stalled peer, repeated clock/close, partial drains and wide/deep trees. Run stack and mem-test probes | 7b.total, 7c.work, 7c.Reconcile, 7c.Layout, 7c.Graphics, 7c.Event | Tests/Core/Stress,Tests/X11/Multi | wt | todo |
| 7b.Display | Count simultaneous creation and frame batches up to 2Q. Audit Display cap, enforce before allocation/retention with typed errors or backpressure, no external retry spill | 7b.app | Backend/X11/Multi,Core/Limits | wt | todo |
| 7b.Display.proof | Prove Display reachable bound, order and retry progress | 7b.Display, 7a.run | Stability/WindowBounds | wt | todo |
| 7b.OutputBytes | Audit OutputBytes cap, enforce before allocation/retention with typed errors or backpressure, no external retry spill | 7b.app | Backend/X11/Windows,Core/Limits | wt | todo |
| 7b.OutputBytes.proof | Prove OutputBytes reachable bound, order and retry progress | 7b.OutputBytes, 7a.run | Stability/WindowBounds | wt | todo |
| 7b.PartialWrites | Audit PartialWrites cap, enforce before allocation/retention with typed errors or backpressure, no external retry spill | 7b.app | Backend/X11/Windows,Core/Limits | wt | todo |
| 7b.PartialWrites.proof | Prove PartialWrites reachable bound, order and retry progress | 7b.PartialWrites, 7a.run | Stability/WindowBounds | wt | todo |
| 7b.SharedMemory | Audit SharedMemory cap, enforce before allocation/retention with typed errors or backpressure, no external retry spill | 7b.app | Backend/X11/,Core/Limits | wt | todo |
| 7b.SharedMemory.proof | Prove SharedMemory reachable bound, order and retry progress | 7b.SharedMemory, 7a.run | Stability/WindowBounds | wt | todo |
| 7b.Commands | Audit Commands cap, enforce before allocation/retention with typed errors or backpressure, no external retry spill | 7b.app | App/Windows,Core/Limits | wt | todo |
| 7b.Commands.proof | Prove Commands reachable bound, order and retry progress (window_backlog_bounded) | 7b.Commands, 7a.run | Stability/WindowBounds | wt | todo |
| 7b.Tasks | Audit Tasks cap, enforce before allocation/retention with typed errors or backpressure, no external retry spill | 7b.app | App/Commands,Core/Limits | wt | todo |
| 7b.Tasks.proof | Prove Tasks reachable bound, order and retry progress | 7b.Tasks, 7a.run | Stability/WindowBounds | wt | todo |
| 7b.Effects | Include Loop.Service.collect failure suffix and receipts. Audit Effects cap, enforce before allocation/retention with typed errors or backpressure, no external retry spill | 7b.app | App/Commands,Core/Limits | wt | todo |
| 7b.Effects.proof | Prove Effects reachable bound, order and retry progress | 7b.Effects, 7a.run | Stability/WindowBounds | wt | todo |
| 7b.Ledger | Include repeated issuance at one instant. Audit Ledger cap, enforce before allocation/retention with typed errors or backpressure, no external retry spill | 7b.app | App/Activation,Core/Limits | wt | todo |
| 7b.Ledger.proof | Prove Ledger reachable bound, order and retry progress | 7b.Ledger, 7a.run | Stability/WindowBounds | wt | todo |
| 7c.Reconcile | Prove depth at reconciliation with rejection before unsafe descent | 7c | Tree/Reconcile/,Stability/TreeDepth | wt | todo |
| 7c.Layout | Prove depth at layout with rejection before unsafe descent | 7c | Layout/,Stability/TreeDepth | wt | todo |
| 7c.Graphics | Prove depth at painting with rejection before unsafe descent | 7c | Graphics/,Stability/TreeDepth | wt | todo |
| 7c.Event | Prove depth at hit testing with rejection before unsafe descent | 7c | Event/,Stability/TreeDepth | wt | todo |
| 7.exit | Integrate registries, update safety, verdicts and report together. Verify targets and acceptance including platform CI, audit evidence and PR checklist | 7a.inventory, 7a, 7a.step, 7a.run, 7b.app, 7b.total, 7c, 7c.rec, 7c.hit, 7c.work, 7c.test, 7b.Display, 7b.Display.proof, 7b.OutputBytes, 7b.OutputBytes.proof, 7b.PartialWrites, 7b.PartialWrites.proof, 7b.SharedMemory, 7b.SharedMemory.proof, 7b.Commands, 7b.Commands.proof, 7b.Tasks, 7b.Tasks.proof, 7b.Effects, 7b.Effects.proof, 7b.Ledger, 7b.Ledger.proof, 7c.Reconcile, 7c.Layout, 7c.Graphics, 7c.Event | docs/safety.md,docs/property-map.md,docs/security-claims.json,review/progress.md | solo | todo |

Exit criterion checked: [ ]

## Phase 6 — Protocol readers

[Requirement 8](PLAN.md#8-protocol-readers). Exit requires all targets and the following acceptance criterion.

For each reader, retain a valid fixture and malformed variants covering truncation
at every boundary of a small record, oversized lengths, unknown tags, invalid units or encoding,
trailing bytes and stale targets where applicable. Keep seeds and minimized regressions under
the [fuzzing conventions](../docs/fuzzing.md). Run the corresponding gate campaigns. A fuzz
success alone leaves the proof obligation open.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 8a.format | Specify RandR and XSettings formats and trace acquisition to production dispatch | — | docs/readers-x11.md | new | done (2026-12-28) |
| 8a.RandR | Validate and prove expected reply, count, lengths and padding. Prove randr_reply_consumed under §8 reader contract | 8a.format | Backend/X11/RandR,Backend/X11/Wire/RandRReply,Stability/X11SettingsReaders | wt | done (2026-12-28) |
| 8a.RandR.fields | Prove individual monitor record and output ID fields, flags, units, identifiers and uniqueness against original bytes | 8a.RandR | Backend/X11/Wire/RandRReply,Stability/X11SettingsReaders | wt | done (2026-12-28) |
| 8a.RandR.caller | Prove production framing and caller rejection for RandR without partial state or accepted event | 8a.RandR | Backend/X11/Wire/Reply,Backend/X11/RandRCaller,Backend/X11/RandR,Stability/X11SettingsReaders | wt | done (2026-12-28) |
| 8a.RandR.ticket | Prove operation negotiation and monitor ticket matching for actual installation, closure, supersession and refresh | 8a.RandR.caller | Backend/X11/Windows,Backend/X11/Client,Backend/X11/Resources,Backend/X11/RandRCaller,Tests/X11/RandRSession,Stability/X11SettingsReaders | wt | done (2026-12-28) |
| 8a.RandR.events | Prove invalidation requires genuine sequenced subscribed event and cannot directly install monitor data | 8a.RandR.ticket | Backend/X11/Windows,Backend/X11/Client,Backend/X11/RandR,Backend/X11/Wire/Event,Backend/X11/RandRCaller,Stability/X11SettingsReaders,Tests/X11/RandRSession | wt | done (2026-12-28) |
| 8a.RandR.reachable.init | Establish consistency of monitor metadata, queue and pending requests at initialized sessions | 8a.RandR.events | Backend/X11/Client,Backend/X11/Windows,Backend/X11/RandRCaller,Stability/X11SettingsReaders | wt | done (2026-12-28) |
| 8a.RandR.reachable.poll | Preserve ticket and request consistency through pressure, actual request submission and synchronization | 8a.RandR.reachable.init | Backend/X11/Windows,Backend/X11/Client,Backend/X11/Sequence,Backend/X11/Resources,Stability/X11SettingsReaders | wt | done (2026-12-28) |
| 8a.RandR.reachable.startup | Preserve discovery order, DPI tickets, live readiness and watch/peer serial separation, preventing duplicate extension queries | 8a.RandR.reachable.init | Backend/X11/Windows,Backend/X11/Client,Backend/X11/Resources,Backend/X11/SettingsWatch | wt | done (2026-12-28) |
| 8a.RandR.reachable.link | Invert Multi.Admission.Read including State.need and connect_initial from no session. Handle terminal session discard separately | 8a.RandR.reachable.init | Backend/X11/Multi,Backend/X11/RandRCaller,Backend/X11/Windows | wt | done (2026-12-29) |
| 8a.RandR.reachable.peer.issue | Prove auxiliary request allocation and matched reply separation from monitor tickets, plus settings watch claims | 8a.RandR.reachable.startup | Backend/X11/SettingsWatch, Backend/X11/Windows | wt | done (2026-12-29) |
| 8a.RandR.reachable.peer.wire | Track actual SelectionWire task and XdndWire transfer and intern serials across polling, receiving, ticking, cleanup and local callbacks | 8a.RandR.reachable.peer.issue | Backend/X11/SelectionWire,Backend/X11/XdndWire | wt | done (2026-12-29) |
| 8a.RandR.reachable.peer.state | Track outstanding waiting, types and translating serials in private SelectionPeer and XdndPeer phases across writes and callbacks | 8a.RandR.reachable.peer.issue | Backend/X11/SelectionPeer,Backend/X11/XdndPeer | wt | done (2026-12-29) |
| 8a.RandR.reachable.peer | Prove separation of outstanding peer, clipboard and watch serials from monitor tickets after startup across PacketStep and LocalStep | 8a.RandR.reachable.peer.issue, 8a.RandR.reachable.peer.wire, 8a.RandR.reachable.peer.state | Backend/X11/Windows,Backend/X11/Client | wt | done (2026-12-29) |
| 8a.RandR.reachable.handlers | Derive Handles and WatchIdle from actual session and intermediate client on atom, DPI and Big replies | 8a.RandR.reachable.startup | Backend/X11/Windows, Backend/X11/Client, Backend/X11/SettingsWatch | wt | done (2026-12-28) |
| 8a.RandR.reachable.discovery | Preserve discovery history through extension and version replies and queued selection, including fallback and errors | 8a.RandR.reachable.handlers | Backend/X11/Windows,Backend/X11/Client,Backend/X11/Wire/Reply | wt | done (2026-12-28) |
| 8a.RandR.reachable.opcodes | Prove negotiation establishes valid SHM, XKB, Present and RandR opcodes, no overlap with core 98 or each other through initialization and read/write updates | 8a.RandR.reachable.discovery | Backend/X11/Client,Backend/X11/Windows | wt | done (2026-12-28) |
| 8a.RandR.reachable.monitor | Preserve consistency through monitor reply, invalidation and refresh, including close, error, deferral and stale ticket | 8a.RandR.reachable.discovery, 8a.RandR.reachable.opcodes | Backend/X11/Windows,Backend/X11/Client,Backend/X11/RandRCaller | wt | done (2026-12-29) |
| 8a.RandR.reachable.other.client | Recover actual scale request or stable client transport, metadata and FIFO through ignored and recovered replies | 8a.RandR.reachable.peer | Backend/X11/Windows,Backend/X11/Client,Backend/X11/Wire/Reply | wt | done (2026-12-29) |
| 8a.RandR.reachable.other.events | Preserve unrelated event dispatch through XDND, deferral, keyboard, ignored settlements, watch and peer errors, symbols filters | 8a.RandR.reachable.other.client | Backend/X11/Windows | wt | todo |
| 8a.RandR.reachable.other.answers | Preserve unrelated answers including XKB settlement, release, cleanup, SHM, Present, modifiers and terminal finish | 8a.RandR.reachable.other.events | Backend/X11/Windows | wt | todo |
| 8a.RandR.reachable.other | Preserve consistency under interleaved other replies, events and readiness changes | 8a.RandR.reachable.peer, 8a.RandR.reachable.other.answers | Backend/X11/Windows, Backend/X11/Client | wt | todo |
| 8a.RandR.reachable.read | Preserve consistency on valid and rejected response, invalidation, settings, close and deferral | 8a.RandR.reachable.init, 8a.RandR.reachable.startup, 8a.RandR.reachable.monitor, 8a.RandR.reachable.other | Backend/X11/Windows,Backend/X11/RandRCaller,Stability/X11SettingsReaders | wt | todo |
| 8a.RandR.reachable.writers | Preserve monitor queue under independent clipboard, XDND and display submission paths via outstanding_push and Discovery.keep | 8a.RandR.reachable.poll | Backend/X11/Windows,Backend/X11/Client | wt | todo |
| 8a.RandR.collision | Reject core 98 and conflicting SHM, XKB, Present and RandR assignments in both orders with valid negotiation controls | 8a.RandR.reachable.opcodes | Tests/X11/RandRSession,Tests/X11/Client | wt | todo |
| 8a.RandR.reachable.multi | Lift PacketReachable through Multi iterations including size, release, session stop, disconnect and reconnect | 8a.RandR.reachable.link, 8a.RandR.reachable.opcodes | Backend/X11/Multi,Backend/X11/RandRCaller | wt | todo |
| 8a.RandR.reachable | Prove monitor ticket and queue consistency across initialized settings watches, barriers, deferred replies and close | 8a.RandR.events, 8a.RandR.reachable.init, 8a.RandR.reachable.poll, 8a.RandR.reachable.read, 8a.RandR.reachable.link, 8a.RandR.reachable.writers, 8a.RandR.reachable.multi | Backend/X11/Windows,Backend/X11/RandRCaller,Stability/X11SettingsReaders | wt | todo |
| 8a.RandR.work | Prove counted reference equality and work bounds for RandR success and failure | 8a.RandR | Backend/X11/RandR,Stability/X11SettingsReaders | wt | todo |
| 8a.RandR.test | Retain RandR valid and all §8 malformed variants, seeds and minimized regressions. Run fuzz x11ext | 8a.RandR.caller | Tests/X11/RandR,Tests/Fuzz/ | wt | todo |
| 8a.XSettings | Validate and prove lengths, count and padding, no unchecked suffix under §8 reader contract | 8a.format | Backend/X11/XSettings,Stability/X11SettingsReaders | wt | done (2026-12-28) |
| 8a.XSettings.caller | Prove production framing and caller rejection for XSettings without partial state or accepted event | 8a.XSettings | Backend/X11/XSettings,Stability/X11SettingsReaders | wt | todo |
| 8a.XSettings.work | Prove counted reference equality and work bounds for XSettings success and failure | 8a.XSettings | Backend/X11/XSettings,Stability/X11SettingsReaders | wt | todo |
| 8a.XSettings.test | Retain XSettings valid and all §8 malformed variants, seeds and minimized regressions. Run fuzz x11ext | 8a.XSettings.caller | Tests/X11/XSettings,Tests/Fuzz/ | wt | todo |
| 8b.format | Specify Wayland formats, units, accepted extensions, failures and acquisition to dispatch per §8b | — | docs/readers-wayland.md | new | todo |
| 8b.XkbKeymap | Validate and prove announced versus available keymap bytes and encoding under §8 reader contract | 8b.format | Backend/Wayland/XkbKeymap,Stability/WaylandInputReaders | wt | todo |
| 8b.XkbKeymap.caller | Prove production framing and caller rejection for XkbKeymap without partial state or accepted event | 8b.XkbKeymap | Backend/Wayland/XkbKeymap,Stability/WaylandInputReaders | wt | todo |
| 8b.XkbKeymap.work | Prove counted reference equality and work bounds for XkbKeymap success and failure | 8b.XkbKeymap | Backend/Wayland/XkbKeymap,Stability/WaylandInputReaders | wt | todo |
| 8b.XkbKeymap.test | Retain XkbKeymap valid and all §8 malformed variants, seeds and minimized regressions. Run fuzz wayland | 8b.XkbKeymap.caller | Tests/Wayland/XkbKeymap,Tests/Fuzz/ | wt | todo |
| 8b.Seat | Validate and prove object, kind, arguments, focus, capabilities. Prove seat_event_checked under §8 reader contract | 8b.format | Backend/Wayland/Seat,Stability/WaylandInputReaders | wt | todo |
| 8b.Seat.caller | Prove production framing and caller rejection for Seat without partial state or accepted event | 8b.Seat, 8b.XkbKeymap | Backend/Wayland/Seat,Stability/WaylandInputReaders | wt | todo |
| 8b.Seat.work | Prove counted reference equality and work bounds for Seat success and failure | 8b.Seat | Backend/Wayland/Seat,Stability/WaylandInputReaders | wt | todo |
| 8b.Seat.test | Retain Seat valid and all §8 malformed variants, seeds and minimized regressions. Run fuzz wayland | 8b.Seat.caller | Tests/Wayland/Seat,Tests/Fuzz/ | wt | todo |
| 8c.format | Specify IBus formats, units, accepted extensions, failures and acquisition to dispatch per §8c | — | docs/readers-ibus.md | new | todo |
| 8c.Wire | Validate and prove Text.decode structure and downstream ranges after D-Bus. Prove ibus_text_bounded under §8 reader contract | 8c.format | Backend/IBus/Wire,Stability/IBusText | wt | todo |
| 8c.Wire.caller | Prove production framing and caller rejection for Wire without partial state or accepted event | 8c.Wire | Backend/IBus/Wire,Stability/IBusText | wt | todo |
| 8c.Wire.work | Prove counted reference equality and work bounds for Wire success and failure | 8c.Wire | Backend/IBus/Wire,Stability/IBusText | wt | todo |
| 8c.Wire.test | Retain Wire valid and all §8 malformed variants, seeds and minimized regressions. Run fuzz desktop | 8c.Wire.caller | Tests/IBus/Wire,Tests/Fuzz/ | wt | todo |
| 8c.Adapter | Validate and prove supported shapes and ranges before commit under §8 reader contract | 8c.format | Backend/IBus/Adapter,Stability/IBusText | wt | todo |
| 8c.Adapter.caller | Prove production framing and caller rejection for Adapter without partial state or accepted event | 8c.Adapter, 8c.Wire | Backend/IBus/Adapter,Stability/IBusText | wt | todo |
| 8c.Adapter.work | Prove counted reference equality and work bounds for Adapter success and failure | 8c.Adapter | Backend/IBus/Adapter,Stability/IBusText | wt | todo |
| 8c.Adapter.test | Retain Adapter valid and all §8 malformed variants, seeds and minimized regressions. Run fuzz desktop | 8c.Adapter.caller | Tests/IBus/Adapter,Tests/Fuzz/ | wt | todo |
| 8d.format | Specify Mac formats, units, accepted extensions, failures and acquisition to dispatch per §8d | — | docs/readers-mac.md | new | todo |
| 8d.Pasteboard | Validate and prove bounded framing and request match. Prove mac_pasteboard_bounded under §8 reader contract | 8d.format | Backend/Mac/Pasteboard,Stability/MacTransferReaders | wt | todo |
| 8d.Pasteboard.caller | Prove production framing and caller rejection for Pasteboard without partial state or accepted event | 8d.Pasteboard | Backend/Mac/Pasteboard,Stability/MacTransferReaders | wt | todo |
| 8d.Pasteboard.work | Prove counted reference equality and work bounds for Pasteboard success and failure | 8d.Pasteboard | Backend/Mac/Pasteboard,Stability/MacTransferReaders | wt | todo |
| 8d.Pasteboard.test | Retain Pasteboard valid and all §8 malformed variants, seeds and minimized regressions. Run fuzz macfiles, macime, macpinch | 8d.Pasteboard.caller | Tests/Mac/Transfers,Tests/Fuzz/ | wt | todo |
| 8d.Service | Validate and prove service framing, payload and request identity under §8 reader contract | 8d.format | Backend/Mac/Service,Stability/MacTransferReaders | wt | todo |
| 8d.Service.caller | Prove production framing and caller rejection for Service without partial state or accepted event | 8d.Service | Backend/Mac/Service,Stability/MacTransferReaders | wt | todo |
| 8d.Service.work | Prove counted reference equality and work bounds for Service success and failure | 8d.Service | Backend/Mac/Service,Stability/MacTransferReaders | wt | todo |
| 8d.Service.test | Retain Service valid and all §8 malformed variants, seeds and minimized regressions. Run fuzz macfiles, macime, macpinch | 8d.Service.caller | Tests/Mac/Transfers,Tests/Fuzz/ | wt | todo |
| 8d.Ax | Validate and prove accessibility framing, bounded payload and target under §8 reader contract | 8d.format | Backend/Mac/Ax,Stability/MacTransferReaders | wt | todo |
| 8d.Ax.caller | Prove production framing and caller rejection for Ax without partial state or accepted event | 8d.Ax | Backend/Mac/Ax,Stability/MacTransferReaders | wt | todo |
| 8d.Ax.work | Prove counted reference equality and work bounds for Ax success and failure | 8d.Ax | Backend/Mac/Ax,Stability/MacTransferReaders | wt | todo |
| 8d.Ax.test | Retain Ax valid and all §8 malformed variants, seeds and minimized regressions. Run fuzz macfiles, macime, macpinch | 8d.Ax.caller | Tests/Mac/Ax,Tests/Fuzz/ | wt | todo |
| 8d.time | Bound completion, refusal and timeout under explicit host and clock assumptions | 8d.Pasteboard.caller | Stability/MacTransferReaders | wt | todo |
| 8.exit | Integrate registries, update safety, verdicts and report together. Verify targets and acceptance including platform CI, audit evidence and PR checklist | 8a.format, 8a.RandR, 8a.RandR.fields, 8a.RandR.caller, 8a.RandR.ticket, 8a.RandR.events, 8a.RandR.reachable, 8a.RandR.work, 8a.RandR.collision, 8a.RandR.test, 8a.XSettings, 8a.XSettings.caller, 8a.XSettings.work, 8a.XSettings.test, 8b.format, 8b.XkbKeymap, 8b.XkbKeymap.caller, 8b.XkbKeymap.work, 8b.XkbKeymap.test, 8b.Seat, 8b.Seat.caller, 8b.Seat.work, 8b.Seat.test, 8c.format, 8c.Wire, 8c.Wire.caller, 8c.Wire.work, 8c.Wire.test, 8c.Adapter, 8c.Adapter.caller, 8c.Adapter.work, 8c.Adapter.test, 8d.format, 8d.Pasteboard, 8d.Pasteboard.caller, 8d.Pasteboard.work, 8d.Pasteboard.test, 8d.Service, 8d.Service.caller, 8d.Service.work, 8d.Service.test, 8d.Ax, 8d.Ax.caller, 8d.Ax.work, 8d.Ax.test, 8d.time | docs/safety.md,docs/property-map.md,docs/security-claims.json,review/progress.md | solo | todo |

Exit criterion checked: [ ]

## Phase 7 — Native boundary

[Requirement 9](PLAN.md#9-native-boundary). Exit requires all targets and the following acceptance criterion.

Use isolated test resources, a fake device and mock broker. Exercise startup,
a permitted render, denied requests, inherited handle cleanup, a failed policy load, an
interrupted call and normal exit. Include a positive control showing that the mock would have
observed an allowed request. Run `scripts/sanitize.sh` and the platform jobs on the matching
systems. Record what was skipped. Reject a report that substitutes another executable or policy.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 9a | Trace Hello through grants, envscan, symbols, entry point and shims. Inventory each caller, arguments, operation, ownership, initialization, env, descriptors, sockets, SHM, brokers, children, handlers, errors and cleanup | — | docs/native-calls.md | new | done (2026-12-28) |
| 9b | Move first acquisition policy to typed Lean request and prove native_plan_permitted for resources and modes | 9a | Backend/X11/NativeRequest,Security/NativeRequests | wt | todo |
| 9b.shim | Restrict shim representation, verify native sizes, cleanup, interruptions and error translation. Update inventory and sanitizer coverage | 9b | Driver/Run,c/,docs/shims.md | wt | todo |
| 9b.test | Reject unapproved caller and bad arguments to approved operation and exercise successful request | 9b.shim | scripts/test-hygiene.sh,Tests/Backend/NativeRequest | wt | todo |
| 9c | Specify exact Linux sandbox, residual display/delegation powers, OS assumptions and device versus supplied picture distinction | 9a, 1b.driver | docs/restricted-linux.md | new | todo |
| 9c.launch | Enforce before app code, retain startup and display, deny devices, inherited/received handles, brokers, delegation and unauthorized exec. Abort failed setup | 9c, 9b.shim, 8a.RandR.caller, 8a.XSettings.caller | scripts/restricted-hello.sh,c/ | wt | todo |
| 9c.test | Run §9 isolated fake device, mock broker and allowed controls, startup/render, policy failure, handle cleanup, interruption and exit | 9c.launch | scripts/test-restricted.sh,Tests/Backend/Restricted | wt | todo |
| 9c.pin | Pin executable, launcher, dependencies, config and policy. Reject substitution and record platform results, sanitizer and skips | 9c.test, 10a | scripts/profile-evidence.py | wt | todo |
| 9.exit | Integrate registries, update safety, verdicts and report together. Verify targets and acceptance including platform CI, audit evidence and PR checklist | 9a, 9b, 9b.shim, 9b.test, 9c, 9c.launch, 9c.test, 9c.pin | docs/safety.md,docs/property-map.md,docs/security-claims.json,review/progress.md | solo | todo |

Exit criterion checked: [ ]

## Phase 8 — Password confidentiality

[Requirement 4](PLAN.md#4-password-confidentiality). Exit requires all targets and the following acceptance criterion.

Add `Tests/App/SecretTrace.lean`. Run pairs with ASCII and combining marks,
paste, undo, cancellation, rejected input, focus changes, stale replies, diagnostics and window
replacement. The observer must detect deliberate leaks via a title, error, scheduled action and
app effect. For the positive case, test two distinct edits that the program actually processes.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 4a | Specify §4 observer and data flow for every channel, messages, retained state, undo, schedule, timing, OS input and explicit release | 1a | docs/login-observer.md | new | todo |
| 4a.app | Build restricted two-window sign-in, separate secrets and clear reachable secret/undo at logout | 4a, 1b | App/Login | wt | todo |
| 4a.observe | Compare all §4 outputs, public host access, refusals, termination and length. Prove inaccessible omitted fields and disabled channels absent | 4a.app | App/LoginObserver | wt | todo |
| 4b | Define input relation without output assumptions, justify shape/public context, prove initialization and distinct related edits | 4a.observe, 2c.deny, 6c.press | App/LoginRelation | wt | todo |
| 4b.edit | Prove edit, paste, composition and undo preservation via secret_fields and secret_values. Fix byte-limit divergence | 4b | App/LoginRelation | wt | todo |
| 4b.frame | Prove equal full and partial frames, titles, other controls, focus, configured/default accessibility and pointer | 4b.edit | App/LoginRelation | wt | todo |
| 4b.step | Prove login_public_step for updates, retries, completions, release, replacement and close | 4b.frame | Privacy/SecretTrace | wt | todo |
| 4c | Prove login_public_trace for all finite runs including equal authorized release and logout | 4b.step | Privacy/SecretTrace | wt | todo |
| 4c.test | Exercise §4 paired traces, two processed edits and leak controls for mirror, title, error, schedule and effect | 4a.observe | Tests/App/SecretTrace | new | todo |
| 4.exit | Integrate registries, update safety, verdicts and report together. Verify targets and acceptance including platform CI, audit evidence and PR checklist | 4a, 4a.app, 4a.observe, 4b, 4b.edit, 4b.frame, 4b.step, 4c, 4c.test | docs/safety.md,docs/property-map.md,docs/security-claims.json,review/progress.md | solo | todo |

Exit criterion checked: [ ]

## Phase 9 — Trusted authentication

[Requirement 5](PLAN.md#5-trusted-authentication). Exit requires all targets and the following acceptance criterion.

Test cancellation on window close, timeout, lost service, reordering, repeated
prompt attempts, origin mismatch and bad replies. Verify an independent successful interaction.
Use a synthetic canary in the isolated fixture and check all public callbacks and logs for it.
Treat this test as supporting evidence alongside the proof and platform isolation review.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 5a | Select real trusted service, diagram process, toolkit, compositor and service. Review global observation, clipboard, capture, IME and accessibility isolation | 9a | docs/authentication.md | new | todo |
| 5b | Define five-state protocol, scoped unique requests, deadlines and outcome-only interface. Reject mismatches, replay, obsolete owners and unsolicited replies | 5a | App/Authentication | new | todo |
| 5b.once | Prove auth_reply_once on reachable sessions including cancellation and expiry | 5b | Security/AuthSession | new | todo |
| 5b.owner | Prove auth_owner_live for scope and service origin | 5b.once | Security/AuthSession | wt | todo |
| 5c | Validate real platform response, isolate transport, unavailable on unsupported systems including shared X11, no fallback | 5b.owner, 9c.pin, 4c | Backend/Authentication,Driver/Authentication | wt | todo |
| 5c.trace | Prove auth_result_only for equal outcomes and public schedules including other app inputs during prompt | 5c | Privacy/AuthObservation | new | todo |
| 5c.test | Test close cancellation, timeout, service loss, reordering, repeated prompts, bad origin and malformed replies | 5b | Tests/App/Authentication | new | todo |
| 5c.live | Verify real independent success with controlled service, disposable identity and synthetic canary absent from callbacks and logs | 5c, 5c.test | scripts/test-auth.sh,Tests/Backend/AuthLive | wt | todo |
| 5.exit | Integrate registries, update safety, verdicts and report together. Verify targets and acceptance including platform CI, audit evidence and PR checklist | 5a, 5b, 5b.once, 5b.owner, 5c, 5c.trace, 5c.test, 5c.live | docs/safety.md,docs/property-map.md,docs/security-claims.json,review/progress.md | solo | todo |

Exit criterion checked: [ ]

## Phase 10 — Public reports

[Requirement 10](PLAN.md#10-public-reports). Exit requires all targets and the following acceptance criterion.

Generate twice with byte-identical results. Delete a proof reference, change
a platform, supply a stale result, omit a denial test and change a dependency in separate
fixtures. The check must reject each inflated claim and preserve valid narrower ones. Check
that an unsupported build renders unknown, all evidence links resolve and no report contains
raw secrets, host paths from test machines or live session contents.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 10b | Join elaborated pairs including secondary, qualified names, locations, primary specs, property map and capabilities deterministically | 10a | scripts/specgraph.lean,scripts/security-report.py | wt | todo |
| 10b.check | Validate build results, revisions, platforms, ambiguity, proposition, definition and assumption review, dependencies, missing checks and stale policies | 10b | scripts/security-report.py | wt | todo |
| 10b.pin | Bind release claims to pinned artifacts and refuse executable or policy substitution | 10b.check, 9c.pin | scripts/security-report.py | wt | todo |
| 10c | Generate plain page and machine report with --check. Include §10 password, Pulse and camera cases, exceptions, evidence links and unsupported unknown | 10b.check | scripts/security-report.py,docs/security.md,docs/security.json | wt | todo |
| 10c.test | Verify byte-identical runs, all §10 mutations, valid narrower claims, link resolution and absence of host paths, secrets or session data | 10c, 10b.pin | scripts/test-security-report.py | wt | todo |
| 10c.ci | Require report and fixtures in gate and platform CI | 10c.test | scripts/gate.sh,.github/workflows/ci.yml | wt | todo |
| 10.audit | Independent audit every PLAN requirement against actual statements, negative controls, unsupported paths and trust boundaries | 10b, 10b.check, 10b.pin, 10c, 10c.test, 10c.ci, 10a, 1.exit, 3.exit, 2.exit, 6.exit, 7.exit, 8.exit, 9.exit, 4.exit, 5.exit | review/progress.md | wt | todo |
| 10.exit | Integrate registries, update safety, verdicts and report together. Verify targets and acceptance including platform CI, audit evidence and PR checklist | 10b, 10b.check, 10b.pin, 10c, 10c.test, 10c.ci, 10.audit | docs/safety.md,docs/property-map.md,docs/security-claims.json,review/progress.md | solo | todo |

Exit criterion checked: [ ]

## Traceability

The task table maps requirements to implementation and fixtures. Record checked names, suites, revision and assumptions here as evidence lands. Separate single-window, X11 Windows, embedding and each native adapter.

| ID | Lean targets (pending) | Verification evidence | Remaining assumptions |
|---|---|---|---|
| 1 | Privacy/Capabilities, profile_handoff_allowed, hello_no_clipboard | hello_no_commands, app.capabilities and mutation control passed, restricted_queue_order, restricted_paste_denied and restricted_stage_order, X11 startRestricted and Trace.submission, profile_start_allowed, x11_profile_start_allowed, profile_resume_allowed, profile_cancellations. RestrictedHello linked, x11_profile_step_allowed and x11_profile_prefix_allowed. profile_handoff_allowed and selection_observation. Private peer and controlled wire traces passed. hello_no_clipboard and hello_startup_witness at 8e12396. docs/capability-audit.md identified automatic paths. profile_paste_input, profile_paste_completion and profile_clipboard_callback at 6072d23. DropGuard.iteration_blocked and refused at 9092adf. Synthetic Multi.step handler and mutation at 0e1d0b1. restricted_drop_denied, xdnd_maintenance_packet and passive_drop_receive at e57d829. Two live owners cb80dcc and review guard b6babf4. Denied cut stage_granted, cutInput_spec and selection controls at 704fb8d | Native driver, server and OS outside pure proof |
| 3 | Security/ActivationHistory, live_ledger_replay, serial_unique_across_windows, handoff_has_mint | docs/history-sites.md, host counterexample, History.Run and Between.keeps, window_history_projection, window_host_ledgers and window_host_counterexample at faa5055. multi_callbacks_fixed, ibus_callbacks_fixed and Callbacks.turns at d4fbac8. Trace.unique_position and History.single_reserves at be0bb5f. Installation.multi_commit_history and shutdown_ready at 156b627. History.native_mint and Trace.accepts_iff_mint at a876617. Installation.running_launch at 74f7847, stage_ledgers and stage_provenance at fba0fee, Dispatch.History.recheck_iff_mint at d8eddf9. Pacing.multi_sample_history and priority_history at ad7d4ed, History.admit_history and native_origin at 9c07012. Admission.multi_admission_history at e528ec9 and Issued.authority at 8741c87. Taking.multi_taken_history at a390e0e and Selected.new_owner at c1066c5. RuntimeBudget.multi_resume_history at efd4ddd and Selected.painted at 85951ec. RuntimeBudget.delivery_iteration at 2a1b03c, Selected.posted_history at a438339. RuntimeBudget.multi_budget_history at 8ce9949, publication_ledgers and PublicationOutput.no_privileged at 3b2c2fe. DropGuard.multi_drop_history at 97a5deb, Entry.contribution and step_entry at 2ee0c1d. SlotTransfer.submission_iff at 464088b, windows_initial_history and launch_failed at 6937630. SlotTransfer.multi_finish_history at 9803bb1, Run.fresh and Run.minted_below at a92d6f6. SlotTransfer.multi_reply_history at bb1509d, Run.ledger_eq and Run.accepts_iff_validated at 8a94cdd, Run.serial_unique_across_windows, Run.issued_event and Run.unique_prefix at 7281d94. Iteration.multi_iteration_history and multi_iteration_failure at ab43d7d, live_ledger_replay, serial_unique_across_windows, window_history_prefix and window_mint_scope at b3ffbd0, Run.release_checked at abb6805. Iteration.multi_step_history, step_error_iff and multi_prefix_failure at fc7537f, live_replay, first_byte_validated and expired_first_byte at ce9bead, app.activationHistory with reachable prefixes and three inverted checks at acbb41f. Iteration.multi_host_history and Path.failure at 192dbcc, State.sent_queue and portals_selected_aligned at da15e75, Runtime.History.step_actions and step_position at f7dd02d. Batch.Driven.history and complete_queue at d4f4a53, portals_permit_validated and portals_expired at bab80a0, step_privileged, step_sync and retry_guarded at 3f95d24. State.serviceStep_consumed and protected_disconnect at 06b5473, Connection.first_byte and disconnect at 326249d, Runtime.History.Run.receipt_history, receipt_position and valid_until at b5ad2af. serviceDecision_iff and serviceTurn_change at 019cd6f, config_controls and Connection.observed_method at 495e31c, Reachable.fresh_write and pending_step at 62b1436. ServiceExchange.queue and Batch.Reached.driven at 3236eeb, path_privileged and path_write_cleanup at f5cb398, Serialized.position, Batch.call and parting_partial at 3d7102b. service_source_history and Evidence.application at efe4df3, Multi.replay_history and send_aligned at 9d68c68, Reachable.registered_induction and Feeding.bytes at e079970. FrameAt.unique and Evidence.write_frame at 671d986, Embed.embed_handoff and response_authority at fe6615c, Adapter.connection and Evidence.connection at 309541a. Evidence.portal_write and MethodBatch.retry at 927433b, single_x11_history and single_x11_handoff at 1e9ac3f, State.application_emit and Adapter.pending_step at c0a5eed. Evidence.pump_handoff and Emission.cursor at efa9d31, Admitted.delta and late_rows at 34b2d90, Ready.start and Ready.step at 8119207. Socket.writeChecked_zero, operations_service_write and Emission.cursor_plan at cb261ef, mac_initial and State.Turn.progress at 932e56e, Win Execution.handoff and Recorded.authorize at 3f418b7. Private checked writes with two negative controls at b735581, mac_history and Calls.transfer_authorized at 8517066, plan_copy, plan_dialog and Queue.handoff at 34d2470. service_offset_history and Emission.authorized_at at 14ddc91, Dispatch.plan_submit and Protected.abi at 471047b, Current.perform and Progress.predecessor at 311759f. portal_handoff_has_mint and Emission.observed_start at 63b6725, mac_transfer_history at b5bfd7f, Trace.copy, Trace.dialog and Executed.iff_trace at 8eb3a98. handoff_has_mint, portal_handoff_coverage and clipboard_handoff_prefix at 7db7624, Trace.protected_abi at 4a96cfb, group_mint and cancellation_ledger at 576b90c. single_token_history, single_key_witness, single_receipt_history, embedded_handoff_history and single_x11_handoff_history at c101909, Pending.control_origin and Pending.unique at 0edbcf0, Discovery.arrival and Launched.initialized at 3a3373d. win_transfer_history, mac_transfer_history, win_transfer_execution, mac_transfer_execution, mac_panel_history and mac_transfer_controls at 5640990, Runtime.step_stream and Committed.advance at 2b45747. mac_menu_activation_history, mac_menu_admission and mac_menu_delivery_history at 8ce25eb, Running.invoke and Budget.position at 6dbb027. Acceptance controls on real histories, menus and portal dispatch at daaaf90, Wayland Execution.record and Execution.handoff at aa0e658. Wayland Execution.copy_decision, applied_position and Served.copies at 369a418. Wayland loop_start_history and Linked.advance at 690340a, ReaderLog.order and Execution.delivery at a49fcee. Execution.sink and Execution.paste_handoff at b214a39, State.sent_exact, Linked.callback_transport and wayland.loop count controls at 66d5d74. Wave 38 checked socket fixtures passed macOS and Windows CI 52442122249, Linux CI canceled by push | Wayland deferred sink recheck and loop handoff composition pending. Validated events do not establish physical origin or specific consent |
| 2 | Security/ClipboardPermissions, read_has_grant, read_at_most_once, read_denied_silent | Pending. Direct late answer after serialized cancellation reproduced in Fields.paste fixture at cb80dcc. See 2b.cancel | Trusted direct host input in class-only API |
| 6 | Security/PresentedInput, route_last_publication, gate_from_presentations, secure_press_reachable | pending | unaudited |
| 7 | Stability/WindowBounds, Stability/TreeDepth, Stability/HitWork, multi_input_initial and multi_input_admission. multi_pending_input_bounded across Multi.Turns. Expanded count only, window_backlog_bounded, accepted_tree_depth, hit_work_bound | docs/resource-bounds.md inventory, X11 input cost proofs | Physical memory, native stack and producers require separate evidence |
| 8 | Stability/X11SettingsReaders, Stability/WaylandInputReaders, Stability/IBusText, Stability/MacTransferReaders, randr_reply_consumed, randr_monitor_fields, seat_event_checked, ibus_text_bounded, mac_pasteboard_bounded | randr_reply_consumed, xsettings_property_consumed, x11.randr, x11.xsettings and fuzz x11ext. randr_wire_agreement, randr_stream_framing, randr_session_reply and randr_backend_reply at 802537a. randr_negotiation, randr_monitor_ticket, randr_monitor_installation and session controls at 3f8d267. randr_monitor_invalidation and negative subscription/version fixtures at 62613bc. randr_monitor_initial and conditional randr_ticket_consistency at cea46d7, randr_poll_consistency at 5c43b0e. StartupConsistent.poll and scale_handoff at f93d580. StartupConsistent.route_link and receive_link at 64f0113. StartupConsistent.route_discovery and discovery_error at 9205fa9 with opcode conflict case. PacketReachable.opcodes and discovery_failure at 8fcb23f exclude conflicts on packet histories. Admission.Read.link, Link.discovery_link, discovery_error and terminal at 6cd7928 with 20000 x11ext streams. StartupConsistent.monitor_reply, monitor_notification, Link.refresh_link and monitor_error at f345494. SerialSafe.no_ticket, SelectionWrite.auxiliary, XdndWrite.auxiliary and pollSettings_serials at 742d981. SelectionPeer and XdndPeer claims_step and delivered_unclaimed at bacf96e, SelectionWire and XdndWire claims_poll, claims_receive and unclaimed_monitor at 4cb378c. PacketReachable.aux and monitor_separate at 1d6d22c. Reply.randr_source and StartupConsistent.interleaved at e0208ed. Whole-run monitor consistency open | unaudited |
| 9 | Security/NativeRequests, native_plan_permitted | docs/native-calls.md, static ELF inspection f92df0b | unaudited |
| 4 | Privacy/SecretTrace, login_public_step, login_public_trace | pending | unaudited |
| 5 | Security/AuthSession, Privacy/AuthObservation, auth_reply_once, auth_owner_live, auth_result_only | pending | unaudited |
| 10 | registry checks | scripts/check-claims.py and six negative controls passed. Draft only | unaudited |

## Gotchas (append-only)
* Sink.authorized gives the offer deadline, not first-byte validity. Batch.Valid is prepared.2.2.1. Use Bypasses.consistent for unrelated X11 replies.
* Recovery can combine old wire continuations and a new client. PacketReachable.aux handles both. A failed Wayland read may refuse the waiting suffix in the same session. Use Advance.before for pre-callback changes.
* INCR can retain a lower bound after FIFO retirement. Unclaimed responses still allow independent peer cleanup. For 3c.single compose Proofs.copied_gate (Call.copied ok) with Execution.approval_position.
* Event watermarks may equal a monitor serial. Track absolute outstanding request claims. A malformed optional Mac record can return a successful turn carrying a refusal. Preserve the difference between a sampled ledger and actual transfer.
* A fatal monitor error can carry a window close batch. Menu queue capacity follows from Boundary.pending and continuation_idle. For Wayland use Running.invoke with Committed.advance and receipt.
* Scale publication reprojects validator coordinates, shutdown resets them. A terminal X11 read can keep the closed session while discarding its reader. Use the actual callback binding to derive Mac authorization before specializing.
* Single key and repeat witnesses share the initial input opportunity. Panel counts include interrupted attempts. Project yield_exact before splitting Wayland rollback expressions.
* Keep pending panel serial provenance separate from immediate reply validation. Wayland repeats can follow already buffered real pointer events. Only the repeat suffix is neutral.
* A decoded method plus pending flag excludes unrelated protocol replies after registration. Include terminal failing observations when projecting traces. Mac cleanup is limited to jobs and window closure.
* A busy panel can enqueue a failure. Current.installed and Queue.handoff turn observed Windows plan results into origin evidence. Use Emission.permit_iff in the backend without importing Driver.
* Call.perform retains exact Mac callback arguments. Use List.filter_eq_append_iff and List.filter_eq_cons_iff for Windows queue positions with duplicates. The socket pair is explicitly unsupported on Windows.
* Use operations_service_write and writePlan_authorized for the production path. Mac give and tell can bypass pending admission. Windows authorization still needs the loop to derive its receipt and permission premises.
* Mac resolved handlers always sample time. Windows staged state can differ from prior geometry or focus. Emission.recheck recovers the original request at a successful permission check.
* Classify the generating event before using callPending. Use Adapter.pending_step and MethodBatch.retry for the protected singleton. Single X11 reports carry authority at issue, a later budget in that turn can expire it.
* Legacy replies enter as retry, tickets as pasted. Both can use existing authority. Use Positions with callback splits, FrameAt.unique for identical batches and Adapter.emitted only after deriving actual State.emit success.
* An ignored event can still produce protocol bytes. Use Feeding.bytes and Calls.position to recover the actual occurrence. Fixed-mode headless scripts project to Run, mode changes use per-call alignment.
* Use the actual pre-service notices in ServiceExchange.live. Cleanup observes slot removal before resume can refill it. Partial bytes can be dropped on final connection retirement without a successful farewell.
* A fresh handshake write inherits its cursor. Use Reachable.normalized to establish zero. Connection.before disambiguates repeated callbacks. serviceTurn_change consumes a typed reply and optional close result.
* State.serviceStep alone admits arbitrary input. Derive State.Scheduled from serviceTurn before serviceStep_consumed. Use (σ := σ) for State.issued_pending. Aligned.step supports adapter-specific transitions.
* Integrate BatchHistory downstream of ServiceHistory. Permission may be sampled later than scheduling. No continuation does not imply an empty command suffix. Check guards after all Lean dependencies finish building.
* A zero-fuel disconnect can discard a slot. Align with admission_silent. Even an empty display batch can collect records. Use State.sent_queue with portals_selected_aligned and prove driver advancement separately.
* Before has no fuel or outer guards. Use step_error_iff for actual failures. Check replacement owners by full address. Use first_byte_validated for pure permission and separately prove queue provenance.
* Use Run.release_checked for newly occupied slots and privileged reports. Empty prefixes have no initialized machine. For X11 retain Attempt.reports even when the public result strips output.
* Position.eventIndex identifies both validator and reported event. Re-arming the clock can change the wire session but requestRefresh_selections preserves consumed selection state.
* Misaddressed replies stop before completion. A matched but incompatible result clears its slot. Growth.retained and Growth.missing separate not-yet-open from retired generations. PacketReachable.opcodes still needs the outer driver projection.
* A submission refusal can differ from the final completion error. InitialBudget.empty also covers retired windows. Discovery error handling has an explicit overlap case until 8a.RandR.reachable.opcodes.
* A drop repair adds no entry. A retired generation retains its historical actions even if its ledger disappears. Deferred buffers can be arbitrary before startup replies when no windows exist.
* Empty budget suffixes disclose placeholders. A callback returning an empty report has a nonempty suffix. Publication requires Born for stored windows. Derive Handles and WatchIdle from actual reads.
* A failed lookahead uses the original pointer queue. Repaint folds use the last matching full owner address. Poll can add unrelated jobs, so prove consistency on filtered jobs. Reserve the last FIFO slot for synchronization.
* Successful paint ticks a ledger at the window sample. Failed paint and shutdown preserve it. Startup with no tickets does not alone exclude a second DPI reply. Capability coverage expects unique def names in X11.Multi even across namespaces.
* Birth bounds include retired but stored owners. The first service reserves the current global serial. A monitor event checks its synthetic flag and subscribed serial but cannot establish server honesty.
* A failed speculative read falls back to State.run. Preserve the first pointer and the original queue. A 16-bit sequence alone cannot identify the activation of a monitor refresh. Mac late menu choice consults both remembered and current rows after #62.
* A RandR reply omits the operation. Select it from the first reply-bearing request. Queued clock times may predate a newer host sample. Windows.accept alone permits pending work, adapters require idle.
* Running launch implies a unique launch edge. Discovery alone can have no runtime and no reports. Use dsimp only at the portal recheck before rewriting its let-bound equivalence.
* A denied cut still queues the write in order until refusal. Runtime.update needs the original event for drag and scroll state. For shutdown use Installation.shutdown_ready. Restricted.cutInput_spec preserves events and activation.
* Sequence synchronization may substitute GetInputFocus. The XDND packet restriction only applies to pollXdnd. A session with field permission can supply .pasted directly after slot cleanup, unlike X11.Multi.Input.
* Deferred XDND polling can emit jobs independently of the current handler. Preserve withdrawal, negative replies and synchronization. A granted read channel alone does not identify the message producer.
* Wire submission and a local edit are separate effects. A matching denied ticket may still reach Restricted.step through direct window input. The launch callback is s.bindings.2.2.1.
* Projection to Windows.Run covers ordinary histories. Restricted decisions can differ. Count failed service collection suffixes and both simultaneous X11 commit batches in storage proofs.
* Local paste can occupy completion immediately. SelectionWire.State.submit_busy detects accepted work even without network transmission. A reset on last-client exit can race the next pacing client.
* Use WM_DELETE_WINDOW on bare Xvfb for graceful close. UTF8_STRING is used for titles too. Check selection-specific atoms and packet opcodes.
* Incoming slot authority needed by profile_resume_allowed must follow from reachability. Share false, pace and latch transform the state before driver turns. Output IDs can repeat.
* Avoid the standalone token admit even as a name for an input admission hypothesis. Reader.align_ok uses absolute alignment. Wayland pointer batches bypass Runtime.receiveInput.
* Multi.Turns induction keeps the initial state fixed. Delivered accounts for the free clipboard slot separately from emitted records.
* The last close can flush commands inside publishWith. Use HYGIENE_JOBS=1 under concurrent memory pressure. Clean up only worker language servers from removed campaign trees.
* Windows.start with clipboard serialization keeps reads in Machine.clipboard. Classify it separately. AppKit accessibility is opt-in and Win32 UI Automation is on demand.
* enqueue_bounded uses the production equation by definitional equality. A bounded authority file read still allows opening a device or blocking on a FIFO.
* A RandR version reply can encode an empty monitor snapshot. Production uses Wire.Reply.read and pending kind. A malformed XSettings property can clear preferences after owner verification.
* HostOutput.frame requests scheduling. The serialized slot and Windows pending commands are separate from the batch. Schema v1 permits pending text only.
* Build only in the verification worktree or isolated worker trees. No simultaneous Lake builds in one checkout. Run single-file checks against built imports.
* X11 uses Windows even for Hello. Runtime.stepWith orders simultaneous delayed and periodic messages differently. Windows.Run.host alone cannot establish ledger or routing history.
* Classify Receipt.request. A field paste creates a synthetic command and can enter Machine.clipboard outside the output records.

## Decisions and deviations from the design document
* 2026-12-28 — During wave 8 the user requested one PR for the entire campaign. This supersedes stacked delivery and per-phase readiness in next-wave §§1b and 5b. Keep #58 against main, merge upstream forward, preserve history and retain separate milestone checks. Verified the original #57 commit b873802 and unchanged review snapshot in published #58. Closed #57 as superseded at the user’s request, retaining its branch. No additional campaign PRs. #56 and #62 remain separate.
* 2026-12-28 — Merged main c93f2b7 (#55). Use Wayland selection and key repeat in 2c.Wayland and 8b. Combined upstream front-window diagnosis and warp with opaque frame and cleanup. Root progress.md follows main unchanged. Reuse the existing Multi.Turns relation for 7a.run as its constructors already use real step. Add separate RandR monitor field proof.
* Resume clean ../verification at PR #57 b873802b10c98bd73e134c5ae4fc432a546743e4, based on e85bc07. Only README.md and review/ changed from main. Preserve the original phase 25 checkout and its untracked review files. No changes to root progress.md.
* Lean 4.36.0, Linux arm64 with X11 and private displays. Baseline property map has 90 proved, 19 partial, 7 tested only, 1 deferred, 0 inapplicable. Wayland, Win32, AppKit, embedding and headless need separate evidence. Recheck #55 Wayland clipboard and #56 menu choice on fetch. Both open. for-lean-2048 is an unmerged integration branch.
* Three worker slots plus orchestrator on eight cores and 15 GiB. Start 10a with 1a. Schedule eligible work across all milestones on the one campaign branch. Codex attribution.
* The reviewed text and native OS assumptions need independent review. Never infer consent from a qualifying input or device exclusion from an API inventory.

### Baseline Hello selection paths

DemoHello → App.simple (initial and update command lists empty) → App.run → Driver.run → Win.runWith on Windows, display host on Linux → X11.Host → Multi.start and Multi.step → Windows.start, step and resume.

| Producer | Request | Guard | Consumer | Refusal |
|---|---|---|---|---|
| Commands.issue via Windows.issueAll, including resumed suffix | clipboardRead | no token, live owner and free slot | Multi.beginSelection → submitSelection read UTF-8 → finishSelection callback | slot busy waits, retired owner or invalid text fails |
| Same command stream including field copy | clipboardWrite | activation at issue and handoff, size and encoding | submitSelection claim | denied receipt or failed handoff |
| Route field gesture via Windows pending pastes | Receipt.paste ticket | live field ticket, owner, free slot | read UTF-8 then completePaste and Route.pasted | stale or invalid completion cannot insert |
| Server selection traffic and XDND | incoming events or drag conversion | wire state and drag negotiation | MultiSession selections and drops | separate from application clipboard requests |

## Blocked / questions for the human
None at bootstrap.

## Log (append-only)
* 2026-12-28 — wave 0 (phase 1, PR pending). Gate allowed 1% weekly, no 300-minute window reported, both thresholds 95%. Validated 167 task IDs and acyclic dependencies. Next 1a, 10a and 8a.format. Commit "wave 0: ledger".
* Baseline b873802 on Linux arm64 passed scripts/gate.sh (48 steps, 416 suites, 1193 specs, 90 hygiene controls), review/Boundary.lean, regenerated specs, property map, API freeze and API pages. Real AppKit clipboard requires macOS. No new proof yet.
* 2026-12-28 — wave 1 (phase 1, draft #58). 1a, 10a, 8a.format done, none returned. Weekly 1%, gates 95%, no 300-minute reading. Full gate 48 steps, 416 suites, 1193 specs, API 21501 declarations, Boundary and regenerated specs clean. Added scripts/test-claims.py for six registry controls. CI 1.c1 open. Next 1.c1, 7a and 9a. Commit "wave 1: 1a, 10a, 8a.format — classify requests and validate draft evidence".
* 2026-12-28 — wave 2 (phase 1, draft #58). 7a, 9a done. Gate 48 steps, 416 suites, 1195 specs, 21506 API declarations, Boundary, registry controls and Linux sanitizers (65 exercised, 97 skipped) passed. Weekly 1%, gates 95%, no 300-minute reading. multi_input_initial and multi_input_admission do not cover all steps. 34 exported shim symbols reviewed for Linux arm64. 1.c1 presents a frame before sampling, actual sanitizer result pending. Prior macOS rerun passed unchanged. Next 1a.test, 1a.platform, 1c. Commit "wave 2: 7a, 9a — prove X11 queue admission and inventory native Hello calls".
* 2026-12-28 — wave 3 (phase 1, draft #58). 1c, 1a.platform, 1a.test done. Gate 51 steps, 417 suites, 1196 specs, 21550 API declarations and Boundary passed. Weekly 1%, gates 95%, no 300-minute reading. First pacing run had recv 104 after the timer. Isolated rerun 40 and 61 fps, then complete rerun green. macOS 161795212698 skipped real_pointer both times. hello_no_commands proves program behavior only. app.capabilities covers the pure policy. Integrated classifier mutation, schema and negative guards in scripts/gate.sh. Next 1b, 7a.step, 8a.RandR. Commit "wave 3: 1c, 1a.platform, 1a.test — share the greeting program and test capability coverage".
* 2026-12-28 — wave 4 (phase 1, draft #58). 1b, 7a.step, 8a.RandR done. Merged #55. Gate 52 steps including Wayland clipboard, 422 suites, 1217 specs, 22118 API declarations, Boundary and Linux sanitizers (75 exercised, 97 skipped) passed. Weekly 2%, gates 95%, no 300-minute reading. Initial scans 1 and 14 failed under memory pressure. Full rerun with HYGIENE_JOBS=1 passed. Step preservation via step_input_bounded, randr_reply_consumed, x11ext 20000. Restricted profile requires display, scheduling and shutdown. Backend integration pending. Next 1b.auto, 1b.test, 7a.run. Commit "wave 4: 1b, 7a.step, 8a.RandR — guard window command issue and prove X11 input and reply bounds".
* 2026-12-28 — wave 5 (phase 1, draft #58). 1b.auto, 1b.test, 7a.run, 1.c1 done. 52 gate steps, 422 suites, 1221 specs, 22127 API declarations and Boundary passed. Weekly 3%, gates 95%, no 300-minute reading. restricted_queue_order, restricted_paste_denied, restricted_stage_order and multi_pending_input_bounded verified. app.capabilities covers blocked reads and stale completions. macOS job 161830547804 on 8958b73 confirmed real_pointer both normally and sanitized. Next 1b.x, 3a, 8a.XSettings. Commit "wave 5: 1b.auto, 1b.test, 7a.run, 1.c1 — prove restricted queue order and whole-run X11 pending input bound".
* 2026-12-28 — wave 6 (phase 1, draft #58). 1b.x, 3a, 8a.XSettings done. Gate 52 steps, 422 suites, 1222 specs, 22158 API declarations, Boundary and x11ext 20000 passed. Weekly 3%, gates 95%, no 300-minute reading. X11.Multi.step_trace and Trace.submission track internal iterations without production logs. xsettings_property_consumed covers the property, not owner correlation. docs/history-sites.md identifies host updates. First guard found a reserved local identifier. Renamed it and reran all checks. Next 1b.driver, 1b.init, 8a.RandR.fields. Commit "wave 6: 1b.x, 3a, 8a.XSettings — guard X11 selection submission and prove XSETTINGS property consumption".
* 2026-12-28 — wave 7 (phase 1, draft #58). 1b.driver, 1b.init, 8a.RandR.fields done. 52 gate steps, 422 suites, 1227 specs, 22183 API declarations, Boundary and x11ext 20000 passed. Weekly 4%, gates 95%, no 300-minute reading. Regenerated API docs after first stale-page check. Private Xvfb 300×196 button at (150,129) changed greeting. Strict RestrictedHello scan 17218 constants, zero violations. profile_start_allowed, x11_profile_start_allowed, profile_resume_allowed, profile_cancellations and randr_monitor_fields verified. First frame authorization does not imply presentation. Next 1b.step, 1c.test, 1c.peer. Commit "wave 7: 1b.driver, 1b.init, 8a.RandR.fields — launch restricted Hello and verify startup grants and RandR monitor fields".
* 2026-12-28 — wave 8 (phase 1, draft #58). 1b.step, 1c.test, 1c.peer done. Gate 52 steps, 422 suites, 1229 specs, 22194 API declarations and Boundary passed. Weekly 5%, gates 95%, no 300-minute reading. Two interrupted runs (signal 15) before complete rerun. x11_profile_step_allowed and x11_profile_prefix_allowed verified. Private peer confirmed two exact frames and no CLIPBOARD or PRIMARY conversions or claims, with positive controls. Closed #57 only after verifying ancestry on #58, now sole campaign PR. Next 1b.run, 1b.observe, 3a.run. Commit "wave 8: 1b.step, 1c.test, 1c.peer — prove X11 step authority and verify Hello on private X11".
* 2026-12-28 — wave 9 (phase 1, draft #58). 1b.run, 1b.observe, 3a.run done. Gate 52 steps, 422 suites, 1231 specs, 22247 API declarations and Boundary passed. Weekly 6%, gates 95%, no 300-minute reading. profile_handoff_allowed and selection_observation verified. History.Run and Between.keeps in App/History. After pacing recv 104, private Xvfb --noreset only for successive pacing clients passed three times at 40 vs 59, 57 and 59 fps, then full gate green. Next 1c.run, 3a.project, 7a.inventory. Commit "wave 9: 1b.run, 1b.observe, 3a.run — prove whole-run handoff authorization and trace concrete host updates".
* 2026-12-28 — wave 10 (phase 1, draft #58). 1c.run, 3a.project, 7a.inventory done. Gate 52 steps, 422 suites, 1236 specs, 22333 API declarations and Boundary passed. Weekly 6%, gates 95%, no 300-minute reading. hello_no_clipboard, hello_startup_witness, window_history_projection, window_host_ledgers and window_host_counterexample checked. Added draft Hello claim and resource inventory. Next 1.audit, 3a.x.init, 3b.init. Commit "wave 10: 1c.run, 3a.project, 7a.inventory — prove Hello clipboard exclusion and check window history projection".
* 2026-12-28 — wave 11 (phase 1, draft #58). 1.audit, 3a.x.init, 3b.init done. Gate 52 steps, 422 suites, 1236 specs, 22385 API declarations and Boundary passed. Weekly 7%, gates 95%, no 300-minute reading. Added 7 follow-ups for XDND, paste, cut and automatic operations. multi_callbacks_fixed and Trace.unique_position checked. No tasks returned. Next 1b.paste, 1b.drop, 1b.drop.test. Commit "wave 11: 1.audit, 3a.x.init, 3b.init — verify X11 callback installation and reservation replay, audit capabilities".
* 2026-12-28 — wave 12 (phase 1, draft #58). 1b.paste, 1b.drop, 1b.drop.test done. Gate 52 steps, 422 suites, 1239 specs, 22414 API declarations and Boundary passed. Weekly 8%, gates 95%, no 300-minute reading. Removing the registration guard failed exactly the denied XDND case. Authorized delivery once and cleanup passed. No tasks returned. Next 1b.fields, 1b.drop.run, 1b.review. Commit "wave 12: 1b.paste, 1b.drop, 1b.drop.test — reject denied paste replies and guard automatic X11 file drops".
* 2026-12-28 — wave 13 (phase 1, draft #58). 1b.fields, 1b.drop.run, 1b.review done. Gate 52 steps, 422 suites, 1242 specs, 22423 API declarations and Boundary passed. Weekly 8%, gates 95%, no 300-minute reading. Five exhaustiveness controls and semantic mutations passed. Two live fields and denied cut probes confirmed local deletion. Late direct answer after cancellation requires 2b.cancel. No tasks returned. Next 1b.cut, 3a.x.commit, 3b.input. Commit "wave 13: 1b.fields, 1b.drop.run, 1b.review — check denied XDND packet bytes over runs and guard automatic work".
* 2026-12-28 — wave 14 (phase 1, draft #58). 1b.cut, 3a.x.commit, 3b.input done. Gate 52 steps, 422 suites, 1242 specs, 22475 API declarations and Boundary passed. Weekly 9%, gates 95%, no 300-minute reading. restricted_stage_order now uses actual restricted stage with same postconditions. Preserved selections and key observations. Linux setup job 161950653715 received 503. Pinned URL unchanged, four bounded retries added and local 503 then 200 fixture passed. Await CI under 1.c2. No tasks returned. Next 3a.x.launch, 3b.stage, 3b.portal replay bridge. Commit "wave 14: 1b.cut, 3a.x.commit, 3b.input — preserve text on denied cut and verify commit, shutdown and validated input".
* 2026-12-28 — wave 15 (phase 2, draft #58). 3a.x.launch, 3b.stage, 3b.bridge, 1.c2 done. Gate 52 steps, 422 suites, 1242 specs, 22528 API declarations and Boundary passed. Weekly 10%, gates 95%, no 300-minute reading. Extra desktop bus tests (two handles, three expirations), Weston smoke (seat and cursor extension unavailable), 100000 X11 streams seed 20261213 and sanitizers (75 exercised, 97 platform skips) passed. CI 161963269632 installed elan and reached Gate, macOS passed, full Linux and Windows checks still required for 1.exit. No tasks returned. Next 3a.x.drive, 3b.admit, 8a.RandR.caller. Commit "wave 15: 3a.x.launch, 3b.stage, 3b.bridge, 1.c2 — verify unique launch, restricted staging and portal replay correspondence".
* 2026-12-28 — wave 16 (phase 2, draft #58). 3a.x.drive, 3b.admit, 8a.RandR.caller done. Gate 52 steps, 422 suites, 1246 specs, 22611 API declarations and Boundary passed. Weekly 10%, gates 95%, no 300-minute reading. Added four RandR framing and receiver proofs, x11ext 20000 passed. Tested serial 65578 with wire sequence 42. Split ticket and invalidation proofs. No tasks returned. Next 3a.x.admit, 3b.issue, 8a.RandR.ticket. Commit "wave 16: 3a.x.drive, 3b.admit, 8a.RandR.caller — check host timing, admission and RandR caller rejection".
* 2026-12-28 — wave 17 (phase 2, draft #58). 3a.x.admit, 3b.issue, 8a.RandR.ticket done. Merged main ec6d5ed (#62) at f0aadcb. Kept both API inventories and property references. Root progress.md equals upstream. Gate 52 steps, 423 suites, 1265 specs, 22870 API declarations, Boundary, x11ext 20000 and Linux sanitizers (75 exercised, 97 platform skips) passed. Weekly 11%, gates 95%, no 300-minute reading. No tasks returned. Next 3a.x.take, 3b.owners, 8a.RandR.events. Commit "wave 17: 3a.x.admit, 3b.issue, 8a.RandR.ticket — integrate main, bind monitor tickets and check admission and command authority".
* 2026-12-28 — wave 18 (phase 2, draft #58). 3a.x.take, 3b.owners, 8a.RandR.events done. Gate 52 steps, 423 suites, 1266 specs, 22956 API declarations and Boundary passed. Weekly 13%, gates 95%, no 300-minute reading. Private bus and Weston smoke (no seat or cursor extension), x11ext 20000, X11 and Pulse 100000 each and WAV 1000000 passed. macOS job 162002945101 passed including real AppKit burst and menu cause, real pointer skipped. No tasks returned. Next 3a.x.budget.resume, 3b.publish.post, 8a.RandR.reachable.init. Commit "wave 18: 3a.x.take, 3b.owners, 8a.RandR.events — prove input selection, generation reuse and RandR notification checks".
* 2026-12-28 — wave 19 (phase 2, draft #58). 3a.x.budget.resume, 3b.publish.post, 8a.RandR.reachable.init done. Gate 52 steps, 423 suites, 1268 specs, 23045 API declarations and Boundary passed after renaming ambiguous helper Failed to BudgetFailure. Private desktop and Weston smoke, x11ext 20000 and X11 100000 passed. Weekly 14%, gates 95%, no 300-minute reading. No tasks returned. Next 3a.x.budget.deliver, 3b.publish.fold, 8a.RandR.reachable.poll. Commit "wave 19: 3a.x.budget.resume, 3b.publish.post, 8a.RandR.reachable.init — prove resume, publication clocks and initial monitor consistency".
* 2026-12-28 — wave 20 (phase 2, draft #58). 3a.x.budget.deliver, 3b.publish.fold, 8a.RandR.reachable.poll done. Gate 52 steps, 423 suites, 1269 specs, 23121 API declarations and Boundary passed. Weekly 15%, gates 95%, no 300-minute reading. x11ext 20000 passed. No tasks returned. Next 3a.x.budget, 3b.publish, 8a.RandR.reachable.startup. Commit "wave 20: 3a.x.budget.deliver, 3b.publish.fold, 8a.RandR.reachable.poll — verify budget delivery, repaint folds and monitor poll preservation".
* 2026-12-28 — wave 21 (phase 2, draft #58). 3a.x.budget, 3b.publish, 8a.RandR.reachable.startup done. Gate 52 steps, 423 suites, 1269 specs, 23185 API declarations and Boundary passed. Weekly 16%, gates 95%, no 300-minute reading. Private bus, Weston smoke, 100000 X11 and Pulse streams each, WAV 1000000 passed. CI on 24e2922 passed macOS 162044284177 including real pointer twice and Windows 162044284583 including 255 pointer checks with 0 of 4 real pointer steps. Linux CI pending. No tasks returned. Next 3a.x.drop, 3b.delta, 8a.RandR.reachable.handlers. Commit "wave 21: 3a.x.budget, 3b.publish, 8a.RandR.reachable.startup — compose budget and publication histories and check discovery ordering".
* 2026-12-28 — wave 22 (phase 2, draft #58). 3a.x.drop, 3b.delta, 8a.RandR.reachable.handlers done. Gate 52 steps, 423 suites, 1269 specs, 23270 API declarations and Boundary passed. Weekly 17%, gates 95%, no 300-minute reading. x11ext 20000 passed. macOS and Windows passed for afd321f, Linux CI still running at wave integration. No tasks returned. Next 3a.x.reply.slot, 3b.launch, 8a.RandR.reachable.discovery. Commit "wave 22: 3a.x.drop, 3b.delta, 8a.RandR.reachable.handlers — check file-drop history, per-owner actions and startup receiver dispatch".
* 2026-12-28 — wave 23 (phase 2, draft #58). 3a.x.reply.slot, 3b.launch, 8a.RandR.reachable.discovery done. Gate 52 steps, 423 suites, 1269 specs, 23350 API declarations and Boundary passed. Weekly 18%, gates 95%, no 300-minute reading. x11ext 20000 passed. macOS and Windows passed on d87ee67. No tasks returned. Next 3a.x.reply.finish, 3b.fresh, 8a.RandR.reachable.opcodes. Commit "wave 23: 3a.x.reply.slot, 3b.launch, 8a.RandR.reachable.discovery — check clipboard submission, initial replay and discovery replies".
* 2026-12-28 — wave 24 (phase 2, draft #58). 3a.x.reply.finish, 3b.fresh, 8a.RandR.reachable.opcodes done. Gate 52 steps, 423 suites, 1269 specs, 23490 API declarations and Boundary passed. Weekly 18%, gates 95%, no 300-minute reading. x11ext 20000 passed. macOS and Windows passed on 0e20360. No tasks returned. Next 3a.x.reply, 3b.windows, 3b.unique. Commit "wave 24: 3a.x.reply.finish, 3b.fresh, 8a.RandR.reachable.opcodes — verify slot completion, serial bounds and X11 extension separation".
* 2026-12-28 — wave 25 (phase 2, draft #58). 3a.x.reply, 3b.windows, 3b.unique done. Gate 52 steps, 423 suites, 1269 specs, 23554 API declarations and Boundary passed. Weekly 20%, gates 95%, no 300-minute reading. Run.ledger_eq, Run.accepts_iff_validated, Run.serial_unique_across_windows, Run.unique_prefix, Run.issued_event and SlotTransfer.multi_reply_history verified. macOS and Windows passed on 210fa70. No tasks returned. Next 3a.x.iteration, 3b.run, 3c.finish. Commit "wave 25: 3a.x.reply, 3b.windows, 3b.unique — derive ledger equality, unique issuance and completion history".
* 2026-12-28 — wave 26 (phase 2, draft #58). 3a.x.iteration, 3b.run, 3c.finish done. Gate 52 steps, 423 suites, 1273 specs, 23639 API declarations and Boundary passed. Weekly 21%, gates 95%, no 300-minute reading. Added C-1 replay and serial proofs, X11 iteration success and failure and Run.release_checked. Split concrete multi-window traces from remaining handoff tests. No tasks returned. Next 3a.x.prefix, 3b.portal, 3b.fixture. Commit "wave 26: 3a.x.iteration, 3b.run, 3c.finish — prove ledger replay and unique serial issuance across window lifetimes".
* 2026-12-28 — wave 27 (phase 2, draft #58). 3a.x.prefix, 3b.portal, 3b.fixture done. Gate 52 steps, 424 suites, 1273 specs, 23706 API declarations and Boundary passed. Weekly 22%, gates 95%, no 300-minute reading. Three inverted fixture checks failed as intended. Split service queue, transport and single-window adapter proofs by actual call sites. No tasks returned. Next 3a.x, 3c.collect, 3c.input. Commit "wave 27: 3a.x.prefix, 3b.portal, 3b.fixture — connect bounded X11 turns and portal rechecks to initialized histories".
* 2026-12-29 — wave 28 (phase 2, draft #58). 3a.x, 3c.collect, 3c.input done. Gate 52 steps, 424 suites, 1273 specs, 23750 API declarations and Boundary passed. Weekly 0% in new reported window, gates 95%, no 300-minute reading. Added 3c.batch to prove driver advancement after collection. Extended input ownership to Host for the output event lemma. No tasks returned. Next 3c.batch, 3c.work, 3c.publish. Commit "wave 28: 3a.x, 3c.collect, 3c.input — derive X11 run histories, ordered service collection and validated single-window inputs".
* 2026-12-29 — wave 29 (phase 2, draft #58). 3c.batch, 3c.work, 3c.publish done. Gate 52 steps, 424 suites, 1273 specs, 23812 API declarations and Boundary passed. Private desktop rerun passed including portal expiry, IBus, settings, dialogs and AT-SPI. Reviewed host dispatch and extended coverage with premature completion mutation. Weekly 1%, gates 95%, no 300-minute reading. No tasks returned. Next 3c.queue, 3c.dispatch, 3c.start. Commit "wave 29: 3c.batch, 3c.work, 3c.publish — route X11 display batches through checked continuations and prove service permissions and command retries".
* 2026-12-29 — wave 30 (phase 2, draft #58). 3c.queue, 3c.dispatch, 3c.start done. Gate 52 steps, 424 suites, 1273 specs, 23930 API declarations and Boundary passed. Weekly 1%, gates 95%, no 300-minute reading. Shared split_occurrence in ActivationReplay. Split control allowlist, pump framing, scheduling and exchange obligations. No tasks returned. Next 3c.schedule, 3c.control, 3c.pump.step. Commit "wave 30: 3c.queue, 3c.dispatch, 3c.start — trace queue consumption, portal jobs and single-window command origins".
* 2026-12-29 — wave 31 (phase 2, draft #58). 3c.schedule, 3c.control, 3c.pump.step done. Gate 52 steps, 424 suites, 1273 specs, 24036 API declarations and Boundary passed. Private desktop including three expirations and fresh activation passed. Reviewed serviceIO and added unconditional write permit mutation. Weekly 2%, gates 95%, no 300-minute reading. No tasks returned. Next 3c.exchange, 3c.selection, 3c.pump.batch. Commit "wave 31: 3c.schedule, 3c.control, 3c.pump.step — check typed service replies, portal control traffic and reachable pump offsets".
* 2026-12-29 — wave 32 (phase 2, draft #58). 3c.exchange, 3c.selection, 3c.pump.batch done. Gate 52 steps, 424 suites, 1273 specs, 24107 API declarations and Boundary passed. Private desktop including portal expiry and fresh activation passed. Reviewed erased exchange evidence and added skipped exchange mutation. Weekly 2%, gates 95%, no 300-minute reading. No tasks returned. Next 3c.source, 3c.headless, 3c.pump.feed. Commit "wave 32: 3c.exchange, 3c.selection, 3c.pump.batch — carry exchange evidence through X11 turns and trace clipboard claims and D-Bus frames".
* 2026-12-29 — wave 33 (phase 2, draft #58). 3c.source, 3c.headless, 3c.pump.feed done. Gate 52 steps, 424 suites, 1273 specs, 24268 API declarations and Boundary passed. Weekly 3%, gates 95%, no 300-minute reading. Added Client and Session name preservation, split byte source and protected method classification. No tasks returned. Next 3c.pump.frame, 3c.embed, 3c.pump.portal. Commit "wave 33: 3c.source, 3c.headless, 3c.pump.feed — trace captured receipts and registration through actual callbacks and headless runs".
* 2026-12-29 — wave 34 (phase 2, draft #58). 3c.pump.frame, 3c.embed, 3c.pump.portal done. Gate 52 steps, 424 suites, 1273 specs, 24356 API declarations and Boundary passed. Weekly 4%, gates 95%, no 300-minute reading. Kept X11-specific composition in X11/PortalHistory and added private serial tracking interface. Split protected emission recovery. No tasks returned. Next 3c.pump.method, 3c.x11, 3c.pump.emit. Commit "wave 34: 3c.pump.frame, 3c.embed, 3c.pump.portal — locate byte origins and connect portal and embedded callbacks to actual histories".
* 2026-12-29 — wave 35 (phase 2, draft #58). 3c.pump.method, 3c.x11, 3c.pump.emit done. Gate 52 steps, 424 suites, 1273 specs, 24417 API declarations and Boundary passed. Weekly 5%, gates 95%, no 300-minute reading. Split platform admission and commit steps. No tasks returned. Next 3c.pump, 3c.mac.accept, 3c.win.step. Commit "wave 35: 3c.pump.method, 3c.x11, 3c.pump.emit — classify portal writes and prove wire serial tracking and single-window X11 history".
* 2026-12-29 — wave 36 (phase 2, draft #58). 3c.pump, 3c.mac.accept, 3c.win.step done. Gate 52 steps, 424 suites, 1273 specs, 24535 API declarations and Boundary passed. Weekly 6%, gates 95%, no 300-minute reading. Split driver decision and private socket controls. No tasks returned. Next 3c.offset.driver, 3c.mac.commit, 3c.win. Commit "wave 36: 3c.pump, 3c.mac.accept, 3c.win.step — trace scheduled portal handoffs and verify macOS admission and Windows step histories".
* 2026-12-29 — wave 37 (phase 2, draft #58). 3c.offset.driver, 3c.mac.commit, 3c.win done. Gate 52 steps, 424 suites, 1273 specs, 24630 API declarations and Boundary passed. POSIX ASan and UBSan and private desktop passed. Added offset wrap rejection and two capability controls. Weekly 6%, gates 95%, no 300-minute reading. No tasks returned. Next 3c.offset.test, 3c.mac, 3c.win.issue. Commit "wave 37: 3c.offset.driver, 3c.mac.commit, 3c.win — bind checked writes to locked decisions and verify platform runtime histories".
* 2026-12-29 — wave 38 (phase 2, draft #58). 3c.offset.test, 3c.mac, 3c.win.issue done. Gate 52 steps, 424 suites, 1273 specs, 24724 API declarations and Boundary passed. The private POSIX case passed 20 repetitions and rejected unchecked retry and shifted continuation mutations. Weekly 7%, gates 95%, no 300-minute reading. No tasks returned. Next 3c.offset, 3c.mac.issue, 3c.win.install. Commit "wave 38: 3c.offset.test, 3c.mac, 3c.win.issue — exercise checked socket retries and trace Mac and Windows transfers".
* 2026-12-29 — wave 39 (phase 2, draft #58). 3c.offset, 3c.mac.issue, 3c.win.install done. Gate 52 steps, 424 suites, 1273 specs, 24842 API declarations and Boundary passed. Weekly 8%, gates 95%, no 300-minute reading. Added Mac pasteboard proof interface. Keep generic guarantees in the verified backend tree and IO correspondence in Driver. No tasks returned. Next 3c.retry, 3c.mac.install, 3c.win.transfer. Commit "wave 39: 3c.offset, 3c.mac.issue, 3c.win.install — derive byte-zero permission and platform queue and transfer checks".
* 2026-12-29 — wave 40 (phase 2, draft #58). 3c.retry, 3c.mac.install, 3c.win.transfer done. Gate 52 steps, 424 suites, 1273 specs, 24920 API declarations and Boundary passed. Private desktop passed. Wave 38 macOS and Windows CI passed, Linux superseded. Weekly 9%, gates 95%, no 300-minute reading. Added a session identity proof and split Wayland delivery work. No tasks returned. Next 3c, 3c.mac.transfer, 3c.wl.batch. Commit "wave 40: 3c.retry, 3c.mac.install, 3c.win.transfer — derive protected portal starts and Windows attempts from observed transfers".
* 2026-12-29 — wave 41 (phase 2, draft #58). 3c, 3c.mac.transfer, 3c.wl.batch done. Gate 52 steps, 424 suites, 1276 specs, 25001 API declarations and Boundary passed. Weston matched two frames without seat or cursor extensions. Added Route cancellation lemma and split panel lifetime and single-window statements. C-0 and C-1 remain partial. Weekly 10%, gates 95%, no 300-minute reading. No tasks returned. Next 3c.single.core, 3c.mac.panel, 3c.wl.start. Commit "wave 41: 3c, 3c.mac.transfer, 3c.wl.batch — publish X11 handoff provenance and verify Mac attempts and grouped Wayland input".
* 2026-12-29 — wave 42 (phase 2, draft #58). 3c.single.core, 3c.mac.panel, 3c.wl.start done. Gate 52 steps, 424 suites, 1281 specs, 25096 API declarations and Boundary passed. Weston matched two frames without seat or cursor extensions. Weekly 11%, gates 95%, no 300-minute reading. No tasks returned. Next 3c.single.desktop, 8a.RandR.reachable.link, 3c.wl.commit. Commit "wave 42: 3c.single.core, 3c.mac.panel, 3c.wl.start — publish single-window guarantees and prove panel origins and Wayland initialization".
* 2026-12-29 — wave 43 (phases 2 and 6, draft #58). 3c.single.desktop, 8a.RandR.reachable.link, 3c.wl.commit done. Gate 52 steps, 424 suites, 1287 specs, 25214 API declarations and Boundary passed. Weston and 20000 x11ext streams passed. Extended proof interfaces for scale, shutdown and discovery tags. Weekly 12%, gates 95%, no 300-minute reading. No tasks returned. Next 3c.menu, 8a.RandR.reachable.monitor, 3c.wl.delivery. Commit "wave 43: 3c.single.desktop, 8a.RandR.reachable.link, 3c.wl.commit — publish desktop callback history and prove X11 reader and Wayland commit transitions".
* 2026-12-29 — wave 44 (phases 2 and 6, draft #58). 3c.menu, 8a.RandR.reachable.monitor, 3c.wl.delivery done. Gate 52 steps, 424 suites, 1290 specs, 25260 API declarations and Boundary passed. Weston and 20000 x11ext cases passed. Added client metadata and monitor recovery proofs. Weekly 13%, gates 95%, no 300-minute reading. No tasks returned. Next 3c.test, 8a.RandR.reachable.peer, 3c.wl. Commit "wave 44: 3c.menu, 8a.RandR.reachable.monitor, 3c.wl.delivery — verify menu causes, monitor refresh transitions and Wayland delivery".
* 2026-12-29 — wave 45 (phases 2 and 6, draft #58). 3c.test, 8a.RandR.reachable.peer.issue, 3c.wl done. Gate 52 steps, 424 suites, 1290 specs, 25344 API declarations and Boundary passed. Weston, private desktop and 20000 x11ext cases passed. Weekly 14%, gates 95%, no 300-minute reading. Split 8a.RandR.reachable.peer and returned stored-field and PacketStep integration to todo. Split Wayland service and reader proofs. Next 8a.RandR.reachable.peer.state, 8a.RandR.reachable.peer.wire, 3c.wl.serve. Commit "wave 45: 3c.test, 8a.RandR.reachable.peer.issue, 3c.wl — test authorization controls and prove Wayland runs and separate X11 request allocation".
* 2026-12-29 — wave 46 (phases 2 and 6, draft #58). 8a.RandR.reachable.peer.state, 8a.RandR.reachable.peer.wire, 3c.wl.serve done. Gate 52 steps, 424 suites, 1290 specs, 25434 API declarations and Boundary passed. Weston and 20000 x11ext cases passed. Weekly 15%, gates 95%, no 300-minute reading. Split Wayland driver installation, transport and callbacks. No tasks returned. Next 3c.wl.install, 8a.RandR.reachable.peer, 3c.wl.reader. Commit "wave 46: 8a.RandR.reachable.peer.state, 8a.RandR.reachable.peer.wire, 3c.wl.serve — track peer request serials and authorize Wayland clipboard copies".
* 2026-12-29 — wave 47 (phases 2 and 6, draft #58). 3c.wl.install, 8a.RandR.reachable.peer, 3c.wl.reader done. Gate 52 steps, 424 suites, 1290 specs, 25555 API declarations and Boundary passed. Weston and 20000 x11ext cases passed. Weekly 16%, gates 95%, no 300-minute reading. No tasks returned. Next 3c.wl.transport, 8a.RandR.reachable.other, 3c.wl.transfer. Commit "wave 47: 3c.wl.install, 8a.RandR.reachable.peer, 3c.wl.reader — link Wayland readers and loop installation and separate X11 session claims".
* 2026-12-29 — wave 48 (phases 2 and 6, draft #58). 3c.wl.transport, 8a.RandR.reachable.other.client, 3c.wl.transfer done. Gate 52 steps, 424 suites, 1290 specs, 25639 API declarations and Boundary passed. Weston and 20000 x11ext cases passed. Weekly 17%, gates 95%, no 300-minute reading. Split session dispatch from interleaved client reads. Wave 47 macOS and Windows CI passed. Next 3c.wl.deadline, 8a.RandR.reachable.other.events, 3c.single.wl. Commit "wave 48: 3c.wl.transport, 8a.RandR.reachable.other.client, 3c.wl.transfer — Check Wayland write ranges, recover deferred sources and isolate RandR reads".
