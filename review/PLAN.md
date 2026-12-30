# Implementation plan for ten verification improvements

Start with a concrete question about one program. Can the Hello demo ask the host for clipboard text?
Follow that request from the program through the window runtime to the X11 selection code. Use the
same method for the more difficult questions about devices, passwords and external effects.

This was the work list for the implementing agent, written when all ten items were open. **The
[ledger](progress.md) says what is done.** The
[review](README.md) and [proof inventory](theorems.csv) describe the baseline at `e85bc07`.
Names in the **Targets** paragraphs below are proposed. Existing results are linked to source.
Check for changes since the snapshot before editing. In particular, account for any new Wayland
clipboard and input paths or menu activation paths that have landed.

## Work order

Keep the review's priority numbers in reports. The first column gives a possible delivery order.
Each lettered step below is small enough to review separately or split again by backend.
The dependencies are for finishing a row. Preparatory work can start earlier.

| Order | Priority and deliverable | Needs (priority IDs) | First evidence a reviewer should see |
|---|---|---|---|
| 1 | [1. Application capabilities](#1-application-capabilities) | Baseline | A checked Hello run and a rejected clipboard operation |
| 2 | [3. Authorization history](#3-authorization-history) | 1a for shared observations | Provenance through a real X11 handoff after retry |
| 3 | [2. Clipboard permissions](#2-clipboard-permissions) | 1 and 3 | Separate proofs for application reads and field paste |
| 4 | [6. Frames and input](#6-frames-and-input) | 3a for the run relation | A hit tied to the last publication in the same window |
| 5 | [7. Resource bounds](#7-resource-bounds) | Baseline, 3a for run bounds | A bound on reachable pending work in X11 |
| 6 | [8. Protocol readers](#8-protocol-readers) | Baseline | One checked decoder and its caller before repeating the pattern |
| 7 | [9. Native boundary](#9-native-boundary) | 1, relevant readers from 8 | One profile with audited native calls and denial tests |
| 8 | [4. Password confidentiality](#4-password-confidentiality) | 1, 2, 3, 6 | Two whole runs of a concrete sign-in view with identical public outputs |
| 9 | [5. Trusted authentication](#5-trusted-authentication) | 4 and 9 | A separate trusted prompt and an app that receives only a result |
| 10 | [10. Public reports](#10-public-reports) | 1a for schema, each claim's evidence for release | A generated report that fails if its evidence goes missing |

Start 10a with 1a so every subsequent change has a place to record its evidence. Work on 7 and 8
can proceed independently of the UI changes. Serialize edits to shared runtime and registry files.
Keep the single-window runtime, X11 window runtime, embedding and native drivers separate in
every coverage table. The [known differences](../docs/property-map.md#gap-w-the-window-runtime)
include the order of simultaneous delayed and periodic messages.

### First session

1. Read [CONTRIBUTING.md](../CONTRIBUTING.md), [proof patterns](../docs/proof-patterns.md),
   [Plan.md §4](../Plan.md) and [the trust boundary](../docs/safety.md). Record the base SHA,
   toolchain, changed files, current property verdicts and active platforms. Reproduce the
   [boundary examples](Boundary.lean) on the base revision.
2. Trace `apps/DemoHello.lean` through `App.simple`, `App.run`, the platform dispatch in
   `Driver.run` and the X11 path. Locate every way a selection request can start. Record this
   in a short inventory with columns for producer, request, guard, consumer and refusal.
3. Complete **1a** and the schema in **10a**. Start with a positive test for normal rendering
   and a negative test for a read rejected by the pure policy. Keep default behavior unchanged.
4. For each later handoff, list the step IDs finished, files owned, theorem and suite names,
   commands run, smallest failing trace for any unsolved case, and the next unblocked step.
   A partial result stays partial in the property map and public report.

### Common proof contract

* Quantify over reachable finite traces starting at the real initialization functions. Include
  failures, retries, callbacks, cancellation and shutdown. Show how the running code generates
  those traces. Prove a successful ordinary execution as well as safety on rejection. A policy
  that rejects everything or an unreachable antecedent cannot establish a useful feature.
* Record **requests**, **accepted decisions**, **handoffs**, and **external observations**
  separately. An accepted request can still fail. A denied request can still leak its argument
  through a diagnostic. Use a logical trace in the proof, never a production log of secret data.
* Keep arbitrary IO in drivers. Use pure deciders with typed inputs and explicit refusal results.
  A theorem about those deciders applies to an executable only to the extent that the integration
  routes every relevant operation through them. Track that integration separately in 9.
* Preserve existing entry points and their tests. Add opt-in profiles first. Document a migration
  before changing defaults. A missing platform implementation must refuse a restricted profile
  that needs it. Never silently fall back to an unrestricted launch.
* For each group below, create matching `LeanGtk/Spec/<category>/<group>.lean` and
  `LeanGtk/Proofs/<category>/<group>.lean` files. Register each public guarantee as a nullary
  `Prop` and one theorem of that type. Use a plain-language PRIMARY or SECONDARY SPEC comment
  with the relevant existing property ID. Distinguish extensions from the original promise.
  Propose new IDs separately if needed. Keep implementation modules independent of both trees.

## 1. Application capabilities

**Goal.** Given a program, platform and fixed configuration, list the requests that can reach
its host. Deliver a first restricted Hello profile on Linux/X11. Keep any claim about a camera
device or the rest of the process pending until 9.

**1a. Inventory and classification.** Start from [Cmd](../LeanGtk/App/Cmd.lean),
[Commands.Request](../LeanGtk/App/Commands.lean), [HostOutput](../LeanGtk/App/Runtime.lean),
[Windows.Output](../LeanGtk/App/Windows.lean) and [X11.Multi](../LeanGtk/Backend/X11/Multi.lean).
Define a closed capability type and a total classifier with its policy check in `App/Capabilities.lean`.
Use exhaustive matches without a permissive wildcard. Split app effects, tasks, internal
scheduling, display, clipboard read/write, field paste, URI, notifications, dialogs, drag/drop,
announcements and shutdown. Give the platform its own inventory for startup, display setup,
shared memory, fonts, settings, input methods, accessibility, sound and cleanup. Mark unavailable
capabilities explicitly. A field paste has a placeholder command in `Receipt.paste`. Classify
the request itself, including the separate clipboard slot.

**1b. Enforce the profile.** Define a default-deny policy chosen outside application state.
Classify before the first point that can cause a host action. Return a bounded reason for denial,
consume the refused item once and preserve order and ownership of the remaining items. Check
automatic operations and delayed work. Trace startup through `X11.Multi.start` and `step`,
including `Windows.start`, `step`, `resume` and selection submission. Filtering just the final
batch is too late if the backend has already built a wire request. Prove that the permissive
configuration preserves the existing semantics or keep the original path unchanged.

**1c. Prove the first program.** Factor the pure Hello program into a reusable library definition
used by [the executable](../apps/DemoHello.lean) and its theorem. Keep `main` as the driver call.
Use [commands_closed](../LeanGtk/Spec/Security/Activation.lean) and
[multi_display_footprint](../LeanGtk/Spec/Privacy/MultiFootprint.lean). Prove separately that
Hello's own updates emit no commands and that restricted runs cannot submit clipboard operations
even through automatic channels. Give the test program a real button interaction and a rendered
frame. A generic closed command type or `Empty` effect type alone leaves built-ins available.

For this first slice, prove a local preservation lemma for each transition and apply it to
arbitrary finite sequences of those transitions. The proof can ignore where a token came from.
Step 3a will add the event history needed for provenance. As a concrete acceptance trace, start
Hello, render the greeting, accept a button press and release, render the alternate greeting
and close. In a separate fixture with the same policy, request a clipboard read before the
first frame and a field paste after it. Both must be denied while rendering continues.

**Targets** · C-0, C-2, C-5 · `Privacy/Capabilities`.
`profile_handoff_allowed` quantifies over every handoff in a restricted run.
`hello_no_clipboard` rules out submitted reads, claims and paste conversions for the specified profile.
State separately whether incoming selection events can still be received on the display connection.

**Acceptance.** In `Tests/App/Capabilities.lean` cover every constructor, startup, field paste,
a blocked queue followed by retry and a second window. Force a disallowed request and check both
the refusal and the absence of backend work. A real X11 peer on a private display must see normal
Hello frames without any clipboard conversion. Adding a new request constructor must force review.

## 2. Clipboard permissions

**Goal.** A restricted application can read clipboard text only with specific authority. Preserve
the ordinary field paste gesture. Existing [clipboard dispatch](../LeanGtk/App/Clipboard.lean)
treats `.clipboardRead` and `.fieldPaste` as different requests.

**2a. Define three modes.** Deny all reads, allow only field paste, or additionally allow a
one-use application read. Keep the legacy API explicit. In restricted mode deny an uncredentialed
`Cmd.clipboardRead` even when a recent unrelated key press exists. Use a new request path with
a host-issued grant bound to operation, live window generation, clipboard channel, recipient,
serial and deadline. Separate a paste ticket from the grant authorizing an app callback. For
writes bind the approved payload and destination. Keep these fields private to the checking code.

**2b. Implement the state machine.** Reserve a grant for one transfer. Revalidate at handoff,
including after backpressure. Record consumption on first submission. A transport continuation may
finish that transfer without authorizing a second read. Retire on refusal, expiry, close or terminal
reply. Reject duplicates. Check the live field, owner, ticket, composition and current permission
before delivery. Define what happens if permission is revoked while waiting. Clear the slot on all
terminal paths, even when a callback is suppressed. Keep text out of failure messages.

**2c. Follow each adapter.** Start with `Route.native`, `Route.pasted`, `Runtime.receiveInput`,
`Commands.issue`, the window clipboard slot and `X11.Multi.beginSelection` / `finishSelection`.
Then cover `Mac.Loop` and `Win.Loop` installation and planning, embedding and any Wayland
transfer support in the target branch. Verify host refusal where unsupported. Preserve
[field_paste_private and field_paste_once](../LeanGtk/Spec/Security/FieldPaste.lean) and
[field_copy_secret](../LeanGtk/Spec/Security/FieldClipboard.lean). A repeated key may create a
new authorized request under the field's existing rules. It cannot reuse a consumed grant.

The [embedding API](../LeanGtk/App/Embed.lean) accepts an application message for
`clipboardReply`. If a restricted host cannot tie that message to a live grant, require a new
checked input carrying the transfer ID and validated payload or refuse this mode for embedding.

**Targets** · C-1, C-5, B-7, X-6 · `Security/ClipboardPermissions`.
`read_has_grant` identifies the unique matching grant or qualifying field input for every read.
`read_at_most_once` counts handoffs and deliveries per ID. `read_denied_silent` excludes host
reads and callback delivery after denial. Include a separate write payload equality lemma.

**Acceptance.** Extend `Tests/App/FieldClipboard.lean` and `Tests/App/WindowRuntime.lean`.
Exercise synthetic and repeated input, missing grants, changed payload, exact deadline and one
tick later, owner replacement, focus loss, composition, two competing requests, late refusal,
malformed and oversized replies, duplicated completion and revocation. Add a private-display peer
test to `scripts/x11-clipboard.sh` that observes no denied request. Keep the legacy demo passing.

## 3. Authorization history

**Goal.** Every accepted privileged handoff in a covered run has a matching earlier activation
in the same window lifetime. The [current theorem](../LeanGtk/Spec/Correctness/WindowRuntime.lean)
establishes acceptance by a window ledger. [portal_first_byte](../LeanGtk/Spec/Security/PortalDispatch.lean)
assumes a replay equality when deriving mint history.

**3a. Close the history gap.** Read `Windows.Run.host` in [Windows.lean](../LeanGtk/App/Windows.lean).
It preserves the model, declarations, scale, waiting commands and a condition on the clipboard
slot. Those equalities leave routing and activation state unconstrained. Do not induct on this
relation alone. Add a stronger run relation with constructors for the actual host transitions
or prove an equivalent refinement from reachable backend states. Include initialization, input
admission, budget continuation, clock advance, clipboard completion, drops, frame scheduling,
shutdown and owner replacement. Prove projection to the existing run relation where applicable.
List each host update site and its preservation lemma. Disallow arbitrary ledger replacement by
construction and derive the invariant from real calls.

**3b. Establish the invariant.** Index histories by window key and generation. Relate each live
ledger to replay from its initial state, including serial reservations made for other windows.
Track a global fresh serial bound, clock monotonicity, uniqueness of issuance across generations,
and expiry. Reuse [Activation.State](../LeanGtk/App/Activation.lean) and the reservation-aware
history used by portal dispatch. Distinguish validated pointer/key input from platform menu causes.
Prove the base case, preservation by each constructor and the induction over all prefixes.

The relevant history definitions live in different layers. Keep the abstract trace in the app
layer. Prove its relation to [portal replay](../LeanGtk/Backend/Portal/Dispatch.lean) at the
backend layer, so the app never imports a backend. Include the separate menu path covered by
[menu_activation_trace](../LeanGtk/Spec/Security/MenuActivation.lean).

**3c. Connect to emission.** Compose with `window_runtime_authority`, clipboard handoff,
`portal_emit` and `portal_first_byte`. Track the original command, owner, operation and payload
through refusal, queueing, reconnect and retry. Recheck before starting a write at offset zero.
After a partial write, preserve protocol framing and do not start a new operation on expired
authority. State a distinct result for the single-window app loop and platform menu path.
Document any remaining time between the last pure check and an actual native operation.

**Targets** · C-0, C-1 · `Security/ActivationHistory`.
`live_ledger_replay`, `serial_unique_across_windows` and `handoff_has_mint`. The final
implication starts from an observed privileged handoff and produces a witness in the actual
input history without a caller-supplied ledger equality. Its deadline is inclusive.

**Acceptance.** Replay two windows interleaving gestures, close and reopen with the same key,
advance and roll back clock samples, delay a portal reply, retry after expiry and exercise the
menu path. Include a positive trace with a real reservation gap. Show that changing only a
ledger cannot be a legal host transition. A qualifying event establishes the modeled gesture,
leaving physical origin and consent to a particular action as separate questions.

## 4. Password confidentiality

**Goal.** In one explicit application profile, changing a password while keeping the declared
public inputs fixed cannot change what a public observer learns. The app in this step is trusted
to follow its verified program. Protection from an untrusted app needs step 5.

**4a. Define the observer first.** [SecureField](../LeanGtk/Widgets/SecureField.lean) calls
`text.set (Field.singleLine s)`. A binding can make this text the application message, as
[Boundary.lean](Boundary.lean) demonstrates. Keep the standard field available. Build a small
two-window sign-in program with a restricted update function and a separate secret value.
Enumerate every route out of its state. For this model, make the following choices explicit.

| Input or output | Rule to prove |
|---|---|
| Edits, paste data and composition | Secret inputs may differ. Related runs have the same public edit shape, selection geometry, success class and visible grapheme counts at every step. Justify each assumption or fix the behavior. |
| Public context | Same public events, input schedule, focus, dimensions, labels, fonts and initial public state. Distinguish trusted input delivery from an untrusted input method. |
| Visible output | Compare frames across all windows, titles, pointer, default and configured accessibility, focus, errors and diagnostics. Include partial redraws and changes to other controls. |
| External operations | Compare order, presence and public payloads of clipboard, drag, URI, notifications, files, app effects, sound and other enabled channels. Prove unused channels absent. |
| Authorized release | Allow only an explicit authentication result at the declared point. Compare runs with equal released results thereafter. State whether length and number of edits are public. |

Include application messages, retained state, undo history and trace fields in the data-flow
audit. A field reaching an untrusted host counts as observable even if the UI never draws it.
Use a trusted internal projection only with a proof that the public interface cannot access the
omitted fields. Compare termination, refusal and trace length. Explain excluded physical timing,
memory inspection and the OS input pipeline in the report.

**4b. Build a relational invariant.** Relate two states with identical public projections and
possibly different secrets. Prove initialization, then preservation and equal public output at
each actual edit, update, frame, retry, completion and close. Use
[secret_fields and secret_values](../LeanGtk/Spec/Security/SecretFields.lean) for the field subcase.
Check equal-grapheme strings with different byte lengths near a limit. If errors diverge, fix
the public behavior or disclose a narrower claim. Do not assume equality of outputs in the
input relation. Show nontrivial related inputs exist.

**4c. Compose over entire runs.** Prove equality of every finite public trace for the concrete
program. Lift to other apps only under independently provable contracts on their updates, views,
subscriptions and effects. Clear reachable secret state and undo history at logout. Treat actual
heap erasure as a separate runtime concern.

**Targets** · X-6, C-5 · `Privacy/SecretTrace`.
`login_public_step` and `login_public_trace` for the chosen observer, with a separate negative
fixture whose secondary window mirrors the secret.

**Acceptance.** Add `Tests/App/SecretTrace.lean`. Run pairs with ASCII and combining marks,
paste, undo, cancellation, rejected input, focus changes, stale replies, diagnostics and window
replacement. The observer must detect deliberate leaks via a title, error, scheduled action and
app effect. For the positive case, test two distinct edits that the program actually processes.

## 5. Trusted authentication

**Goal.** The application asks a trusted service to authenticate a user and receives a scoped
outcome. The claim covers credentials entered in that service's prompt. A malicious application
can still draw its own imitation prompt.

**5a. Specify the boundary.** Pick a supported platform service with a trusted input path and
document its guarantees before adding the adapter. Separate the service, display compositor,
app process and toolkit in a data-flow diagram. Require isolation from global input observation,
clipboard reads, screen capture, input methods and accessibility paths that could bypass the
service. Do not advertise isolation on a shared X11 session without evidence. On unsupported
systems return a typed unavailable result. Never fall back to an in-process password widget.

**5b. Model the protocol first.** Define a finite state machine in a proposed
`App/Authentication.lean` with idle, outstanding, completed, cancelled and expired states.
Bind requests to the intended service, application, purpose, live owner, unique request ID and
deadline. Accept one authenticated reply for an outstanding request. Expose only the agreed
outcomes, such as success, refusal, cancellation and unavailability. Keep service handles,
credential bytes, raw input and verbose native errors out of app messages. Reject unsolicited
replies, origin mismatches, replay, duplicate completions and obsolete owners. Reuse platform
authentication mechanisms. Do not build a new credential verifier in the toolkit.

**5c. Integrate one supported service.** In the backend, validate the native response and map it
to the pure protocol. Limit the driver to transport and the smallest required platform calls.
Prove a trace projection showing that equal approved outcomes and public schedules yield equal
app observations for different credential inputs. Document the assumption that the service
and OS isolate the prompt. Test with a separate controlled service and disposable test identity.
Keep a mock-only milestone explicitly labeled until a real service passes.

**Targets** · C-1, C-5, X-6 extensions · `Security/AuthSession` and `Privacy/AuthObservation`.
`auth_reply_once`, `auth_owner_live`, `auth_result_only`. The last target includes other app
inputs during a prompt, beyond the type of its reply.

**Acceptance.** Test cancellation on window close, timeout, lost service, reordering, repeated
prompt attempts, origin mismatch and bad replies. Verify an independent successful interaction.
Use a synthetic canary in the isolated fixture and check all public callbacks and logs for it.
Treat this test as supporting evidence alongside the proof and platform isolation review.

## 6. Frames and input

**Goal.** Show which published tree was used for every hit test and which observations justify
a secure press. Keep toolkit publication, backend submission and physical display distinct.

**6a. Track the last publication.** Use the run relation from 3a. Associate each window lifetime
with its last successfully installed tree, layout, scale and lifecycle session. Use a logical
frame number unless the running code needs it. Locate every write to `Route.State.root` and
every change to the secure gate. Begin with [Route.present and Route.close](../LeanGtk/App/Route.lean),
[Runtime.publish](../LeanGtk/App/Runtime.lean) and the
[window frame results](../LeanGtk/Spec/Correctness/WindowRuntime.lean).
Prove non-publication transitions preserve the routing tree or explicitly invalidate it on
closure. A failed render cannot silently install a prospective tree. Include retries, scrolling,
animation, scale rollback, retained local state and incremental input.

**6b. Relate input to publication.** Specialize [hit_geometry and hit_topmost](../LeanGtk/Spec/Security/HitTesting.lean)
to the witnessed tree for fresh hit tests. For pointer grabs prove continuity or cancellation
of the original recipient. A captured pointer can legitimately leave the original bounds.
Include focus repair and modal transitions. Distinguish tree visibility from physical occlusion
by the compositor. If backend acknowledgments exist, state exactly what they acknowledge.

**6c. Derive secure dwell.** Use the actual `SecureAction.observe` and `permit` configuration in
[Host](../LeanGtk/App/Host.lean). Define the expected samples from input, lifecycle and publication
events independently of the stored gate. Prove the gate equals a replay over those observations,
including resets. Apply [secure_press](../LeanGtk/Spec/Security/SecureActions.lean) to obtain
the uninterrupted suffix. Show that coalescing and the fast input path preserve all required
samples or force ordinary routing.

**Targets** · H-1, H-8, H-9 · `Security/PresentedInput`.
`route_last_publication`, `gate_from_presentations`, `secure_press_reachable`.

**Acceptance.** Extend `Tests/Event/SecureAction.lean`, `Tests/App/Route.lean`, `Tests/App/Frames.lean` and
`Tests/App/WindowRuntime.lean`. Cover a tree replacement under a stationary pointer, later
overlay, disappearing target, same key with a new lifetime, held grab, delayed frame, failed
redraw and two windows. Test just before and at the dwell threshold. Record any case in which
toolkit publication and display acknowledgment disagree.

## 7. Resource bounds

**Goal.** State bounds with a quantity, unit, limiting parameter and failure behavior. The
number of messages in a queue gives no bound on an arbitrary app message's heap size.

**7a. Inventory and prove one queue.** Make a table of every persistent buffer, queue, tree,
cache and recursive traversal. Include ownership, admission site, removal, pending suffix,
retention after failure and existing result. Start with `X11.Multi.State.enqueue`, which checks
the cost of pending input against `Limits.eventQueue`. Prove the invariant across start, normal
steps, input expansion, replacement and shutdown. Then account separately for pending display
actions, output bytes, partial writes, shared memory, the window command backlog, task and effect
lists and the activation ledger. A time window alone need not bound the number of gestures.
Use the existing [queue proofs](../LeanGtk/Spec/Stability/Queues.lean) where applicable.

**7b. Close gaps one at a time.** For a missing cap, propose a limit in
[Limits](../LeanGtk/Core/Limits.lean) with a stated unit. Check before costly allocation or
retention, return a typed error or apply backpressure, and prove ordering and progress of retries.
Avoid an unbounded retry list outside the bounded queue. State explicit bounds on the number
and size of commands an app can return or constrain the restricted profile. Cover total retained
space across simultaneous windows, including shared objects, with an explicit accounting rule.

**7c. Depth and work.** Prove that accepted trees respect `treeDepth` at construction,
reconciliation, layout, painting and hit testing. Check rejection paths on over-deep input before
descent. Bound other non-tail recursion by its own measure. Make payload loops tail recursive or
iterative and prove any fuel adequate. For hit testing and parsers, follow the counted reference
pattern in [Inflate](../LeanGtk/Spec/Stability/Inflate.lean). Prove equality of results and a
bound on counted operations for success and failure. Keep the known mixed-key reconciliation
case explicit. A general linear claim requires changing the reuse algorithm or its input domain.

**Targets** · S-4, S-6, S-7, V-9 · `Stability/WindowBounds`, `Stability/TreeDepth`,
`Stability/HitWork`. First deliver `multi_pending_input_bounded`, then
`window_backlog_bounded`, `accepted_tree_depth` and `hit_work_bound`. Distinguish logical
depth from physical stack consumption and byte models from resident memory measurements.

**Acceptance.** Test at limit minus one, exact limit and limit plus one with small valid
configurations. Exercise a stalled peer, rapid repeated events at the same clock, repeated
close/reopen, partial drains and wide or deep trees. Run `Tests/Core/Stress.lean` via the
gate's 1 MiB stack probe and `scripts/mem-test.sh` where supported. Publish a coverage table
showing any remaining unbounded component before updating S-4, S-6 or S-7.

## 8. Protocol readers

**Goal.** Close the reader gaps identified in B-1, B-6 and B-7. Track a row per entry point,
including which decoder actually handles the bytes in production.

| Slice | Implementation under `LeanGtk/Backend/` | First proof and corresponding tests |
|---|---|---|
| 8a | `X11/RandR.lean`, `X11/XSettings.lean` | Check expected reply, lengths, count and padding before use. Prove no unchecked suffix escapes. Extend `Tests/X11/RandR.lean`, `XSettings.lean` and `fuzz x11ext`. |
| 8b | `Wayland/XkbKeymap.lean`, `Wayland/Seat.lean` | Relate announced and available keymap bytes. Validate target object, event kind, arguments, focus and capabilities before delivery from `State.receive`. Extend `Tests/Wayland/XkbKeymap.lean`, `Seat.lean` and `fuzz wayland`. |
| 8c | `IBus/Wire.lean`, `IBus/Adapter.lean` | After D-Bus decoding, prove `Text.decode` validates the text structure and ranges used downstream. Reject unsupported shapes before commit. Extend `Tests/IBus/Wire.lean`, `Adapter.lean` and `fuzz desktop`. |
| 8d | `Mac/Pasteboard.lean`, `Mac/Service.lean`, `Mac/Ax.lean` | Prove framing, bounded payload and matching request or target. Bound pasteboard completion, refusal and timeout behavior separately. Extend `Tests/Mac/Transfers.lean`, `Ax.lean` and the relevant fuzz targets. |

**Method for each slice.** Write the expected format, accepted extensions, units and failure
behavior independently of the implementation. Prove cursor advancement and bounds for successful
incremental reads, exact consumption for fixed complete records, and a precise need-more result
for partial inputs where supported. Bound lengths before allocation, including count products,
offsets and conversions to native sizes. For already decoded values use structural bounds.
Trace input from native acquisition to dispatch. Show that rejection cannot emit an accepted event
or publish partially initialized state. Prove termination of repeated transfers under explicit
clock and host assumptions. Add bounds on work with the approach in 7c.

**Targets** · `Stability/X11SettingsReaders`, `Stability/WaylandInputReaders`,
`Stability/IBusText`, `Stability/MacTransferReaders`. Start with `randr_reply_consumed`,
`seat_event_checked`, `ibus_text_bounded` and `mac_pasteboard_bounded`. Add separate caller
lemmas where a parser guarantee depends on prior framing or subsequent validation.

**Acceptance.** For each reader, retain a valid fixture and malformed variants covering truncation
at every boundary of a small record, oversized lengths, unknown tags, invalid units or encoding,
trailing bytes and stale targets where applicable. Keep seeds and minimized regressions under
the [fuzzing conventions](../docs/fuzzing.md). Run the corresponding gate campaigns. A fuzz
success alone leaves the proof obligation open.

## 9. Native boundary

**Goal.** Reduce trusted code and expose every remaining assumption between a pure handoff
and the platform. Deliver one enforceable Linux profile first. Record independent evidence
for each target OS and backend.

**9a. Audit the path.** Join [the shim inventory](../docs/shims.md), `scripts/envscan.lean`,
[driver startup](../LeanGtk/Driver/Run.lean), grant configuration, linked symbols and the
actual demo entry point. For each call list the caller, allowed arguments, native operation,
resource owner, error path and cleanup. Include initialization, environment, descriptors
inherited or received later, shared memory, sockets, broker services and child processes.
Identify all privileged handlers supplied by the application. A call allowlist alone leaves the
values passed to a permitted function unchecked.

**9b. Move policy into Lean.** Start with a single resource acquisition path from the inventory.
Introduce a typed, validated request and prove that the pure plan can name only permitted
resources and modes. Pass the smallest representation needed to the shim. Keep pointer lifetime,
OS handles and syscall error translation in the shim. Verify bounds on native size conversions
and cleanup on failure. Add a negative fixture for an unapproved caller and another for a
disallowed argument to an otherwise approved operation. Extend `scripts/test-hygiene.sh` and
the affected `Tests/Backend/` fixture. Update the shim inventory and sanitizer coverage.

**9c. Enforce a deployment profile.** For the Hello artifact from 1, choose a supported OS
sandbox, state the threat model and pin the executable, launcher, dependencies, configuration
and policy identities in the release evidence. Apply restrictions before any app-controlled
code runs. Permit the required display and startup resources. Deny direct device access,
unapproved handles, camera brokers, unauthorized process launch and other delegated acquisition
paths in scope. A rejected sandbox setup must abort the restricted launch. Review the residual
powers of the display connection. Explicitly distinguish opening a camera from receiving a
picture supplied by another party.

**Targets** · S-1, C-0, C-5 · `Security/NativeRequests`.
`native_plan_permitted` covers the pure decision. Separately record checked call edges, manual
review of native code and OS enforcement. Restrict the public camera claim to the exact
configuration for which all required mechanisms are present. Otherwise keep it unknown.

**Acceptance.** Use isolated test resources, a fake device and mock broker. Exercise startup,
a permitted render, denied requests, inherited handle cleanup, a failed policy load, an
interrupted call and normal exit. Include a positive control showing that the mock would have
observed an allowed request. Run `scripts/sanitize.sh` and the platform jobs on the matching
systems. Record what was skipped. Reject a report that substitutes another executable or policy.

## 10. Public reports

**Goal.** Answer a reader's question about a particular build in one sentence, then give a link
to the exact evidence and a clear exception. Keep the [review snapshot](README.md) as historical
context. Never use its totals as a live input.

**10a. Define a reviewed claim registry.** Use a small versioned data file under `docs/` keyed
by stable claim ID. Each entry names the application, revision, profile, platform and backend,
the observer or operation, permitted differences, exclusions, dependencies, property IDs,
qualified theorem names, checked suites and required native evidence. Keep separate fields
for Lean proof, static checks, tests, manual review and deployment enforcement. Give unavailable
evidence an explicit unknown status. Keep user-facing text reviewed by a human.

**10b. Generate from checked inputs.** Use a standard-library Python script under `scripts/`
with deterministic ordering and a `--check` mode. Join the registry to the elaborated pairs in
`scripts/specgraph.lean`, the primary descriptions in `specs.csv`, the current property map,
the capability inventory and per-build results. Include secondary specs. Resolve qualified
names and source locations. Reject ambiguous names, mismatched source revisions, changed
propositions awaiting review, stale policies, missing checks and unsupported platforms. Bind
release claims to artifact identity. Avoid treating a matching theorem name as sufficient
evidence of the wording. Require review of changed definitions and assumptions.

**10c. Publish a plain-language page and a machine-readable report.** Start with cases covering
all evidence levels. For example, the following are appropriate for the baseline.

| Question | Short answer | Evidence and exception |
|---|---|---|
| Can Copy put this password on the clipboard? | The built-in password field suppresses Copy and Cut. | `field_copy_secret` and `secret_copy`. An app that knows the text can request a separate write. |
| Can this encoder request recording? | The PulseAudio encoder excludes recording requests. | `pulse_closed_commands`. Other APIs and processes remain outside the theorem. |
| Can this executable access my camera? | Unknown for an unrestricted build. | No device exclusion follows from the command list. Step 9 supplies the deployment evidence for a narrower answer. |

**Targets** · S-2, C-0, C-5 and the relevant per-claim IDs. Deliver a checked schema, generator,
fixtures and CI check. This step checks traceability. It introduces no theorem certifying English
prose. Do not turn a partial property into an unqualified green claim.

**Acceptance.** Generate twice with byte-identical results. Delete a proof reference, change
a platform, supply a stale result, omit a denial test and change a dependency in separate
fixtures. The check must reject each inflated claim and preserve valid narrower ones. Check
that an unsupported build renders unknown, all evidence links resolve and no report contains
raw secrets, host paths from test machines or live session contents.

## Integration and release checklist

Run the following from the repository root. Use a separate worktree for independent builds.
While developing, check changed files against current imports. Once integrated, run the full
gate. Follow the repository's shared registry ownership rules.

```sh
lake build
lake build tests Tests
lake env lean review/Boundary.lean
python3 -I scripts/make_specs_csv.py
scripts/check-specs.sh
python3 -I scripts/check-property-map.py
scripts/check-api.sh
python3 -I scripts/gen-api-docs.py --check
scripts/gate.sh
```

* Update umbrella imports, test registration and the reviewed API additions before running
  the checks. Review generated diffs, including `specs.csv`. Regenerate API pages if needed.
  Keep the historical examples tied to the old API or replace them with explicit compatibility
  cases if an approved migration changes a premise.
* For protocol changes run the relevant fuzz and private-display fixtures. Use
  `scripts/with-xvfb.sh` and `scripts/with-pulse.sh` for live tests. For native changes run
  sanitizers and platform CI. Include a supported-path test and a denied-path test for every
  security decision. Do not use real credentials or personal devices.
* Update [safety.md](../docs/safety.md), [property-map.md](../docs/property-map.md) and
  the report together. A property stays partial while any applicable path lacks its promised
  evidence. Keep intentionally narrower profiles separate from toolkit-wide verdicts.
* Record passing checks, missing platforms, new trust assumptions, remaining counterexamples
  and follow-up tasks in each implementation PR. Close a row only when its targets,
  negative fixtures and positive run are reproducible at the named revision.
