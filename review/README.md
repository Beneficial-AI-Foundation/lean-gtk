# What can a LeanGtk user rely on?

**The strongest assurances attach to particular operations.** The supplied password field hides characters on specific output paths. The PulseAudio encoder cannot request a recording stream. Neither fact gives every application built with LeanGtk a privacy policy.

[Search the 1,210 registered theorems](theorems.html) · [Check five boundary examples in Lean](Boundary.lean) · [See the project's 117 design goals](../docs/property-map.md)

Review snapshot of the working tree based on `2f1eb65`, including the three pending Wayland key-repeat specifications. The counts describe this snapshot. The table includes the primary and secondary spec pairs, excluding unregistered helper lemmas. Search by theorem, topic or path. Each row gives the project's description and the Lean declaration. Interpret the description in light of its hypotheses and the definitions it calls.

## Claims for a general audience

| Claim | Verdict | What the evidence supports |
|---|---|---|
| “This program can't access my webcam.” | Unsupported for an executable | No built-in camera command appears in [Cmd](../LeanGtk/App/Cmd.lean#L152). A source search also found no obvious camera API in the toolkit, C shims or demos. A host can implement its own operations and perform independent IO. There is no camera access policy in the proved model. |
| “This program can't steal my password.” | False as a guarantee for all apps | The application supplies the binding, can receive the edited text and can use it in another output. Even a pure view could display that text in an ordinary label. |
| “The password field hides the characters from its display, default accessibility tree and debug description.” | Proved with conditions | With public inputs fixed, any two passwords with the same grapheme count give identical observations, including failures. A grapheme is the toolkit's unit for a visible character. Length can leak. |
| “Copy and cut in this password field won't put the password on the clipboard.” | Proved for field handling | The editor helpers and router exclude writes. Application commands are separate. Paste is possible. |
| “The app can read the clipboard only when I paste.” | False at the command interface | A field requests paste on a paste key. An app can separately request clipboard text without an activation token. The host may refuse. |
| “This audio encoder can't ask PulseAudio to record.” | Proved | The control command bytes exclude opcode 5. The proof covers successful packet encodings. It gives no assurance about other code or devices. |
| “The toolkit's built-in chooser only asks to list files and returns a confirmed selection.” | Proved in the chooser model | A matching confirmation and candidate are required. The host decides how to honor a path. |
| “A drawing cannot overwrite pixels beyond its clip.” | Proved in the renderer | Every surface pixel outside the clip is unchanged. The app chooses the drawing and clip, and the display server controls presentation. |

## How much is covered?

| Spec directory | Primary | Secondary | Total |
|---|---:|---:|---:|
| Correctness | 830 | 99 | 929 |
| Stability | 154 | 20 | 174 |
| Security | 69 | 8 | 77 |
| Privacy | 29 | 1 | 30 |
| **Total** | **1,082** | **128** | **1,210** |

The [property map](../docs/property-map.md) separately rates **90 proved, 19 partial, 7 tested or enforced by checks, and 1 deferred**. These are the project's judgments. The map checker verifies coverage and names. It cannot judge whether theorem statements justify the wording. One goal can depend on dozens of proofs. One theorem can support several goals. No security percentage follows from either count.

| Design area | Proved | Partial | Checks or tests only | Deferred |
|---|---:|---:|---:|---:|
| Structural integrity | 0 | 2 | 4 | 1 |
| Geometry | 3 | 2 | 0 | 0 |
| Rendering | 12 | 0 | 0 | 0 |
| Text | 8 | 1 | 0 | 0 |
| Layout | 12 | 2 | 0 | 0 |
| Input and gestures | 8 | 2 | 0 | 0 |
| Views and runtime | 10 | 1 | 0 | 0 |
| Animation | 7 | 1 | 0 | 0 |
| Accessibility | 8 | 0 | 0 | 0 |
| Backends | 5 | 3 | 1 | 0 |
| Capabilities and information flow | 2 | 4 | 0 | 0 |
| Optimization | 5 | 1 | 1 | 0 |
| Sound | 10 | 0 | 1 | 0 |

Of the six capability goals, C-2 (closed built-in commands) and C-4 (completed drops) are rated proved. C-0 (allowed effects), C-1 (user action), C-3 (file grants) and C-5 (other output leaving the process) are partial. These four gaps matter more to a privacy claim than the overall count.

## Selected theorems and their limits

Names below omit `LeanGtk.Proofs.`. Each link opens the corresponding specification module.

| Theorems | Safety guarantee | What remains open |
|---|---|---|
| [secret_values, secret_fields, secret_copy](../LeanGtk/Spec/Security/SecretFields.lean) | Masked retained text, equal observations at equal grapheme count, no copy or cut command on a secret editor | The observer omits handlers, history, app state, other controls, timing and memory. The public label must stay fixed. |
| [field_copy_secret, field_copy_gate](../LeanGtk/Spec/Security/FieldClipboard.lean) | A focused concealed field's router can request only reads. Ordinary field writes go through activation checks. | A program can issue an independent write with an accepted token. |
| [field_paste_private, field_paste_once, field_paste_stale](../LeanGtk/Spec/Security/FieldPaste.lean) | Paste key and live field required for a field read. Matching ticket, owner, composition and size checks govern insertion. Stale tickets do nothing. | No guarantee of a host reply. Changed text can reach the program. |
| [activation_mint, activation_gate, activation_trace](../LeanGtk/Spec/Security/Activation.lean) | Synthetic events mint nothing. A guarded dispatch against a replayed ledger requires an earlier qualifying event within the inclusive deadline. | “Genuine” is a predicate on event data. It cannot establish physical origin or consent to a particular destination. |
| [commands_closed](../LeanGtk/Spec/Security/Activation.lean), [commands_channels, commands_tasks](../LeanGtk/Spec/Correctness/Commands.lean) | App effects originate in app commands. Deferred and forwarded effects preserve order. Stale scoped tasks cannot deliver. Simple app initialization and updates return empty command lists. | Automatic field behavior and the driver's IO remain. An effect interpreter defines what an app request does. |
| [host_footprint, host_authority, display_footprint](../LeanGtk/Spec/Privacy/Footprint.lean) | Native steps produce no wire bytes. Task and effect arrays follow receipts. Privileged receipts require ledger acceptance. Empty effect types exclude app effects in display batches. | Allowed channels can carry sensitive content. The outer record equality alone says little about its contents. |
| [multi_display_footprint, window_runtime_footprint](../LeanGtk/Spec/Privacy/MultiFootprint.lean) | X11 batches preserve owners. Turn outputs are tied to processed messages, waiting commands, field operations and frames. | The first theorem enumerates fields for arbitrary batches. The second concerns actual runtime transitions. Neither constrains all native calls. |
| [window_runtime_authority, window_runtime_run, window_runtime_budget, window_runtime_kept](../LeanGtk/Spec/Correctness/WindowRuntime.lean) | Checks the issuing window's ledger, relates runs to message processing and bounds work in messages per turn while retaining pending work. | A message budget gives no bound on arbitrary update cost. A run theorem about processing order does not establish ledger history. |
| [portal_first_byte](../LeanGtk/Spec/Security/PortalDispatch.lean) | A successful first-byte check needs a live owner and prepared request. Mint history follows given a replay equality. | Prove that equality for reachable states and connect the check to the actual write. |
| [chooser_grant](../LeanGtk/Spec/Security/Grants.lean), [xdnd_completed](../LeanGtk/Spec/Security/Xdnd.lean) | Confirmation matches the current ticket and path. X11 delivery traces back to a started transfer. | A path does not identify an immutable file. X11 messages alone cannot establish who initiated the drop. |
| [pulse_closed_commands, pulse_create_plain_playback](../LeanGtk/Spec/Privacy/AudioFootprint.lean) | Eight possible control codes. Audio frames use a separate channel. Creation requests specify playback. | No claim about unrelated audio APIs, the server's behavior or information encoded in playback data. |
| [render_eq_denote, render_outside_clip](../LeanGtk/Spec/Correctness/Render.lean), [parallel_sequential, parallel_spans](../LeanGtk/Spec/Correctness/Parallel.lean) | Pixel agreement with a reference and clipping. Parallel results agree with the specified sequential paths under their respective hypotheses. | Agreement with a reference leaves room for errors in the reference or the presentation path. |
| [layout_containment](../LeanGtk/Spec/Correctness/LayoutCore.lean), [hit_geometry, hit_topmost](../LeanGtk/Spec/Security/HitTesting.lean), [secure_press](../LeanGtk/Spec/Security/SecureActions.lean) | Containment or reported overflow, visible hit geometry, and a qualifying suffix of samples spanning the required delay. | Need a run invariant tying sampled targets to what stayed on screen. Overflow can occur. |
| [control_names](../LeanGtk/Spec/Correctness/ControlAudit.lean), [theme_contrast](../LeanGtk/Spec/Correctness/Contrast.lean), [focus_cycle](../LeanGtk/Spec/Correctness/Focus.lean) | Nonblank interactive names, contrast for declared theme pairs and cyclic tab order within a scope. | A generic name can be unhelpful. Custom colors and actual assistive technology need separate evaluation. |
| [wayland_frame_progress](../LeanGtk/Spec/Stability/WaylandFrame.lean), [inflate_work_bounded](../LeanGtk/Spec/Stability/Inflate.lean), [wav_decode_work_bounded](../LeanGtk/Spec/Stability/Wav.lean) | Framing progress and explicit bounds on counted operations of equivalent decoders. | No universal parser, wall-clock, stack or process-memory bound. |

## Three places where the wording matters

### 1. A hidden password can still be an application message

[SecureField](../LeanGtk/Widgets/SecureField.lean#L18) builds two separate paths. Its public node text is a bullet mask. Its editor initializer reads the original text, and its change handler calls `text.set (Field.singleLine s)`. The checked example in [Boundary.lean](Boundary.lean) instantiates the setter with the identity function. The resulting message is the single-line edit itself. There is no need for an implementation bug for the application to learn it.

The [observer](../LeanGtk/Widgets/SecureField.lean#L43) compares layout and painting results, the default accessibility tree and a specific debug string. This is a useful two-execution confidentiality theorem. For example, switching between two four-grapheme strings with the same public inputs cannot change these observations. Changing a public label based on the password, displaying a second widget, or observing a sequence of typing times falls outside that comparison. A raw string in the model also has no proved erasure deadline.

**Consequence for product design.** If the app is permitted to read the password, the defensible stronger claim is about where the password can go. If the app itself is untrusted, move credential entry and verification to a trusted component outside its control. Give the app an opaque, scoped result. Isolate raw keyboard events, clipboard data, accessibility, previews and diagnostics as well. A masked widget in a hostile app cannot establish that the user is interacting with a genuine sign-in prompt.

### 2. A gesture is different from permission for a specific action

[Activation.genuine](../LeanGtk/App/Activation.lean#L34) checks the synthetic flag and event kind. A non-repeat key down or pointer down/up can qualify. The ledger checks the serial and time, including equality at the deadline. The [command gate](../LeanGtk/App/Cmd.lean#L201) has no field linking that event to the intended text, URI or operation. The same accepted token passes the clipboard-write gate for any text in the same state. This says nothing about subsequent native success. Clipboard reads and application effects take paths without this token check.

The strongest history theorem here starts with a replay of a supplied trace. The window theorem instead looks up the owner's ledger at a turn. [Windows](../LeanGtk/App/Windows.lean#L232) reserves serials across windows. The theorem's acceptance predicate alone does not prove the global uniqueness and provenance of every reachable record. Establish a run invariant covering initialization, reservation, time, admission, retries, close/reopen and delayed delivery. Include menu activation on platforms that issue it. Then prove a driver handoff property against that invariant. A physical user’s intent still needs a trusted event source and an explicit confirmation design.

### 3. A closed output type can carry arbitrary data

The display record is reconstructed from its fields. This is valuable when adding a new field would require updating the proof. With an empty effect type, the absence of app effects is substantive. But [Cmd](../LeanGtk/App/Cmd.lean#L152) still includes clipboard, URI, notification and other built-ins, and pixels and titles can carry information. [Driver.run](../LeanGtk/Driver/Run.lean#L80) can accept an application-specific IO handler. A native entry point may also do work before the driver starts. No theorem about the return type of a pure function alone can exclude those actions.

The [capability guard](../docs/safety.md#reproducing-the-capability-guard) adds evidence for specific driver modules and shipped roots. Its scan of allowed calls does not verify all arguments or native implementations. A camera device, a broker request, a previously opened handle or a cooperating helper need not have “camera” in a Lean symbol name. The stronger claim needs a named binary, platform, permissions and trust assumptions. Camera hardware access and receipt of camera images from another program also require different policies.

## Improvements in priority order

| Priority | Change | Success criterion |
|---|---|---|
| 1 | Offer a restricted profile for one concrete demo. Start with `Empty`, a list of permitted built-ins and a fixed driver configuration. Audit startup and callbacks. | For every reachable run of that executable's model, all external requests belong to its declared allowlist. Include field-generated traffic, retries and error paths. Add a negative fixture for every denied channel. |
| 2 | Complete the history proofs for C-1, H-1 and H-8. | Each guarded handoff has a matching live owner and input within the deadline. Each hit and dwell sample refers to the last published tree until replacement or closure. Document the separate assumption connecting publication to physical visibility. |
| 3 | Add a privacy profile for clipboard and authentication. Require a specific grant for app clipboard reads, bind sensitive actions to a payload and destination, and consume grants if promising one use. | Compare whole public traces for two secret inputs, including errors, output order, other widgets, accessibility and effects. Specify allowed differences such as length or authentication result. Route authentication through a trusted service when the app must never learn the secret. |
| 4 | Enforce camera restrictions at deployment and connect them to the reviewed build. | Deny direct device access, inherited handles and broker or helper paths under stated OS assumptions. Exercise denials in integration tests. Publish the binary identity and policy beside any badge. Treat tests as evidence about that configuration. |
| 5 | Close resource and parser gaps. | Bound recursion depth (S-4), remaining queues and per-stage work (S-6/7). Extend reader coverage to the missing Wayland input, X11 settings and macOS transfer paths (B-1/6/7). Tie counted costs to explicit operations and limits. |
| 6 | Keep evidence legible as the code changes. | Generate a per-platform claim list with exact observers, preconditions, native dependencies and one counterexample to each broader interpretation. Run the boundary cases in CI if adopted. |

**Which goals need a change of design?** The [property map's gap analysis](../docs/property-map.md#deferred-and-partly-proved) identifies claims that fail as written. A 512-chord cap can prevent the requested curve tolerance. Mixed keyed and unkeyed reconciliation can reuse one old child twice, defeating a general linear bound. The two runtimes can order simultaneous delayed and periodic work differently. Tighten the accepted inputs, publish conditional bounds or change the algorithms before trying to prove the stronger statements. Similarly, a process allowed arbitrary IO cannot simultaneously promise unconditional camera exclusion. Assumptions about Lean, compilation, native code, device behavior and the OS should be explicit even after extending verification.

## Evidence and reproduction

The [CSV export](theorems.csv) and [offline table](theorems.html) have the same 1,210 unique names as the elaborated spec graph. The primary subset matches [specs.csv](../specs.csv). The environment scan counts 4,531 theorem declarations in proof modules, including auxiliary declarations. Counting those as independent safety promises would inflate the result.

I checked the complete registry mechanically and read selected statements and implementations in depth, especially the privacy and authority paths. The other design verdicts follow the repository's map. I did not independently validate every specification's intended meaning, audit native binaries, run the full runtime test suite or test physical devices.

From the repository root, with the pinned toolchain and current executable targets built, the review uses

```sh
lake build LeanGtk
scripts/check-specs.sh
python3 scripts/check-property-map.py
scripts/check-hygiene.sh
lake env lean review/Boundary.lean
```

The build, property map check, hygiene scan and standalone Lean file all passed. The spec checker found 1,210 pairs and zero errors. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The standalone examples are outside the library and the registry. They add no runtime behavior. The new corollary explicitly rules out the record-stream opcode at the command position of a successfully encoded control frame. Its interpretation relies on the protocol meaning of opcode 5.
