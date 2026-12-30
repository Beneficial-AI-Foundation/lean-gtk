# Audit of sections 1, 2, 3, 7, 8 and 9

Row 10.audit.done, made on 2026-12-30 on commit 7c2acf9d by a worker who wrote none of the proofs. It compares
[PLAN.md](PLAN.md) with the statements, the code, the tests and the documents.

**Result.** No requirement was found to be false in a run that can happen, and no demand is unmet. Section 7 is signed
off with words that say more than its theorems. Sections 1 and 9 have checks that do not notice an important change.
Two limits of section 9 and one of section 7 are missing in the documents that a user reads. Sections 2, 3 and 8 are in order,
apart from stale documents.

## Serious findings

1. **The bound on the depth of a view does not cover most ways to start a program.** The exit table of section 7 says
   "Proved, for every reachable run". `accepted_tree_depth`, `accepted_tree_depth_hosts` and `hit_work_reachable`
   cover ordinary windows, the embedding, tests without a display, and X11 starts that need no grant for each
   clipboard transfer. They do not cover the **default restricted launch** on X11, nor the loops of Wayland,
   Windows and macOS. Their descriptions say "ordinary or restricted" and "both X11 hosts". The property map says
   "in every run". For the missing starts it is proved that the number of nodes on the screen is bounded
   (`kept_screen_bounded`), but not the depth, nor the bound on hit-test steps that depends on it. I know of no run that breaks the
   bound: a view that is too deep is refused before it is laid out.
   *Repair:* one more statement over `KeptWindows` and `NativeWindow`, as `kept_screen_bounded` has it. Until then
   correct the exit table, the descriptions, row S-4 of `docs/property-map.md` and row 7c of `docs/resource-bounds.md`.
   **Repaired** in 3d2efa8c (`kept_tree_depth`, `kept_hit_work`, `headless_windows_kept`, `tree_hit_work`).

2. **Nothing notices if the restricted Hello is no longer restricted.** I changed `apps/RestrictedHello.lean` to start
   the program with the ordinary `App.run`. The build, the coverage script, the check of the claims' form, the
   source scan, the scan of the program and both X11 clipboard tests passed. The reason is that Hello never uses the clipboard, so
   the test sees the same with and without a restriction. The claim `hello.clipboard` is about this program. The file is
   correct today. *Repair:* put the launch line under the digests of `scripts/test-capability-coverage.py`, or state in Lean
   that `main` is the restricted launch.
   **Repaired** in 10.fix.guards, in both ways. `main_restricted` and `main_x11` are theorems in `apps/RestrictedHello.lean`
   itself, so the program does not compile if `main` starts Hello in another way. `main_sealed` does the same for
   `apps/SealedHello.lean`. The launch lines and `App.runRestricted` and `App.runSealed` have a digest with controls in
   `scripts/test-capability-coverage.py`. The change that I had planted now stops the build and the script. The sign-in
   program has no executable yet, so it has no launch line.

3. **Two rules of the sandbox can be removed and every behaviour test passes.** Landlock is the second wall behind the
   filter for system calls. I removed its rules for abstract sockets and signals (`scopes`), and then those for TCP
   (`network`). Both times `test-sealed-hello.sh` passed 75 of 75 and `test-restricted.sh` 237 of 237 (without its
   part `mutations`). The first wall still refuses these calls, so nothing opened. For `scopes` I checked that the
   digest in `docs/restricted-policy.json` asks for a review; no test says what is wrong. `docs/restricted-linux.md` says "Landlock refuses abstract
   sockets again" and that it refuses signals again, and does not say that this is untested in the finished program.
   *Repair:* two more mutations with a launcher whose first filter permits these calls, or a sentence in the document.
   **Repaired** in 10.fix.guards. The mutations `no-scopes` and `no-tcp-rules` of `scripts/test-restricted.sh` start behind
   a first filter that permits everything. With the unchanged rules Landlock alone refuses an abstract socket, a signal, and
   `bind` and `connect` of TCP there, and each mutation is found by exactly these checks. The launcher of the product is unchanged.

4. **The sandbox is never tested by CI, and the documents for users do not say so.** The Linux machine of CI is x86-64, where
   the sandbox scripts skip. All evidence comes from one aarch64 machine. The ledger says this clearly.
   `docs/restricted-linux.md` says only that one machine was tested. A change that breaks the sandbox is green
   in CI. *Repair:* one sentence there and in `docs/safety.md`, or a CI job on arm64 Linux.
   **Repaired** in 10.fix.guards: `docs/restricted-linux.md` (limits of a pinned installation) and `docs/safety.md` say it.

## Small findings

Documents that are stale. Most say **less** than what is proved:

5. `docs/property-map.md`, "Missing" of B-1, B-6 and B-7, asks for statements that exist (`seat_event_checked`,
   `ibus_text_bounded`, `mac_ax_request_checked`, `mac_pasteboard_bounded`). The ledger says the same of B-7 in the exit of section 2.
   *Repair:* write what is still missing.
   **Repaired** in 10.fix.docs.
6. `docs/native-calls.md`, line 168: "Its attacks (9c.test) and its record (9c.pin) are open". Both are done. *Repair:* delete.
   **Repaired** in 10.fix.docs.
7. `docs/readers-x11.md`, line 84: "The other writers and receiver still need preservation proofs". They have them
   (`randr_monitor_reachable`). `docs/readers-wayland.md`, line 143: "No theorem says anything about an accepted
   keymap". `wayland_keymap_accepted` does. The lists "Extend", "Open" and "proposed" there and in
   `docs/readers-mac.md` mix done and open work. *Repair:* mark each entry.
   **Repaired** in 10.fix.docs: all of the entries are done, and each list says so.
8. The list of trusted code in `docs/safety.md` lacks `c/lgtk_launch.c` (217 lines), `c/lgtk_seal.c` (59) and
   `c/lgtk_seal.h` (101). `docs/shims.md` has them. This one says **more** than the evidence: the trusted code looks
   smaller than it is. *Repair:* add three rows.
   **Repaired** in 10.fix.docs.
9. Line counts in `docs/safety.md` and `docs/shims.md` are old: `lgtk_appkit.m` 1058, now 1061; `lgtk_appkit.h` 179,
   now 199; `lgtk_appkit_lean.c` 232, now 233; `lgtk_pointer.inc` 183, now 186; `lgtk_win.c` 1294, now 1320;
   `lgtk_win.h` 97, now 101. Line 1126 of safety.md gives the drivers 631 lines without sound, its own table 1764.
   *Repair:* let a script write or check the numbers.
   **Repaired** in 10.fix.docs. `scripts/check-property-map.py` compares each number with the file and wants a row for each C
   file and driver module. The sums in the text are removed.
10. `docs/property-map.md`, S-5: "golden images on two platforms" in the list, three in the table. *Repair:* three.
    **Repaired** in 10.fix.docs.
11. `docs/resource-bounds.md`, line 150, still calls limits "proposed" and "missing". I did not check each of them.
    *Repair:* say which exist. `review/PLAN.md`, line 7: "All ten items are open". *Repair:* point to the ledger.
    **Repaired** in 10.fix.docs. The limits called missing exist: `window_lists_bounded`, `x11_total_bounded`,
    `x11_driver_total_bounded`.

Evidence in the ledger:

12. Section 1 cites CI run 52364078202, which "passed the installer step". The step passed, but the run as a whole was
    **cancelled**. Section 1 also cites a check at 931081d with a CI run of the commit before it, 003913c. *Repair:* say both.
    **Open here:** only the coordinator edits the ledger. The replacement text was sent with 10.fix.docs.
13. Section 9 says "49 attempts after the seal". The script prints 48, and the policy lists 48. The exit mark of section 9 has no
    date. *Repair:* correct both.
    **Open here:** only the coordinator edits the ledger. The replacement text was sent with 10.fix.docs.
14. Section 8: 9 of 201 planted faults were not caught. That other checks imply them is the opinion of the worker
    who planted them. *Repair:* list the nine with the reason for each.
    **Repaired** in 10.fix.docs. The logs of the worker name the nine. I planted them again, with all suites of the input
    method and of RandR, and the same nine passed. Seven are implied, by my reading of the code. One is not
    tested but proved, and one was neither:

    | Fault: this check is left out | Why the tests did not see it | A proof fails |
    |---|---|---|
    | The editor is not secret (`Adapter.focused`) | `Service.Target.ofEditor` asks the same in the same function | yes |
    | The window is not closed or closing (same) | **Not implied for a window that is closing**, and no test has one. The theorem `focused_public` says exactly this | yes |
    | The view is not hidden; not disabled; both (same, three faults) | `Focus.repair` takes the focus from such a view at each presentation, and both properties are inherited | no |
    | The ticket of the second half of a key (`InputMethod.drain`) | `sync` runs first and drops that half when the focus changes | yes |
    | A context path has at most ten bytes behind its stem (`Wire.contextOf`) | The number is at most 2^31-1 and has to be written in the shortest way. The check only bounds the work | yes |
    | No output is left over in a RandR reply (`RandRReply.records`) | The size has to match the counts, so bytes are left over too, and `Reply.read` refuses them | yes |
    | What waits is dropped when no window is active (`InputMethod.drain`) | **Not implied.** The answers for a held key come after its window is closed. If they stay, nothing is read until another window has the focus. New test in `ibus.adapter-stream`: "a key that is held is given up after its window is gone" catches it | no |

    **Open here:** only the coordinator edits the ledger. The replacement text was sent with 10.fix.docs.
15. `test-restricted.sh` failed once in two checks of its part `supplied` ("gives the bytes and no descriptor"). A
    fault was planted at that time (owner of the display), but two more runs with it passed that part, as did
    seven runs of the unchanged code. So the test probably depends on timing; the cause was not found.
    *Repair:* find it, as a test that fails at random is soon ignored.
    **Repaired** in 10.fix.docs. The fault of the test was found: it read 8 bytes after the injected call and took them for the
    planted ones. When the display had sent an ordinary event before, it got that event. Moving the pointer first made
    both checks fail each time, without any descriptor received. The test now reads up to the planted bytes, always
    makes such an event, and says what it got when it fails. That this was also the cause of the one failure that I
    saw is likely, but its output was not kept.

Statements:

16. The description of `program_total_bounded` says "everything that is kept". Some parts are excluded, and the Wayland
    part depends on a budget that is given to it. With the default limits the sum is about 7 * 10^22 bytes, so it shows that an end
    exists and protects no real machine. The documents say this openly. *Repair:* the first sentence of the description.
    **Repaired** in 10.fix.docs.
17. `multi_pending_input_bounded` covers only the ordinary X11 starts and those with IBus. `x11_total_bounded` covers the
    others. *Repair:* name it in the description.
    **Repaired** in 10.fix.docs.

18. **Statements about "every run" that leave out the default restricted launch.** Found after the audit, while finding 1 was
    repaired. `App.runRestricted` gives each clipboard transfer its own grant unless the caller asks for less. Its history is
    `Windows.Restricted.Scoped.Trail`, and `Windows.History.Run` has only the ordinary budgets and those of a profile that
    allows the clipboard by class. A script unfolded all 1364 `Prop` definitions of `LeanGtk/Spec` and listed those that
    reach a relation of runs, a start or a profile, and I read each that speaks of "restricted", "every run", "any run" or
    "every program". The table is [below](#finding-18-which-launches-a-statement-covers). For the statements in part (c) no
    theorem says anything about the default restricted launch. I know of no run that breaks one of them.
    **Correction:** that script read the module `LeanGtk`, and that module does not import almost 100 modules of `LeanGtk/Spec`,
    with about 270 PRIMARY statements. `scripts/check-launches.sh` reads all of them. It found three more that name a start:
    `latency_loop_off`, `latency_loop_received` and `vsync_loop_off`, now in the table.
    *Repair:* **descriptions repaired** in the commit that adds this finding: they name the starts and the neighbour, or what is
    not covered. **Proofs repaired** in row 3.scoped for the activation history, `serialized_paste_input` and the window runtime, the last
    also for a profile that allows the clipboard by class. Row 4b.kept.scoped did the same for `editor_kept`,
    `editor_renewed` and `single_line_*`. **Open:** row 4b.scoped (sign-in program).

## Faults that I planted

Each was made in a private copy or in the worktree and taken back. "Proof" means that a theorem no longer checks.

| Section | Fault | Caught by |
|---|---|---|
| 1 | Opening a link counts as a task | `app.capabilities` |
| 1 | A paste into a field counts as an announcement | proof (`Proofs/Privacy/Capabilities`), `app.capabilities` |
| 1 | The restricted Hello starts without restriction | **nothing** (finding 2) |
| 2 | `App.runRestricted` ignores the chosen access | `test-restricted-clipboard.py`; no static check |
| 2 | A paste is delivered during composition | proof, `app.clipboardPermissions` |
| 2 | A grant lives one tick longer | proof, `app.clipboardPermissions` (7 failures) |
| 2 | The window of the grant is not compared | proof, `app.clipboardPermissions` |
| 3 | An activation ends one tick early | proof, `app.activationHistory` |
| 3 | A reservation leaves no gap | proof (`App/ActivationReplay`), `app.activationHistory` |
| 3 | The first byte of an X11 claim is checked with an old time | proof, `x11.claim-loop` |
| 7 | The queue of late answers takes one too many | proof (`Proofs/Stability/WindowBounds`), `app.bounds` |
| 7 | A tree may be one level too deep | proof, `tree.depth` (6 failures) |
| 7 | Views may nest one level less | proof, `view.stateful` |
| 7 | One task too many | proof; the suite could not be built with it |
| 8 | Text attributes of IBus are not checked | proof, `ibus.wire` (13 failures) |
| 8 | Bytes behind the X11 settings are accepted | proof, `x11.xsettings` (14 failures) |
| 8 | The length of a Wayland keymap is not compared | proof, `wayland.seat` |
| 8 | A reserved field of a macOS transfer is not checked | proof; the suite could not be built with it |
| 8 | Bytes behind a macOS accessibility request are accepted | proof; the suite could not be built with it |
| 9 | A path is compared by its length only | proof (`Proofs/Security/NativeRequests`); its suite could not run in my harness |
| 9 | The owner of the display is not checked | `test-sealed-hello.sh` |
| 9 | Core files are permitted | `test-sealed-hello.sh` |
| 9 | The authority file may be a pipe or a device | `test-sealed-hello.sh` |
| 9 | The hash of the program is not compared | `test-sealed-hello.sh` |
| 9 | No Landlock rule for abstract sockets and signals | **no behaviour test**, only the digest of the policy (finding 3) |
| 9 | No Landlock rule for TCP | **no behaviour test** (finding 3) |

## What was checked, and what was not

* The statements were read as Lean, with the definitions below them. I looked for hypotheses that no run meets, for definitions that
  are always true and for relations that leave out runs. Finding 1 is the only case of the last kind that no document names.
* One full build of the tests. All 454 suites passed on the unchanged code, except `dev.preview`, which failed because I
  started the program outside `lake`.
* Run unchanged: `test-sealed-hello.sh` (75 checks), `test-restricted.sh` (256 checks and 5 on interruption), both X11
  clipboard scripts for restricted programs, `test-capability-coverage.py`.
* The names in the exit tables exist. The CI runs 52506659097, 52559888037, 52578779648, 52603482237, 52643030965 and 52678024202
  are green and belong to the commits named. 52364078202 is finding 12.
* **How far the guarantees go.** On X11 the restricted launch and its driver use the verified decision, and digests guard
  the text of the driver. The drivers of Wayland, Windows and macOS call the same loop and have no such digest. On every
  platform the last step, the system call, is IO or C code: tested, not proved. The documents say so.
* **Not checked:** anything on macOS or Windows itself, and Wayland against a real compositor. The fuzz runs, `mem-test.sh`, `sanitize.sh`, `test-hygiene.sh`,
  `check-specs.sh` (needs another full build) and the full gate were not run. `docs/embedding.md` was not read, nor the last part of `docs/publications.md`. Sections 4, 5, 6 and 10 are not part of this audit.
* The folder `docs/platform-notes`, named in the task, does not exist, and nothing refers to it.

## Tables

Verdicts: **met**; **met, limit named** (a document names the limit); **met, limit NOT named**; **not met**.
"IO code" is tested and not proved.

| Section | Demands | Met | Limit named | Limit NOT named | Not met |
|---|---|---|---|---|---|
| 1. Application capabilities | 21 | 17 | 3 | 1 | 0 |
| 2. Clipboard permissions | 26 | 16 | 10 | 0 | 0 |
| 3. Authorization history | 21 | 19 | 2 | 0 | 0 |
| 7. Resource bounds | 18 | 6 | 10 | 2 | 0 |
| 8. Protocol readers | 19 | 16 | 3 | 0 | 0 |
| 9. Native boundary | 18 | 10 | 6 | 2 | 0 |
| All | 123 | 84 | 34 | 5 | 0 |

Demands that hold for every section (runs from the real start, a witness, a pair of statement and proof) are met, with finding 1 as the exception.

### Section 1: Application capabilities

| No. | Demand | Statement or test | Verdict | Remark |
|---|---|---|---|---|
| 1.1 | One closed type of capabilities, a total classifier without a catch-all | `App/Capabilities.lean`; suite `app.capabilities` | met | Two wrong classes planted, both caught |
| 1.2 | Classes for every kind of request | `Capability`, `Capability.request` | met |  |
| 1.3 | Inventory of platform work, with what is missing on each platform | `Backend/PlatformCapabilities`; `docs/capability-audit.md` | met | The code file was only skimmed |
| 1.4 | The paste receipt and the separate clipboard slot are classified | `Capability.receipt`, `Capability.slot` | met | The first planted fault below was caught here |
| 1.5 | Everything outside the state of the app is denied by default | `Capability.Policy.check`; `launch_handoff_allowed` | met |  |
| 1.6 | Classify before the first action of the host | `profile_start_allowed`, `x11_profile_step_allowed` | met, limit named | The driver is IO code: tested. safety.md says so |
| 1.7 | A denial is short, reported once and keeps order and owner | `restricted_queue_order`, `restricted_stage_order` | met |  |
| 1.8 | Automatic and delayed work is checked too, also at the start | `profile_paste_input`, `profile_paste_completion`, `profile_resume_allowed`, `launch_drop_denied` | met |  |
| 1.9 | Without a profile nothing changes | `App.run` keeps its own path; the older suites | met | By reading and test |
| 1.10 | Hello is a module, and its `main` only calls the driver | `App/Hello.lean`, `apps/RestrictedHello.lean` | met | See finding 2 about which call |
| 1.11 | Hello emits no command | `hello_no_commands` | met |  |
| 1.12 | Target `profile_handoff_allowed`: every handoff of a restricted run | `Spec/Privacy/Capabilities`: `profile_handoff_allowed`, `launch_handoff_allowed` | met, limit named | Up to the handoff. The bytes are written by IO code |
| 1.13 | Target `hello_no_clipboard` | `hello_no_clipboard`, `hello_launch_no_clipboard` | met | About the restricted launch, not about the program file (finding 2) |
| 1.14 | Incoming selection events are stated apart | `selection_observation` | met |  |
| 1.15 | Trace of a start, a drawing, a press, a release and a close | `hello_startup_witness`, `hello_launch_witness`; `app.capabilities` | met, limit named | The theorem reaches the start and the first turn. The rest is a test |
| 1.16 | A read before the first frame and a paste after it are denied, and drawing goes on | `app.capabilities`, `x11.multi` | met |  |
| 1.17 | Tests for every constructor, start, paste, retry, second window | `app.capabilities` | met |  |
| 1.18 | A refusal also means no work of the backend | `x11.multi`; `restricted_paste_denied` | met |  |
| 1.19 | A real X11 peer sees no clipboard traffic of the restricted Hello | `scripts/x11-clipboard.sh` | met, limit NOT named | Passes too when Hello is started without any restriction (finding 2) |
| 1.20 | A new constructor forces a review | `scripts/test-capability-coverage.py` | met | Not planted by me; the script plants its own |
| 1.21 | No claim about a camera before section 9 | `docs/security-claims.json` | met |  |

### Section 2: Clipboard permissions

| No. | Demand | Statement or test | Verdict | Remark |
|---|---|---|---|---|
| 2.1 | Three modes, the old one explicit | `Access` `.scoped` (default), `.classOnly`; ordinary launch | met | Ignoring the choice was planted and caught |
| 2.2 | A read without a permission is denied, however recent the key | `read_denied_silent`; `scripts/test-restricted-clipboard.py` | met |  |
| 2.3 | A grant is bound to operation, window, channel, recipient, serial and deadline; its fields are private | `App/ClipboardPermissions.lean` | met |  |
| 2.4 | A paste ticket is not a grant | Two separate types: `Route.Pasting` and `Grant` | met |  |
| 2.5 | A write is bound to its text and its destination | `write_payload_exact` | met, limit named | Does not follow the stored text to the program that pastes. safety.md says so |
| 2.6 | Reserve one transfer, check again after waiting | `scoped_transport`, `scoped_transport_ready` | met |  |
| 2.7 | Used up at the first submission, no second read | `read_at_most_once` | met |  |
| 2.8 | Ended by refusal, expiry, close and answer; duplicates refused | `State.refuse_gone`; `app.clipboardPermissions` | met |  |
| 2.9 | Field, ticket, composition and permission are checked before delivery | `State.check`, `scoped_field_private` | met | Two faults planted, both caught |
| 2.10 | A permission taken away while a read waits | `app.clipboardPermissions`, `app.windowRuntime` | met, limit named | Taken away and given back between two checks is not noticed. Named |
| 2.11 | The slot is emptied at every end | `scoped_crossing`, `scoped_transport` | met |  |
| 2.12 | No text in failure messages | `app.capabilities` ("redacts refusals") | met |  |
| 2.13 | X11 | `scoped_launch`, `scoped_enforced` | met |  |
| 2.14 | macOS | `mac_paste_key` | met, limit named | Fields only; refuses the restricted launch |
| 2.15 | Windows | `win_paste_key` | met, limit named | The same |
| 2.16 | Embedding | `embed_restricted_refused` | met, limit named | Refuses; not covered by the paste-key theorems. Named |
| 2.17 | Wayland | `wayland_paste_key` | met, limit named | Fields only; refuses the restricted launch |
| 2.18 | Older theorems are kept | `field_paste_private`, `field_paste_once`, `field_copy_secret` | met |  |
| 2.19 | Repeated key | `native_paste_key`; `app.fieldClipboard` | met |  |
| 2.20 | Target `read_has_grant`, every read | `read_has_grant` | met, limit named | For the default restricted launch on X11. `.classOnly` is excluded and named |
| 2.21 | Target `read_at_most_once`, submissions and deliveries | `read_at_most_once` | met, limit named | The same |
| 2.22 | Target `read_denied_silent`, no request and no callback | `read_denied_silent` | met, limit named | The same |
| 2.23 | The written text is the granted text | `write_payload_exact` | met, limit named | See above |
| 2.24 | The list of tests | `app.clipboardPermissions`, `app.windowRuntime`, `app.fieldClipboard`, `x11.scopedClipboard` | met | All labels found, all pass |
| 2.25 | A peer on a private X11 display | `scripts/test-restricted-clipboard.py` | met | Run; it failed when a fault was planted |
| 2.26 | The old demo still works | `scripts/x11-clipboard.sh` | met | This part was not run again |

### Section 3: Authorization history

| No. | Demand | Statement or test | Verdict | Remark |
|---|---|---|---|---|
| 3.1 | A stronger relation of runs with all kinds of steps | `Windows.History.Run` | met |  |
| 3.2 | It projects to the older relation | `window_history_projection` | met |  |
| 3.3 | A list of all places that change the ledger | `docs/history-sites.md` | met | The list is kept by hand |
| 3.4 | No step may replace the ledger freely | `window_host_ledgers` | met |  |
| 3.5 | History by key and generation | `window_mint_scope` | met |  |
| 3.6 | The ledger is the replay of the history, with reservations | `live_ledger_replay` | met | Leaving out the reservation was planted and caught |
| 3.7 | Fresh numbers, a clock that never goes back, unique, expiry | `serial_unique_across_windows`; `App/HistoryFresh` | met | A shifted deadline was planted and caught |
| 3.8 | The causes of a menu choice are kept apart | `menu_activation_trace`, `mac_menu_activation_history` | met |  |
| 3.9 | Start, preservation and every prefix | `window_history_prefix`, `single_initial_history` | met |  |
| 3.10 | The backend relates to the replay; the app layer does not import the backend | `portal_handoff_coverage` | met |  |
| 3.11 | Owner, operation and text of a command are kept through queue, refusal and retry | `clipboard_handoff_prefix`, `single_retry_history` | met |  |
| 3.12 | Checked again at the first byte; a started frame is finished | `x11_claim_write_history`, `x11_claim_refusal_history`, `scoped_claim_write_history`, `wayland_selection_write`, `portal_write_history` | met, limit named | That the system call writes these bytes is IO code. Planted fault caught |
| 3.13 | A separate result for one window and for menus | `single_token_history`, `mac_menu_admission` | met |  |
| 3.14 | The time between the last check and the system call is documented | `docs/history-sites.md`, `docs/safety.md` | met | It has no bound; the documents say so |
| 3.15 | Target `live_ledger_replay` | the same | met | The caller gives no equality |
| 3.16 | Target `serial_unique_across_windows` | the same | met |  |
| 3.17 | Target `handoff_has_mint` | `handoff_has_mint`, `scoped_handoff_has_mint` | met, limit named | The scoped one is about the clipboard only, as that host has no portal. Named |
| 3.18 | Tests: two windows, same key again, clock back, late portal, retry, menu | `app.activationHistory`, `x11.claim-loop`, `x11.portal-loop`, `wayland.loop` | met |  |
| 3.19 | A run with a real gap in the numbers | `app.activationHistory` | met |  |
| 3.20 | Changing only a ledger is not a legal step | `window_host_counterexample` | met |  |
| 3.21 | No claim about origin or consent | `docs/history-sites.md`, `docs/safety.md` | met |  |

### Section 7: Resource bounds

| No. | Demand | Statement or test | Verdict | Remark |
|---|---|---|---|---|
| 7.1 | Inventory of every buffer | `docs/resource-bounds.md` | met, limit named | Lists without a bound are in it |
| 7.2 | Target `multi_pending_input_bounded` | `Spec/Stability/WindowBounds` | met, limit named | Covers ordinary and IBus starts. `x11_total_bounded` covers the restricted ones |
| 7.3 | Bounds for drawing, output, partial writes, shared memory, tasks, effects, ledger | `x11_turn_checked`, `native_turn_checked`, `activation_ledger_bounded` | met, limit named | The driver lists for sound, Win32 and AppKit have no theorem. Named |
| 7.4 | Missing limits added, checked before memory is used | `turn_admission`, `native_turn_admission` | met, limit named | The queue to the bus service is still open (row 7b.bus). Named |
| 7.5 | No retry list without end | `window_backlog_progress` | met |  |
| 7.6 | Commands that an app returns | `window_backlog_bounded` | met |  |
| 7.7 | A total over all windows with a rule for counting | `program_total_bounded` | met, limit named | Far above any real use. Docstring: finding 16 |
| 7.8 | Target `accepted_tree_depth`: build, compare, lay out, paint, hit | `Spec/Stability/TreeDepth` | met, limit NOT named | Not for the default restricted launch, Wayland, Windows, macOS (finding 1) |
| 7.9 | Other recursion | `Spec/Stability/Recursion`; `core.recursion` | met, limit named | The stack of compiled code is tested |
| 7.10 | Loops are tail calls or have enough fuel | `core.recursion`; `codec_rounds_suffice`, `raster_rounds_suffice` | met, limit named | For the loops that are listed |
| 7.11 | Target `hit_work_bound`: equal result, bounded steps, also on a miss | `hit_work_bound`, `hit_work_reachable` | met, limit NOT named | The first is true for every tree. The second has the gap of finding 1 |
| 7.12 | Mixed keys are an explicit exception | `reconcile_linear`; `docs/resource-bounds.md` | met, limit named |  |
| 7.13 | Target `window_backlog_bounded` | the same | met |  |
| 7.14 | Depth is not stack, and the model is not the process | `docs/resource-bounds.md` | met |  |
| 7.15 | Tests one below, at and above each limit | `core.limit-triples` | met | 37 limits |
| 7.16 | Stalled peer, equal clock, reopen, partial drains, wide and deep | `x11.display-bounds`, `wayland.display-bounds`, `app.bounds`, `tree.depth` | met | Two faults planted, both caught |
| 7.17 | Stress on a 1 MiB stack; `mem-test.sh` | `core.stress`; `scripts/mem-test.sh` | met, limit named | mem-test failed once and passed once; the cause was not shown. The ledger says so. Not run by me |
| 7.18 | A table of what is covered before S-4, S-6, S-7 change | `docs/property-map.md` | met, limit named | All three stay partly proved |

### Section 8: Protocol readers

| No. | Demand | Statement or test | Verdict | Remark |
|---|---|---|---|---|
| 8.1 | A row for each entry point | `docs/readers-*.md` | met |  |
| 8.2 | X11: RandR, settings, keyboard map | `Spec/Stability/X11SettingsReaders` | met | The readers with proofs are the ones that the driver calls |
| 8.3 | IBus | `Spec/Stability/IBusText` | met |  |
| 8.4 | Wayland: keymap and seat | `Spec/Stability/WaylandInputReaders` | met |  |
| 8.5 | macOS records | `Spec/Stability/MacTransferReaders` | met | The Objective-C side is tested only on macOS |
| 8.6 | The format is written down apart from the code | `docs/readers-*.md` | met, limit named | Partly stale (finding 7) |
| 8.7 | Exact consumption, and "needs more" | `randr_stream_framing`, `seat_stream_read` | met | Allowing bytes at the end was planted twice and caught |
| 8.8 | Lengths are checked before memory is used | `mac_pasteboard_bounded`, `wayland_keymap_framed` | met | Planted and caught |
| 8.9 | From the reader to the delivery | `randr_session_reply`, `ibus_text_delivery`, `mac_record_delivered` | met |  |
| 8.10 | A refused record changes and sends nothing | `seat_stream_refused`, `ibus_signal_refused` | met |  |
| 8.11 | Transfers end | `mac_transfer_time` | met, limit named | Assumes that driver and clock are on time. Named |
| 8.12 | Bounded work | `randr_reply_work`, `xsettings_work`, `wayland_keymap_work`, `seat_event_work`, `ibus_reader_work`, `mac_*_work` | met |  |
| 8.13 | Target `randr_reply_consumed` | the same | met |  |
| 8.14 | Target `seat_event_checked` | the same | met |  |
| 8.15 | Target `ibus_text_bounded` | the same | met | Planted fault caught |
| 8.16 | Target `mac_pasteboard_bounded` | the same | met | Planted fault caught by the proof |
| 8.17 | Lemmas for the callers | `mac_pasteboard_caller`, `ibus_adapter_checked`, `xsettings_session_answer` | met |  |
| 8.18 | Valid and broken records for each reader | `x11.xsettings`, `x11.randr`, `wayland.seat`, `wayland.xkb`, `ibus.wire`, `mac.transfers`, `mac.ax` | met, limit named | 9 of the workers' 201 faults were not caught (finding 14) |
| 8.19 | Seeds and fuzz runs in the gate | `fuzz x11ext`, `wayland`, `desktop`, `macwire` | met | Not run again |

### Section 9: Native boundary

| No. | Demand | Statement or test | Verdict | Remark |
|---|---|---|---|---|
| 9.1 | A table of the paths to native calls | `docs/native-calls.md` | met | One stale passage (finding 6) |
| 9.2 | The privileged handlers | `docs/native-calls.md`; `scripts/envscan.lean` | met, limit named | That no other queue builds a privileged request was read, not proved. Named |
| 9.3 | One typed way to acquire; target `native_plan_permitted` | `native_plan_permitted`, `native_start_permitted`, `native_start_refused` | met, limit named | X11 only. A wrong path comparison was planted and caught |
| 9.4 | Sizes and cleanup in C | `docs/shims.md`; `scripts/sanitize.sh` | met, limit named | Tested |
| 9.5 | A caller and an argument that are not approved fail | `scripts/test-hygiene.sh`; `backend.native-request` | met | The Lean compiler accepts the tactic `constructor` for the private type; the scan refuses it. The document says so |
| 9.6 | Inventory and sanitizer lists are up to date | `docs/shims.md` | met | Line counts: finding 9 |
| 9.7 | Sandbox, threat model, fixed file identities | `docs/restricted-linux.md`, `docs/restricted-policy.json` | met |  |
| 9.8 | In force before any code of the app | `c/lgtk_launch.c`; `scripts/test-restricted.sh` | met |  |
| 9.9 | No devices, no inherited handles, no broker, no start of programs | `scripts/test-restricted.sh` | met, limit NOT named | Refused. But two rights of the second layer can be removed unnoticed (finding 3) |
| 9.10 | A failed setup ends the start | `scripts/test-sealed-hello.sh` | met | Four planted faults caught |
| 9.11 | What the display can still do | `docs/restricted-linux.md` | met |  |
| 9.12 | Call graph, review by hand and system rules are kept apart | `docs/native-calls.md` | met |  |
| 9.13 | The camera claim names the exact configuration | `docs/security-claims.json` | met, limit named | The wording waits for a human. Named |
| 9.14 | Tests: device, broker, start, handle, failure, interruption, end | `scripts/test-restricted.sh` | met | Run: 256 checks, 48 attacks, 251 points of interruption |
| 9.15 | Each refusal has a control that succeeds | `scripts/test-restricted.sh` | met, limit named | 70 controls. Two calls named in the output have none on this kernel; the document names four |
| 9.16 | Sanitizers and platform jobs, skips recorded | `scripts/sanitize.sh`; CI | met, limit NOT named | No CI job tests the sandbox; the user documents do not say it (finding 4) |
| 9.17 | Another program or policy is refused | `scripts/profile-evidence.py`; `scripts/test-sealed-hello.sh` | met | Skipping the hash check was planted and caught |
| 9.18 | Evidence for each system | `docs/restricted-linux.md` | met, limit named | One aarch64 machine. Named |

### Finding 18: which launches a statement covers

The question is whether the default restricted launch on X11, with a grant for each transfer, is covered (a) by the
statement itself, (b) by another one with a name, or (c) by nothing.

| Statement | Covered | By |
|---|---|---|
| `route_last_publication`, `route_last_publication_hosts`, `fresh_hit_presented` | (b) | `scoped_last_publication`, `scoped_presented_x11` |
| `last_publication_witness` | (b) | `scoped_publication_witness` |
| `presentation_steps`, last part | (b) | `scoped_input_routes` |
| `gate_from_presentations`, `gate_from_presentations_hosts` | (b) | `scoped_gate_from_presentations`, `scoped_presented_x11` |
| `secure_press_reachable`, `secure_release_reachable`, `secure_hold_reachable` | (b) | the statements with `scoped_` before the name |
| `press_made` | (b) | `press_made_reachable`, second part |
| `press_made_reachable` | (a) | |
| `grab_trace` | (b) | `scoped_grab_trace` |
| `handoff_has_mint`, `clipboard_handoff_prefix` | (b) | `scoped_handoff_has_mint` for the clipboard. The restricted host has no desktop service |
| `x11_claim_write_history`, `x11_claim_slot_history`, `x11_claim_refusal_history` | (b) | the statements with `scoped_` before the name |
| `x11_claims_marked`, `read_has_grant`, `launch_handoff_allowed`, `launch_drop_denied` | (a) | |
| `hello_no_clipboard`, `profile_handoff_allowed`, `restricted_drop_denied` | (b) | `hello_launch_no_clipboard`, `launch_handoff_allowed`, `launch_drop_denied` |
| `accepted_tree_depth`, `hit_work_reachable`, `screen_text_bounded`, and their `_hosts` | (b) | `kept_tree_depth`, `kept_hit_work`, `kept_screen_bounded` |
| `field_pastes_bounded` | (b) | `windows_kept_bounded` |
| `window_roster_bounded`, `multi_pending_input_bounded` | (b) | `windows_kept_bounded` and `x11_total_bounded` |
| `stored_frames_bounded`, `stored_frames_bounded_hosts` | (b) | `windows_kept_bounded` |
| `settings_never_change`, `activation_ledger_bounded`, `window_backlog_bounded`, `window_lists_bounded`, `x11_*_bounded`, `display_changes_bounded`, `shared_memory_bounded`, `partial_write_bounded`, `xsettings_published` | (a) | |
| `randr_monitor_reachable` | (b) | `scoped_randr_monitor_reachable` |
| `login_route` and its parts, `login_frame_now`, `login_frame_next`, `login_relation_focus`, `login_relation_reflexive`, `login_relation_plain`, `login_answers` | (a) | They are about one call or one moment. The conditions of `login_route` are proved only by `login_route_run` |
| `window_runtime_order` and the other statements about one turn | in part | `scoped_commands` and `restricted_queue_order` have the order of the commands |
| `editor_kept`, `editor_renewed` | (b), was (c) | `scoped_editor_kept`, `scoped_editor_renewed`, new in row 4b.kept.scoped |
| `single_line_editor`, `single_line_seated`, `single_line_password` | (b), was (c) | `scoped_line_editor`, `scoped_line_seated`, `scoped_line_password`, new in row 4b.kept.scoped |
| `login_channels`, `login_origin`, `login_route_run`, `login_step_telling` | **(c)** | |
| `login_relation_start`, `login_step_changes`, `login_step_window`, `login_step_level` | **(c)** | |
| `live_ledger_replay`, `serial_unique_across_windows`, `window_mint_scope`, `window_host_ledgers`, `window_history_prefix` | (b), was (c) | `scoped_ledger_replay`, `scoped_serial_unique`, `scoped_mint_scope`, `scoped_host_ledgers`, `scoped_history_prefix`, new in row 3.scoped |
| `serialized_paste_input` | (b), was (c) | `scoped_paste_input`, new in row 3.scoped |
| `latency_loop_off`, `latency_loop_received`, `vsync_loop_off` | **(c)**, one part | What they say about a new loop is about the ordinary start. The rest is about every loop. The descriptions say so |
| `window_runtime_run`, `window_runtime_source` | (b), was (c) | `restricted_runtime_run`, `restricted_runtime_source`, new in row 3.scoped, for both restricted launches |

`window_history_projection` and `window_host_counterexample` say "ordinary" and are about that alone. The statements about
Wayland, Windows, macOS and one window are about hosts that have no such launch, and are not in the table.
