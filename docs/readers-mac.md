# macOS reader contracts for the pasteboard, services and accessibility

This is the specification and caller audit for [8d](../review/PLAN.md#8-protocol-readers)
at 41e614a, covering B-1, B-6, S-7, C-1 and H-10 where applicable. Phase 26 is included.
The formats come from the shim in [c/macos](../c/macos/lgtk_appkit.m) and its
[header](../c/macos/lgtk_appkit.h), and were written before the comparison with the Lean decoders.
There is no outside protocol: both ends belong to this project. [shims.md](shims.md) covers the
size and test coverage of the C files, not these layouts.

Nothing here was built or run. Names of theorems and tests were found by reading. A statement
marked **proposed** was not elaborated then. Each of them is proved now, in `Spec/Stability/MacTransferReaders.lean`.

Offsets start at zero. All integers are little-endian. Length arithmetic uses natural numbers
before any narrowing. Unless said otherwise, an unused byte must be zero. CAP is 2^24, the
`LGTK_TRANSFER_CAP` of the shim. "Within limit L" means within both the program's `L` and
`Limits.default.L`.

| Entry point | Bytes | Decoder in production |
|---|---|---|
| Pasteboard reply | LPB1, 32 bytes and text | [Pasteboard.State.receive](../LeanGtk/Backend/Mac/Pasteboard.lean), through `Transfer.decode` and `Clipboard.decode` |
| Service record | 128 bytes, tag 17, 18, 19 or 23 | [Service.decode](../LeanGtk/Backend/Mac/Service.lean) |
| Accessibility action | LAA1, 24 bytes or more | [Ax.Request.decode](../LeanGtk/Backend/Mac/Ax.lean), then `Snapshot.late` |

`Transfer.decode` also reads panel replies (LPN1) for [Panels](../LeanGtk/Backend/Mac/Panels.lean).
`Service.decode` passes tag 22 to `Magnify.decode` and other tags to `Event.decode`. Text of input
methods (LTX1), files (tags 20 and 21, LPF1) and pinches have their own readers and are outside 8d.

## Common envelope and production path

| Boundary | Required behavior |
|---|---|
| Ring, [lgtk_appkit.m](../c/macos/lgtk_appkit.m) | 4096 records of 128 bytes, each with an optional variable record. The variable bytes together stay within CAP, checked by subtraction before the copy. First in, first out. If either bound is exceeded, the fault ENOBUFS stays until the window is closed, and it is reported before the records that still wait, so those are lost. |
| `lgtk_mac_record` | Hands out one whole record, or EAGAIN for a timeout or a wake-up. EINVAL for null arguments, EDEADLK on the main thread. |
| Glue, [lgtk_appkit_lean.c](../c/macos/lgtk_appkit_lean.c) | EAGAIN becomes `none`, any other code an IO error. A variable record below 24 bytes or above CAP is refused before the Lean array is allocated. A transfer refuses cap > CAP and input > CAP − 32 before the call, and size > cap or a size without bytes before the copy. |
| [Loop](../LeanGtk/Backend/Mac/Loop.lean), `State.read` | May read ahead and merge moves, scrolls and changing pinches ([Merge](../LeanGtk/Backend/Mac/Merge.lean)). |
| `State.wake` | LTX1 first. Then refuse a record above `Service.inputLimit`, and one that is not 128 bytes unless accessibility is on and it starts with LAA1. Then files. The rest is staged as `.display`. |
| [Backend](../LeanGtk/Backend/Mac/Backend.lean), `accept` | LAA1 goes to `Ax.Request.decode`, everything else to `Service.decode`. |
| `State.issue` and `call` | One receipt gives one transfer with cap `TransferCall.budget`. A reply above the cap is an error before any decoding. |

A 128-byte action is possible, so the magic and not the size selects the decoder. LAA1 as a tag is
0x3141414c, which is no event tag.

No reader here is incremental. The native layer delivers whole records, so a proper prefix is
**refused**, never answered with need-more. The only "not yet" is a panel reply of zero bytes. A
pasteboard reply of zero bytes is an error.

A refusal has one of three effects. The contracts below name which one.

| Effect | When |
|---|---|
| Counted | The turn goes on with the unchanged window and one more entry in `Stats.refused` |
| Run ends | The turn returns an error and no successor state. The driver runs its cleanup |
| Inert | `receive` returns the old state and `none`, for a stale serial. The loop turns this into "missing pasteboard reply", which ends the run |

An errno from the shim is an IO error, not a `Result` error. It also ends the run.

## Pasteboard

The shim gets typed arguments, not a packet: operation, serial, expiry in ns, payload and cap. The
32-byte request that Lean's `pack` builds is only a transcript. `Service.transfer` passes on
what follows its header.

| Argument | Requirement of the shim |
|---|---|
| operation | 1 read, 2 write. 3 to 8 belong to panels and files |
| serial | Not 0, else EINVAL |
| cap | 32 to CAP for 1 and 2, else EINVAL |
| length | At most CAP − 32. A payload that is not UTF-8 is EILSEQ |

| Reply offset | Field | Accept |
|---|---|---|
| 0 | u32 magic | 0x3142504c, "LPB1" |
| 4 | u32 operation | 1 read, 2 write. That of the request |
| 8 | u32 status | 2 success, 4 failed |
| 12 | u32 length in bytes | Exactly size − 32. 0 for a write and for status 4 |
| 16 | u64 serial | Not 0. That of the request |
| 24 | u64 reserved | 0 |
| 32 | UTF-8 text without terminator | Within `clipboard`. NUL is allowed |

* A pasteboard without a string is status 4. An empty string is status 2 with length 0. The two
  must stay different.
* Text that does not fit into cap − 32, or cannot be encoded, is status 4 with length 0. It is never cut.
* A write checks the inclusive expiry before `clearContents` and again before `setString:`.
* Refuse: any size below 32, another magic or operation, a nonzero reserved field, serial 0, a length
  that differs from the rest, a payload where none belongs, another status, text over the limit and
  bad UTF-8.

`Transfer.decode` checks `displayReply` against the whole size first. It compares the length, as a
natural number, with the bytes that remain, then checks the service limit, and only then copies. No
product or offset is computed from the input. `expectEnd` makes consumption exact. The cap is at
most 2^24 and fits UInt32.

`State.receive` then checks, in this order: a panel reply is an error; a serial above the last one is an error;
no pending request or an older serial is inert; another operation is an error. Every completion
frees the slot (`State.receive_free`). An error returns no state. Each branch ends in a finite
number of reads. There is no loop over the input except the copy and the UTF-8 check.

## Records about the pointer

Tags 8 enter, 9 leave, 10 move, 11 down, 12 up and 13 scroll, 128 bytes. `Event.decode` reads them. They have no text and no
editor, so the two words that other events use for that hold the time.

| Offset | Field | Accept |
|---|---|---|
| 4 | u32 button | 11 and 12: at most 254. Else 0 |
| 8 | u32 modifiers | any bits |
| 16, 20 | i32 place in 1/64 point | cut to the limits |
| 24, 28 | i32 distance in 1/64 point | scroll only, else 0 |
| 36 | u32 precise | scroll only, 0 or 1 |
| 40 | u32 stamped | 1 the record has a time, 2 it has none. **0 is refused** |
| 44 | u32 stamp | whole ms of `NSEvent.timestamp` modulo 2^32. 0 if there is none |
| others | | 0 |

* A shim from before this change sends 0 at 40, so its records are refused and never read as "time 0". The length is still 128,
  because all records of this shim share it.
* The conversion is `lgtk_mac_stamp` in [lgtk_appkit.h](../c/macos/lgtk_appkit.h). A time that is not above 0, is not a number or has
  2^53 ms or more becomes "none".
* The program gets the event without a stamp (`Event.decode_unstamped`). `Event.stamp?` gives it to the monitor of protected
  buttons only ([publications.md](publications.md) §4).
* A malformed record ends the run.

## Service records

All are 128 bytes.

| Tag at 0 | Fields | Accept | Malformed | Not asked for |
|---|---|---|---|---|
| 17 menu choice | u32 item tag at 4, u64 revision at 8, u32 cause at 16 | tag and revision not 0, cause 0 other, 1 mouse, 2 key | counted | counted |
| 18 appearance | u32 bits at 4 (1 dark, 2 contrast, 4 reduced motion), u32 text scale in 1/64 at 8 | bits at most 7, scale 1 to 512 | **run ends** | **run ends** |
| 19 full screen | u32 state at 4 | 0 or 1 | counted | not applicable |
| 23 About | none | the one record `aboutRecord` | counted | counted |

`Service.optional` lists tags 17, 19, 22 and 23. Appearance is not among them.

* The shim sends a choice only for an enabled item of the current window. The item carries the
  revision with which its rows were last published. An equal menu only gets a new revision.
* The cause is that of the last button release or key press within 2 s, else 0.
* Appearance is sent at registration and when it changes. The shim remembers it as sent, also if Lean refuses it.
* `Service.decode` requires size 128 and `displayReply` ≥ 128 before it reads. For tags 17, 19 and 23
  it compares the whole record with the only valid one, so exact consumption follows from equality.
  For tag 18 it reads 16 bytes and requires the other 112 to be zero.
* Registration and menu publication return no bytes: `Service.send` answers `.empty`, so
  `Request.check` always succeeds in production. Request identity is the revision, not a reply.

**Matching.** After phase 26 a choice need not name the menu of now. `Menu.Snapshot.late` accepts a choice
of one of the last `Mac.Menu.remembered` = 4 other revisions if that row was enabled and the menu of now has an enabled
row with the same group key, row key, title and hint. The message and the token are those of now. Otherwise the
choice is counted with `notFound "row of a menu choice"`. A menu with the same rows keeps its revision.

## Accessibility actions

| Offset | Field | Accept |
|---|---|---|
| 0 | u32 magic | 0x3141414c, "LAA1" |
| 4 | u32 action, one bit | 1 activate, 2 focus, 4 set value, 8 increment, 16 decrement, 32 minimum, 64 maximum, 128 page up, 256 page down |
| 8 | u64 revision of the tree | Not 0 |
| 16 | u64 handle | Not 0 |
| 24 | only for 4: u32 length n | Exactly size − 28, within `paragraphBytes` |
| 28 | only for 4: n bytes of UTF-8 | No NUL |

Every other action is exactly 24 bytes. The shim sends an action only if its element belongs to the
current surface and revision, is enabled and visible, and offers the action. It never sends the
value of a password field. The value is at most CAP − 28 bytes.

`Request.decode` checks `displayReply` first, then magic, identifiers and action. It checks n against
the limit before `bytesN`, which refuses more than remains, then UTF-8, NUL and `expectEnd`.

**Matching.** A handle belongs to one lifetime of one view.

| Revision of the action | Result |
|---|---|
| Older, handle still there | Tried against the tree of now, with all its checks. Delivered, or counted with the reason |
| Older, handle gone | Counted with `notFound "view of an accessibility action"` |
| That of now | Delivered. An unknown handle or an action that is not offered **ends the run** |
| Newer | **Ends the run** |

A malformed action ends the run whatever revision it names, because `accept` decodes before it compares.
So does any action if the program did not turn accessibility on.
The tree published to the shim (LAX1) goes the other way. Lean writes it and the shim checks it.

## What merging changes

A choice, an appearance, a report or an action is `Merge.Kind.other`. It is never merged and nothing merges across
it. It can be read ahead of its turn and kept in `State.ahead`. The next wait delivers it through
the same `State.wake`, so no check is bypassed (`mac_loop_merges`, `mac_loop_ahead`). Two effects matter:

* More frames can be drawn between the click and its delivery, which is why `late` exists.
* A record kept ahead is dropped when the window closes or the run ends. That is a closing window, not a loss of an accepted event.

## Differences between the shim and Lean

1. **Appearance scale.** The shim limits the scale only to a positive int32. Lean refuses more than 512 (8×), and that ends the run.
   Smallest counterexample to "the shim sends only what Lean accepts": bits 0, scale 513. It needs
   a body font above 8 times the system font size.
2. **Lowered limits, actions.** The shim does not know the program's limits. With `paragraphBytes := 1`
   the value "ab" is a legal record of the shim and ends the run, even for an old tree. With the
   default limits no such record exists: 28 + n ≤ 2^24.
3. **Lowered limits, pasteboard.** No difference: the cap carries the limit, and longer text is status 4.
4. **Header and limit.** Both `clipboard` and `displayReply` are 2^24 by default, and the
   reply holds 32 bytes of header. So text of 2^24 − 31 to 2^24 bytes is within `Limits.clipboard` but a
   read fails and a write is refused by `submit`.
5. **Accepted extensions.** Lean also accepts status 3 for LPB1, and actions 512 (point) and 1024 (wheel) with
   two signed coordinates in 1/64 point within `side`. The shim sends none of these. Windows shares this
   decoder. Keep the extensions, name them in the statement and test them.
6. **Module doc of `Pasteboard.lean`** (corrected in row 8d.Pasteboard). It says that LPB1 requests have statuses 0 and 1 on the wire, and that a malformed reply
   cancels the operation "before continuing". No request header reaches C, and the loop does not continue: the run ends.
   The text should be corrected by the worker who owns the file.
7. **Silent failure.** A failed copy, and a failed read by the program, give no message and no count. Only a failed paste
   into a text field is counted (`noText`). "Refusal" is therefore visible to the program only through the absence of an answer.

## Behavior in time

| Event | Behavior |
|---|---|
| Submission | One synchronous `transfer` call within one turn. `lgtkOnMain` is `dispatch_sync` to the main queue |
| Completion | The same turn decodes the reply. Between turns `State.reading` is false (`mac_field_paste_once`, for every turn, not only pastes) |
| Refusal before the call | Service off, or activation expired: counted. Window closing: the receipt is dropped |
| Refusal by the host | Status 4: the slot is free. errno: the run ends |
| Expiry of a write | An admission check. Handed over at time ≤ expiry (`mac_transfer_history`), checked again twice in C |
| Timeout | **None.** A read has no deadline, and neither call has a limit on its duration |

So 8d.time cannot prove a timeout for the pasteboard. The smallest counterexample is a `transfer`
that does not return, for example because the main queue is blocked, or because the program that owns the pasteboard supplies its text late.
In the Lean model a host call always yields a result, so the model cannot even express this case.
The bound needs these explicit assumptions:

* **H1.** Each transfer returns, with a value or an error, within D on the worker's clock.
* **H2.** Worker and main thread read one monotonic clock (`CLOCK_MONOTONIC` in `lgtk_mac_now`).
  Lean needs less: `State.time` takes the maximum with the last sample, and `Transfer.sample` refuses a rollback.
* **H3.** The main run loop runs. Without it H1 fails.

Under them each issued request ends in one turn as completed, refused or failed, and the call adds at most D.
Two limits of the claim must be stated:

* **Not the whole sequence.** A program that answers each paste with another read never stops. The bound is
  per request, or N·D for N requests, plus the other calls between them.
* **Not the time of the effect.** `setString:` can end after the expiry. If the expiry passes between the
  two checks, or `setString:` fails, the answer is status 4 and the pasteboard is already empty.
  [safety.md](safety.md) records this.

## Proved today

| Subject | Theorems |
|---|---|
| Slot | `State.receive_free`, `State.receive_late`, `State.dispatch_read`, `State.dispatch_field`, `State.dispatch_submit` in `Pasteboard` |
| Field paste | [mac_field_paste_read, mac_field_paste_once, mac_field_paste_prompt](../LeanGtk/Spec/Correctness/MacFieldPaste.lean) |
| Transfers | [mac_transfer_history, mac_transfer_execution, mac_transfer_controls, mac_panel_history](../LeanGtk/Spec/Security/ActivationHistory.lean) |
| Cap | `State.TransferTurn.dispatched` (cap is the budget, a longer reply is an error), `Trace.bound`, `Trace.read_abi` |
| Service | `decode_about`, `decode_menu`, `decode_fullScreen`, `decode_fullScreenRecord`, `fullScreen?_eq`, [menu_record](../LeanGtk/Spec/Security/MenuActivation.lean) |
| Choices | [menu_same_rows, menu_older_bounded, menu_choice_late](../LeanGtk/Spec/Correctness/MacMenuChoice.lean), [mac_menu_delivered, mac_menu_quiet](../LeanGtk/Spec/Correctness/MacMenuDelivery.lean) |
| Actions | [mac_ax_late](../LeanGtk/Spec/Correctness/MacAxLate.lean), `Snapshot.late_some`, `step_action`, `step_action_malformed` |
| Merging | [mac_loop_merges, mac_loop_ahead, mac_loop_unmerged](../LeanGtk/Spec/Correctness/MacMergeLoop.lean) |
| Refusals | [mac_refusals_harmless](../LeanGtk/Spec/Correctness/Refusal.lean) |

**Proved since this was written** in `Spec/Stability/MacTransferReaders.lean`, for the pasteboard, service and accessibility records,
their callers and the time of a turn (rows 8d.Pasteboard to 8d.time). The work is in the section [Work](#work). The list below is
the state before that.

**Open at 41e614a.** For `Transfer.decode`: layout, bounds, exact consumption. For the pasteboard: serial and operation match of
every completion, not only of a field paste. For `Service.decode`: tag 18 in both directions, and that
a valid menu record is accepted. For `Request.decode`: everything about the layout. For all three: work bounds. For the loop: the
bound in time.

## Work

One counting model for the three readers, that of the other protocol readers (`Wayland.Count`): one unit is one byte that is looked at or
copied, one field of fixed width, or one check. The counted reader gives the same result, also the same error. The bounds
hold for every sequence of bytes, also a refused one.

| Reader | Units | Statement |
|---|---|---|
| `Transfer.decode` | size + 18, and 2 above a limit | `mac_pasteboard_work` |
| `Pasteboard.State.receive`, without the callback of the application | 3·size + 25 | `mac_pasteboard_work` |
| `Service.decode`, with `Event.decode` and `Magnify.decode` | 520, and 1 for a size other than 128 | `mac_service_work` |
| `Ax.Request.decode` | 3·size + 16, and 2 above a limit | `mac_ax_request_work` |

`step` in the backend reads an action twice, once for its revision and once in `Snapshot.late`, so a delivered action costs twice this bound.
The search for the view and the action policy come after the reader and are not counted.

## Proposed statements

All are proved now under these names. The text is the proposal, and
[MacTransferReaders](../LeanGtk/Spec/Stability/MacTransferReaders.lean) has the statements as they are.

All go to `Stability/MacTransferReaders`, one theorem each. `Transfer.Op.words` is private and `Transfer.Reply`
has no encoder, so the first statement needs a public reference beside the decoder:
`Transfer.Reply.payload` (the bytes of a success, else empty), `Transfer.Reply.record : Reply → ByteArray` (the table above) and

```lean
/-- proposed, not elaborated -/
def Transfer.Reply.Fits (lim : Limits) (r : Transfer.Reply) : Prop :=
  let n := r.payload.size
  let kind : LimitKind := if r.op = .read then .clipboard else .paragraphBytes
  r.serial ≠ 0 ∧ (r.op = .write → n = 0) ∧
  n ≤ lim.get kind ∧ n ≤ Limits.default.get kind ∧
  32 + n ≤ lim.displayReply ∧ 32 + n ≤ Limits.default.displayReply
```

**`mac_pasteboard_bounded`** (primary, B-1, B-6, C-1), proposed:

```lean
def mac_pasteboard_bounded : Prop :=
  (∀ lim b r, Transfer.decode lim b = .ok r ↔ b = r.record ∧ r.Fits lim) ∧
  ∀ (μ ε : Type) (lim : Limits) (s waiting done : Pasteboard.State μ lim) (c : Transfer.Clock lim)
    (r : Commands.Receipt μ ε) (packet : Transfer.Packet) (b : ByteArray),
    s.dispatch c r = .ok (waiting,packet) →
    (∀ result, waiting.receive b = .ok (done,some result) →
      ∃ reply, Transfer.decode lim b = .ok reply ∧ reply.op = packet.op ∧ reply.serial = packet.serial ∧
        done.busy = false ∧ done.serial = waiting.serial ∧
        ((∃ m, result = .pasted m) ∨ (∃ t x, result = .field t x) → ∃ x, Pasteboard.Holds lim b x)) ∧
    (waiting.receive b = .ok (done,none) → done = waiting) ∧
    ∃ answer, (waiting.receive answer).isOk = true ∧ ∀ d, waiting.receive answer ≠ .ok (d,none)
```

* The equivalence gives exact consumption, the bounds and the refusal of every proper prefix and suffix at once,
  because `record` has one size for each payload.
* The last line is the successful run. A status 4 reply with the serial and operation of `packet` is a witness if
  `displayReply` ≥ 32, which `submit` checked.
* An error has no successor state by its type. The caller statement must say what the loop does with it.
* `.pasted (k text)` holds a message, so the relation of the message to the text needs the callback of `r.command`.
  Add it if the worker can state it without opening the private `Pending`.

**`mac_pasteboard_caller`**, proposed: for `s.plan t = .ok (.transfer (.submit packet) cap k)` with a pasteboard operation, a
successful `k bytes = .ok n` implies `bytes.size ≤ cap.toNat`, a completion of the board for `packet`, and that `n` differs from
the state after the receipt was taken off only in the board and in one of: one message, one field text, one count, nothing. Every other `bytes` gives an error. Start from
`State.plan_submit` and `State.TransferTurn.dispatched`.

**`mac_service_records`** (primary, B-1, B-6), proposed: for all `lim` and `b`,

* `Service.decode lim b = .ok (.menu revision tag (cause := cause))` ↔ `b = Service.menuRecord revision tag cause ∧ tag ≠ 0 ∧ revision ≠ 0 ∧ 128 ≤ lim.displayReply`;
* the same for `.appearance` with a public `appearanceRecord bits scale`, bits ≤ 7 and 1 ≤ scale ≤ 512, and the exact four fields;
* the same for `.about` and `.fullScreen on`;
* a record with tag 17, 18, 19 or 23 gives no other kind of input.

`mac_service_caller`, proposed: a decoding error of an `optional` record is the ordinary turn with one refusal; a decoding error of another record,
and an appearance that was not asked for, is the error of the turn. The target part cites `menu_choice_late` and `mac_menu_delivered`.

**`mac_ax_request_checked`** (primary, B-1, B-6), proposed: `Ax.Request.decode lim b = .ok q ↔ q.encode lim = .ok b`. By
reading, both directions make the same checks: `displayReply` against 24, 28 + n or 32, nonzero
identifiers, text and position. The coordinates fit Int32 because `side` is also checked against its default.
Add the consequence `b.size ≤ 28 + n` and the fields, so that the reader need not trust `encode`.
The target part is `mac_ax_late`, which already is the caller statement for `step`. Only the size gate in `State.wake` remains to be stated.

**Work.** Counted twins as in [randr_reply_work](../LeanGtk/Spec/Stability/X11SettingsReaders.lean): equal to the decoder, and a
bound on success and on failure. The bound is linear in `b.size` for a reply and an action, and constant for a service record.

### Counterexamples to the wording of the plan

| Wording | Counterexample | Statement to make instead |
|---|---|---|
| Bound the timeout of the pasteboard | A host call that does not return | Completion within D under H1 to H3 |
| Precise need-more for partial input | No reader here is given a part of a record | Every proper prefix is refused |
| Rejection leaves things as they were | A malformed action, reply or appearance ends the run | No accepted event and no successor state; counted only for optional records and older targets |
| Matching target (rejects stale ones) | An action of tree 1 on a button that tree 2 renamed is delivered. Test `renamed` | The same lifetime of the same view, and the checks of now |
| Service request identity | `Service.send` has no reply to match | The revision, by `menu_choice_late` |
| Fuzz macfiles, macime, macpinch | None of them gives LPB1, LAA1 or tags 17, 18, 19 and 23 to these decoders as its subject | Run them as asked, and add a target that does |

These are differences in the words, not reductions. The plan says "where supported" and "where applicable" for need-more and stale targets.
The timeout is the one requirement that cannot be met as written. It needs an entry in the ledger.

## Malformed variants, reproduction and remaining controls

The rows .test (2026-12-29) added the cases that this table calls missing, with bytes written by hand, and the fuzz target
`macwire` with kept inputs. The table is the state before that.

Tests are in [Transfers](../Tests/Mac/Transfers.lean), [Ax](../Tests/Mac/Ax.lean), [Loop](../Tests/Mac/Loop.lean),
[Menu](../Tests/Mac/Menu.lean) and the C files [AppKit.c](../Tests/Backend/AppKit.c) and [AppKitLean.c](../Tests/Backend/AppKitLean.c).

| Variant | Pasteboard | Service | Accessibility |
|---|---|---|---|
| Valid fixture | `copying`, `pasting`, `fieldPastes` | `serviceCodec`, `menuInput`, `about`, `appearance` | `codecs` (all 11 actions), `host` |
| Truncation at every boundary | Only LPN1, in `invalid`, and the empty reply in `fieldEnds`. **Missing for LPB1**: 1 byte and more | Only 127 bytes. **Missing for 0 to 126** | `codecs` |
| Oversized length | **Missing** for LPB1: length one more and one less than the rest, 2^32 − 1 | Fixed size | `malformed` |
| Limit −1, 0, +1 | One over the limit in `pasting`, and through the loop with the cap in `fieldEnds`. **Missing**: exactly at the limit | `displayReply` 127 in `serviceCodec` | Lowered limits in `malformed`. **Missing** at the limit, and through `State.wake` |
| Unknown tag, operation, status | LPN1 in `invalid`. **Missing for LPB1** | Causes in `serviceCodec`. An unknown tag belongs to `Event.decode` | Magic and mixed bits in `malformed`. **Missing**: 0 and 2048 |
| Units or encoding | `pasting`: bad UTF-8, NUL accepted | Scale 0 and 513, and the unknown bit 8, in `serviceCodec` | UTF-8, NUL and `side` in `malformed` |
| Reserved bytes | LPN1 in `invalid`. **Missing for LPB1** | All of menu, one of appearance. **Missing**: the other 111 of appearance | None exist |
| Trailing bytes | LPN1 in `invalid`. **Missing for LPB1** | `serviceCodec` | `codecs` |
| Stale or foreign request or target | `pasting`, `cancellations`. Through the loop a future serial and the wrong operation, in `fieldEnds`. **Missing** through the loop: an old serial | `older`, `forgotten`, `lateChoice`, `changedRows` | `older`, `newer`, `renamed`, `lifetimes` |
| Refusal by the caller | `fieldEnds`. **Missing**: failed copy and failed program read | `ordering`, `menuInput`. **Missing**: appearance that was not asked for | `unavailable`, `host`. **Missing**: a malformed action of an older tree |
| Native side | `transfers`, `transfer_order`, `encodings`, `arguments`, `full_queue` | `same_menu`, `causes` | `accessibility`, `bad_trees` |

An expiry between `clearContents` and `setString:` cannot be tested without a clock hook in the shim. None exists.

There are no kept seeds or regressions for these three readers. Add one fuzz target, for example `macwire`, with an independent
second reader for LPB1 replies, tags 17, 18, 19 and 23, and LAA1. It needs a module in `Tests/Fuzz/`, a kind in
[Corpus.lean](../Tests/Fuzz/Corpus.lean), a branch in [Fuzz.lean](../apps/Fuzz.lean), a step in [gate.sh](../scripts/gate.sh) and a row in
[fuzzing.md](fuzzing.md). `macpinch` is the nearest model, with kept cases.

## Grouping of the remaining rows

All rows write the same new Spec and Proofs file, so they cannot run beside each other without a conflict. The three decoders are
short, have a fixed layout and use lemmas that exist (`u32le_step`, `bytesN_step`, `bytesN_ok`). Most caller theorems exist.

| Worker | Rows | Reason |
|---|---|---|
| 1 | 8d.Pasteboard, 8d.Service, 8d.Ax, their .caller rows, 8d.time | One proof method and one file. The caller part is mostly citation. Time needs the pasteboard caller |
| 2 | The three .work rows and the three .test rows | One counting model and one fuzz target for all three. Both need only the final decoders |

That is two integration rounds for the 13 rows after this one, 7 and 6, with every requirement kept. The risk is in worker 1: the equivalence for `Transfer.decode` and the
caller statement of the pasteboard are the largest proofs. If that worker runs short, it should deliver the finished theorems and leave
8d.time with the pasteboard caller to worker 2, not split by reader. One worker for everything is not advisable: the
fuzz target and the counted twins are separate work of about the same size.
