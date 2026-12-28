# Phase 24: three more requests

The plan for the three issues that were open on 2026-12-27: #47, #48 and #49. All three come from
the viewer that leanpdf builds on lean-gtk. The task rows are in [progress.md](../progress.md),
"Phase 24"; this document has the design that the rows cite by section ("§").

It was written by reading the code at `8ef1487`, the head of pull request #50. That pull request was
merged on 2026-12-27 (`594e717`) while this plan was written, and closed #47. Nothing was built for
the plan. Two things were measured (§4.2): what an X server sends for AltGr and for a second layout
(`scripts/xkb-probe.py`), and whether it still reports a change of the layout once XKB is on
(`scripts/xkb-notify-probe.py`). The results decide the design of #48.

## 1. How to use this document

* The ledger row says what a task owns and needs. The section named in the row says what to build,
  what to state and how to check it. A brief gets that section, §2 and §3, and the text of the issue
  (`gh issue view N`).
* An "Enough" list is the issue's own list. A task is done when every item has a test or a statement
  by name, or is recorded as a known limit with its reason (CLAUDE.md, "never weakened silently").
* The defaults of §5 hold until the human says otherwise. On 2026-12-27 the human answered the
  defaults of phase 23 with "default it all, I'll trust you"; the entry in the ledger's Blocked list
  for this phase is there to be read, not to wait for.
* Names of new definitions are proposals. A task that finds a design here wrong stops, reports, and
  the orchestrator records the change in Decisions.

## 2. Issues and rows

| Issue | What is asked | Rows | Section |
|---|---|---|---|
| #47 | X11: a program that closes during a clipboard or drag transfer must not end this one | none to build (pull request #50, merged); 24.11 for the evidence | §4.1 |
| #48 | X11: AltGr types the third level (`@` and `€` on a German keyboard) | 24.1, 24.2, 24.3, 24.4 | §4.2 |
| #49 | Copy, cut and paste in a live text field | 24.5 to 24.10 | §4.3 |
| all | Documents, evidence, comments on the issues | 24.11 | §7 |
| all | Checks by hand | 24.12 | §7 |

## 3. Rules for every row

The rules of `docs/requests-plan.md` §3 hold here too. In short, and with what differs:

**Base.** The branch `phase-24-requests-2` was cut from `fix-47-peer-errors` (#50) and holds `main`
at `594e717`, in which #50 is merged. At the start of every wave: if `origin/main` has new commits,
`git merge --no-edit origin/main`. Never rebase.

**Machines.** Every row can be written on Linux, where the gate runs in full. Rows 24.8 and 24.9
change what the AppKit and the Win32 loop do; the CI jobs `macos` and `windows` check them. Such a
row is done when the gate passes here, and a red job of its wave becomes a row `24.cK` before
anything else is selected. No row of this phase changes a C shim, unless 24.8 or 24.9 finds that it
must; then it says so in its report.

**The public interface only grows.** `scripts/check-api.sh` must show additions only. This phase
adds one case to `HostInput` and one each to `Embed.Op` and `Embed.Input` (§4.3, decision D6); a
program that matches on all their cases must add one. It adds no case to `Cmd`, `RawEvent`,
`TextEvent` or `WindowEvent`. New fields of public records have defaults.

**Nothing from outside ends the program.** The reply to the new XKB requests and the text of a paste
go through a total, bounded decoder before other code sees them (B-1, B-6). What is refused is
counted, and the loop goes on.

**Shared files** (subagents report the lines, the orchestrator writes them): the registries of
CLAUDE.md, and `CHANGELOG.md`, `docs/safety.md`, `docs/property-map.md`, `docs/api-additions.tsv`,
`docs/api/`, `docs/requests-evidence.md`. `scripts/gate.sh` and `.github/workflows/ci.yml` are lists:
a row may add its lines.

**Issues.** The pull request body has a section "Issues": `Closes #N` once all rows of the issue are
done and its "How to check it" was run, `Part of #N` before. For #47 the line is "closed by #50".
When the last
row of an issue is done, comment on the issue with the names of its tests and statements. Never
close an issue by hand.

## 4. The issues

### 4.1 #47: a program that closes during a transfer (no row to build)

**Today.** Pull request #50 fixed it. It is merged, and the issue is closed. `Client.State.receivePeers` is a receiver around `receiveShared`: an
error for a request that itself named a window outside our ID grant, not a root and not of the
settings watch, ends only the transfer with that window (`SelectionPeer.leave`, `XdndPeer.leave`).

**Enough**, with what #50 has for each item:

| Item of the issue | Test or statement |
|---|---|
| An error for a request that only answers a foreign window ends that one transfer; the client stays open and still owns the text | `x11_peer_error_survives`, `x11_peer_subject`; `scripts/x11-clipboard.sh` (40 requestors that vanish, then a real paste) |
| The same in the middle of a long (`INCR`) transfer | `scripts/x11-requestor.py part`; `SelectionPeer.leave_watching`; the watch on `DestroyNotify` |
| Errors for the program's own windows stay terminal | `x11_peer_error_only`; `suite x11.selectionWire` and `suite x11.selectionPeer` |
| A drag source that closes after `XdndDrop` | `scripts/xdnd-peer.py --mode gone` and `vanish` in `scripts/x11-drop.sh`; `suite x11.xdndPeer`, "a source that closed ends only its own drag" |

**Other windows of other programs.** I looked for every request that can name one
(`changeProperty`, `sendEvent`, `getProperty`, `changeWindowAttributes`, `getWindowAttributes`,
`convertSelection`, `translateCoordinates`). Besides the clipboard and drags there is one user: the
settings watch, which reads the window of the XSETTINGS manager. It already survives `BadWindow` for
its own requests (`SettingsWatch.lean`, "BadWindow is recoverable only for a correlated operation on
the foreign settings window"), and #50 leaves those to it. Requests to the root stay terminal, as
the issue allows.

**What this phase does.** Row 24.11 runs the script of the issue five times against `demo-notes`
after a copy, then pastes into a second program, and puts the result and the table above into
`docs/requests-evidence.md`. Rows 24.7 and 24.2 add requests on X11: none of them may name a window
of another program without an entry in `Sequence.Operation.subject` (ledger, Gotchas, #47).

**Known limit, unchanged.** A drag source that closes without a word while the program waits for it
holds the drop target for up to 5 seconds.

### 4.2 #48: AltGr on X11 (rows 24.1 to 24.4)

**Today.** `Keymap.create` (`Backend/X11/Keymap.lean`) puts `Mode_switch` (`0xff7e`) and
`ISO_Level3_Shift` (`0xfe03`) into one `modeMask`. `Keymap.select` reads columns 2 and 3 of the key
when a bit of that mask is in the event's state. The connection never turns the XKB extension on.

**Measured** on Xvfb with xkb-data 2.42 (`scripts/with-xvfb.sh python3 -I scripts/xkb-probe.py de
de,ru us,de de,fr us,de,ru`). `ISO_Level3_Shift` is on modifier row 7 (Mod5, bit `0x80`) in every
layout. Columns of `GetKeyboardMapping`:

| Layout | Width | Key Q (24) | Key 2 (11) |
|---|---|---|---|
| `us` | 7 | `q Q q Q 0 0 0` | |
| `de` | 7 | `q Q q Q at Greek_OMEGA at` | |
| `de,ru` | 10 | `q Q Cyrillic_shorti Cyrillic_SHORTI at Greek_OMEGA 0 0 0 0` | |
| `de,fr` | 10 | `q Q a A at Greek_OMEGA ae AE 0 0` | `2 quotedbl eacute 2 twosuperior oneeighth asciitilde oneeighth 0 0` |
| `us,de` | 10 | `q Q q Q at Greek_OMEGA 0 0 0 0` | `2 at 2 quotedbl twosuperior oneeighth 0 0 0 0` |
| `us,de,ru` | 15 | `q Q q Q at Greek_OMEGA Cyrillic_shorti Cyrillic_SHORTI 0 …` | |

State of a press of Q, as a client without XKB and a client with XKB see it:

| Keyboard | Keys | Without XKB | With XKB |
|---|---|---|---|
| first layout | Q | `0x00` | `0x00` |
| first layout | AltGr+Q | `0x80` | `0x80` |
| first layout | Shift+AltGr+Q | `0x81` | `0x81` |
| second layout | Q | `0x80` | `0x2000` |
| second layout | AltGr+Q | `0x80` | `0x2080` |
| second layout | Shift+AltGr+Q | `0x81` | `0x2081` |

What follows from it:

1. **Without XKB the second layout and AltGr look the same.** Both arrive as Mod5. Today's reading
   (Mod5 selects columns 2 and 3) is right for the second layout and wrong for AltGr. The reading
   that the issue proposes (Mod5 selects columns 4 and 5) is right for AltGr and would break the
   second layout: with `de,ru`, the Russian й would become `@`. So the connection must turn XKB on.
   Then the state has the layout in bits 13 and 14, and Mod5 means the third level only.
2. **The columns are: first layout levels 1–2, second layout levels 1–2, then the further levels of
   the first layout, then those of the second, then the third layout.** How many further levels a
   key has in the first layout is not in the table. `de,ru` and `us,de` give the same shape for Q,
   but `at` belongs to the first layout in one and to the second in the other. So the core table
   answers a keyboard with one layout exactly, and a keyboard with two only in part.
3. **`XkbGetMap` gives the symbols by layout and level for each key.** With it the answer is exact
   for up to four layouts. This is the "nice to have" of the issue.

**Change, in four rows.**

*Row 24.1, the key table (pure).*

* `Keymap` gets `level3Mask` (the modifier rows 3 to 7 that hold a key with `ISO_Level3_Shift` in
  any column) beside `modeMask` (the rows with `Mode_switch`), and a flag `xkb : Bool`, an argument
  of `create` and `ofReplies` with the default `false`.
* With `xkb = false`, `select` reads as today: one mask of both symbols, columns 2 and 3. Keep
  today's function as the reference (`selectCore`) and state that the two are equal (Spec first).
  A server without XKB has no third level, and a server that has XKB but would not turn it on for
  us sends what the second table shows in its middle column.
* With `xkb = true`: the layout is `g = (state >>> 13) &&& 3`, the third level is
  `state &&& level3Mask ≠ 0`, and `modeMask` is not read. The pair of columns is 0–1 for the first
  layout, 2–3 for the second, 4–5 for the third level of the first, 6–7 for the third level of the
  second. If the pair of a third level is empty or outside the width, the key reads as without
  AltGr (the issue's second item). If the pair of the second layout is empty, the first layout is
  read. A third or fourth layout reads as the first; this is the known limit that row 24.4 removes.
* Shift, Caps Lock, Num Lock and the keypad choose inside the pair exactly as today.
* Tests in `Tests/X11/Keymap.lean`: the rows of the first table with the states of the second, for
  both values of `xkb`. Expected with `xkb = true`: `de` AltGr+Q `@`, Shift+AltGr+Q `Ω`, AltGr+E
  `€`; `us` AltGr+Q `q`; `de,ru` second layout Q `й`, AltGr+Q `й`; `de,fr` second layout AltGr+Q
  `æ`. One case is wrong on purpose and says so: `us,de`, second layout, AltGr+Q gives `q` and not
  `@`, until 24.4.
* Statements (S/P `Correctness/X11Keymap`, B-6): `x11_keymap_core` (a table made with
  `xkb = false` selects as `selectCore` for every key and state); `x11_keymap_level3` (with XKB, the
  first layout, the third-level bit and a pair 4–5 that is not empty, the symbol is column 4, or
  column 5 with Shift, when the key is not a keypad key under Num Lock); `x11_keymap_plain` (where
  the pair of the third level is empty, the event is the one without the bit).

*Row 24.2, turn XKB on.*

* At the start, with the other extensions: `QueryExtension "XKEYBOARD"`, then `UseExtension`:
  8 bytes, the major opcode, minor 0, length 2, `wantedMajor = 1`, `wantedMinor = 0` as 16-bit
  numbers. The reply has 32 bytes: `supported` in byte 1, then the server's version after the
  length. The layouts are in `/usr/include/X11/extensions/XKBproto.h` (`xkbUseExtensionReq`,
  `xkbUseExtensionReply`); read them there, do not pin the header.
* A new case of `Sequence.Operation` and of the reply kinds, on the model of `.shm` and its
  `queryVersion`. `Client.State` remembers the answer. No extension, or `supported = 0`: `xkb`
  stays `false`, the program runs as today, and nothing is counted as an error.
* The key table is made with the answer. If the tables arrive first, they are made again.
* **Every reader of an event's state must ignore bits 13 and 14.** With XKB on, key, button,
  motion, enter and leave events carry the layout there. Find the readers (`Translate.lean`,
  `Keymap.modifiers`, the pointer and drag code, what `InputMethod.lean` passes to IBus) and add a
  test that a pointer event with state `0x2000` translates as with `0x0000`.
* **`MappingNotify` stops when XKB is on, so this row also subscribes to the events of XKB.**
  `Translate.lean` makes the tables again when `MappingNotify` arrives. Measured on Xvfb with
  `scripts/with-xvfb.sh python3 -I scripts/xkb-notify-probe.py`, a client on a bare socket, for
  `setxkbmap de` and then `setxkbmap us,de`:

  | Client | Events after each change |
  |---|---|
  | without XKB | 2 `MappingNotify` (modifier, keyboard) |
  | `UseExtension` only | none |
  | `UseExtension` and `SelectEvents` | 3 `XkbNewKeyboardNotify` |

  Without this a layout changed while the program runs would no longer be followed, which works
  today. After a positive `UseExtension` the client sends `SelectEvents` (minor 1, 16 bytes, length
  4: `deviceSpec = 0x100`, `affectWhich = 3`, `clear = 0`, `selectAll = 3`, `affectMap = 0xff`,
  `map = 0xff`) for `NewKeyboardNotify` (0) and `MapNotify` (1). Both come as one event code, the
  `first_event` of `QueryExtension`, with the kind in byte 1. A total decoder of the 32 bytes
  (B-1) reads the kind and nothing that it does not need; every other kind is ignored. Either event
  does what `MappingNotify` does: the tables are made again, and several in a row need one refresh.
  A sent event (`SendEvent`) is not trusted, as today. `MapNotify` was not seen in the measurement;
  check it with a change of one key (`xmodmap`), or say that it was not checked. `MappingNotify`
  stays handled, for a server without XKB.
* XKB is used only if both requests were sent. The table must not read bits 13 and 14 before the
  answer to `UseExtension` is there.
* `scripts/x11-keys.sh`, in the gate and under `scripts/with-xvfb.sh`, with `demo-notes` or another
  demo with a text field and the read-back that `scripts/x11-notes.sh` uses. Keys are sent by
  keycode through XTest from a Python peer (take the calls from `scripts/xkb-probe.py`), AltGr as
  keycode 108. Cases: `de`: AltGr+Q, AltGr+E, Shift+AltGr+Q, AltGr+7 give `@`, `€`, `Ω`, `{`. `us`:
  Q gives `q`. `de,ru` with the second layout locked (`XkbLockGroup` from the peer): Q gives `й`;
  back in the first, AltGr+Q gives `@`. A change of the layout while the program runs (`us`, then
  `de`) is followed. The script skips with a message if `setxkbmap` is missing; add the package
  that has it to the `gate` job of `.github/workflows/ci.yml`, so that CI does not skip.
* Statements (S/P `Correctness/X11Xkb`): the request decodes back to its fields (B-2); the reply
  decoder is total and reads 32 bytes (B-1); a client that got no or a negative answer issues and
  receives exactly as before (the conservativity of this row); the event decoder is total, and an
  event of the extension makes the tables again exactly when it is one of the two kinds and was not
  sent by another client.

*Row 24.3, the symbols by layout (pure, new files).*

* `Backend/X11/XkbMap.lean`: the request `XkbGetMap` (28 bytes, minor 8, length 7,
  `deviceSpec = 0x100`, `full = 0x0002` for the key symbols, all other fields 0) and a decoder of
  its reply. After the header come, for each key from `firstKeySym`, `nKeySyms` records of
  `ktIndex[4]`, `groupInfo`, `width`, `nSyms` (16 bits) and `nSyms` symbols of 32 bits
  (`xkbGetMapReply`, `xkbSymMapWireDesc`). The number of layouts of a key is the low four bits of
  `groupInfo`; the symbol of layout `g` and level `l` is at `g * width + l`.
* The decoder is total and bounded: it refuses a reply where `nSyms ≠ layouts × width`, where a
  count passes the length of the reply or a limit from `Limits`, where the key range is outside the
  one of the setup, or where a part other than the key symbols is present.
* A layout that a key does not have is found as the server says in bits 6 and 7 of `groupInfo`:
  wrap around, clamp to the last, or go to the layout named in bits 4 and 5.
* Tests with replies built by hand for the rows of the first table, a truncated reply, counts that
  lie. Statement (S/P `Stability/X11XkbMap`,
  B-1): the decoder never reads past the reply, and what it returns has `layouts × width` symbols
  for every key.

*Row 24.4, use them.*

* After a positive `UseExtension`, and whenever the tables are made again, the client also asks
  `XkbGetMap`. `Keymap.ofXkb` makes a table from the answer and the modifier table; `select` is the
  same function over a common lookup "symbol of key, layout, level". Level is 0 or 1 by Shift, plus
  2 for the third level; a level that the key does not have, or `NoSymbol` there, drops the third
  level first.
* A reply that is refused is counted, and the table of row 24.1 stays in use.
* Mutated replies of `XkbGetMap` and `UseExtension` in the fuzz target of the X11 extensions
  (`Tests/Fuzz/X11Ext.lean`).
* The wrong case of 24.1 becomes right: `us,de`, second layout, AltGr+Q gives `@`. Add to
  `scripts/x11-keys.sh`: `us,de` with AltGr+Q in the second layout; `us,de,ru` with Q in the third.
* Statement (S/P `Correctness/X11XkbKeys`): for a key with the layout and the level present,
  `select` gives the symbol at `g * width + l` of the decoded reply.
* **Known limits, for `docs/safety.md`:** the key types are not read, so the level comes from Shift
  and the third-level modifier only, with Caps Lock by case as today; a fifth level and above is
  never reached; a state that a real key type maps otherwise (Caps Lock as a level on a keypad
  type, for example) reads as the plain rule says.

**Enough** (the issue's list): `ISO_Level3_Shift` selects the third level, with Shift choosing
(24.1, 24.2); `Mode_switch` keeps columns 2 and 3 (24.1, without XKB); a key without a third level
behaves as without AltGr (24.1); the third level of the second layout (24.3, 24.4).

**Check.** The issue's table as a test of `Keymap.select` (24.1), `scripts/x11-keys.sh` (24.2,
24.4), and by hand with `setxkbmap de` (24.12).

**Not in this phase.** Wayland (`Backend/Wayland/XkbKeymap.lean` reads its own table from the
compositor; nobody reported a fault there). The key types of XKB. Compose and dead keys are not
changed; a dead key on a third level goes through the same lookup.

### 4.3 #49: copy, cut and paste in a live field (rows 24.5 to 24.10)

**Today.** The router owns the text of a field that has the focus: `Route.State.editor` for
`TextField` and `SecureField` (a `TextInput`), `Route.State.multiline` for `TextEditor.editable`
(an `EditorInput.State` for each owner). A key goes to the text first, then to the program's
shortcuts (`Shortcut.route`, "Text input gets first refusal"). `editKey` and `EditorInput.editing`
know undo, redo and select all, but not C, X and V, so those fall through to the program, which
cannot see the selection. `TextField.shortcut`, `copy`, `cut`, `paste` and `insert` exist as hooks
with their theorems (`copy_secret`, `copy_empty`, `insert_text`), but nothing calls them for a live
field.

There is a second gap, which decides the design of paste. The router's output has only messages
(`Route.Output.emissions`). Every host answers a clipboard read by calling `reply : String → μ` and
queueing that message (`X11/Multi.lean` `delivery`, `Mac/Pasteboard.lean` `Pending.paste`,
`Win/Loop.lean` `replies`, `Embed.Op.clipboardRead`). A message goes to the program, never to the
router's editor. So a paste into a live field needs a new way back.

**Change.** The field handles the three keys itself (the issue's first alternative, decision D4).

*Row 24.5, copy and cut (pure; no host changes).*

* The chord is `TextField.shortcut`: a press, not a repeat (since the check by hand on macOS, a repeat of V too), Control or ⌘, no Alt, no Shift, the
  letter C, X or V. When a live field has the focus (`editor` or the focused owner of `multiline`),
  the router consumes the chord before the program's shortcuts, as it does for undo. While a
  composition is open (pre-edit or local Compose), the key is consumed and does nothing.
* `Route.Output` gets `clips : List Clip`, empty by default, with
  `Clip.write (token : UserActivation) (text : String)` and, for row 24.6,
  `Clip.read (ticket : Nat)`.
* **Copy:** nothing if the selection is empty or the field is secret; else
  `Clip.write token selected`. The token is the one that `Activation.State.observe` issued for this
  key event. Today it reaches the router only inside `Config.during token` (the two callers of
  `receive` in `Route.lean`); `during` keeps it in a new field of `Config` with the default `none`.
  An event without a token writes nothing.
* **Cut:** as copy, and the selection is deleted by one edit (`input.edit (.insert "")` for one
  line, `EditorInput.State.command (.edit (.insert ""))` for several), which sends `onChange`. One
  undo brings text and selection back. If there is nothing to write, nothing is deleted.
* `EditorInput.State.selected : String`, the selected text. The clipboard policy stays out of
  `EditorInput`, as its module text says.
* `Host` (and `Windows` for each window) turns each `Clip.write token text` into
  `Cmd.clipboardWrite token text` and gives it to `Commands.run` before the commands that `update`
  returns for the same event. So it passes the same gate (`Cmd.execute`), gets the same receipt and
  reaches every host as a program's own copy does. No host changes.
* `UITest` gets a clipboard: a write that passed the gate sets it, `UITest.clipboard` reads it,
  `UITest.setClipboard` stands for another program. `Backend/Headless.lean` the same.
* Statements (S/P `Security/FieldClipboard`):
  `field_copy_gate` (C-1): every write the router asks for carries the token issued for the event
  it is handling, and `Cmd.execute` accepts it at that moment (from `Activation.minted`).
  `field_copy_secret` (X-6): with a secret field in focus, `clips` has no write, for every event.
  `field_copy_empty`: an empty selection gives no write and changes nothing.
  `field_cut_once` (H-10): after a cut the text is the old text without the selection, the write
  has exactly the selected text, and one undo gives the old text and selection.
  `field_keys_same`: `clips` is empty unless the event is a key with a field chord and a live field
  has the focus; for every other event the output is what it was before this row.
* Tests in `Tests/App/FieldClipboard.lean` with `UITest`: select a word in `TextEditor.editable`
  and copy; the same in a `TextField`; cut and undo; a `SecureField` leaves the clipboard alone for
  copy and cut; an empty selection; a program shortcut on Control+C fires when no field has the
  focus and does not when one has.

*Row 24.6, paste (pure).*

* On the paste chord the router remembers `pasting := some (ticket, owner)` and puts
  `Clip.read ticket` out. Tickets count up. A new paste replaces the open one, so at most one is
  open.
* `Host` turns `Clip.read ticket` into `Commands.Request.fieldPaste ticket`. No `Cmd` makes this
  request, so a program cannot ask for it. It takes the clipboard slot as `.clipboardRead` does
  (`Clipboard.accepted`). It needs no activation, like `Cmd.clipboardRead`.
* The answer comes as `HostInput.pasted (ticket : Nat) (text : String)`; in `Windows`, to the window
  that asked. The router inserts only if `pasting` has this ticket, the field of that owner is
  still live and has the focus, and no composition is open. Then: `TextField.insert` for one line
  (which makes it one line), `command (.edit (.insert text))` for several; one edit, one undo step,
  `onChange` once. In every other case nothing changes. `pasting` is cleared when its ticket
  answers.
* Over a limit of the buffer the edit fails as a whole: text, selection and history stay, and the
  error is in the output's `errors`.
* `Headless` and `UITest` answer `fieldPaste` with their clipboard text.
* Every other match on all cases of `Commands.Request` (the native loops, `Embed.operation`) gets
  the new case in this row as a request that the host refuses and counts, so that the build passes.
  Rows 24.7 to 24.10 replace that.
* Statements (S/P `Security/FieldPaste`): `field_paste_once` (H-10, T-3): an accepted answer changes the field
  that asked by exactly one insertion at its selection (of `Field.singleLine text` in one line),
  and one undo restores it. `field_paste_refused`: an answer that does not fit changes neither
  text, selection nor history. `field_paste_stale`: an answer with another ticket, without an open
  paste, for a field that lost the focus or was replaced, or during a composition changes nothing
  but `pasting`.
* Tests: the check of the issue, select a word in an `editable`, copy, move the caret, paste; paste
  over a selection; paste text with line breaks into a `TextField`; paste into a `SecureField`
  (allowed); paste over the limit; focus moved before the answer; two pastes, answers in the wrong
  order.

*Rows 24.7 (X11), 24.8 (macOS), 24.9 (Windows), 24.10 (embedding).* Each host learns the one new
request and gives the validated text back as `HostInput.pasted` and not as a message.

* **X11:** `Clipboard.request` and `Multi.beginSelection` read for `.fieldPaste` as for
  `.clipboardRead`; `Multi.delivery` hands the text to the window of the request. In
  `scripts/x11-clipboard.sh` or beside it: two programs with a field each; type, select a word,
  Control+C in one, Control+V in the other, read back; cut; a secure field; then the vanished
  requestors of #47 still pass.
* **macOS:** `Pasteboard.Pending` gets a case for the ticket; the loop passes the answer on.
  `Tests/Mac/Transfers.lean`; in `scripts/test-macos-driver.sh` a field with made ⌘C and ⌘V key
  events, checked against the real pasteboard with `pbpaste` and `pbcopy`. The program's menu rows
  have no key equivalents in the system menu (`lgtk_appkit.m`, `keyEquivalent:@""`), so ⌘C reaches
  the view as a key; say in the report if that turns out wrong.
* **Windows:** in `Win/Loop.lean` the continuation of `.paste` collects answers for the router
  beside `replies`. `scripts/win-clipboard.py` and `scripts/test-win.sh`.
* **Embedding:** `Embed.Op.fieldPaste (ticket)` and `Embed.Input.pasteReply (ticket) (text)`; a
  paragraph in `docs/embedding.md`.
* **Wayland** has no clipboard at all today (`Wayland/Loop.lean`, "Wayland desktop services"). The
  keys are consumed, the requests are counted as refused. A known limit for `docs/safety.md`.

**Enough** (the issue's list): the live editor handles copy, cut and paste through the activation
check of `Cmd.clipboardWrite` (24.5, 24.6, `field_copy_gate`); one paste is one undo step
(`field_paste_once`); a paste over a limit is refused without a change (`field_paste_refused`); an
empty selection leaves the clipboard alone (`field_copy_empty`); a `SecureField` never puts its
text on the clipboard (`field_copy_secret`); single-line and multi-line fields (both in 24.5 and
24.6); all three systems (24.7 to 24.9).

**Check.** The `UITest` of the issue (24.6); between two programs on X11 (24.7); in the CI jobs
`macos` and `windows` (24.8, 24.9); by hand (24.12).

**Not in this phase.** Commands for the rows of an Edit menu (a program cannot yet tell the focused
field to copy when a menu row is clicked; it needs new cases of `Cmd`, decision D7). The PRIMARY
selection and the middle button on X11. Control+Insert, Shift+Insert and Shift+Delete. The
display-only `TextEditor`, whose selection the program holds and can copy itself.

## 5. Decisions with their defaults

| | Question | Default |
|---|---|---|
| D1 | #47 has pull request #50. Build more? | No. #50 is merged and closed the issue; the phase adds evidence only. |
| D2 | #48: turn the XKB extension on for the connection? | Yes. Measured: without it AltGr and a second layout cannot be told apart. With it, key and pointer events carry the layout in bits 13 and 14 of their state. |
| D3 | #48: read the symbols with `XkbGetMap` (the issue's "nice to have")? | Yes, rows 24.3 and 24.4. Measured: the core table gives `q` for AltGr+Q in the German half of `us,de`. |
| D4 | #49: who handles the keys? | The field itself. It takes Control or ⌘ with C, X and V before a program's shortcut on the same chord, as it does for undo. |
| D5 | #49: when does a cut delete? | At once, as one undo step. If the system then fails to take the text, it is gone from the field until undo. The gate cannot refuse, because the token is of the same event. |
| D6 | #49: how does the pasted text come back? | `HostInput.pasted`, with `Embed.Op.fieldPaste` and `Embed.Input.pasteReply`: new cases of three public types. A program that matches on all cases of one of them must add a case. |
| D7 | #49: commands for an Edit menu? | Not in this phase. A new case of `Cmd` stays for ever, and the issue does not ask for it. |
| D8 | #49 on Wayland? | Not built; there is no clipboard on Wayland yet. |

## 6. Order of work

Two chains that share no file, and one row of new files:

* **Keys:** 24.1 → 24.2 → 24.4. Row 24.3 creates only new files and can run in the first wave; 24.4
  needs it.
* **Fields:** 24.5 → 24.6 → 24.7, 24.8, 24.9, 24.10. The four host rows own different files.
* 24.4 and 24.7 both work in `Backend/X11/`, on different files (`Keymap`, `Client`, `Translate`
  against `Multi` and `App/Clipboard.lean`). If one of them finds that it needs a file of the
  other, they go into different waves.

A possible sequence with at most three worktrees a wave: (24.1, 24.5, 24.3), (24.2, 24.6),
(24.4, 24.7, 24.8), (24.9, 24.10), 24.11.

## 7. The end of the phase

**Row 24.11** (the orchestrator). `docs/requests-evidence.md` gets a table for each of the three
issues, one line for every item of "What would be enough" with its test or statement, and the
names are checked against the sources. `docs/safety.md`: the keyboard of X11 (XKB is used for the
layout and the level, the limits of §4.2), the clipboard in fields (who can write, the limit of a
cut, Wayland), the reading of C-1 (a key in a field is a user action that writes the clipboard
without the program). `docs/property-map.md`, `CHANGELOG.md`, a paragraph in the tutorial that copy
and paste work in fields without code. Run the "How to check it" of every issue and put commands and
results into the pull request. Comment on the issues.

**Row 24.12 [human].** None of these stops the phase; what is not done is listed under "Never
tried" in `docs/safety.md`.

1. X11 with a real German keyboard: AltGr with Q, E, 7, 8, 9, 0, ß and + give `@ € { [ ] } \ ~`.
2. X11 with two layouts and the desktop's own switch: both type their letters, AltGr works in
   each, and a switch while a field has the focus is followed.
3. A dead key on a third level: with `de`, AltGr+ü and then A give `ä`.
4. Copy a word from a field of a lean-gtk program into another program and back, on X11, on macOS
   (TextEdit) and on Windows (Notepad). Cut, then undo.
5. A password field: copy and cut put nothing on the clipboard; paste works.
6. Paste a long text and a text with line breaks into a one-line field.
7. Start a composition with an input method, press paste, finish the composition.
