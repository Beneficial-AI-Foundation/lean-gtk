# Phase 26: a choice in the macOS menu bar is not lost

The plan for issue #54: "macOS: a menu choice is lost when a frame is drawn before the loop reads
it". Today a choice in the menu bar of macOS gives no message, and leaves no trace, if the program
draws a frame between the user's click and the moment the loop reads the choice. After this phase
such a choice reaches the program as long as its row still means the same, and a choice that is
dropped after all is counted. The task rows are in [progress.md](../progress.md), "Phase 26"; this
document has the design that the rows cite by section ("§").

**Since 2026-12-28 this is the first part of phase 26.** The second part is
[macos-frames-plan.md](macos-frames-plan.md), for the issues #59, #60 and #61. Both are one pull request
with `main` as its base (phase 25 is merged); its rows 26.7 to 26.16 and the order of all rows are
there, in §8. Where this document says "stacked on #55" or names pull request #56, read: the pull
request of phase 26.

It was written by reading the code at `2f1eb65` (the head of pull request #55, phase 25, which holds
`main` at `e85bc07`). Nothing was built for the plan. One thing was run (§3): a program of 40 lines
against the pure macOS backend, which shows the loss. No Mac was at hand, so nothing here was
measured on a real menu.

## 1. How to use this document

* The ledger row says what a task owns and needs. The section named in the row says what to build,
  what to state and how to check it. A brief gets §3, §4, §6 and the section of its row.
* The defaults of §7 hold until the human says otherwise. The entry in the ledger's Blocked list for
  this phase is there to be read, not to wait for (the answer of 2026-12-27, "default it all, I'll
  trust you", is taken to cover them).
* Names of new definitions, statements and files are proposals. A task that finds a design here
  wrong stops, reports, and the orchestrator records the change in Decisions.
* A requirement that cannot be met as written is never weakened silently: leave it out, record the
  obstacle, split the row (CLAUDE.md).

## 2. What is asked, and the rows

The issue asks for three things. "Keep the protection" (an old action must not hit a new row in the
same slot), "do not drop a choice whose row still means the same", and "if a choice is dropped after
all, an event or a counter would let a program notice it".

| What | Rows | Section |
|---|---|---|
| The menu keeps its revision while its rows are the same, and a choice of an older menu finds its row by its keys (pure) | 26.1 | §5.3 |
| The backend and the loop use it, and count a choice that finds no row; the stand-in for AppKit | 26.2 | §5.4 |
| A real menu: choices while the program draws | 26.3 | §5.5 |
| The same loss for an accessibility action (not in the letter of the issue, D8) | 26.4 | §5.6 |
| Documents and evidence | 26.5 | §9 |
| Checks by hand on a Mac | 26.6 | §9 |

## 3. What was found

**The loss, reproduced.** The program of §10 has a menu with one row, "Zoom out", and draws a frame
for every picture that arrives. `lake env lean` on it, in a checkout that was built at `2f1eb65`,
prints on 2026-12-28:

```
start: model (0, 8), requests 1
choice of revision 1, read at once: model (0, 7), refused 0
a picture arrived: model (1, 8), frame 1, menu requests 1
choice of revision 1, read after that frame: model (1, 8), refused 0
choice of revision 2, read after that frame: model (1, 7), refused 0
```

The model is (pictures, zoom). The same record zooms out when the backend reads it at once (line 2).
When one frame is drawn first, it does nothing (line 4): the zoom stays 8, and `refused` stays 0.
Only a record with the new revision works (line 5), and the shim stamps a choice with the revision
that the row had at the click.

**F1. The revision counts frames.** `Backend.commit` calls `Menu.Snapshot.publish` for every
published frame (`LeanGtk/Backend/Mac/Backend.lean:113`), and `publish` adds one to the revision
"even if labels are unchanged" (`Menu.lean:128`). `Snapshot.target` answers `none` for every
revision but the current one (`Menu.lean:58`).

**F2. The drop is silent.** `Backend.accept` has
`let some (activation,msg) := s.menu.choose … | return (s,.pump)` (`Backend.lean:203`). Nothing is
added to `refused`, so `Loop.Stats.refused` does not count it.

**F3. When it happens on a Mac** (from the code, not measured). `-[LGTKCommand choose:]` runs on the
main thread and puts a record with the revision of its item into the queue
(`c/macos/lgtk_appkit.m:316`). The worker publishes frames on its own thread. A choice is lost when
the worker publishes a frame between that moment and its reading of the record: while it computes or
presents a frame, or when an answer of a task or a timer is handled first. A program at rest loses
nothing. A program that draws all the time loses a share of the choices that grows with the time
its frames take.

**F4. The suite states the loss as wanted.** These tests pass today and say that the choice is
dropped. Each of them changes in this phase, and each change is named in the report of its row:

| Test | What it says today |
|---|---|
| `Tests/Mac/Menu.lean`, `stale` | after a second `publish` of the same table, `lookup 1 1` is `none` |
| `Tests/Mac/Loop.lean`, `menuInput` | the second click with revision 1 leaves the model at 1 |
| `Tests/Mac/Loop.lean`, `menuToken` | "the row of the old revision is gone" |
| `Tests/Mac/Loop.lean`, `appearance`, `failedPublication` | the packet after a frame has revision 2 |
| `Tests/Mac/Loop.lean`, `stagedClick` | "A click read at a timer deadline can become obsolete before delivery" |
| `Tests/Mac/Loop.lean`, `nativeServices` | one menu request for every frame |
| `Tests/Backend/AppKitDriver.c`, the window that opens panels | "the row that is chosen has a new revision every time", and a record with the revision before is dropped; `lgtk_mac_service` asks for `revision == ++menus` |
| `Tests/Mac/Ax.lean`, `host` | a press with revision 1 after the frame of a focus change is ignored |

**F5. The shim already does its part.** `lgtk_mac_service` keeps the installed menu when headings,
labels, tags and enabled flags are the same, and only gives its items the new revision
(`lgtk_appkit.m:389`), because macOS closes an open menu when the bar is replaced. An item that
macOS still tracks after a replacement keeps its old revision (`lgtk_appkit.m:305`). So the shim
needs no new code. What is wrong is on the Lean side: the revision says "this frame", and it should
say "these rows".

**F6. Messages never leave Lean.** The shim knows titles, tags and flags. The messages of the rows
(`targets`) stay in the snapshot. So Lean can give the rows new messages without telling the shim.

**F7. Accessibility has the same loss.** `Ax.Snapshot.prepare` adds one to its revision for every
frame (`Ax.lean:148`). The macOS backend reads an action with `Ax.Snapshot.current`
(`Backend.lean:176`), which answers `none` for an older revision, and the backend then goes on
without a count. `Ax.Snapshot.late`, which sends such an action to the same view of the tree of now,
exists and has its theorem (`late_some`); only Windows uses it (`Win/Uia.lean:80`). Read from the
code and from the test of F4; not reproduced by a run of its own.

**F8. Other systems.** Windows, X11 and Wayland have no menu of the system: a `MenuBar` is drawn
inside the window, and its clicks are ordinary input, read against the tree at delivery. Nothing
changes there.

## 4. Today

* `LeanGtk/Backend/Mac/Menu.lean` (172 lines). `Snapshot` has `revision`, `groups` (what the shim
  gets: for each group a key, a title and its rows; for each row a key, a title, a hint, a tag and
  `enabled`) and the private `targets` (for each tag the message and `Command.activated`, `none` for a
  disabled row). `publish table title` checks keys, counts and sizes, numbers the rows from 1 in the
  order of declaration, and returns the next snapshot with the packet `LGM1`. `target`, `lookup` and
  `choose ledger revision tag cause` answer only for the current revision. `lookup_stale` is the
  theorem for that.
* `LeanGtk/Spec/Security/MenuActivation.lean`: `menu_activation_mint`, `menu_choice`, `menu_record`,
  `menu_activation_trace`. `menu_choice` is about `choose`, and its first part is
  `revision ≠ s.revision → s.lookup revision tag = none`.
* `LeanGtk/Backend/Mac/Backend.lean`. `commit` (line 91): for a published frame it builds the table
  from the model, calls `publish`, installs the table on the keyboard route, and puts one
  `Service.Request.menu` into `requests`. For a frame that was not published the menu stays as it is.
  `accept` (line 165): a record of tag 17 is decoded by `Service.decode` (`menu_record`), and then
  `choose` decides. A message goes through `Host.enqueue` and a `.pump`.
* `LeanGtk/Backend/Mac/Service.lean`: `menuRecord revision tag cause` is the only record of a choice;
  `Service.send` gives the shim the titles (with the hint), tags and flags. Tag 17 is in
  `Service.optional`: a malformed record is counted and does not end the run.
* `LeanGtk/Backend/Mac/Loop.lean`: `Stats.refused` and `Stats.refusal` (line 100). The loop sends the
  requests of a turn after the frame, before effects and further input.
* `c/macos/lgtk_appkit.m`: `LGTKCommand` (an `NSMenuItem` with `revision` and `owner`), `choose:`,
  `lgtk_mac_service`. `c/macos/lgtk_menu.inc`: the application menu and `lgtkInstallMenu`.
* Tests. `Tests/Mac/Menu.lean` and `Tests/Mac/Loop.lean` are pure. `Tests/Backend/AppKitDriver.c` is
  a stand-in for AppKit under the real Lean worker (`scripts/macos-fixtures/Client.lean`); it runs on
  Linux in the gate through `scripts/test-macos-driver.sh`. `Tests/Backend/AppKit.c` tests the shim
  alone on a Mac (`scripts/macos-smoke.sh`, CI job `macos`), with `lgtk_test_select`, which calls
  `performActionForItemAtIndex:` on the installed menu. `scripts/macos-fixtures/Field.lean` with
  `FieldKeys.m`, `FieldKeysLean.c` and `FieldFake.c` is the model for a Lean program that drives a
  real window through a helper of its own: first with a stand-in on every system, then on macOS with
  AppKit.
* `docs/safety.md` (line 712): "A revision comes with every published frame."

## 5. The design

### 5.1 What is built and what is not

Built:

* **The revision stands for the rows that the shim shows.** It advances only when a group or a row
  changes: a key, a title, a hint, a tag, an enabled flag, or their number or order. A frame with the
  same rows gives the rows their new messages and sends nothing to the shim (F6).
* **A choice of an older menu finds its row by its keys.** The snapshot remembers the rows of the
  last `Menu.remembered` = 4 menus before the current one. For a choice of one of them, the row with
  that tag there is looked up, and then the row of now in the group with the same key that has the
  same key, the same title and the same hint. If both are enabled, the choice is that of the row of
  now.
* **A choice that finds no row is counted** in `Stats.refused`, with the reason
  `Error.notFound "row of a menu choice"`.
* **The same for an accessibility action** of an older tree on macOS (row 26.4, D8).

Not built:

* A message to the program about a dropped choice (D5).
* A change of what the shim does. An open menu still closes when a row changes (F5).
* Keeping the message that a row had at the moment of the click (D2).
* Anything for Windows, X11 or Wayland (F8).

The bounds: at most 4 older menus are kept, each within the limits of one menu (`Limits.children`,
`Limits.nodes`, `Limits.displayReply`). Finding the row of an older menu reads one older menu and
the menu of now once.

### 5.2 The rule

For a record with revision `r`, tag `t` and cause `c`:

| Case | What happens |
|---|---|
| `r` is the revision of now | Row `t` of now, as today (`choose`) |
| `r` is one of the remembered menus; row `t` there was enabled; the menu of now has a group with the same key, and in it a row with the same key, title and hint, which is enabled | That row of now: its message of now, and a token under the conditions of `choose` |
| Anything else: `r` is not remembered or is in the future, the tag is unknown, the row was or is disabled, or its group, key, title or hint is gone or changed | No message and no token. Counted once |

The protection of `lookup_stale` stays. The tag of an older menu is never used as a place in the menu
of now: the row is found by its keys and its text. So an old action cannot reach another row that
now sits in the same slot.

### 5.3 The menu, pure (row 26.1)

`LeanGtk/Backend/Mac/Menu.lean`. Everything is added; `publish`, `target`, `lookup`, `choose` and
`lookup_stale` keep their types and their meaning, and `menu_choice` keeps its text (D6).

* `Menu.remembered : Nat := 4`, with the reason in its docstring: each change of the rows needs a
  frame of its own, a choice waits for a few frames at most, and an older choice is counted.
* `Snapshot` gets a private field for the older menus, newest first: for each its revision and its
  groups. `Snapshot.empty` has none.
* `Snapshot.shown (revision) : Option (Array Group)`: the rows that the shim showed under this
  revision, if it is the current one or a remembered one.
* `publish` also remembers the menu it replaces, and forgets the oldest beyond `remembered`. The
  empty snapshot (revision 0) is not remembered: no row ever had that revision.
* `Snapshot.update table title : Result (Snapshot μ lim × Option ByteArray)`. It makes the same
  checks as `publish` and fails with the same errors. If the snapshot is not the empty one and the
  groups are equal to the current ones, it keeps the revision and the older menus, takes the new
  messages, and returns no packet. Otherwise it is `publish`, with its packet. The first
  publication always has a packet, also for an empty table.
* `Snapshot.resolve (revision) (tag) : Option UInt32`: the tag of now for a choice, by the table of
  §5.2. For the current revision it is the tag itself.
* `Snapshot.late ledger revision tag cause`: `choose` for the current revision and the resolved tag.
  The names follow `Ax.Snapshot.current` and `Ax.Snapshot.late`.

Statements, in `Spec/Correctness/MacMenuChoice.lean` with proofs in `Proofs/Correctness/`:

* `menu_same_rows` (S-7, H-7). When `publish` fails, `update` fails with the same error. When
  `publish` succeeds, `update` succeeds with the same groups and, for every tag, the same target
  under its own revision. If the snapshot is not the empty one and the groups are those of before,
  `update` keeps the revision, returns no packet, and `shown` answers as before for every revision.
  Otherwise `update` returns what `publish` returns.
* `menu_older_bounded` (S-7). After `publish` or `update`, at most `remembered` revisions other than
  the current one have rows in `shown`, and the menu that was replaced is among them.
* `menu_choice_late` (S-7, C-1, H-7). For the current revision `late` is `choose`. When `late` gives
  a result for another revision, then `shown` knows that revision, the row with this tag there was
  enabled, the menu of now has a group with the same key and in it a row with the same key, title
  and hint that is enabled, and the result is `choose` for the current revision and the tag of that
  row. And when such rows exist, `late` gives a result: the first such row of now.

Tests, in `Tests/Mac/Menu.lean`: the same table twice keeps the revision and gives no packet; a new
message under the same revision is the one that `late` and `choose` send; a changed title, hint,
flag, order or number of rows gives the next revision and the packet of `publish`; a row inserted
before the chosen one, so that the old tag now names another row, and `late` still finds the right
one; a row that was renamed, is disabled now, was disabled then, or whose group has another key; one
change more than `remembered`; a revision of the future, revision 0 and tag 0; a token for the mouse
and for a key through `late`; the first publication of an empty table. The check `stale` keeps its
lines for `publish` and `lookup`.

### 5.4 The backend and the loop (row 26.2)

* `Backend.commit` calls `update`. It puts a `Service.Request.menu` into `requests` only when there
  is a packet. The table is installed on the keyboard route for every published frame, as today.
* `Backend.accept` calls `late`. Without a result it sets
  `refused := [.notFound "row of a menu choice"]` and goes on with `.pump`.
* `Loop.Stats.refused` names the new case in its docstring. The statements about the loop keep
  their text. Proofs that unfold `commit` or `accept` are repaired; which ones is said in the report.
* `c/macos/lgtk_appkit.m` and `lgtk_appkit.h`: only the comments that say "a revision comes with
  every frame".

Statements, in `Spec/Correctness/MacMenuDelivery.lean`:

* `mac_menu_delivered` (S-7, C-1). For a window with a menu whose earlier input is done: a turn for
  the record of a choice either sends the message that `late` gives, with the ledger that `late`
  gives, and counts nothing; or `late` gives nothing, exactly one refusal is counted, and the turn is
  that of `.pump` on the unchanged state. Never both and never neither.
* `mac_menu_quiet` (S-7). A turn whose frame has the same rows as the menu before asks the shim for
  no menu, and a choice after it gets the message of the new model.

The statements name private parts of the backend state (`menu`). The row adds the accessors it
needs, and nothing else becomes public.

Tests, in `Tests/Mac/Loop.lean`. The checks of F4 are rewritten to what holds now, and their old
expectations are quoted in the report. New: the program of §10 (a frame between the choice and its
reading: the zoom changes, nothing is refused); a frame that changes another row's flag, as Undo
does; a frame that disables the chosen row, or renames it (no message, one refusal with the
reason); a choice with `activated` after a frame (one token, with the time of the delivery); thirty
frames with the same rows give one menu request; a frame that was not published leaves the messages
of before; `stagedClick` now delivers.

The stand-in for AppKit, `Tests/Backend/AppKitDriver.c` with `scripts/macos-fixtures/Client.lean`,
on Linux in the gate. Its `lgtk_mac_service` refuses a call whose rows are those of the installed
menu, which shows that a frame alone sends none. The window that opens panels keeps its five
choices; what the record with the revision before does now is decided by the rule of §5.2 and
written into the comment. One more window: the stand-in hands out a choice stamped with the
revision of frame k only after frame k+1 was presented, three times, and the program must get three
messages and count no refusal.

`Tests/Apps/PdfShell.lean` is checked for an expectation about revisions.

### 5.5 A real menu (row 26.3)

A program of its own, as `Field.lean` is for the text field (§4):

* `scripts/macos-fixtures/Menus.lean`: the program. Its model counts the frames. Each round is one
  effect: the handler chooses a row of the menu bar through the helper and then answers, the answer
  changes the model, and so a frame is drawn. The record of the choice lies in the queue of the shim
  from before that frame. The message of a row carries the frame count for which the menu was built,
  so the program sees whether a frame came in between.
* `MenuChoice.h`, `MenuChoice.m`: on the main thread, `performActionForItemAtIndex:` on a row of the
  installed menu bar, as `lgtk_test_select` does it. It needs no permission and touches no
  clipboard, so it runs on every Mac. `MenuChoiceLean.c` is its Lean side.
* `MenuChoiceFake.c`: a stand-in for AppKit and the helper, for every system. It stamps a choice as
  the shim does: with the revision of the last `lgtk_mac_service` call, also when that call had the
  same rows.
* `scripts/test-macos-driver.sh` builds and runs both, after the part for the text field. The CI job
  `macos` runs that script already, so the workflow file does not change.

The checks. Each prints one line, and the program ends with an error if one fails:

| Check | Expected |
|---|---|
| Rounds with the same rows | Every choice arrives; `Stats.refused` is 0 |
| The race was there | In at least half of those rounds a frame came between the choice and its message. Fewer is an error: the check would prove nothing |
| Another row changes its flag with every frame | Every choice arrives |
| The message of now | A choice that waited for a frame gets the frame count of the newer menu |
| The frame in between disables the chosen row | No message; one refusal for each such round |
| The frame in between renames the chosen row | No message; one refusal for each such round |
| Two choices in one round | Both arrive, in order |
| Five changes of the rows before the reading | No message; one refusal |

`Tests/Backend/AppKit.c` says that AppKit delays a menu item that is chosen again and again. So the
number of rounds on a real menu is chosen by a measurement in CI: as many as fit in 20 s, and at
least 30. With the stand-in it is 200.

The row also shows that the check finds the fault: it runs the program with the stand-in at the
commit before 26.2 and quotes the lines that fail.

### 5.6 An accessibility action of an older tree (row 26.4)

F7. On macOS a press by VoiceOver, or by any other accessibility client, that waits in the queue
while a frame is drawn is dropped without a count.

* `Backend.accept` reads an action with `Ax.Snapshot.late`. A view has one handle for its lifetime,
  and `late` checks everything against the tree of now (`late_some`).
* An action of an older tree never ends the run. Today `current` drops it, so it cannot fail. With
  `late` the checks of now can refuse it: the view is gone, its entry changed, the action is not
  offered any more. Each of these is counted once, with its reason. An action of the current tree
  that fails is treated as today. The row first reads how `Win/Loop.lean` treats the errors of
  `Uia.State.action`, and says in its report what it found.
* Statement `mac_ax_late` in `Spec/Correctness/MacAxLate.lean` (S-7, B-6): a turn for an action of
  an older tree either carries out the delivery that `late` gives or counts one refusal, and the run
  goes on in both cases.
* Tests, in `Tests/Mac/Ax.lean`: the press of F4 now arrives; a press for a view that is gone, and
  one for a view whose name changed, are counted and the next input still works; a focus request of
  an older tree; an action of the current tree as before.

No real check with VoiceOver is part of the row (§9, by hand).

## 6. Rules for every row

* **Base.** The branch `phase-26-menu-choice` was cut from `phase-25-wayland-clipboard` at `2f1eb65`.
  While #55 is open, merge `origin/phase-25-wayland-clipboard` at the start of a wave; never rebase.
* **Machines.** Every row is written and checked on Linux. The pure tests and the stand-ins run
  there in the gate. A real menu is checked only by the CI job `macos`, so a wave with 26.3 is done
  when that job is green. A red job becomes a row `26.cK` before anything else is selected.
* **The interface only grows.** `scripts/check-api.sh` shows additions only. `publish`, `target`,
  `lookup`, `choose`, `lookup_stale` and `Ax.Snapshot.current` stay, with their meaning.
* **Statements keep their text.** `menu_activation_mint`, `menu_choice`, `menu_record` and
  `menu_activation_trace` are not edited. If one of them turns out to be false after a change, the
  row stops and reports.
* **A changed test is said aloud.** The tests of F4 state the old behaviour. A row that changes one
  quotes the old line and the new one in its report. No other expectation is changed to make a test
  pass.
* **Untrusted input.** A record from the shim is decoded by `Service.decode` before anything else,
  as today. Nothing of an older menu is trusted because the shim sent its revision: the row is found
  again in the menu of now.
* **Nothing from outside ends the program.** A choice or an action that finds nothing is counted.
* **No parsing and no policy in C.** The shim is not taught the rule of §5.2.
* **Shared files.** Subagents report the lines for `LeanGtk.lean`, `Tests/Registry.lean`,
  `specs.csv`, `docs/api-additions.tsv`, `docs/safety.md`, `docs/property-map.md` and `CHANGELOG.md`;
  the orchestrator writes them.
* **Integrity** as in CLAUDE.md: no `sorry`, no new axiom, and a statement that is not proved is
  not called proved.

## 7. Decisions with their defaults

| | Decision | Default | Why |
|---|---|---|---|
| D1 | What the revision stands for | The rows that the shim shows, not a frame | Both proposals of the issue, together. The messages never leave Lean (F6) |
| D2 | Which message a late choice gets | The message of the row of now | The older message is not kept, and every control inside the window works so: input is read against what is shown at delivery. A program that wants a choice to be tied to what the row said puts that into the key or the title; then the row is another one and the choice is counted |
| D3 | When a row "still means the same" | Same key of the group, same key, same title, same hint, enabled then and now. Not compared: the heading, the place, the tag, the message | The key is the program's name for the command, and title and hint are what the user read |
| D4 | How many older menus are remembered | 4, a named constant | A change of the rows needs a frame of its own, and a choice waits for a few frames. More costs memory for every menu; fewer loses a choice behind two changes |
| D5 | What a program hears of a dropped choice | `Stats.refused` and `Stats.refusal`, at the end of the run. No message | It is how every other refusal of this driver is told. After this phase a choice is dropped only when its row changed, and macOS closes an open menu at that moment |
| D6 | `choose` and `menu_choice` | Stay as they are; `late` stands beside them | As `Ax.Snapshot.current` and `late`. No statement of C-1 loses text |
| D7 | The shim | Comments only | F5 |
| D8 | Accessibility actions | The same rule, in row 26.4 | The same fault through another door, and it hits users of VoiceOver. It is not in the letter of #54: strike the row and §5.6 if it is not wanted here |
| D9 | The first publication | Always sent, also for an empty table | The shim then never depends on what it showed before the window |

Hard to change later: D2 and D3, because programs will rely on which choices arrive.

## 8. Order of work

26.1 first. Then 26.2, which needs it. Then 26.3 and 26.4 in one wave: their files are apart. Then
26.5, and 26.6 when a person has a Mac.

| Wave | Rows |
|---|---|
| first | 26.1 |
| second | 26.2 |
| third | 26.3, 26.4 |
| fourth | 26.5 |

## 9. The end of the phase

Row 26.5: `docs/safety.md` (the paragraph of line 712 says what the revision stands for, what is
remembered, what is counted; the accessibility paragraph likewise), `docs/property-map.md` (S-7, C-1
and H-7 name the new statements), `CHANGELOG.md`, the evidence in the pull request body (the lines
of §5.5 from the CI job `macos`), and "Closes #54".

Row 26.6, by hand on a Mac, because no script moves a real pointer through a real menu:

1. A demo that animates all the time: choose a row of its menu with the mouse twenty times. Each
   choice has its effect.
2. The same with the keyboard (Control+F2, arrows, Return).
3. A row that opens a file panel (`activated`) while the program animates: the panel opens.
4. With VoiceOver on, press a button of the window while the program animates, ten times (26.4).
5. The program of the issue: its "Zoom out" while pictures arrive.

Until somebody makes them they are listed under "Never tried" in `docs/safety.md`.

## 10. The program of §3

Saved anywhere as a file, run from the root of a built checkout with `lake env lean FILE`.

```lean
import LeanGtk.Backend.Mac.Loop
import LeanGtk.Core.Bytes.Writer
import LeanGtk.View.Primitives
open LeanGtk

private def lim := Limits.default
private def record (tag : UInt32) (x y : Int32 := 0) (scale : UInt32 := 0) : ByteArray :=
  let w := (Bytes.Writer.empty 128).u32le tag |>.zeros 12 |>.i32le x |>.i32le y
  let w := w.zeros 8 |>.u32le scale |>.u32le 0 |>.u32le 0 |>.u32le 0
  (w.zeros 80).bytes
private def geometry := record 1 2048 2048 64
private def choice (tag revision cause : UInt32) : ByteArray :=
  ((Bytes.Writer.empty 128).u32le 17 |>.u32le tag |>.u32le revision |>.u32le 0 |>.u32le cause
    |>.zeros 108).bytes

/-- Model: pictures that arrived, and the zoom. Message 0: a picture arrived. Message 1: zoom out. -/
private def viewer : Program (Nat × Nat) Nat Nat Nat where
  init := ((0,8),[])
  scene m := Window "Viewer" (Text s!"{m.1} pictures, zoom {m.2}")
  update msg m := (if msg == 0 then (m.1+1,m.2) else (m.1,m.2-1),[])

private def services : Mac.Service.Config (Nat × Nat) Nat where
  menu := some fun m => MenuCommands.build m [
    {group := "view",key := "out",title := "Zoom out",message := 1}]

#eval show IO Unit from do
  let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
  let .ok face := Face.parse lim bytes | throw (.userError "font")
  let cfg : Mac.Backend.Config Nat lim := {fonts := .single face,controlMotion := false}
  let .ok (s,_) := Mac.Backend.start viewer cfg geometry (services := services)
    | throw (.userError "start")
  IO.println s!"start: model {s.runtime.model}, requests {s.requests.length}"
  let .ok (c,_) := Mac.Backend.step s (.display (choice 1 1 1)) | throw (.userError "control")
  IO.println s!"choice of revision 1, read at once: model {c.runtime.model}, refused {c.refused.length}"
  let .ok (t,o) := s.deliver 0 | throw (.userError "deliver")
  IO.println s!"a picture arrived: model {t.runtime.model}, frame {o.uploaded}, menu requests {t.requests.length}"
  let .ok (u,_) := Mac.Backend.step t (.display (choice 1 1 1)) | throw (.userError "late")
  IO.println s!"choice of revision 1, read after that frame: model {u.runtime.model}, refused {u.refused.length}"
  let .ok (v,_) := Mac.Backend.step t (.display (choice 1 2 1)) | throw (.userError "new")
  IO.println s!"choice of revision 2, read after that frame: model {v.runtime.model}, refused {v.refused.length}"
```
