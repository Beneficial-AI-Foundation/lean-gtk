# Phase 26, second part: frames on macOS keep up with the input

The plan for three issues of 2026-12-28:

* #59 "macOS: input that waits while a frame is built is not merged, so scrolling, dragging and
  pinching fall behind";
* #60 "macOS: a publication that changes no pixel is presented all the same";
* #61 "A moved image at scale 2 costs about 20 ms a frame: per-pixel clamp, copy and byte order".

The first part of phase 26 is [menu-choice-plan.md](menu-choice-plan.md), for issue #54. Both parts
are one phase and one pull request, because the human asked for that on 2026-12-28. The task rows
are in [progress.md](../progress.md), "Phase 26". Rows 26.1 to 26.6 cite the menu plan. Rows 26.7
to 26.16 cite this document, as "frames §".

It was written by reading the code at `c93f2b7` (`main` with phase 25). Nothing of the design was
built. Three things were run in the Linux sandbox (§3): a program against the pure macOS backend,
a benchmark scene of a moved page, and a profile of that scene. No Mac was at hand, so every number
of a Mac in this document is the issue's, not mine.

## 1. How to use this document

* The ledger row says what a task owns and needs. The section named in the row says what to build,
  what to state and how to check it. A brief gets §3, §4, §6 and the section of its row.
* The defaults of §7 hold until the human says otherwise.
* Names of new definitions, statements and files are proposals. A task that finds a design here
  wrong stops and reports, and the orchestrator records the change in Decisions.
* A requirement that cannot be met as written is never weakened silently: leave it out, record the
  obstacle, split the row (CLAUDE.md).
* Rows 26.11 to 26.14 are performance work. They follow Plan.md §8.1 and
  [perf/protocol.md](perf/protocol.md). A change that shows no gain is reverted, and its record
  stays.

## 2. What is asked, and the rows

| Issue | What | Rows | Section |
|---|---|---|---|
| #60 | A publication that changes no pixel is not handed to the window | 26.7 | §5.2 |
| #59 | The rule by which records that wait are merged (pure) | 26.8 | §5.3 |
| #59 | The loop reads ahead and merges; the stand-in for AppKit | 26.9 | §5.4 |
| #59 | A real window with a burst of input | 26.10 | §5.5 |
| #61 | The scene of the issue in the benchmark, and its profile | 26.11 | §5.6 |
| #61 | Experiment: the clamp to alpha | 26.12 | §5.7 |
| #61 | Experiment: rows that are copies | 26.13 | §5.8 |
| #61 | Experiment: the byte order of the upload | 26.14 | §5.9 |
| all | Documents and evidence | 26.15 | §9 |
| all | Measurements by hand on a Mac | 26.16 | §9 |

## 3. What was found

### 3.1 Two of the three show without a Mac

The program of §10.1 runs against the pure macOS backend (`lake env lean FILE` from a built
checkout). Its output at `c93f2b7`:

```
start: frames 1, damage { x0 := 0, y0 := 0, x1 := 800, y1 := 600 }
an answer for something out of view: model (0, 1), frames to present 1, damage empty true
five scroll records: model (15, 1), frames to present 5
one record with the sum: model (15, 1), frames to present 1
```

* Line 2 is issue #60. The message changes the model and no pixel. The backend still hands over a
  whole frame, and says itself that its damage is empty.
* Lines 3 and 4 are issue #59. Five scroll records give five frames. One record with the sum of
  their distances leaves the program in the same state with one frame.

### 3.2 The scene of #61, measured here

The scene of §10.2 is the issue's: one opaque page image that moves under a clip, on a target of
3456 × 1956 device pixels. It runs in the headless runtime, as the scenes S1 to S7 do, so it times
what `Runtime.step` does for a frame and nothing of AppKit.

Machine: the Linux sandbox, aarch64, 8 cores, one-minute load 1.7 to 2.2, `bench` built from
`c93f2b7` plus the scene. Three runs of 20 frames for each line, 60 frames. Times in ms.

| Scene | Frame, median / p95 | Whole frame to BGRA, median / p95 |
|---|---|---|
| page at 1:1, moved by (7, 24) pixels a frame | 16.9 / 18.8 | 2.7 / 3.2 |
| page at scale 2, moved the same way | 16.5 / 19.1 | 2.8 / 3.2 |
| page at scale 3, clip of the whole window | 15.9 / 17.9 | 2.9 / 3.2 |
| pinch: the scale grows by 0.003 a frame from 2 | 15.1 / 17.0 | 2.8 / 3.2 |
| page at 1:1, moved by (0, 24): a plain scroll | 15.3 / 17.5 | 2.7 / 3.3 |
| the same view published again, nothing moved | 0.09 | (not part of the frame) |

"To BGRA" is one call of `Transfer.rectBytes .bgra` for the whole frame, timed apart. It is what
`Mac.Surfaces.rows` does before a write, for the rows that changed.

A profile with `gdb` (60 samples of all threads for each scene, one thread works):

| Where the working thread is | 1:1 | scale 2 |
|---|---|---|
| in `ImageRow.row` and below | 84 % | 80 % |
| of that, in `Surface.clampTo` itself | 60 % | 44 % |
| of that, in the loop `SolidRow.loop` itself | 22 % | 34 % |

These are few samples, so read them as "about half", not to the percent.

### 3.3 Findings

* **F1. One record, one turn.** `Mac.Loop.perform` (`Backend/Mac/Loop.lean:3050`) handles `.poll`
  with one call of `ops.next` (line 3097). `State.wake` (line 333) stages that record, and
  `State.ready` (line 501) gives it to the backend in a later turn. Nothing looks at the records
  that wait in the ring of the shim.
* **F2. The ring is full after 4096 records, and that ends the run.** `lgtkPush`
  (`c/macos/lgtk_appkit.m:72`) sets the fault `ENOBUFS` when `lgtkUsed == LGTK_MAC_EVENTS` (4096,
  `lgtk_appkit.h:19`). `lgtk_mac_record` returns a fault as an error, and the worker ends. I read
  this and did not provoke it. At 120 records a second it takes 34 seconds of frames that are
  slower than the input.
* **F3. The toolkit has a merging rule already, and it is narrower than the issue asks.**
  `Event/Fast/Coalesce.lean` and `App/Fast/Latency.lean` drop a pointer move in favour of the next
  one, only while no button is held, the pointer is inside, and no view in the tree has a hover
  handler, a recogniser or a secure target (`Runtime.Input.eligible`). X11 uses it when the program
  sets `latching` (`Backend/X11/Loop.lean:66`, off by default). `Backend/Mac` does not use it.
  Scrolls and pinches are barriers there and are never merged. The statements are in
  `Spec/Correctness/{Coalescing,Latency}.lean` (H-3, H-8, H-9).
* **F4. A scroll record has no phase.** The record of tag 13 carries the place, the distances, the
  modifiers and `precise` (`Backend/Mac/Event.lean`, `lgtk_appkit.m:200`). The issue says "with the
  same modifiers and phase". There is no phase to compare, so the rule of §5.3 uses what the record
  has.
* **F5. A pinch says how the scale changes, so pinches multiply.** `Backend/Mac/Magnify.lean`: the
  factor of an event is `1 + change / 65536`, and "the numbers are never added up". Its module text
  also says "The queue of the shim merges and drops nothing". That stays true: the merging of this
  phase is in Lean.
* **F6. A wait that finds nothing takes the remembered wake-up.** `lgtk_mac_wake` sets `lgtkRung`,
  and a `lgtk_mac_record` that ends without a record clears it (`lgtk_appkit.m:132` to 135). A read ahead
  with 0 ms is such a wait. `Mac.Loop` asks for late answers after every wait before it blocks
  again (`State.woke`, `LateEar`, `Spec/Correctness/MacLate.lean`), so no answer should be lost,
  but row 26.9 has to show that, not assume it.
* **F7. The damage of an unchanged publication is empty, and nobody looks.** `Backend.commit`
  (`Backend/Mac/Backend.lean:91`) builds a `PresentOp` with the whole image whenever
  `out.published` holds, and sets `damage := Surfaces.damage …` beside it. `Loop.install` (line
  287) turns the operation into a `Frame`, `State.running` (line 531) returns `.present`, and
  `Surfaces.present` reserves a surface, brings it up to date and assigns it. §3.1 shows the empty
  damage. In the headless scene of §3.2 such a turn costs 0.09 ms, so nearly all of the 7.1 ms of
  the issue is the present.
* **F8. `Tests/Backend/Conformance.lean` compares the macOS backend with the others** through
  `Mac.Backend.interface` (B-9). A change of what `Backend.commit` hands over could show there.
  This is why §5.2 puts the skip into the loop and leaves the backend as it is.
* **F9. `Surface.clampTo` is a call, three times a pixel.** `Graphics/Surface.lean:355` has no
  `@[inline]`. `SolidRow.read` (`Graphics/Fast/SolidRow.lean:76`) calls it for the three colour
  channels of every source pixel, and the generated C has the function
  `lp_lean_x2dgtk_LeanGtk_Surface_clampTo`, which the profile finds as a frame of its own. This is
  point 1 of the issue, seen here on another machine.
* **F10. A moved page is drawn again in full, also for a plain scroll.** The table of §3.2: the
  damage of the scroll by (0, 24) is the whole page, 2856 × 1956 pixels. `PageShift.detect`
  (`Graphics/Fast/PageShift.lean`) did not take this display list. I did not find out why. S4
  (four pages at 150 %) does use it.
* **F11. The image loop divides once a pixel.** `ImageRow.step` (`Graphics/Fast/ImageRow.lean:31`)
  computes `base + 4*(u/d)` for every pixel, also for the identity grid, where `d = 1`.
* **F12. The conversion to BGRA is already a bulk loop.** Experiment 19.9
  (`docs/perf/experiments/format-19.9.md`) replaced a push for every byte by a copy of the row and
  an exchange of channels in place. 27 MB in 2.7 ms is about 10 GB/s. So point 3 of the issue has
  less to give than points 1 and 2. What is left around it: `Mac.Surfaces.rows` allocates the
  converted rows, and the shim copies them into the surface, so every changed byte is moved twice.
* **F13. Tests that feed moves, scrolls or pinches through `Loop.perform` one after the other**
  will see them merged when merging is on. `Tests/Mac/Loop.lean` has such tests for other things:
  `cursors` (the tour of the pointer, line 946) and `fingers`/`zooms` (pinches, line 1009).
  `Tests/Backend/AppKitDriver.c` scripts its records by the number of frames and reads. §6 says
  what to do with them.

## 4. Today

**Input.** The shim puts one record of 128 bytes into its ring for every event of AppKit. The
worker calls `ops.next ms`; the shim hands over the oldest record or waits. `Loop.perform` gives
the record to the continuation of `.poll`, which is `State.wake`: it keeps the record in `staged`
and lets the runtime see the clock. In a later turn `State.ready` gives the staged record to
`Backend.step`, which decodes it, routes it and publishes. A published view gives one frame, and
the frame is presented before anything else happens. Then the loop polls again. So the number of
frames is the number of records that publish, however many wait.

**Present.** `Backend.commit` hands over the whole image of the front as one `PresentOp` in RGBA,
with the damage since the front before. `Surfaces.present` picks one of three IOSurfaces, converts
the rows that this surface has missed to BGRA (`rows`), writes them (`ops.write`) and assigns the
surface to the layer (`ops.assign`). With empty damage it still picks a surface, writes what that
surface missed in earlier frames, and assigns it.

**An image.** `Spans.run` draws `transform m (image img .nearest)` under a rectangular clip with
`ImageRow.rows`. For every device row it finds the source row once. Along the row it calls
`SolidRow.loop` with the step `ImageRow.step`: a division for the source column, four loads, three
calls of `clampTo`, a test of alpha, and four stores for an opaque pixel. The clamp is there because
image bytes can come from anywhere: `Surface.get` always answers a premultiplied colour, and the
fast row has to equal it for every input (`Proofs.image_rows`, P-1). For an opaque pixel the clamp
changes nothing, because no channel is above 255.

## 5. The design

### 5.1 What is built and what is not

Built:

* The loop does not hand a frame to the window when its damage is empty (§5.2).
* A pure rule that merges two neighbouring records of the same kind (§5.3), and a loop that reads
  the waiting records before it stages one (§5.4). On by default, with a switch in `Loop.Config`.
* A check with a real window and a burst of input, in the CI job `macos` (§5.5).
* The scene of the issue as benchmark scenes (§5.6), and three experiments on it (§5.7 to §5.9).

Not built, with the reason:

* **Merging in the shim.** CLAUDE.md: no policy in C. The ring stays as it is.
* **A ring that does not fault when it is full.** With merging, 4096 records that wait and do not
  merge are far away. The fault stays the honest answer to a worker that has stopped reading.
* **Merging on X11, Wayland or Windows.** Not asked. X11 keeps `latching`.
* **A blit of the front before for any move of an image** (F10). It would repaint only the strips
  that come into view, for scrolls in both directions, and it is the larger gain for a scroll. It
  is also a new raster path with its own proof, and it does nothing for a pinch. It is named in
  §9 as the candidate for the next round, with the numbers of §3.2.
* **A swap of bytes in C while the shim copies into the surface.** Plan.md §8.4 puts native
  kernels behind a Decisions entry of the human. §5.9 does not need it.

### 5.2 An unchanged publication is not presented (row 26.7, issue #60)

**Where.** In `Loop.State.install` (`Backend/Mac/Loop.lean:287`). Today:
`let frame ← submission out.present session.1.damage`. New: the frame is dropped when its damage
is empty and the window has been given a frame before.

```
/-- Whether a frame goes to the window: the first one always, a later one if it changed a pixel. -/
def Frame.due (shown : Nat) (f : Frame) : Bool := shown = 0 || !decide f.damage.IsEmpty
```

`shown` is `s.stats.frames`. `Surfaces.damage` answers the whole image when the size changed or
there was no front, so empty damage already means: same size, and a front before.

**Why in the loop and not in `Backend.commit`.** The issue names `commit`. The backend's output is
compared with the other backends (F8), and it is the loop that knows what the window has been
given. `Backend.commit`, `Backend.Output` and `Surfaces` stay as they are.

**What still happens in such a turn.** Everything else of `install` and of `State.running`: the
title and the bounds of the view, full screen, the editor of the input method, the pointer, the
menu, accessibility, the work of the budget. Only `.present` and the readback of `checkFrames` are
left out. `Config.stopAfter` counts from the first frame, which is never left out.

**Counting.** `Stats.frames` stays "frames shown", so it no longer counts these. A new field
`Stats.unchanged : Nat := 0` counts them: "publications that changed no pixel and were not
presented". A test that expects a number of frames and now gets fewer has found such a publication:
its report says which one, and the expectation becomes the pair of both numbers.

**To state and prove** (S/P `Correctness/MacPresentSkip`, property B-8, R-4):

* `mac_present_due`: `install` keeps the frame of a budget exactly if `Frame.due` holds for it,
  and counts it in `unchanged` otherwise.
* `mac_present_same`: for a step of the backend that publishes with empty `damage`, the bytes of
  the new front are the bytes of the front before. So the layer already shows the frame that is
  left out. Read first `Spec/Correctness/{Damage,PartialPresent,Presentation}.lean`: the runtime
  states there that its upload rectangles cover every changed pixel. If these statements do not
  give the equality for `Backend.step` without new work on the runtime, state it for the pair of
  fronts under the hypothesis they give, say so in the report, and the orchestrator records it.

**Tests.** `Tests/Mac/Loop.lean`: (1) the program of §10.1, line 2: no `present` in the transcript,
`unchanged = 1`; (2) the same message after a resize: presented; (3) a program with a `.frames`
subscription and a timer without delay whose messages change nothing in view keeps getting its
ticks and its timer, and ends as before (the pattern of `asker`, line 715); (4) with `checkFrames`
the count of `checked` equals `frames`; (5) a title that changes while no pixel does still reaches
the window. `Tests/Backend/AppKitDriver.c`: one window in which a timer message changes nothing:
the stand-in refuses a surface call or an image for it.

### 5.3 The rule for merging (row 26.8, issue #59)

A new module `Backend/Mac/Merge.lean`, pure, with no import of the loop. It works on records,
because that is what waits.

```
/-- What a record is for merging. Everything that is not named here is `other`. -/
inductive Kind where
  | move (e : PointerEvent)      -- tag 10, also with a button held
  | scroll (e : ScrollEvent)     -- tag 13
  | pinch (r : Magnify.Report)   -- tag 22 whose phase gives exactly [.changed]
  | other

def kind (lim : Limits) (record : ByteArray) : Kind
/-- The record that stands for `a` followed by `b`, if there is one. -/
def join? (lim : Limits) (a b : ByteArray) : Option ByteArray
/-- The reference for a list of records: fold `join?` over neighbours, at most `lim.eventQueue`
records into one. -/
def run (lim : Limits) : List ByteArray → List ByteArray
```

`kind` uses `Event.decode` and `Magnify.decode`. A record that does not decode is `other`, so it
reaches the backend untouched and is refused there as today.

| `a`, `b` | They merge if | The merged record |
|---|---|---|
| move, move | the modifiers are equal | `b`, byte for byte |
| scroll, scroll | both are `precise`; the place and the modifiers are equal; in neither direction do the two distances have opposite signs; both records and the sums are within `lim.side * 64` in each direction | `b` with `dx` and `dy` replaced by the sums |
| pinch, pinch | both are `changed`; the place is equal; the two changes do not have opposite signs; both changes and the combined change are within the limits of `MagnifyEvent.bounded` | `b` with the change `a + b + round(a·b / 65536)` |
| anything else | never | — |

Why these conditions:

* **Moves.** The later record is kept as it is, so nothing is made up, as in `Coalesce` and
  `Latency`. A held button does not block the merge: this is what the issue asks for a drag, and
  it is the difference to F3.
* **Scrolls, same direction.** A scroll view clamps its offset. Two scrolls of the same sign move
  a clamped offset to the same place as their sum. Two of opposite signs do not: at the top,
  "up 10, down 5" ends at 5 and the sum ends at 0. So a change of direction is a barrier.
* **Scrolls, precise only** (changed 2026-12-28 before the first wave, with the human's agreement). A
  `Slider` or stepper moves one step for every scroll event, whatever its distance
  (`Adjustment.steps`, `Widgets/Slider.lean`). Five clicks of a wheel merged into one would move it one
  step in place of five. So a record that is not `precise` (the clicks of a wheel) is a barrier. A
  trackpad over such a control can still give fewer steps while the program is behind; `docs/safety.md`
  says so.
* **Scrolls, within the limits.** The validator clamps a distance to `limits.side * 64`
  (`RawEvent.clamp`). A sum beyond it would lose distance without a word, so it is not made. The same
  holds for the change of a pinch.
* **Scrolls, same place.** The place decides which view scrolls. A trackpad does not move the
  pointer while two fingers scroll, so this costs nothing where it matters.
* **Pinches, same direction** (added 2026-12-28, found by row 26.8). A program that limits its zoom ends
  elsewhere if "out, then in" becomes one event, as a clamped offset does. So a change of direction is
  a barrier here too.
* **Pinches.** The factors multiply (F5). `a + b + a·b/65536` is the change of the product, rounded
  to the unit of the field. A record that begins, ends or cancels a gesture is `other`.
* **Nothing is merged across another record.** A press, a release, a key, a resize, a menu choice,
  a text of an input method, an accessibility action: each stays where it is.

**To state and prove** (S/P `Correctness/MacMerge`, properties H-9, H-3, S-7):

* `mac_merge_moves`: if two moves merge, the result is the second record.
* `mac_merge_scroll`: the merged scroll decodes to the second one with the sum of the distances;
  and for every clamp to an interval, applying the two distances in turn and applying the sum end
  at the same offset (the lemma that justifies the rule of signs).
* `mac_merge_pinch`: the merged pinch decodes to a `changed` event at the same place, and its
  factor differs from the product of the two factors by less than 1/65536.
* `mac_merge_order`: `run` keeps every `other` record, in order, and every record of its output
  is an input record or the merge of a run of neighbours of one kind (H-9: the order of presses,
  releases and keys, and the last position of the pointer).
* `mac_merge_bounded`: `run` never returns more records than it got, and one output record stands
  for at most `lim.eventQueue` input records.

**Tests** (`Tests/Mac/Merge.lean`): each line of the table both ways; a move between two scrolls
blocks them; two clicks of a wheel (`precise = 0`) never merge, nor one with a precise scroll; a pinch
that ends is not merged into; sums beyond `lim.side * 64`, and at the end of the `Int32` range, do not
merge; a record with one byte changed in its padding is `other`; a property test compares the
final state of a small program (a clamped offset, a zoom) after a random list of records with its
state after `run` of the list, with the seed in the report.

### 5.4 The loop reads ahead (row 26.9, issue #59)

**The switch.** `Loop.Config.mergeInput : Bool := true`. Its text says what a program gives up:
positions, scroll steps and pinch steps that arrived while a frame was built reach it as one. A
program that needs every position sets it to false. The state keeps the choice.

**Where.** In `Loop.perform`, in the case `.poll ms resume` (line 3096), not in `State.plan`. The
plan and the sixty theorems about it keep their text.

1. If the state holds a record that was read ahead (`State.ahead : Option ByteArray`, new), take
   it and do not call `ops.next`. Otherwise call `ops.next ms` as today.
2. If merging is on and the record is a move, a scroll or a pinch: call `ops.next 0` again and
   again. While the next record merges with the one in hand (`Merge.join?`), keep the merged one.
   Stop at the first record that does not merge (it becomes `ahead`), at the first empty answer,
   or after `lim.eventQueue` records.
3. Give the record in hand to `resume`, with a new sample of the clock, as today. Afterwards note
   in the state: `ahead`, how many records were merged away (`Stats.merged : Nat := 0`, new), and
   whether the staged record stands for more than one (`State.merged : Bool`).

The loop never waits for more input. It takes what is there.

**The record that was read ahead** is given to the next `.poll` through the same `resume`, so
every check of `State.wake` applies to it: the length, the texts of an input method, the notices
about files, the report of full screen. While `ahead` holds a record, a `.poll` does not block,
whatever `ms` says.

**Secure actions (H-8).** A secure action needs the pointer to have rested on it. Positions that
nobody looked at must not count as rest. `Runtime.Latency.interrupt` resets that dwell, and X11
calls it when it skips samples. Here: when the staged record stands for more than one,
`State.ready` gives it to a backend whose runtime was interrupted (`Backend.State.interrupted`,
new, one line). A drag has a button down already, so nothing changes for it; a merged run of moves
before a press makes the secure button wait once more for its delay, never less.

**Late answers (F6).** `perform` applies `State.woke` after the whole poll, read-ahead included.
So after a read ahead that found nothing and took the remembered wake-up, the ear is woken, and
the loop asks for answers before it blocks. The four statements of
`Spec/Correctness/MacLate.lean` keep their text and are proved again over the new `perform`.

**To state and prove** (S/P `Correctness/MacMergeLoop`):

* `mac_loop_merges`: for a host in `EStateM` whose `next` hands out a list of records, the records
  that the continuations of `.poll` receive are `Merge.run` of that list when merging is on, as
  far as they waited together, and the list itself when it is off. No record is lost and none is
  given twice.
* `mac_loop_ahead`: a record that was read ahead is the next one that a `.poll` delivers, before
  any call of `ops.next`.
* `mac_loop_unmerged`: with `mergeInput := false`, `perform` is the `perform` of today (the same
  calls of the host in the same order).
* `perform_turn`, `perform_ear`, `perform_waited`, `perform_asked` and the `mac_late_*` statements
  keep their text. If one cannot, the row stops and reports.

**Tests.** `Tests/Mac/Loop.lean`: the program of §10.1, lines 3 and 4, through the loop: five
scroll records that wait give one frame and the same model; with the switch off, five. A press
between moves keeps its place. A record of composed text behind a run of moves is read ahead and
delivered next. A late answer that arrives during a read ahead is heard (the pattern of
`lateAnswers`, line 840). A secure button: a run of merged moves onto it, then a press at once, is
refused; after the delay it works. `Tests/Backend/AppKitDriver.c`: a window whose stand-in holds
200 scroll records when the first is read; it counts frames and the reads with 0 ms.

### 5.5 A real window with a burst of input (row 26.10, issue #59)

The pattern of `scripts/macos-fixtures/Field.lean` with `FieldKeys.m`, `FieldKeysLean.c` and
`FieldFake.c`: one Lean program, a helper that is real on macOS and a stand-in on every system,
run by `scripts/test-macos-driver.sh`, so by `gate` with the stand-in and by the CI job `macos`
with a real window. The workflow file stays.

`scripts/macos-fixtures/Bursts.lean` shows a view with an offset and a zoom. The helper
(`BurstInput.m`) makes events and gives them to the window on the main thread, in one block, so
that they wait together: no permission, no other program, no clipboard. Read first how
`FieldKeys.m` delivers its keys, and use the same way for `scrollWheel:`, `mouseDragged:` and
`magnifyWithEvent:`.

Checks, each with one line of output:

1. 300 scroll events of the same direction in one block: the offset is the sum; the frames are
   fewer than 30; `Stats.merged` is at least 200.
2. The same with `mergeInput := false`: 300 frames or as many as publish, `merged = 0`. This says
   that check 1 measured merging and not a slow helper.
3. 300 drag events with a press before and a release after: the program sees the press, the last
   position, and the release, in this order.
4. A scroll up between scrolls down is not merged away: the program sees at least three scrolls.
5. 60 pinch events between a begin and an end: the zoom is the product within 1 %, and the program
   sees the begin and the end.
6. 5000 moves in one block: the run goes on, nothing is refused. (4096 would fill the ring. If
   AppKit hands the block over faster than the worker reads, this check fails with the fault of
   F2, and the row reports that instead of hiding it.) *As built (26.10):* 4000 and 1000. Nothing reads the ring while a block
   is handed over, so 5000 in one block always fill it; a window of its own shows that fault.
7. A key between two halves of a burst of moves arrives between them.
8. 20 clicks of a wheel (not precise) in one block reach the program as 20 scrolls. The scrolls of the
   checks 1, 2 and 4 are precise ones.

The numbers 30, 200 and 1 % are first guesses. If a real window gives others for a reason the
row can name, the row changes them and says why.

### 5.6 The scene (row 26.11, issue #61)

`Tests/Bench/Page.lean`, from the scratch scene of §10.2, with checks of pixels as S4 has them.
Target 3456 × 1956, one opaque page image, in the headless runtime.

| Name | What |
|---|---|
| `S10.move` | the page at 1:1, moved by (7, 24) pixels a frame, back after 16 frames |
| `S10.scale2` | the page at scale 2, moved the same way |
| `S10.pinch` | the scale grows by 0.003 a frame from 2 |
| `S10.bgra` | `S10.move`, and the changed rows converted to BGRA as `Mac.Surfaces.rows` does |

The metric of each is the p95 of the frame, as for S4. `apps/Bench.lean`, `scripts/bench.py`,
`scripts/perf-gate.sh` and the table of `docs/perf/protocol.md` learn the names; `perf-gate.sh`
treats them as it treats the `.bgrx` scenes (absent in older files). No target is set (D8).

The row also writes `docs/perf/experiments/page-26.md`: the numbers of ten rounds on a quiet
machine and a `gdb` profile of all threads (`scripts/profile.sh`), with the ranked functions. It
answers two questions that §3.3 left open and that decide what 26.13 does: why `PageShift.detect`
does not take the plain scroll (F10), and what share of the scale 2 frame the division of F11 has.

### 5.7 Experiment: the clamp to alpha (row 26.12, issue #61 point 1)

**Prediction, written before measuring.** The clamp is about half of the frame (§3.2), and it is a
call. Inlined it is a compare and a select on bytes that are loaded already. Expected: `S10.move`
and `S10.scale2` 25 to 45 % less; S4 less too; S1, S2, S3, S5, S6 unchanged.

**Arm A: `@[inline]` on `Surface.clampTo`,** or `@[inline]` on a copy of it that only the fast rows
use, if inlining it everywhere makes any other scene slower. No statement changes: the definition
is the same, and `Proofs.image_rows` and `Proofs.solid_rows` keep their text. Check in the
generated C that `Tree/Fast/Spans.c` no longer calls the function.

**Arm B, only if A leaves the clamp visible in the profile: no clamp for an opaque pixel.**
`SolidRow.read` loads alpha first; for alpha 255 the colour is the three bytes as they are
(`clampTo_of_le`, since no byte is above 255). P-1 as before.

**Admission** by Plan.md §8.1: the theorem, goldens byte for byte, the gain under the protocol, no
other scene more than 2 % slower. The record is `docs/perf/experiments/clamp-26.md`. Because
`Graphics/Surface.lean` is under everything, the build of this row is a whole build.

### 5.8 Experiment: rows that are copies (row 26.13, issue #61 point 2)

Two cases in which a device row needs no loop over pixels.

**A row of an opaque image at 1:1.** If the grid is the identity in x (`step = divisor`, so a
source column for every device column) and every pixel of the source run is opaque, then the
device run is the source run, byte for byte: source-over with an opaque source stores the source,
and the clamp changes nothing. One `ByteArray.copySlice`. Whether the run is opaque has to be
known without a scan for every frame. Two ways, the row picks by measurement:

* scan the alpha bytes of the run once a row (a loop of the kind that 19.9 found the compiler turns
  into a bulk loop), then copy;
* or keep the answer with the image: a function `Image.opaqueRows` computed when the image is made
  is not possible without changing `Image`, which is `Surface`. So this way needs a cache keyed by
  the image in the painter, and is only worth it if the scan shows in the profile.

**A device row whose source row is that of the row above** (scale 2 and more). Its bytes inside
the clip are those of the row above, if the row above was drawn by this call with the same
columns. Copy it. `Graphics/Fast/RowReuse.lean` does this for `Image.scaleNearest`; read it first.

**To prove:** `ImageRow.rows` with these cases equals the reference for every image, grid,
rectangle and destination (`Proofs.image_rows` keeps its text; the new cases are inside). The
copy is taken only where its condition was tested, never assumed.

**Prediction.** `S10.move`: from about 15 ms towards the cost of one pass over 27 MB, 3 to 5 ms.
`S10.scale2`: 30 to 45 % less. `S10.pinch`: unchanged (the scale is no whole number).
The record is `docs/perf/experiments/rowcopy-26.md`. If 26.11 found that the plain scroll can take
`PageShift` with a small change of the detection, that is reported and not done here.

### 5.9 Experiment: the byte order of the upload (row 26.14, issue #61 point 3)

After 26.12 and 26.13 the conversion is a larger share of a smaller frame. It is 2.7 ms for a
whole frame here (F12).

**Step 1, measure.** `S10.bgra` after 26.13, with a profile. If the conversion is below 10 % of
the frame, the row ends here with a record that says so.

**Step 2, one of these, chosen by the profile:**

* **32 bits at once.** If the generated C of `PixelFormat.Fast.loop` exchanges bytes one at a
  time, a loop that loads four bytes, exchanges two and stores four in one step (P-1 against
  `toServerRow`, R-10).
* **One pass in place of two.** `Surfaces.rows` builds the converted rows in a fresh array and the
  shim copies them. If the profile shows the allocation or the first touch of that array, reuse
  one scratch array for the rows of a frame (the pattern of `Graphics/Fast/Scratch.lean`, checked
  by the codegen guard).

**Not in this row:** a surface in RGBA order, which would need no conversion. Whether AppKit shows
such a surface correctly cannot be found out from the sandbox. It is a line in §9 for the person
with a Mac (D7).

The record is `docs/perf/experiments/upload-26.md`.

## 6. Rules for every row

* **Additions only in the public interface.** `scripts/check-api.sh` after every wave. New names:
  `Loop.Config.mergeInput`, `Loop.Stats.unchanged`, `Loop.Stats.merged`, the module
  `Mac.Merge`, `Backend.State.interrupted`, the statements.
* **The tests of F13.** A test that feeds moves, scrolls or pinches one after the other to say
  something else (pointer shapes, the phases of a pinch) sets `mergeInput := false` in its
  configuration and names the test in its report. No expectation of such a test changes. A test
  that counts frames and meets §5.2 changes as §5.2 says, with the old line quoted.
* **The statements that keep their text:** the four of `Spec/Correctness/MacLate.lean`, every
  `plan_*` statement of the loop, `Proofs.image_rows`, `Proofs.solid_rows`, `Proofs.span_render`,
  `Proofs.transfer_fast`. A row that cannot keep one stops and reports.
* **Order in shared files.** `Backend/Mac/Loop.lean` and `Backend/Mac/Backend.lean` are changed by
  26.2, 26.4, 26.7 and 26.9, in this order (see §8). `Tests/Backend/AppKitDriver.c` and
  `scripts/test-macos-driver.sh` by 26.2, 26.3, 26.7, 26.9 and 26.10.
* **Timing.** The timed runs of 26.11 to 26.14 are made by the orchestrator when no other task
  builds or tests (one-minute load below 2), ten interleaved rounds at least, both arms from one
  commit where the choice can be made at run time and from two neighbouring commits where it is
  made at compile time, as 19.9 and 19.10 did. The subagent of the row writes the prediction,
  builds both arms and makes a first run to see that they work; that run is not data.
* **Goldens.** No golden changes in this phase. A row that sees one change stops.
* **Hygiene** as everywhere: no `sorry`, no `!` accessor, no `partial`, loops over payloads are
  folds or tail calls, limits from `Limits`.

## 7. Decisions with their defaults

| | Decision | Default | The other way |
|---|---|---|---|
| D1 | Is merging on unless a program turns it off? | On. The issue asks for it; GTK compresses motion events by default; a program that is slower than its input otherwise falls behind without knowing why | Off, as `latching` on X11: a program opts in |
| D2 | What merges | The table of §5.3: moves also with a button held; precise scrolls of one direction at one place; pinch changes of one direction. Not the clicks of a wheel (§5.3) | Only what `Latency` allows today (no button, no handler in the tree), which would not help a drag or a scroll |
| D3 | Does the loop wait for more input to merge? | Never. It takes what waits | — |
| D4 | Secure actions | A merged run of moves restarts the dwell (H-8 holds as stated) | — |
| D5 | Other backends | Unchanged | The same rule for X11 and Wayland, as a later phase |
| D6 | How an unchanged publication is counted | `Stats.unchanged`; `Stats.frames` counts frames shown | Count it in `frames` too, so that old numbers stay |
| D7 | The byte order | Lean only (§5.9). A swap in C and a surface in RGBA order are not planned | A Decisions entry of the human for either |
| D8 | Targets for the new scenes | None. Before and after are the evidence | A target, once the numbers of a Mac are known |
| D9 | The blit for any move of an image (F10) | Not in this phase, but for the plain vertical scroll of one page: row 26.17, added by the human on 2026-12-28 | A row of its own in the next one |
| D10 | A full ring | Stays a fault | Drop moves in the shim, which would be policy in C |

## 8. Order of work, both parts

```
26.1 ──► 26.2 ──► 26.3
              ├──► 26.4 ──┐
              └──► 26.7 ──┴──► 26.9 ──► 26.10 (also after 26.3: one script)
26.8 ───────────────────────────┘
26.11 ──► 26.12 ──► 26.13 ──► 26.14
26.3, 26.4 ──► 26.5 ──► 26.6 [human]
26.10, 26.14, 26.5 ──► 26.15 ──► 26.16 [human]
```

A first wave can take 26.1 (wt), 26.8 (new) and 26.11 (wt). At most three `wt` rows run in one
wave. 26.7 and 26.4 both follow 26.2 and touch different functions of `Backend.lean` and
`Loop.lean`; both are `wt`.

## 9. The end of the phase

**Row 26.15, documents and evidence.** `docs/safety.md`: what is merged and what never is, the
switch, the restart of the dwell, that an unchanged publication is not presented, and under "Never
tried" the checks of 26.16. `docs/perf/`: a page `phase26.md` with the before and after of S10
and of every older scene, and the records of the experiments. `docs/property-map.md`: H-9, H-8,
B-8 and P-1 name the new statements. `CHANGELOG.md`: the three changes, and "Changed" for the
default of merging. The pull request body gets "Closes #59", "Closes #60", "Closes #61" (each only
if its rows are done) beside "Closes #54" of 26.5.

**Row 26.16, [human], on a Mac with Apple silicon.** The measurements that the sandbox cannot make:

1. The PDF viewer of the issues, 1200 scroll inputs in 10 s at 300 %: the time until all are
   handled (26 s before), and the frame, median and p95 (19.3 / 21.7 ms before).
2. The same for the pinch (29 s; 25.4 / 28.3 ms).
3. The viewer with its two timers for pacing put back: frames for 1200 inputs (3475 before).
4. `bench S10.move 200`, `S10.scale2`, `S10.pinch`, `S10.bgra` at the commit before 26.12 and at
   the end.
5. A drawing with the pointer in a program with `mergeInput := false`: every position arrives.
6. If wanted: a surface in RGBA order (D7), with `checkFrames`.

**Named for the next round:** the blit for any move of an image (D9), with F10 and the numbers of
§3.2 and of 26.11.

## 10. The programs of §3

### 10.1 Against the pure backend

Run with `lake env lean FILE` from the root of a built checkout.

```lean
import LeanGtk.Backend.Mac.Loop
import LeanGtk.Core.Bytes.Writer
import LeanGtk.View.Primitives
open LeanGtk

private def lim := Limits.default
/-- A record of `Mac.Event`: tag, place in 1/64 point, scroll distance in 1/64 point, scale. -/
private def record (tag : UInt32) (x y : Int32 := 0) (dx dy : Int32 := 0) (scale : UInt32 := 0)
    (precise : UInt32 := 0) : ByteArray :=
  let w := (Bytes.Writer.empty 128).u32le tag |>.zeros 12 |>.i32le x |>.i32le y |>.i32le dx |>.i32le dy
  (w.u32le scale |>.u32le precise |>.zeros 88).bytes
private def geometry := record 1 (x := 25600) (y := 19200) (scale := 128)

private def mark : Image := Image.ofFn 40 20 fun _ _ => .ofRgb 42 53 65

/-- Model: the offset of the page, and how many answers came for something out of view.
Message `some d`: the wheel moved by `d`. Message `none`: such an answer. -/
private def viewer : Program (Int × Nat) (Option Int) Nat Nat where
  init := ((0,0),[])
  scene m := Window "Viewer" (.emit {
    kind := .custom "Page"
    props := {minimum := ⟨Len.ofPx 400,Len.ofPx 300⟩,clipped := true
              draw := some fun _ _ _ => .transform ⟨1,0,0,1,0,((m.1 % 200 : Int) : Rat)⟩ (.image mark .nearest)}
    handlers := {onAdjust := some fun
      | .wheel d => some (some (d.y.units / 64))
      | _ => none}})
  update msg m := (match msg with
    | some d => (m.1+d,m.2)
    | none => (m.1,m.2+1),[])

#eval show IO Unit from do
  let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
  let .ok face := Face.parse lim bytes | throw (.userError "font")
  let cfg : Mac.Backend.Config (Option Int) lim := {fonts := .single face,controlMotion := false}
  let .ok (s,o) := Mac.Backend.start viewer cfg geometry | throw (.userError "start")
  IO.println s!"start: frames {o.uploaded}, damage {repr s.damage}"
  let .ok (s,_) := Mac.Backend.step s (.display (record 8 (x := 6400) (y := 6400))) | throw (.userError "enter")
  -- Issue 60: an answer that changes nothing in view.
  let .ok (t,o) := s.deliver none | throw (.userError "deliver")
  IO.println s!"an answer for something out of view: model {t.runtime.model}, frames to present {o.uploaded}, damage empty {decide t.damage.IsEmpty}"
  -- Issue 59: five scroll records of 3 points each, as they wait in the ring of the shim.
  let mut u := t
  let mut frames := 0
  for _ in [0:5] do
    let .ok (n,o) := Mac.Backend.step u (.display (record 13 (x := 6400) (y := 6400) (dy := -192) (precise := 1)))
      | throw (.userError "scroll")
    frames := frames + o.uploaded
    u := n
  IO.println s!"five scroll records: model {u.runtime.model}, frames to present {frames}"
  let .ok (v,o) := Mac.Backend.step t (.display (record 13 (x := 6400) (y := 6400) (dy := -960) (precise := 1)))
    | throw (.userError "sum")
  IO.println s!"one record with the sum: model {v.runtime.model}, frames to present {o.uploaded}"
```

### 10.2 The scratch scene

It was a file `Tests/Bench/Moved.lean` and one case in `apps/Bench.lean`, built with
`lake build bench` and not committed. Row 26.11 makes the scenes of §5.6 from it. Its core:

```lean
private def W : Nat := 3456
private def H : Nat := 1956

private def pagePixel (x y : Nat) : Rgba :=
  if x%220 < 150 && y%23 < 6 then .ofRgb 42 53 65
  else .ofRgb (200+x%50).toUInt8 (y%251).toUInt8 113

/-- Offset of the page and its scale as a fraction over 1000. -/
structure Model where
  x : Int
  y : Int
  scale : Nat

private def page (image : Image) (moving : Bool) (m : Model) : View (Int × Int) :=
  let k : Rat := (m.scale : Rat)/1000
  let w : Int := (image.w*m.scale/1000 : Nat)
  let h : Int := (image.h*m.scale/1000 : Nat)
  let frame : IRect := if moving then ⟨-m.x,-m.y,-m.x+w,-m.y+h⟩ else ⟨0,0,W,H⟩
  .emit {kind := .custom "Page"
         props := {minimum := ⟨Len.ofPx W,Len.ofPx H⟩,clipped := true
                   draw := some fun _ _ _ =>
                     .clip (.rect frame) (.transform ⟨k,0,0,k,-m.x,-m.y⟩ (.image image .nearest))}
         handlers := {onAdjust := some fun
           | .wheel d => some (d.x.units / 64,d.y.units / 64)
           | _ => none}}
```

The program starts at the offset (600, 600), takes one scroll input a frame through
`Runtime.step` (the pointer enters first, as in S4), and reverses the direction every 16 frames.
The time of a frame is the time of that `Runtime.step`. The images were 5000 × 6000 at 1:1,
2500 × 3000 at scale 2 and 1700 × 2000 at scale 3. The conversion was timed apart, with
`LeanGtk.Transfer.rectBytes .bgra front.surface front.surface.bounds`; `Surface.rectBytes`
without the local `csimp` of `Mac/Surfaces.lean` is the reference and takes 300 ms.
