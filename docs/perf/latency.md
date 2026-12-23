# Input latency: late pointer latching

Task 19.4. Measured on 2026-12-23 at commit `b8c2114` with `scripts/latency-test.sh`.

**Results**

1. Today every waiting pointer sample that changes the picture gets a whole frame of its own. After
   200 such samples the next hover or key press shows up 1.1 to 1.5 s late (medians).
2. With late latching the same press or hover shows up after 16 to 32 ms (medians), close to the idle
   value.
3. Without a flood, latching makes no difference that this test can show.
4. The existing batch limits stay as they are. Nothing measured here depends on them.

Latching is opt-in and not wired in. The X11 loop still behaves as in line 1.

## Where the time goes

Read from `Backend/X11/{Multi,Host,Loop}.lean` and `App/Runtime.lean` at the commit above.

* **One event per runtime step.** `Multi.State.work` prefers a waiting input over decoding the next
  packet. One X11 event is decoded, routed and published before the next one is looked at. If it
  changes anything visible, that is a full frame: layout, paint, raster and upload.
* **The socket is read once per turn**, up to 16 MiB. A backlog is therefore read in one go and then
  worked off frame by frame. New input waits behind all of it.
* **A sample that arrives while a frame is prepared** waits for the rest of that frame, then for one
  frame per earlier sample that changes the picture. The clock step comes before the input, so
  during an animation it also waits for one animation frame.
* **Timers wait too.** While a turn reports `more`, the driver sends `.pump` and no clock reading.
  Timers stand still until the backlog is gone. This is read from the source, not measured.

## The operation

`LeanGtk/App/Fast/Latency.lean`. Just before a frame, `latch` moves from the oldest waiting input
forward to the newest pointer sample that no other input separates from it. Presses, releases, keys,
scrolls, crossings, clock readings and inputs of other windows are barriers.

| Statement (`Spec/Correctness/Latency.lean`) | What is proved |
|---|---|
| `latency_order` | only replaced motion is skipped; barriers and final position are unchanged |
| `latency_newest` | the chosen sample is the newest one before the next barrier; with only motion waiting, the newest of all |
| `latency_session` | over any arrivals and decisions, nothing is delivered twice, reordered or lost except replaced motion |
| `latency_bounded` | one decision uses at most `Limits.eventQueue` samples; a clock reading behind a flood is next |
| `latency_stream` | the validated stream is a coalesced form of the full one, with the same exit state |
| `latency_incremental` | deciding after each decoded packet gives the same choice |
| `latency_frame` | the frame is the ordinary runtime step from the chosen sample; a secure dwell starts again |
| `latency_exact` | secure and path-sensitive windows, held buttons and every-sample mode get every input as today |

**Limits of the guarantee**

* If a press or key is already waiting, the frame shows the newest sample *before* it. Showing a later
  one would reorder input. The later sample follows after the barrier.
* While a button is held nothing is skipped. Dragging a slider or a selection gains nothing.
* One `onHover` handler, gesture recognizer or secure target anywhere in the window switches skipping
  off for the whole window, as `Runtime.Input.eligible` requires.
* The pointer position after routing is checked at run time in `Runtime.Latency.step`, with the oldest
  input as the fallback. The router has no lemma for it, because its functions are private.

## Method

The script starts a private Xvfb and the Counter demo, injects input with XTEST and reads a small part
of the window back until its pixels change. The time runs from just before the injection to the first
readback that differs. It includes the readback, which repeats about every 0.2 ms.

* *Hover* moves onto the "+" button. *Key* presses space on that button and waits for the new count.
* *Flood* first sends 200 samples that cross the edge of the "−" button each time, at 1 kHz or as one
  burst. Only the hover or key press after them is timed.
* Each round starts fresh clients. The order of the arms alternates between rounds.

Both arms are the same demo. *Today* is the commit above. *Latched* adds the wiring described below in
a scratch copy that is not committed.

**Environment.** Linux 7.0.14 aarch64 sandbox, 8 processors, 15 GB, Lean 4.36.0, Xvfb. Other builds ran
all the time: the load average was 19 to 25. The numbers are indicative. They support the difference
between a second and some tens of milliseconds, and no finer comparison.

```
scripts/latency-test.sh                                      # this checkout, about a minute
scripts/latency-test.sh --rounds 4 today=BINARY latched=BINARY
```

## Measurements

Three sessions of four rounds, seeds 191, 192 and 193. Each cell gives the median / p95 in ms of each
session. Idle rows have 80 samples per session and arm, the others 12, so their p95 is the largest
value.

| Case | Today | Latched |
|---|---|---|
| hover, idle | 25.8 / 31.7, 25.8 / 29.5, 30.3 / 39.8 | 25.3 / 33.3, 26.3 / 39.2, 28.5 / 40.6 |
| key, idle | 15.5 / 25.1, 15.7 / 25.4, 16.5 / 31.3 | 15.5 / 21.4, 14.5 / 21.6, 21.9 / 39.5 |
| hover after 200 samples at 1 kHz | 1121.7 / 1308.9, 1118.0 / 1828.8, 1333.5 / 1756.9 | 25.6 / 46.0, 28.3 / 36.9, 29.3 / 55.0 |
| key after 200 samples at 1 kHz | 1143.7 / 1346.3, 1094.3 / 1336.8, 1515.1 / 1765.9 | 26.1 / 53.4, 23.5 / 37.6, 32.3 / 71.3 |
| hover after a burst of 200 | 1320.9 / 1654.7, 1226.1 / 1937.6, 1519.8 / 1649.0 | 25.3 / 43.5, 24.6 / 36.2, 28.5 / 48.8 |
| key after a burst of 200 | 1288.1 / 1633.8, 1277.0 / 2686.2, 1547.8 / 2349.0 | 16.2 / 36.2, 21.0 / 26.7, 28.3 / 45.0 |

* The backlog of a burst is 6 to 8 ms per sample, about the cost of one frame at this load.
* A flood that stays inside one button does not build up a backlog today either. In one session of two
  rounds (load 24 to 25, 6 samples per case) today's medians were 14 to 33 ms, latched 13 to 26 ms.
  Such samples change nothing, so they cost no frame.
* Hover is about 10 ms slower than a key press in the idle rows. The likely reason is the fade: its
  first frame still shows the old colour, and the next one comes a frame interval later.

The flood is a worst case: every sample changes the picture. A real pointer crosses edges less often.

## Coalescing limits

| Limit | Value | Role |
|---|---:|---|
| `Limits.eventQueue` | 4096 | storage; also the latch budget. The merge on overflow (`offerRaw`) is not used by the X11 loop |
| `Limits.msgsPerFrame` | 1024 | messages per frame |
| `X11.Backend.Config.quantum` | 64 | transitions per turn |

No change. The delay comes from giving each sample a frame, not from the size of a batch: 200 samples
are far below 4096. A smaller limit would only refuse input earlier; every accepted sample
would still get its frame. With latching, a flood of 200 already costs about as much as a single event, so there is no delay left for a
different limit to remove. Other values were not measured.

## Wiring for the X11 loop

All of it is in `Backend/X11/Multi.lean`; the driver does not change.

1. `State` gets `hold : Option Bool := none` (permission for the waiting sample) and
   `skipped : Nat := 0`.
2. After each `.read`, look at `inputs`. If it holds one motion and `hold` is empty, set `hold` to
   `Runtime.Latency.allowed .hover` of that owner's window. If it holds two inputs of the same owner and
   `hold` is `some true`, call `Held.absorb` with the count in `skipped`. On success keep only the newer
   input. `latency_incremental` justifies deciding packet by packet.
3. In `State.work`, just before a waiting input selects `.runtime`, select `.read` while undecoded bytes
   remain, `hold` is `some true`, exactly one input waits and `skipped + 1 < eventQueue`.
4. In `State.run`, when it takes an input, reset both fields. If `skipped` was not 0, apply
   `Runtime.Latency.interrupt` to that window first.

The view returns the raw event of `.ordinary (.native owner e)` and nothing for any other input. Compare
the owners before absorbing. The multi-window step does not repeat the run-time check of the pointer
position; a lemma in `App/Route.lean` that a genuine move sets `pointer` would settle it.

Skipping needs the application's consent: the caller promises that nothing outside the window tree
watches intermediate positions. Before adoption, run the paired evaluation of Plan.md §8.1 and §8.2 on
a quiet machine.
