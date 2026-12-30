# Input latency: late pointer latching

Task 19.4. Measured on 2026-12-23 at commit `b8c2114` with `scripts/latency-test.sh`.

**Results**

1. Today every waiting pointer sample that changes the picture gets a whole frame of its own. After
   200 such samples the next hover or key press shows up 1.1 to 1.5 s late (medians).
2. With late latching the same press or hover shows up after 16 to 32 ms (medians), close to the idle
   value.
3. Without a flood, latching makes no difference that this test can show.
4. The existing batch limits stay as they are. Nothing measured here depends on them.

Since task 19.4b the X11 loop can latch, with `Driver.Config.latching`. It is off by default, and then the
loop behaves as in line 1. See [In the X11 loop](#in-the-x11-loop) and the
[paired evaluation](#paired-evaluation-task-194b), which was made on a quieter machine and gives smaller
delays. The sections up to "Coalescing limits" describe task 19.4 and its figures.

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
* The pointer position after routing needs no check at run time: `Route.native_move` proves that a
  genuine move sets it.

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

## In the X11 loop

`Driver.Config.latching`, next to `sharedMemory` and `vsync`, default `false`. All of the logic is in
`Backend/X11/Multi.lean`.

1. **Decode ahead.** While the oldest waiting input is a pointer sample that everything behind it could
   still replace, the loop decodes the next packet it has already read (`State.ahead`). It stops at
   anything else, at a pending change of scale and when no bytes are left.
2. **Decide once.** `State.take` asks the window for permission and moves to the newest reachable
   sample. This differs from the plan of 19.4, which absorbed sample by sample and kept the permission.
   Now nothing is cached that a frame in between could make stale.
3. **Deliver.** If samples were skipped, the secure dwell of that window starts again.

If a packet decoded ahead gives an error, for example because the queue is full, it is not consumed. The waiting
sample is delivered and the packet is read again. This rule is tested, not proved.

| Statement (`Spec/Correctness/LatencyLoop.lean`) | What is proved |
|---|---|
| `latency_loop_follows` | over a whole turn, inputs leave the queue in order and once; only motion is skipped, with a newer sample of the same window right behind it, below the queue budget, with the switch and the window's permission |
| `latency_loop_received` | each input taken from the queue was handed to the step function of the application (`Windows.step`, or that of its restriction), and the answers are in the turn's output in that order |
| `latency_loop_take` | one decision, for any state |
| `latency_loop_exact` | other inputs are never skipped; held buttons, drags and protected windows get every sample |
| `latency_loop_off` | switched off, every place that could differ does what it did before |
| `latency_loop_pointer` | the pointer ends at the chosen sample; other windows are untouched |
| `latency_loop_ahead` | only pointer motion at the front waits for more decoding |

**What the statements leave open.** `latency_loop_received` does not describe the other answers of a turn, such
as continuations, clock ticks during a wait for the input method, and keys that it releases. It also
does not say which arrivals the server caused.

**What the tests leave open** (`Tests/X11/LatencyLoop.lean`, on against off).

* Pixels are compared only after all fades have ended. A button that the pointer only crossed fades out without the
  switch and never lights up with it, so pictures in between differ.
* Random scripts that overflow a queue of 24 entries with the switch off are skipped, since there is
  nothing to compare with.
* No test runs latching together with an input method.

Skipping needs the application's consent: the caller promises that nothing outside the window tree
watches intermediate positions.

## Paired evaluation (task 19.4b)

### Prediction

Written after one trial round that tested the script, and before the series. Twelve rounds, fixed in
advance, both arms from one program (`Tests/Backend/LatchDemo.lean`), order alternating.

| Case | Expected change with latching | Reason |
|---|---|---|
| hover, key, idle | none | one sample waits at most, so nothing is skipped |
| hover or key after 200 samples at 1 kHz | none on a quiet machine | a frame takes about 0.6 ms, so no backlog forms |
| hover or key after a burst of 200 | about 110 ms less, at least 80 % | 200 frames become a few |
| processor time of the burst | at least 80 % less | the same |
| processor time of sweeps at 1 kHz | within 10 % | samples arrive slower than frames are prepared |
| 3 s idle | none, 0 ms and 0 wake-ups | no input, no work |

### Result

Measured on 2026-12-24 on a work-in-progress commit (`65d5d8e`, since squashed into the commit of task
19.4b). The loop code that runs is the same; only proofs and statements changed afterwards.
Linux 7.0.14 aarch64 sandbox (virtual machine), 8 processors, 15 GB, Lean 4.36.0, Xvfb. Load average at the
start of each round: 2.3, 1.9, 1.3, 1.2, 1.0, 1.6, 1.6, 1.1, 1.2, 1.4, 1.3, 2.1. The machine was fairly
quiet but shared.

```
scripts/latency-test.sh --pair --rounds 1 --seed N --log FILE      # twelve times, N = 401 to 412
```

Medians in ms of the twelve round medians. The last two columns are the median of the paired differences and
its interval from order statistics (96.1 %).

| Case | Off | On | On - off | 95 % interval |
|---|---:|---:|---:|---:|
| hover, idle | 10.0 | 9.6 | +0.7 | -1.5 to +2.0 |
| key, idle | 3.2 | 3.6 | 0.0 | -0.6 to +3.1 |
| hover after 200 samples at 1 kHz | 10.9 | 11.3 | +1.6 | -4.8 to +3.8 |
| key after 200 samples at 1 kHz | 1.8 | 1.8 | 0.0 | 0.0 to 0.0 |
| hover after a burst of 200 | 125.4 | 12.5 | **-116.1** | -120.8 to -109.3 |
| key after a burst of 200 | 129.8 | 5.5 | **-123.3** | -127.3 to -119.1 |
| processor time, burst of 200 and a key | 140.2 | 23.0 | **-123.0** | -144.4 to -117.0 |
| processor time, 2 s of sweeps at 1 kHz | 209.4 | 209.6 | +5.1 | -26.4 to +23.3 |
| processor time, 3 s idle | 0 | 0 | 0 | 0 to 0 |
| context switches, 3 s idle | 0 | 0 | 0 | 0 to 0 |

* **The gain is real only when input waits.** After a burst the last input shows up about 0.12 s earlier, and the
  burst costs about 84 % less processor time.
* **Ordinary use shows no benefit.** Single inputs and even motion at 1 kHz are within the noise. This window
  draws a frame faster than such samples arrive. The large gain for the 1 kHz flood in task 19.4 came
  from the load of 19 to 25 at that time. A slower machine or a heavier window may see it; that was not
  measured here.
* **Idle stays idle.**

### Against the rule of Plan.md §8.1

| Condition | State |
|---|---|
| a theorem | yes, the statements above |
| byte-identical goldens | yes with the switch off; with it on, skipped intermediate pictures are the point |
| a measured gain | yes for a backlog, none otherwise |
| no regression above 2 % elsewhere | **not shown**: the interval for sweeps is -13 % to +11 %; other scenes were not run |

### Recommendation

Keep the switch **off by default**. It helps applications that fall behind their input, and those can turn it on
if they accept skipped positions. Making it the default needs a consent rule, a heavier window where
frames are slower than samples, and enough rounds to settle the 2 % question for ordinary motion.
