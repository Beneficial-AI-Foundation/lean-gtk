# Frame pacing: the timer, Present notifications and the S3 jitter

Task 19.3a. Measured on 2026-12-23 on the branch of this task, based on commit `4dd2816`.
Task 19.11 then changed the timer. Its rules and measurements are in
[The timer since 19.11](#the-timer-since-1911); the figures of the first task are kept as they were.

**Results**

1. **Vsync pacing cannot change the S3 jitter.** S3 runs headless, with a wait loop of its own. No X11
   code takes part. The jitter there comes from when the operating system lets the process run.
2. **Today's X11 timer is too slow for its cadence.** Lantern Bay asks for 60.0988 frames per second and
   reached 55.6 to 57.0, on a loaded machine. Waits are rounded up to whole milliseconds, and each deadline is
   counted from the last frame instead of from a fixed grid, so every delay is kept. *Fixed by task 19.11.*
3. The Present requests, events and the new clock work against Xvfb, which has no real refresh. Whether
   frames land on a refresh of a screen is not tested anywhere yet.
4. Everything is opt-in. No loop uses it. The wiring for 19.3b is at the end.

**Environment.** Linux 7.0.14 aarch64 sandbox (virtual machine), 8 processors, 15 GB, Lean 4.36.0, Xvfb
21.1.16. Other builds ran all the time, with load averages of 12 to 29. All times are indicative.

## The clock

`App/Fast/Vsync.lean` keeps `Scheduler.Clock` and changes only its *pace*: how long after the last frame
the next may start. A frame is always `Clock.advance` at that pace.

| State | Pace | Default |
|---|---|---|
| nothing trusted: no extension, refused, last answer late or none yet | the interval, as today | 16.67 ms |
| last answer in time, next one awaited | the limit | 50 ms |
| an answer is ready | the shortest frame time | 4.17 ms |

* One notification is requested after each frame, only while something animates, never two at a time.
* The first request, and each one after a late answer, is a probe: the timer runs until it is answered.
  A server that answers once a second therefore changes nothing.
* An answer lost for good leaves the clock on the timer for the life of that window. A second request
  would break the rule of one outstanding notification.
* `msc` and `ust` decide nothing. The request says "the next refresh" (target 0, divisor 1). On this Xvfb
  `ust` agrees with the host's monotonic clock to about 0.05 ms, but nothing may rely on that.

| Statement (`Spec/Correctness/Vsync.lean`) | What is proved |
|---|---|
| `vsync_single` | at most one request outstanding; at most one frame for each answer |
| `vsync_rate` | frames × shortest frame time ≤ elapsed time; frames without an answer are a full interval apart |
| `vsync_progress` | a frame is due at the wake-up time, at most the limit after the last one |
| `vsync_idle` | nothing animates: no request, no wake-up, no frame |
| `vsync_time` | time never runs back; each step is at most the cap |
| `vsync_timer` | without timely answers, runs equal `Clock.advance` exactly |
| `vsync_counters` | `msc`, `ust`, foreign and repeated notifications have no influence |

`Spec/Correctness/X11PresentExt.lean` has the wire layer: `x11_present_ext_requests`, `_replies`,
`_events`, `_ticker`.

`PresentPixmap` is not modelled, and 19.3b does not need it. It would move pixels through server pixmaps
and could avoid tearing, but the clock needs only `NotifyMSC`, and the pixels already go by MIT-SHM.

### 60.0988 Hz on a 60 Hz display

One frame per refresh. The game's fixed step makes up the difference: over a simulated minute (3600
frames, 3603 ticks) five frames ran two ticks. The frame time is the host's reading, so uneven delivery
shows when the two rates drift past each other:

| Delay of an answer | Frames with no tick | Frames with two |
|---|---:|---:|
| none | 2 | 5 |
| up to 0.3 ms | 7 | 10 |
| up to 2 ms | 63 | 66 |

Smoothing the frame time would help, but needs either `ust` or a filter. It is not part of this task.

Displays faster than the interval animate at their own rate, up to the shortest frame time (240 frames
per second by default). That costs more power than today. `Config.floor` limits it.

## Measuring

```
scripts/pacing-test.sh                       # both parts, about a minute
scripts/pacing-test.sh --live                # protocol and clock only
scripts/pacing-test.sh --demo timer=COMMAND vsync=COMMAND
```

The demo part gets a DAMAGE event from the server for each upload and notes the host time.

**What Xvfb is.** It has no display hardware. Its Present extension counts a pretended refresh of about
60 Hz with a software timer. It cannot be started without the extension; the reply for an unknown name
stands in for that case.

* The test can show: requests are accepted, events decode, one frame per answer, when frames reach the
  server, missed and doubled frames against a cadence.
* It cannot show: tearing, whether a frame makes the next scanout, or how steady a real refresh is. A gain
  or loss from vsync on Xvfb says little about a screen.

| Live client, 120 refreshes, two of three runs | Median | p5 to p95 | Range |
|---|---:|---:|---:|
| time between answers | 16.4, 16.9 ms | 14.2 to 18.8, 13.1 to 19.8 ms | 11.1 to 28.2 ms |
| arrival after `ust` | 0.05, 0.04 ms | 0.03 to 0.07 ms | up to 4.0 ms in the third |

The unevenness is already in the server's own time stamps. Xvfb's pretended refresh is a worse clock than
the client's timer.

| Lantern Bay before 19.11 | Load | Frames | Frames/s | Median | p95 off cadence | Longest | Missed | Doubled | Behind |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 20 s | 26.2 | 1119 | 55.98 | 17.33 ms | 6.91 ms | 48.8 ms | 26 | 3 | 82 periods |
| 50 s | 14.0 | 2778 | 55.56 | 17.64 ms | 5.70 ms | 31.3 ms | 42 | 7 | 227 periods |
| 50 s, again | 17.4 | 2852 | 57.04 | 17.42 ms | 3.32 ms | 28.0 ms | 5 | 1 | 153 periods |

The missed gaps account for only a part of the periods lost. The rest is lost a little in every frame:

* `Loop.millis` rounds each wait up to a whole millisecond. `strace` shows only whole ones. This adds
  half a millisecond on average.
* `Clock.frame` sets the next anchor to the time the frame really began. A late wake-up moves all later
  frames as well.

## The timer since 19.11

**The rule.** Deadlines are the multiples of the interval in host time. After a frame at any time the next
one is due at the first multiple after it. `Clock.advance` and the plans are unchanged: the runtime passes
`Clock.gridPace`, the distance from the last frame to the next grid point, as their pace.

* A late wake-up moves no later deadline. A frame that is late by less than an interval is followed by the
  next grid point.
* After a stall or a suspension one frame is due, then the grid point after it. Nothing is caught up.
* The grid starts at time zero of the runtime's clock and needs no state. All windows and frame observers
  share its points, so they also share wake-ups. The first frame of an animation comes at the next grid
  point, up to one interval after its start. Before, it always came a whole interval after.
* Two frames can be closer than an interval if the first was late. In any stretch of time there is at
  most one for each interval, plus one.

**Which time is published.**

| Reader | Time | Reason |
|---|---|---|
| `Sub.frames` | the grid point | A frame late by less than an interval has a step of exactly one interval, so a fixed-step game gets one tick in each frame. |
| animation tracks | the reading of the host, as before | A track is a function of time and has no ticks. Tests and goldens that set the clock by hand keep their values. |

The step is capped as before. Published time is less than one interval behind the host clock, except for
what the cap cuts off. A test that sets the clock by hand sees `Sub.frames` rounded down to a grid point.

Simulated: ten minutes of the 60.0988 Hz game, 36,059 grid points, wake-ups late by a random time
(seed 1911). "Exact" waits to the nanosecond, "1 ms" rounds up.

| Timer | Late by up to | Frames | Frames/s | Frames with no tick | With two or more |
|---|---:|---:|---:|---:|---:|
| old: from the last frame, 1 ms | 1 ms | 34,283 | 57.1 | 0 | 1,775 |
| from the last frame, exact | 1 ms | 35,004 | 58.3 | 0 | 1,054 |
| grid, 1 ms | 1 ms | 36,059 | 60.1 | 0 | 0 |
| **grid, exact** | 1 ms | 36,059 | 60.1 | 0 | 0 |
| grid, exact, publishing the time of the wake-up | 2 ms | 36,059 | 60.1 | 8,951 | 8,950 |

So the grid alone restores the rate. Exact waits then remove a delay of up to 1 ms in each frame.

**The wait.** `Loop.remaining` is the exact time to the earliest deadline. On Linux `lgtk_wait` uses
`ppoll`, which counts on the same monotonic clock and never ends early. macOS has no `ppoll`, and its
`poll` counts milliseconds. There `lgtk_wait` rounds up to a microsecond, waits with `select`, then asks
`poll` without waiting what is ready. Both bound the time, report an interruption instead of retrying, and
leave the rest to the loop, which computes a new wait from its deadline. The Wayland and AppKit loops still
round up to a millisecond. With the grid that no longer lowers their rate.

| Statement (`Spec/Correctness/Cadence.lean`) | What is proved |
|---|---|
| `cadence_rate` | over any readings, frames × interval ≤ grid points passed; at most one frame per interval, plus one |
| `cadence_exact` | wake-ups late by less than an interval: a frame at every grid point |
| `cadence_late` | a late frame does not move later deadlines; the next is at most an interval away |
| `cadence_gap` | after any gap one frame, then none before the next grid point |
| `cadence_idle` | nothing animates: no frame and no wake-up |
| `cadence_runtime`, `cadence_frames` | the window clocks and the clock of frame observers follow these rules |
| `cadence_time` | published time never runs back, steps are capped, the lag is under one interval |
| `cadence_steps` | on-time frames are one interval apart; the fixed step gets `k` or `k + 1` ticks |
| `cadence_wait` | the wait is exact, never late, and never short below 24 days |

Lantern Bay on Xvfb, `scripts/pacing-test.sh --demo --seconds 40`, arms interleaved, three rounds fixed in
advance. The commit before this task against this task. Other builds ran, so the times are indicative.

| Arm | Load | Frames | Frames/s | Median | p95 off cadence | Longest | Missed | Doubled | Behind |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| before 1 | 28.7 | 2161 | 54.04 | 17.78 ms | 12.83 ms | 94.0 ms | 253 | 77 | 242 periods |
| after 1 | 28.9 | 2384 | 59.60 | 16.42 ms | 10.45 ms | 66.4 ms | 131 | 112 | 20 periods |
| before 2 | 25.4 | 2261 | 56.53 | 17.33 ms | 9.33 ms | 49.1 ms | 106 | 53 | 142 periods |
| after 2 | 24.0 | 2394 | 59.85 | 16.33 ms | 8.98 ms | 36.6 ms | 82 | 79 | 10 periods |
| before 3 | 23.4 | 2281 | 57.03 | 17.06 ms | 8.64 ms | 44.0 ms | 77 | 52 | 123 periods |
| after 3 | 20.3 | 2396 | 59.90 | 16.42 ms | 9.01 ms | 54.0 ms | 80 | 93 | 8 periods |

The periods still lost are delays longer than an interval, which nothing makes up. "Doubled" rises: after a
late frame the next one is on time again, so the gap between them is short. Before, that gap was a whole
interval and the delay was kept. The spread of single gaps (p95) comes from the machine and did not improve.

### What 19.3b has to change

`Vsync` still falls back to a constant interval. To fall back to this timer:

1. `Pacer.pace` gives `cfg.interval` in its last case. It must give `clock.gridPace cfg.interval`, so it
   needs the clock as an argument, and `Vsync.wake` and `Vsync.step` pass it on.
2. `timerStep` must use `c.advance sample (c.gridPace cfg.interval) cfg.cap`. `vsync_timer` then says that
   the fallback equals the grid timer, with the same wording.
3. `vsync_rate` changes. Its second half says that a frame without an answer comes a whole interval after
   the one before. On the grid it comes at the next grid point. Its first half needs every pace to be at
   least `Config.least`, and a grid pace can be shorter. Either bound the frames as `cadence_rate` does, or
   use the larger of the two paces, but then the fallback is not exactly the timer.
4. `vsync_progress` keeps its form, since a grid pace is at most the interval.
5. In step 6 of the wiring below, set the *pace* that `Runtime.animate`, `Runtime.schedule`,
   `Host.sampleFrame` and `Host.plan` now compute with `gridPace`, not the interval.
6. `Host.sampleFrame` publishes the grid point (`Clock.beat`). A frame started by an answer must publish the
   host's time (`Clock.frame`) instead: on a display faster than the interval, several frames would
   otherwise show the same time.

## The S3 jitter

Target: p95 at most 1 ms. Last quiet value: 2.06 ms ([phase 17](phase17.md)).

**What it measures.** `Tests/Bench/Images.lean` steps the headless runtime. It waits for absolute
deadlines `epoch + tickTime i`: sleep until 1 to 2 ms before, then read the clock in a loop. The jitter is
the difference between two successive *completion* times, less the ideal period. So

    jitter = | change of start delay + change of step time |

There is no X server, no `Scheduler` wait and no `poll` in it. Deadlines are not computed from the end of
a frame, so nothing accumulates.

**Breakdown.** A scratch copy of the workload also recorded start delay and step time. Its *spin* variant
never sleeps. Ranges of p95 in ms over six runs of 240 frames at a load of 17 to 23:

| Variant | Start delay | Change of start delay | Change of step time | Jitter |
|---|---:|---:|---:|---:|
| as committed | 1.6 to 2.9 | 2.3 to 3.8 | 1.1 to 2.7 | 3.1 to 4.4 |
| never sleeps | 0.2 to 1.1 | 0.7 to 2.5 | 0.7 to 1.6 | 1.6 to 2.6 |

| Possible cause | Finding |
|---|---|
| Sleep overshoot | Large. A plain 14 ms sleep in Python overshoots by 0.07 ms at the median and 2.0 to 3.3 ms at p95, more than the reserve of 1 to 2 ms. |
| Waiting for a processor | Large here. In 1,190 frames, 338 were over 1 ms; in 196 of those the thread had been queued for more than 0.5 ms. |
| Interruptions the guest does not count | Large. A loop that only reads the clock lost 5 to 6% of 6 s in some 220 gaps of 0.5 to 10 ms, nearly all without queueing. The likely cause is the host of the virtual machine; that is not proved. |
| Step time | A smaller share. The median is 0.8 ms and the p95 1.1 to 1.8 ms; back to back 0.7 and 0.8 to 1.3 ms. The tail looks like the same interruptions. |
| Garbage collection | None. Lean counts references. |
| Deadline from the frame end | Not in S3. It is in the X11 loop, see above. |

Raising the priority (`nice -15`, three runs) did not bring any variant to 1 ms.

**Conclusion.** Most of the jitter seen here comes from the machine and the bench's sleep, not from the
toolkit's step. Even without any sleep the target was missed. A change to the X11 loop cannot meet it,
because S3 does not run that loop.
Not known: the split on a quiet host. The 2.06 ms were measured on one, and this breakdown was not.

> **Questions for the owner, no change made**
>
> 1. May the bench's wait loop keep a larger reserve than 1 to 2 ms, or not sleep at all? That changes the
>    workload. With a reserve of 5 ms the jitter here was 2.2 to 3.9 ms, so it is no sure gain.
> 2. Should the phase 19 exit count the pacing of *presented* frames (this script, on a real display or a
>    quiet machine) instead of S3's headless completions? Vsync pacing can only be seen there.

## Recommendation for 19.3b

1. First repeat the breakdown on a quiet host. If the clock-reading loop alone has gaps over 1 ms more
   often than in 5% of frames, the limit is out of reach on that machine.
2. Wire the clock as below, off by default, and judge it by missed and doubled frames and the rate.
3. The timer that remains the fallback has exact waits and deadlines on a grid since task 19.11. Adapt
   `Vsync` to it as listed [above](#what-193b-has-to-change).

### Wiring, step by step

| Step | File | Change |
|---|---|---|
| 1 | `Wire/Reply.lean` | `ReplyKind.presentVersion` and its data, decoded with `PresentExt.replyBody` |
| 2 | `Sequence.lean`, `Resources.lean`, `Ids.lean` | an `Operation` for the extension; an identifier kind for the event context, taken from the client's range |
| 3 | `Client.lean` | negotiate like `Sharing`: `query`, `discover`, version, then allow `select` and `notify`; check for equal opcodes. `windowId` gives none for generic events, so add a message for a completion, using `Ticker.notice?` |
| 4 | `Client.lean`, `Windows.lean` | an error with `Ticker.refused` gives `Pacer.refuse` and does not close the connection, as `receive` already does for MIT-SHM |
| 5 | `Windows.lean` | after the first mapped window: `select`, then `offered := true`. When that window closes, start again with a new `Pacer` and context on another one. All windows share one runtime clock, so there is one pacer per connection |
| 6 | `Multi.lean` | keep the `Pacer`. Before each `.clock`, set the runtime's interval to `pacer.pace cfg`. It must reach `Host.sampleFrame`, `Host.plan`, `Runtime.animate` and `Runtime.schedule`, which all read `cfg.host.interval` |
| 7 | `Multi.lean` | a completion calls `Pacer.answer` with the host time at which it was read, then a clock step follows. A frame calls `Pacer.frame`. After the publication `Pacer.arm` may give a serial: put `Ticker.request` in the same batch, before the uploads |
| 8 | `Loop.lean`, `Host.lean` | a switch in `Driver.Config`, like `sharedMemory`. `wakeAt` already carries the pace |
| 9 | S/P `Correctness/VsyncLoop` | the loop's pacer follows `Vsync.step`; with the switch off all outputs are unchanged |

Two points to watch:

* The runtime has two anchors, `Host.State.frameAnchor` and the animation clock's `lastFrame`. "Animating"
  means either is set. Call `Pacer.frame` once if either one produced a frame.
* While a turn reports `more` the loop sends no clock reading. A backlog delays the answer too, and an
  answer read after the limit counts as late.
