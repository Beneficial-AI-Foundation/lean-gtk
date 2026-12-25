# Frame pacing: the timer, Present notifications and the S3 jitter

Task 19.3a. Measured on 2026-12-23 on the branch of this task, based on commit `4dd2816`.
Task 19.11 then changed the timer. Its rules and measurements are in
[The timer since 19.11](#the-timer-since-1911); the figures of the first task are kept as they were.
Task 19.3b wired the clock into the X11 loop, off by default. See [Vsync in the X11 loop](#vsync-in-the-x11-loop).

**Results**

1. **Vsync pacing cannot change the S3 jitter.** S3 runs headless, with a wait loop of its own. No X11
   code takes part. The jitter there comes from when the operating system lets the process run.
2. **Today's X11 timer is too slow for its cadence.** Lantern Bay asks for 60.0988 frames per second and
   reached 55.6 to 57.0, on a loaded machine. Waits are rounded up to whole milliseconds, and each deadline is
   counted from the last frame instead of from a fixed grid, so every delay is kept. *Fixed by task 19.11.*
3. The Present requests, events and the new clock work against Xvfb, which has no real refresh. Whether
   frames land on a refresh of a screen is not tested anywhere yet.
4. Everything is opt-in. *Since task 19.3b the X11 loop can use it, with `Driver.Config.vsync`.*

**Environment.** Linux 7.0.14 aarch64 sandbox (virtual machine), 8 processors, 15 GB, Lean 4.36.0, Xvfb
21.1.16. Other builds ran all the time, with load averages of 12 to 29. All times are indicative.

## The clock

`App/Fast/Vsync.lean` keeps `Scheduler.Clock` and changes only its *pace*: how long after the last frame
the next may start. A frame is always `Clock.advance` at that pace.

| State | Pace | Default |
|---|---|---|
| nothing trusted: no extension, refused, last answer late or none yet | up to the next grid point of the timer | at most 16.67 ms |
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
| `vsync_rate` | each frame with an answer takes up the shortest frame time, each other one a grid point; one without an answer comes no earlier than the next grid point |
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

## Vsync in the X11 loop

`Driver.Config.vsync`, next to `sharedMemory`, default `false`. It exists for X11 only.

**Who decides.** The loop keeps one `Vsync.Link` for each connection: the clock above, fed with every clock
reading, answer and publication. It tells the clocks of the runtime what a reading means
(`Scheduler.Drive`, set in `Windows.Machine.drive`):

| Drive | When | Effect on frames | Time that `Sub.frames` sees |
|---|---|---|---|
| `grid` | switch off | the timer's grid | grid point |
| `resume` | switch on, nothing trusted | the same grid | grid point, never before the last published time |
| `hold` | an answer is awaited, or came too soon after the last frame | none | |
| `now` | the answer is there, or the limit has passed | one, for every window | the host's reading |

While the display leads, the loop wakes up for `Vsync.wake` instead of the frame deadlines. All other
wake-ups stay.

**The conversation.** After shared discovery the client asks for the extension and its version. When a window
is mapped, it selects completion events for it. After each publication with something animating it sends one
request, before the pixels of that frame. All windows share the clock, so only one of them is asked.

| Event | What happens |
|---|---|
| no extension, or another version | one or two requests in all, then the timer |
| an error for a Present request | the connection stays open, the timer runs, nothing is tried again |
| an answer that does not come | one frame at the limit (50 ms), then the timer |
| answers slower than the limit | the timer throughout |
| the asked window closes | its events end first; a new clock state asks another mapped window |
| a hidden window | asked as before; if the server stops answering, as for a missing answer |
| nothing animates | no request and no wake-up; a late answer is read and ignored |

An answer lost for good leaves the timer in charge until the asked window closes. That is the rule of one
outstanding request.

**`vsync_rate` was replaced.** It said "frames × `Config.least` ≤ elapsed time" and "a frame without an answer
comes a whole interval after the one before". On the grid both are false: a late frame can be followed
after less than `least`. Now it bounds the frames with an answer by `least` each and the others by one for
each grid point, and it holds from any state, not only from an idle clock.

| Statement (`Spec/Correctness/VsyncLoop.lean`) | What is proved |
|---|---|
| `vsync_loop_follows` | a turn with any input changes the clock only by inputs of `Vsync.step` and new conversations |
| `vsync_loop_off` | switched off, every hook in the turn is the old behaviour, and it stays off |
| `vsync_loop_progress` | the wake-up comes at the limit at the latest, a reading from then on draws, and after a missing answer the timer leads |
| `vsync_loop_idle` | nothing animates: no request, no wake-up from the clock |
| `vsync_loop_errors` | only an error for our own Present request is treated in another way than before |
| `vsync_loop_time` | a frame started by the display publishes the host's time |

Not proved, only tested: that the session, which has its own `pacing` flag, never sets it by itself. For
the switch-off path `Tests/X11/VsyncLoop.lean` compares a digest of every packet, wake-up, frame and
published time in four scripted sessions with those of the commit before this task. The other cases of that
file cover each row of the table above, and 40 random displays.

### Lantern Bay, switch on against off

`scripts/pacing-test.sh --pairs 4 --seconds 40`. Four rounds, fixed in advance, arms in turn, the same
binary (`Tests/Backend/VsyncDemo.lean`), Xvfb 21.1.16, other builds running.

| Arm | Load | Frames | Frames/s | Median ms | p95 off cadence ms | Longest ms | Missed | Doubled | Behind |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| timer 1 | 14.3 | 2400 | 60.00 | 16.66 | 6.73 | 41.9 | 30 | 26 | +4 |
| vsync 1 | 13.5 | 2340 | 58.50 | 16.80 | 5.55 | 39.6 | 65 | 6 | +64 |
| timer 2 | 9.6 | 2403 | 60.10 | 16.64 | 5.75 | 30.1 | 22 | 20 | -0 |
| vsync 2 | 9.6 | 2208 | 55.20 | 17.05 | 11.90 | 44.1 | 224 | 28 | +196 |
| timer 3 | 10.9 | 2404 | 60.10 | 16.65 | 2.51 | 27.2 | 1 | 1 | -0 |
| vsync 3 | 8.3 | 2335 | 58.38 | 16.76 | 3.11 | 36.0 | 65 | 0 | +69 |
| timer 4 | 5.8 | 2403 | 60.10 | 16.67 | 2.72 | 20.3 | 0 | 0 | -0 |
| vsync 4 | 3.9 | 2173 | 54.34 | 17.00 | 14.23 | 47.8 | 263 | 46 | +230 |

**What this shows.** On Xvfb the switch makes the pacing worse. In all four rounds the vsync arm drew fewer frames
(54.3 to 58.5 per second against 60.0 to 60.1) and missed more periods (65 to 263 against 0 to 30). It had
fewer doubled frames in rounds 1 and 3 and more in rounds 2 and 4.

A separate run of 12 s under `strace` (load 11) shows where periods go. Of 656 answers 47 came two or more
counts of the server after the one before. In 31 of these the request had left the client within 8 ms after
the previous answer, about 3 ms at the median, so half a period or more was left. Whether the server handled
those requests late or its counter had moved on was not examined. In the other 16 the client was late itself:
its frame took 8 ms or more on the loaded machine. That is a cost of the design. The request goes out after
the publication, so a slow frame loses a whole refresh, where the grid timer only draws late.

**What it cannot show.** Xvfb has no display. Its "refresh" is a software timer of whole milliseconds that
jitters by itself ([above](#measuring)), and it completes a request whether or not anything could be seen. So
these figures say nothing about frames that miss or repeat a real refresh, about tearing, or about how steady
a real display's answers are. "Missed" and "doubled" count gaps against the game's own cadence, not against
the refresh. The vsync arm follows the fake clock by design, so its spread is that clock's spread.
The switch stays off. A decision needs a run on a real screen.

`scripts/pacing-test.sh --live` also runs the loop with a timer of 40 Hz, twice for two seconds. Switched
off it draws 40 frames per second, switched on about 60. So the display really leads.

## The S3 jitter

Target: p95 at most 1 ms. Last quiet value: 2.06 ms ([phase 17](phase17.md)).

**What it measures.** `Tests/Bench/Images.lean` steps the headless runtime. It waits for absolute
deadlines `epoch + tickTime i`: sleep until shortly before (1 to 2 ms until task 19.17, 5 to 6 ms since), then read the clock in a loop. The jitter is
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

**Resolved by task 19.17.** The wait loop now stops sleeping 5 ms before each deadline instead of 1 ms.
The frames, the timed interval, the metric and the limit are unchanged. Measured on 2026-12-24 on an Apple
M5 Max (18 cores, 64 GB, macOS 27.2.1), ten rounds of 20 frames per scene, the two programs in alternating
order. The old program is that of commit `47580bb`. Values are p95 in ms, the median of the rounds with their range:

| Scene | Margin 1 ms | Margin 5 ms | Target |
|---|---:|---:|---:|
| S3, machine about 75% idle | 2.44 (1.53 to 2.70) | **0.08** (0.07 to 0.28) | 1 |
| S3.bgrx, machine about 75% idle | 1.89 (1.58 to 2.14) | **0.09** (0.05 to 0.22) | 1 |
| S3, other programs using 80 to 90% of the processors | 4.59 (1.71 to 8.27) | 1.29 (0.10 to 2.63) | 1 |
| S3.bgrx, the same load | 4.60 (1.41 to 5.35) | 0.75 (0.18 to 6.09) | 1 |

A 14 ms sleep on this machine ends 3.5 ms late (median of 200), so with the old margin the deadline had
passed before the step began. A loop that only read the clock had no gap over 0.5 ms in 5 s. On a loaded
machine the limit is still missed, and on the loaded virtual machine above a margin of 5 ms gave 2.2 to
3.9 ms: judge S3 on a machine that is mostly idle. Raw values:
[margin-19.17.csv](experiments/margin-19.17.csv), [margin-19.17-busy.csv](experiments/margin-19.17-busy.csv).

## A window on macOS

Task 19.18. Lantern Bay in an AppKit window of 768×720 points on the same Mac, 10 s for each run, both
variants twice in alternating order. An instrumented copy of the shim noted the time after each frame was
given to the layer. Jitter is the distance of successive notes from the cadence of 16.639 ms. The first
60 frames are left out.

| Client thread | Machine | Frames/s | Jitter p95 | Longest gap | Gaps over 1.5 periods |
|---|---|---:|---:|---:|---:|
| default class | loaded | 60.1 | 7.66, 8.34 ms | 26.9, 38.2 ms | 8, 11 |
| user-interactive | loaded | 60.1 | 0.96, 0.93 ms | 17.8, 18.0 ms | 0, 0 |
| default class | about 75% idle | 60.1 | 2.92, 2.70 ms | 20.8, 20.6 ms | 0, 0 |
| user-interactive | about 75% idle | 60.1 | 0.89, 1.20 ms | 18.1, 18.0 ms | 0, 0 |

The client waits on a condition variable with a time limit. In the default class that wait ended 2.5 to
3.0 ms late at the median and up to 17.8 ms late under load; in the user-interactive class 1.0 ms late, and
never more than 1.1 ms. The shim now puts the client thread into that class. What is left is mostly the
rounding of each wait up to a whole millisecond.

These times say when a frame reaches the layer, not when the screen shows it. No tool here saw the scanout.

## A window on Windows

Task 22.8. Lantern Bay, without sound, in a Win32 window of 256×240 pixels on the Windows virtual machine
(Windows 11 on ARM64, the x86-64 program emulated, 4 processors, 8 GB). Two runs of 8 s for each row, in
turned order. A temporary copy of the shim noted the time after each `BitBlt`. Jitter is the distance of
successive notes from the cadence of 16.639 ms. The first 60 frames are left out.

| Client thread | Machine | Frames/s | Jitter p95 | Longest gap | Gaps over 1.5 periods |
|---|---|---:|---:|---:|---:|
| normal | quiet | 60.1, 60.1 | 3.31, 3.49 ms | 34.7, 28.8 ms | 1, 2 |
| highest priority | quiet | 60.1, 60.1 | 3.74, 3.96 ms | 33.4, 33.4 ms | 4, 2 |
| normal | 4 busy processes | 60.1, 60.1 | 0.42, 0.48 ms | 17.3, 17.8 ms | 0, 0 |
| highest priority | 4 busy processes | 60.1, 60.1 | 0.40, 0.42 ms | 17.2, 17.5 ms | 0, 0 |

The cadence is right in every run. A quiet machine is *worse* than a busy one. A likely reason is that
idle processors of the virtual machine must be woken by its host; that was not examined, and a real
machine may differ. A higher priority of the client thread does not help, so the shim leaves it alone.

These times say when a frame is copied to the window, not when the screen shows it. Raw values:
[pacing-win-22.8.csv](experiments/pacing-win-22.8.csv).

## Open

* A run with `vsync := true` on a real display, with a compositor and without one.
* The game sees the host's time in frames that the display starts, so its fixed step can run no tick or two in
  a frame when an answer is late ([table](#600988-hz-on-a-60-hz-display)). Smoothing would need `ust` or a filter.
* Sending the request when a frame starts, not after its publication, would lose fewer refreshes to slow frames.
  It changes `Pacer.arm`, `vsync_single` and the rule that an idle clock requests nothing. Not tried.
* The Wayland, AppKit and Win32 loops do not use this clock.
