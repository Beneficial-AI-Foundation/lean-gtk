# Sound pacing: Lantern Bay on private sound servers

Task 20.23, for the exit criterion of [the sound plan](../sound-plan.md), section 10. Measured on
2026-12-22 at commit `9223ee6` with `scripts/audio-pacing.sh`.

**Results**

1. At the default latency (80 ms), 14 of 16 runs of 60 s or more had no underrun on PulseAudio, and
   14 of 14 on PipeWire. The 2 others fell together with other work on the machine, during which
   the sound arrived with pauses of 48 to 139 ms.
2. The 66,119 frames dropped on PulseAudio in the earlier 20 s run come from the late start of its
   null sink. They are dropped in the first 2 s. With a sink that is already running, nothing is
   dropped.
3. The clocks of this test do not drift measurably. A real sound card's does, and nothing corrects
   it: at an assumed 100 ppm an underrun or a skip comes within minutes to three quarters of an
   hour.
4. Recommendation: keep `latency` 80 ms and `maxQueue` 250 ms.

## Method

The script starts a private display and a private server for each run and plays on the null sink,
which has a clock. The demo runs unchanged (`--measure 60`). Its connection goes through a relay
that passes every byte on and reads along; `/proc` gives the context switches and processor time of
the sound thread. A row is recorded every 0.25 s. The head of the script defines each column.

* **Exact:** delivered frames, underruns (messages of the server) and, from the tune itself, which
  frames are missing. Each run compares delivered frames and underruns with the demo's own counters
  and fails if they differ.
* **Calculated:** the client's queue. Against the client's own status in an instrumented copy of
  the demo it was at most 29 ms off after the start. At the end of a run the script compares it
  with what the demo dropped there: in one run it was 49 ms too high, and the script said so.
* **Server queue:** its buffer less the unused credit. This is an upper limit, because servers ask
  for sound in portions.

The variations use a scratch copy of the demo in which only `StreamConfig` differs.

**Environment.** Linux 7.0.14 aarch64 sandbox (virtual machine), 8 processors, 15 GB, Lean 4.36.0,
Xvfb, PulseAudio 17.0, PipeWire 1.4.2 with WirePlumber 0.5.8. Two other agents built on the machine
at times, so each run records the load average and the processors in use ("busy").

**Side by side or alone.** The two servers ran at the same time except where noted. One run alone
on each server gave the same picture (PulseAudio: least server queue 11 ms, 76 wake-ups/s;
PipeWire: 34 ms, 99 wake-ups/s; no underruns). Other builds disturbed the numbers; the second
server did not visibly.

**The relay** is not the reason for the good result: without it, the demo reported 0 underruns on
PulseAudio in two runs of 60 s, and in two of 30 s beside four busy processes.

## Default settings

`latency` 80 ms, `maxQueue` 250 ms. No run had an underrun in the first second. "Later" is after
it; "dropped late" is after 3 s.

| run | server | load | busy | underruns later | accepted | delivered | dropped | dropped late | client queue max ms | server queue ms, least / median | wake-ups/s | cpu ms/s |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 60 s, 1 | PulseAudio | 8.3-9.3 | 6.8 | 0 | 2644585 | 2568767 | 75818 | 0 | 38 | 3 / 54 | 83 | 1.4 |
| 60 s, 2 | PulseAudio | 9.3-5.0 | 2.8 | 0 | 2644585 | 2568742 | 75843 | 10395 | 246 | 9 / 59 | 80 | 1.4 |
| 60 s, 3 | PulseAudio | 4.7-2.2 | 0.7 | 0 | 2643851 | 2568596 | 75255 | 0 | 40 | 15 / 70 | 77 | 1.6 |
| 60 s, 1 | PipeWire | 8.3-9.3 | 6.8 | 0 | 2644585 | 2644354 | 231 | 0 | 29 | 45 / 80 | 106 | 2.3 |
| 60 s, 2 | PipeWire | 9.3-5.0 | 2.8 | 0 | 2645319 | 2645294 | 25 | 0 | 33 | 40 / 70 | 102 | 1.9 |
| 60 s, 3 | PipeWire | 4.7-2.2 | 0.7 | 0 | 2644585 | 2644354 | 231 | 0 | 24 | 55 / 80 | 100 | 2.1 |
| 60 s, sink running | PulseAudio | 2.1-1.5 | 1.4 | 0 | 2644585 | 2644585 | 0 | 0 | 34 | 11 / 57 | 80 | 1.9 |
| 60 s, sink running | PipeWire | 2.1-1.5 | 1.4 | 0 | 2645319 | 2645294 | 25 | 0 | 33 | 33 / 64 | 101 | 2.5 |
| 60 s, 4 busy processes | PulseAudio | 1.7-3.8 | 4.9 | 0 | 2644585 | 2568752 | 75833 | 0 | 35 | 15 / 62 | 80 | 2.3 |
| 60 s, 4 busy processes | PipeWire | 3.8-4.6 | 4.7 | 0 | 2644585 | 2644585 | 0 | 0 | 36 | 38 / 70 | 101 | 2.1 |
| 300 s | PulseAudio | 4.4-1.8 | 1.3 | 0 | 13228796 | 13153668 | 75128 | 0 | 40 | 13 / 67 | 78 | 1.4 |
| 300 s | PipeWire | 4.4-1.8 | 1.3 | 0 | 13228796 | 13228354 | 442 | 0 | 27 | 53 / 80 | 100 | 1.9 |

The rows with 4 busy processes ran one server at a time. A few dropped frames at the end of a run
are what was still queued when the demo stopped without a drain.

**All runs.** The same set ran once more just before, with an earlier version of the script whose
queue calculation was wrong; its underrun counts are valid, being equal to the demo's. With the
runs alone, the two without the relay and a last one with the committed script this makes, for
runs of 60 s or more:

| server | runs | with underruns |
|---|---:|---|
| PulseAudio | 16 | 2: 5 underruns (4.5 to 8.8 s) and 11 (28.8 to 43.5 s) |
| PipeWire | 14 | 0 |

In both PulseAudio runs the sound arrived with pauses of 48 to 139 ms around the underruns, against
20 to 30 ms normally, and pauses that long use up the cushion.

* **5 underruns:** 7.7 of the 8 processors were in use. The script had started no busy processes, so
  this was other work, presumably another agent's build.
* **11 underruns:** the script's four busy processes had run beside the demo for 28 s without one.
  The underruns began just before the load rose from other work, while 3.6 to 5 processors were in
  use, and went on at up to 7.7. Processor time alone does not explain the first pauses. What held
  the demo up then was not found.

Four busy processes alone caused no underrun in any other run. PipeWire had none in a run with 7.2
to 8 processors in use from beginning to end.

So the criterion holds on both servers on a machine that is not disturbed. On a disturbed one it
does not always hold on PulseAudio.

**Simulation rate.** The accepted frames show that the simulation kept 60.0988 Hz. The demo
presented 51 to 55 pictures a second in the runs without the relay, so some callbacks run two ticks.

**Before phase 16** (commit `5f21e57`, same sound code, slower drawing), three runs of 60 s:
PulseAudio 4, 0 and 0 underruns after the first second, PipeWire 0, 0 and 0. The run with 4 was at a
rising load (4.4 to 8.8). These are too few runs to credit phase 16 with a difference.

## The dropped frames on PulseAudio

Without a stream, PulseAudio's null sink renders blocks of up to 2 s, and it takes no sound of a new
stream before the block ends. The client sends the 80 ms it has credit for, then its queue fills.
The client's own counters, over time (instrumented copy, times from the first write):

```text
  s     dropped      total
 0.33   10,414      10,414  ########
 0.57   11,006      21,420  ################
 0.83   11,007      32,427  #########################
 1.08   11,007      43,434  #################################
 1.31   10,273      53,707  #########################################
 1.56   11,007      64,714  ##################################################
 (about 1.8: the sink begins to take sound)
 2.12   10,837      75,551  ##########################################################
 2.12 to 20 s: none, no underrun
```

An earlier trace had six drops with 65,448 frames in all. The 66,119 of the earlier run are 671 more,
which fits the 15 ms still queued at its end; its own curve was not recorded.

* **The late start is the cause.** With another client's silent stream on the sink from 3 s before
  the demo, 0 frames were dropped in 60 s. In the trace of 20 s the queue never held more than
  2,935 frames (67 ms, while the client collected its first 80 ms).
* **Not clock drift:** that would be spread over the run. The last drop in any run with the default
  settings was at 4.2 s.
* **Not the demo:** the same demo drops nothing on PipeWire, except at its end.

The last drop, after the sink has started, is a leftover: the queue is then nearly full, and jitter
takes it over the limit. If it stays just below, **it never empties**, because the demo makes sound
exactly as fast as it is played. In one 60 s run about 165 ms, and in one 300 s run about 200 ms,
stayed queued to the end: that much more delay for the whole session. The same would follow any
stall of a real device. `maxQueue` is the bound on this delay.

## Clock drift in a long session

The demo makes 44,100 frames for each second of `CLOCK_MONOTONIC`; no display clock is involved,
neither Xvfb's nor a monitor's. Both null sinks run on timers of the same machine. The slope of
"made but not yet played" over 300 s was -0.1 ms/min on PipeWire, and -2.3 and -1.0 ms/min on
PulseAudio (two runs). That is at most 40 ppm; whether PulseAudio's is real cannot be told from two
runs. The 60 s runs scatter within 4 ms/min around 0.

**So these runs say nothing about the drift of a sound card.** What follows is arithmetic from the
measured queues, with assumed deviations. 1 ppm is 0.06 ms/min.

| | room | at 20 ppm | at 100 ppm |
|---|---:|---:|---:|
| Card faster: underrun, PulseAudio (least server queue of quiet runs) | 8 to 16 ms | 7 to 13 min | 1.3 to 2.7 min |
| Card faster: underrun, PipeWire | 32 to 55 ms | 27 to 46 min | 5 to 9 min |
| Card slower: full queue (250 ms, and 20 ms up to a full server) | about 270 ms | 225 min | 45 min |

* **Card faster:** the sound runs dry and there is a gap. The client then holds sound back until
  80 ms are queued, so by design the gap is up to about 80 ms. It starts again with a full cushion.
* **Card slower:** the delay grows from 80 to about 330 ms, then the policy `flush` drops the queue.
  The tune skips about a quarter of a second, without silence, because the server still has its
  80 ms. The drop at 4.2 s above was of this kind: 236 ms skipped, no underrun.

Minutes matter for a game, so something should correct this in time. Not implemented here:

* **App:** resample by a fraction of a percent to keep the queue at a set level (`Audio.Resample`
  exists). `Status.queued` shows only the client's queue, so an app can see the slow card but not
  the fast one.
* **Toolkit:** report the server's queue in `Status`; the driver now ignores `Op.position`. Then the
  app, or a helper, can steer in both directions. A second step is to trim a queue that has stayed
  well above the latency target for some seconds, which also cures the leftover delay above.

## Other settings

Two runs of 15 s for each cell on a quiet machine (busy 0.7 to 1.9). **No run had an underrun**, nor
did the same 24 runs before (busy 1.1 to 3.0). Where underruns begin on a quiet machine is therefore
below 40 ms and was not found. The least server queue shows how near they are:

| latency | maxQueue | PulseAudio: least server queue ms | wake-ups/s | PipeWire: least server queue ms | wake-ups/s |
|---:|---:|---:|---:|---:|---:|
| 40 | 250 | 6, 6 | 102, 101 | 15, 15 | 148, 147 |
| 80 | 250 | 17, 12 | 79, 79 | 58, 57 | 101, 101 |
| 120 | 250 | 28, 30 | 66, 66 | 77, 77 | 76, 77 |
| 40 | 150 | 5, 7 | 102, 102 | 16, 12 | 148, 147 |
| 80 | 150 | 5, 13 | 78, 77 | 35, 54 | 100, 100 |
| 120 | 150 | 16, 21 | 66, 67 | 34, 77 | 77, 77 |

The cushion differs between runs of one setting: it is whatever was in the server when the stream
settled, and nothing rebuilds it before the next underrun. `maxQueue` had no effect on underruns.
On PipeWire the client's queue stayed below 40 ms after the first 3 s, so either value is enough
while the device takes sound.

Beside four busy processes (busy 5.1 to 5.7), three runs of 20 s each on PulseAudio at 80 and at
120 ms had no underrun either.

## Recommendation

* **`latency`: keep 80 ms.** It meets the criterion on both servers on an undisturbed machine. 40 ms
  leaves 5 to 8 ms on PulseAudio. 120 ms adds 40 ms of delay and roughly 5 to 15 ms to the least
  queue on PulseAudio; the pauses seen on the disturbed machine, 48 to 139 ms, are partly longer
  than either.
* **`maxQueue`: keep 250 ms.** Nothing measured here needs more, and 150 ms brought no fewer
  underruns. The one argument for 150 ms is the bound on the delay left after a stall; trimming
  would address that better.

## Not measured

* A real sound card, its clock and its drift; a real display; a machine that is not virtual.
* Whether 120 ms prevents the underruns of a disturbed machine: no run compared the two there.
* What a listener hears. Gaps and skips are inferred from the counters and the sound's bytes.
* Sessions over 5 minutes.
