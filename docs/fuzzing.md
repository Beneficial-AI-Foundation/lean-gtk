# Fuzzing

Plan.md §4.13, §4.14, §9 (task 21.1). The proofs are about definitions. Fuzzing runs the compiled
code on input that somebody has damaged, and compares it with something else: a second reader, a
model or a slower path. It finds bugs. It does not show that there are none.

## The targets

`lake exe fuzz TARGET [CASES [SEED [START]]]`. A case is a function of the seed and its number.

| Target | Input | Checked | Not checked |
|---|---|---|---|
| `font` | The six bundled fonts, cut short or with up to eight changed bytes | Loading and one outline end with a result or an error. An outline has closed contours, stays in its bounds and has an advance | That the outline is the right one: there is no second font reader. Kerning, ligatures and marks. Fonts of other makers |
| `events` | Streams of 8 to 24 raw window events, with a disconnection or a close at the end | H-3 to H-5: validated events, a release or a cancellation for every press, a focus that exists, Tab order | Text layout and widgets. The window has three plain cells |
| `x11` | One recorded server stream, damaged at one of its 35 packets | Framing, limits, correlation of replies, bounded queues and writes | The meaning of the decoded values. Other servers and later traffic |
| `x11ext` | Replies and events of Present, MIT-SHM and RandR, XSETTINGS, lists of dropped files | The same values, or the same kind of refusal, as a second reader | The requests. The session around them |
| `wayland` | In turns: messages, keymaps, whole sessions with a hostile compositor | Second readers for messages and keymaps. A model of the compositor and of the client for sessions, for three ways to cut the stream, and for every shape of the mouse pointer. One session in three has a clipboard: offers, copies, pastes, readers and drags in any order | The pipes of the clipboard and their time limits. Drops, which are refused. Real shared memory |
| `pulse` | Three in four: a damaged server stream. One in four: a session with an app, a server and a clock | A second reader of the protocol, a second model of every stream, exact deadlines and counters | A real server or device. How it sounds |
| `wav` | Small sound files, damaged in up to three places | A second reader: verdict, format, samples, place of the error, encoding again | Large files. The limit is 2047 bytes here |
| `png` | Small pictures, damaged in up to three places | A second decoder: verdict, size, pixels, place of the error, both encoders | Large pictures. The sides are at most 40 and 36 here |
| `dbus` | Streams of messages in both byte orders, with or without the login | A second reader, the same bytes when encoded again, a model of the session, independence of the cuts | A real bus. Passing of descriptors |
| `desktop` | Messages of IBus and of the settings portal with wrong contents | A second reader: text, keys, preferences, refusals | The wire format, which `dbus` covers. Other services |
| `win` | Event records of the Windows shim, a few in a row, some with changed bytes | A second reader: events, remembered scale, halves of characters, kind of refusal | The shim, which writes the records. Windows itself |
| `macfiles` | The records and file lists of the macOS shim for dropped and opened files, some damaged | A second reader: the files, their order, refusals, the serial | The shim (23.12, 23.13). It is not part of a campaign and has no kept cases |
| `macime` | The text records of macOS input methods, some damaged or cut | A second reader: editor number, text, caret, replacements, refusals | The shim (23.16). It is not part of a campaign and has no kept cases |
| `macpinch` | Pinch records in and out of order, some damaged | A second reader and a second repair of the stream | The shim (23.19). It is not part of a campaign; 11 kept cases |
| `macwire` | One record of the macOS shim: an answer of the pasteboard or a panel, a menu choice, the appearance, full screen, About, or an accessibility action. Half are damaged, cut short or too long | A second reader: content, kind of refusal, which refusals end the run, and what a waiting read makes of an answer | The shim. Whether the menu row or the view still exists, which `mac.loop` and `mac.ax` test. It is not part of a campaign; 16 kept cases |
| `diff` | Small windows with moving layers and key presses | The retained frame equals a cold one, painted pixel by pixel | Text, images from files, large windows |

All targets are pure: no socket, no window and no sound device is opened. A target also checks that
it reached every kind of outcome, but only in a run that is long enough: from 100000 cases on
(`font`, `events`, `x11`, `wav`) or from 20000 on (the others). `diff` has no such check; it has a
wrong frame that must be noticed. The module docs in `Tests/Fuzz/` and `Tests/Diff/Frames.lean`
have the details.

## One run

```
scripts/fuzz.sh                          # builds, then font with 100000 cases
scripts/fuzz.sh png 50000 7              # another target, 50000 cases, seed 7
scripts/fuzz.sh --wall 1200 font 2000000 # may take 20 minutes, not 5
lake exe fuzz png 1 7 1234               # replays case 1234 of seed 7
```

`fuzz.sh` stops a run after 300 s with exit code 124. `--wall SECONDS` or the variable
`LGTK_FUZZ_WALL` sets another limit, and 0 removes it. `font` has the same limit built in, and
reads the same variable.

A failure prints `FAIL`, the reason, and a replay command. Most targets also print a smaller input
that still fails. A failure before the first case has no number: `fuzz wayland` and `fuzz diff` can
print `FAIL` without a replay command. So look at the exit code too.

## Campaigns

```
scripts/fuzz.sh --campaign DIR --cpu-hours 24 --jobs 10
scripts/fuzz.sh --summary DIR
```

Take a directory outside the repository, on a disk that is not cleaned up. On macOS put
`caffeinate -i` in front, so that the machine stays awake. The children run with `nice 10`.

* **Chunks.** The campaign is many short runs of about 60 s (`--chunk-seconds`). Each has its own
  seed, made from the base seed (`--seed`), the target and the number of the chunk. The speed of
  the target so far gives the number of cases, but never fewer than its coverage check needs.
* **Division.** Every kind of case gets the same share of the CPU time. `wayland` has three kinds
  and gets three shares, `pulse` has two and gets two, every other target gets one: 15 shares in
  all. The next chunk goes to the target that is furthest behind. `--targets a,b` leaves the
  others out.
* **CPU time** is what the system reports for each child when it ends. Only clean chunks count
  towards the goal.
* **A clean chunk** ends with exit code 0, prints no `FAIL`, repeats the request in its first line,
  and prints its last line. Everything else is a failure: another exit code, a signal, more than
  900 s (`--wall`), more than 1024 MB of memory (`--memory-mb`), too much output. The rest of a
  failed chunk is not run. The campaign goes on with other chunks. After ten failures
  (`--max-failures`) it gives a target up and says so.
* **Stopping.** Ctrl-C or SIGTERM ends the children, and what they did does not count. The same
  command goes on later. A chunk counts when it is in `DIR/state.json`, which is replaced as a
  whole, so SIGKILL or a power cut loses only the chunks that were running. After SIGKILL the
  children finish by themselves; a limit on their CPU time ends one that hangs in a loop.
* **No mixing.** The campaign runs a copy of the executable in `DIR/run`, so the checkout can be
  rebuilt. But going on needs the same commit, the same executable and the same settings.
  Otherwise it refuses, and you take a new directory. Only `--jobs` may change. So do not commit
  before the campaign has ended, or go on from a second worktree at the old commit.
* **Exit codes.** 0: all done and clean. 1: there were failures. 2: refused. 3: stopped before
  the end.

### Reading a summary

The first line says `running`, `complete, no failure`, `complete, WITH FAILURES`, `STOPPED BEFORE
THE END` or `ENDED WITH FAILURES`. Only `complete, no failure` is a clean campaign. The table has
the CPU time, cases and number of clean chunks, and the failures, for each target. A share can pass
100 %, because the last chunk is not cut short. Below it are the commit, the SHA-256 of the
executable, the machine and the sessions. Then every failure follows with its reason, the replay command, the command for the
whole chunk, and the file with the output.

If a chunk crashes or hangs, the case is not known. Run the whole chunk again, and halve the range
with the last two arguments, CASES and START, until one case is left.

## The corpus

`Tests/fuzz-corpus/` has small inputs that matter: those that found bugs, those that caught
planted bugs, and one for each outcome. The suite `Fuzz.Corpus` replays all of them in
`lake exe tests`. `lake exe fuzz corpus` does the same alone.

The files hold bytes, not seeds. A seed gives another input as soon as somebody changes the
generator. `MANIFEST.tsv` has a line for each file: the decoder, its arguments, the checksum, the
outcome and the origin. The outcome is the list of coverage counters that are not zero. The suite
fails if a file is missing, extra or changed, if the checker complains, if the outcome is another
one, or if a kind of input has no file at all.

Three files are references: `diff` keeps a seed and a number, because its scenes exist only in its
generator. The changed bytes of `font` belong to the bundled fonts, and `x11` starts from the recording in
`Tests/X11/Fixtures/`. If one of those changes, these files must be made again.

**To keep a new finding:**

1. Keep the case, before or after the fix:
   `lake exe fuzz keep NAME TARGET SEED INDEX "what it found (seed S, case N)"`.
   The name has letters, digits and `-`. This writes the file and its line.
2. If the bug is still there, the outcome is `?` and the suite fails. After the fix,
   `lake exe fuzz corpus` prints the outcome. Check that it is right, and put it into the line.
3. A file made by hand works as well. Write the line with `0` as checksum and `?` as outcome.
   `lake exe fuzz corpus` first prints the checksum and then the outcome.

A few cases of `desktop` cannot be kept, because no message can carry them (a table with one key
twice). `keep` says so. Take another case with the same effect.

If the suite fails after a change to a checker, look at the difference first. A new counter is
fine: update the line. An input that no longer reaches its outcome needs a replacement.

## Planted bugs

A target that never fails may be blind. Plant bugs and see whether it notices them.

1. Copy the checkout to a scratch directory, together with `.lake`. Never plant in the repository.
2. Add a module with `initialize planted : String ← return (← IO.getEnv "BUG").getD ""`.
3. For a definition `foo`, write `fooBug` with the bug behind `if planted == "B1"`, and put
   `@[implemented_by fooBug]` on `foo`. The proofs still compile, and one build holds all bugs.
4. Run `BUG=B1 lake exe fuzz TARGET 60000 5` for each bug, and once without `BUG`.
5. If a bug survives, first check that it changes a result at all. If it does, the generator or the
   checker has a gap.
6. Keep the first case that catches a bug, with `keep`.

## Results

### Bugs found in the library

`fuzz wayland` found three (task 21.8, all fixed): a hidden window ended its session, a close
request before the first configure was an error, and a keymap could write `3_8` for 38. With the
library from before the fix, the corpus fails on all three files.

### Planted bugs

For this corpus 73 bugs were in one scratch build: most of those of tasks 21.1b and 21.1c, eight new
ones in the code behind `wav`, `pulse`, `events` and `x11`, and the keymap bug from above. The
targets caught 72 of them with seed 5 and at most 100000 cases. The other one is in the Paeth filter
of PNG (`<` for `≤` in the first comparison) and changes no result. The corpus alone catches the
same 72. No bug was planted for `font` and `diff`.

Task 23.24b planted eleven more around the pointer shapes of Wayland. `fuzz wayland` caught ten with
seed 5 and 20000 cases; the other one changes no result.

Task 25.4b planted five around the clipboard of Wayland (an offer destroyed twice, a text given to a source that was
replaced or cancelled, a paste for the wrong reader, a second copy from one key press). `fuzz wayland` caught each
within 300 cases, with five seeds. The kept cases `wayland-*` have one for each. The clipboard makes the target about a
quarter slower.

### The trial

2026-12-24, on an Apple M5 Max with macOS 27.2.1, at commit c0bf077 (executable 638a97bf…), base
seed 20261224:

```
scripts/fuzz.sh --campaign DIR --cpu-hours 0.42 --jobs 6
```

It was stopped with Ctrl-C's signal after 80 s and continued with the same command. The end was
`complete, no failure`, after 26.5 CPU-minutes in 5 minutes. No chunk used more than 44 MB of
memory.

| Target | CPU time | Share reached | Cases | Clean chunks | Failures |
|---|---:|---:|---:|---:|---:|
| font | 0:02:26 | 135 % | 339499 | 3 | 0 |
| events | 0:02:00 | 111 % | 412134 | 3 | 0 |
| x11 | 0:01:50 | 102 % | 5132849 | 3 | 0 |
| x11ext | 0:01:53 | 105 % | 9888733 | 3 | 0 |
| wayland | 0:05:26 | 100 % | 1333727 | 8 | 0 |
| pulse | 0:03:36 | 100 % | 2669337 | 5 | 0 |
| wav | 0:01:49 | 101 % | 4570393 | 3 | 0 |
| png | 0:01:49 | 101 % | 160121 | 3 | 0 |
| dbus | 0:01:50 | 102 % | 405083 | 3 | 0 |
| desktop | 0:01:52 | 104 % | 7504375 | 3 | 0 |
| diff | 0:01:52 | 104 % | 1046 | 4 | 0 |
| **all** | 0:26:29 | 105 % | 32417297 | 41 | 0 |

A first trial of 32 CPU-minutes at commit ceed859 ended `complete, WITH FAILURES`: one chunk of
`pulse` failed. It was a false alarm of the checker, not a bug in the library. When a stream has
drained on the silent device, only the session knows whether it is over. The model could drop it to
make room while the session had kept it, and then called a right refusal ("id is in use") wrong. The
model now remembers such streams. The failed chunk passes since then, and so did 9 million more cases
with other seeds. Two of these cases are in the corpus (`pulse-kept-name`, `pulse-kept-pause`).

### The campaign of 24 CPU-hours

2026-12-24, on the same machine, at commit 1006ef6 (executable 638a97bf…), base seed 20261224, from
05:52 to 08:26 UTC:

```
scripts/fuzz.sh --campaign DIR --cpu-hours 24 --jobs 10
```

The end was `complete, WITH FAILURES`: 1.33 billion cases, 24.02 CPU-hours of clean chunks, and eight
failed chunks, all of `dbus`.

| Target | CPU time | Share reached | Cases | Clean chunks | Failures |
|---|---:|---:|---:|---:|---:|
| font | 1:43:11 | 100 % | 10267853 | 101 | 0 |
| events | 1:43:21 | 100 % | 15686358 | 103 | 0 |
| x11 | 1:42:52 | 100 % | 210353137 | 103 | 0 |
| x11ext | 1:42:51 | 100 % | 401818270 | 103 | 0 |
| wayland | 5:08:38 | 100 % | 53853415 | 308 | 0 |
| pulse | 3:25:42 | 100 % | 110698912 | 206 | 0 |
| wav | 1:42:54 | 100 % | 194039588 | 104 | 0 |
| png | 1:43:06 | 100 % | 6916788 | 104 | 0 |
| dbus | 1:42:57 | 100 % | 16769984 | 104 | 8 |
| desktop | 1:42:51 | 100 % | 311393215 | 103 | 0 |
| diff | 1:42:56 | 100 % | 45507 | 104 | 0 |
| **all** | 24:01:24 | 100 % | 1331843027 | 1443 | 8 |

**The eight failures are one false alarm of the checker, not a bug in the library.** The checker cuts
every message at a few places, one of them after 16 bytes, and expects the decoder to ask for more. A
message without fields and without a body has exactly 16 bytes, so it was whole there, and the decoder
was right to accept it. The checker now cuts only before the end. All eight cases pass with it, and one
is in the corpus (`dbus-sixteen-bytes`).

Two more runs followed, both `complete, no failure`:

| Run | Commit | Targets | CPU time | Cases |
|---|---|---|---:|---:|
| `dbus` with the corrected checker | c34821f | dbus | 1:45:04 | 16927983 |
| Code changed since the campaign (updates, focus, drawing of shadows) | d0cb475 | font, events, diff | 1:30:24 | 7658156 |

So no target has an unexplained failure. The other targets were not run again after 1006ef6. The
campaigns ran on macOS only. Linux has had only the short runs of the gate.
