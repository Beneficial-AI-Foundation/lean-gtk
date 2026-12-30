# Audit of sections 6 and 10, and of the general requirements

On commit 849654b6, 2026-12-30, by somebody who wrote none of it. It continues [audit.md](audit.md) and [audit-login.md](audit-login.md).
"Proved" means that I checked a Lean file of mine, "run" that I ran it, "read" that I only read it.

**Result.** The named targets of section 6 exist, have a proof and are not empty. The unchanged tree is green: 456 suites and the guards
listed below. I found one behaviour that misses the purpose of the rules for protected buttons (finding 1), one gap between the X11
statements and the application (2), one planted fault that nothing catches (3), and proposals for the public page that say false
things today (4). No false sentence is on the public page now, because all five answers are "unknown". But the gate does not guard
all of its text, nor all of the evidence behind a review (5, 6).

## Serious findings

1. **A protected button counts as shown if most of it is clipped away.**
   *Claimed:* the picture must show "the whole target" (`secure_uncovered`), and another visible text ends the hold. `docs/publications.md` §8:
   "Compared are the texts that are drawn in the button".
   *True:* only the visible frame is checked, that is, what is left after clipping. `LaidOut.words` compares the texts of the view, also those that are
   clipped away. I made a button "Pay 5000" of which only "Pa" and "50" can be seen. After the rest it takes a click. If the clip comes
   while the button is held, the release still sends the message. In that run the button also changed its size and place.
   *How known:* run, in the runtime of one window, with a look at the pictures. Not run on a display. `Uncovered` says "visible frame", so no theorem is
   false. No document names the case.
   *Repair:* ask that the visible frame is the whole frame, or name the limit in `docs/safety.md`, `docs/publications.md` §8 and claim C.
   A button that is scrolled half out of its view is the ordinary case, so this is a decision for the maintainer.

2. **On X11 no statement says that the protected buttons are those of the application.**
   *Claimed:* `settings_never_change` says "the policy that the application gave at its start". `press_made_reachable`, `scoped_presented_x11`
   and the `_hosts` statements are read as being about the running program.
   *True:* on X11 they say "there are settings such that". None says that `settings.host` is the `host` of the configuration given to the
   driver. `wayland_native`, `win_native` and `mac_native` say it (`rc.host = cfg.backend.host`).
   *How known:* run. I let both X11 hosts drop `routing.secure`. All 3595 jobs of `lake build` passed, so no proof notices. The suites
   `x11.latencyLoop` (300 failures) and `x11.shmLoop` (3) do. The code is right today. The default button of an alert does not depend on this.
   *Repair:* add `settings.host = cfg.host` to the X11 statements. Until then say it in their descriptions.

3. **Nothing tests a protected button that fades in by itself.**
   *Claimed:* the button counts only if it "is not just coming in" (`secure_uncovered`, `docs/publications.md` §8).
   *True:* the code does this. But an entering view is stored as fully opaque, so `Composition.moving` is the only guard. I made it always false. All proofs and **all
   456 suites passed**, and a button with `.transition .opacity` on itself took a click at 75 % of its fade. On the clean code the same press is refused.
   *How known:* run, with and without the fault. The stories fade a view **around** the button, which another rule refuses.
   *Repair:* one story with the transition on the button itself, and a statement that a permitted target is not in `moving`.

4. **Three of the five drafts in `claim-proposals.md` are out of date, and two would mislead a user.** Read, against the statements.
   * **C, protected buttons.** "If the program changes what the button does while it is held, the new action is sent" is false: the message of the
     press is sent (`secure_click_message`), except for a gesture or a drag. Missing: another text cancels; only fully opaque buttons work;
     the clipped button (finding 1). "Rested on the visible button" says too much: the rest counts from the publication, not from the display. The
     draft names no system, and `press_made_reachable` is X11 only.
   * **D, sign-in.** "Not proved: a whole session" and "wait for 4c" are false now. `login_public_step` and `login_public_trace` exist. They
     are for two X11 launches and **not** for the default restricted one, Wayland or one window. A limit in bytes can tell two passwords
     of equal length apart. A new draft has to say both.
   * **E, authentication.** "Not tried with the real service" is false now: `docs/authentication.md` reports polkit 126 with PAM, and the prompt of GNOME Shell,
     both in a container. "The driver is not proved" stays true and must stay.
   * **A, paste,** fits `read_has_grant` for the default restricted launch on X11. **B, a slow display,** fits `partial_write_bounded`. Its question asks about
     "my memory" and its sentence only about one buffer, so a quick reader takes it for a "no". Ask about that buffer.
   * **sealed-hello.camera:** the shorter exception drops what the registry has: the kernel, launcher, loader, C library, Lean runtime, root and other
     processes of the user are trusted, and the evidence file has no signature. Keep both.

   *Repair:* rewrite C, D and E before a person reviews them.

## Smaller findings

5. **A review stays valid when a check behind it is emptied.** The fingerprint has the test files, but not the scripts that a claim names under
   `static`, nor the C code, nor `apps/`. In a copy with made-up reviews and with results that I supplied as passed, I replaced
   `check-hygiene.sh` by one line that prints OK. I also emptied the coverage script, started the restricted Hello without restriction, and changed `lgtk_seal.c`. Each
   time every answer stayed. A changed test file took its answer away, as it should. *Limits:* a real build would refuse the
   changed Hello (see the faults), and a real installation has hashes of its own. The page says that a review covers "the files of the tests", so it is not
   false. *Repair:* add the static scripts and the launch file to the fingerprint, or say on the page that they are not in it. (Run.)
6. **The fixed text of the public page is not guarded.** I changed "Unknown does not mean no" to "Unknown means that you are safe" in
   `security-report.py` and wrote the pages again. `--check` and all 74 report tests passed. *Repair:* test the sentences that carry the meaning. (Run.)
7. **`secure_unpainted` says less than its first line.** "Nothing is painted over a protected target" is stated by `Composition.Bare`: the pixel is what the
   button paints "over some ground". Where the button paints nothing itself, this is true of every drawing. `Button.plain` rests on a transparent
   ground. I proved that a target that draws nothing is `Bare` in any drawing. The running check (`Composition.shows`) is stronger, so this is no
   hole. *Repair:* state that later drawings leave the pixel unchanged, as `spares_pixel` does, or say it in the description. (Proved.)
8. **The stamp in the statements about whole runs is not tied to the press.** `HeldShort` says that `p.stamp` is not too old, but not that it is the stamp of that press.
   With no stamp it is always true. The tie is only in statements about one step (`secure_message_kept`, `secure_stamps_short`). Dropping the stamp did break proofs. *Repair:*
   tie it in `HeldShort`, or say so. (Read.)
9. **"Visible text" rests on one definition that only tests check.** The guarantees speak of `LaidOut.words` and trust it. See fault 3. *Repair:* none
   needed beyond saying it.
10. **Documents that are behind the code** (read). `docs/embedding.md`: "The X11 and Wayland drivers check the time stamps"; Windows and macOS do too.
    `docs/safety.md`: H-1 "that nothing replaces the tree between two frames" is listed as open, but `presentation_steps` covers the inputs.
    S-5 says "no arm64 Linux" in CI; there is a job now, but it builds three programs and attacks the sandbox, and runs no suites.
    `docs/publications.md` still has old plan text and an open point about waiting presses. No guide tells an application how to protect a button (`routing.secure`).
11. **`claim-checklist.md`:** the list of what ends a review lacks the test files and the descriptions of statements. Both do end it.
12. **`review/Boundary.lean` is in no gate and no CI job.** The release checklist asks for it by hand. It passes today. (Run.)
13. **The ledger** still calls rows 4, 5 and 6 "pending, unaudited" in its traceability table. (Read.)

## Requirements

| Requirement | Statement or test | Verdict |
|---|---|---|
| 6a. Last publication of each window, `route_last_publication` | the same, `scoped_presented_x11`, `native_publication`, `first_view_exists` | met |
| 6a. A failed redraw installs nothing; scroll, scale, retry | `presentation_steps`; `app.frames` | met |
| 6b. A fresh hit is in the published tree | `native_fresh_hit` and its siblings | met |
| 6b. A grab continues or is cancelled | `grab_continues`, `grab_ends`, `native_grab` | met; a lost device is reported on Wayland only, documented |
| 6b. Say what an acknowledgment means | `docs/publications.md` | met; no display confirms a picture, documented |
| 6c. The gate is a replay of expected samples, `gate_from_presentations` | the same, `scoped_gate_from_presentations`, `native_gate` | met |
| 6c. `secure_press_reachable` with the actual configuration | the same, `scoped_…`, `native_secure_press` | met for the runtime and native drivers; X11 limit **not** documented (2) |
| 6. The list of traces, just before and at the limit | `event.secureAction`, `app.frames`, `app.windowRuntime` | met |
| 6. Cases where publication and display disagree | table in `docs/publications.md` §8 | met; a failing `BitBlt` has no test, documented |
| Rule: cancelled if held too long | `secure_hold_reachable`, `native_secure_hold`, `secure_stamps_short`, `native_stamps_short` | met; finding 8 |
| Rule: cancelled if the visible text changes | `secure_change_ends` | met for texts of the view; clipping **not** documented (1) |
| Rule: the click sends the message of the press | `secure_click_message`, `secure_message_kept` | met; gestures and drags excepted, documented |
| Rule: whatever covers the held button cancels | `secure_uncovered`, `secure_unpainted`, `screen_composed` | met; findings 1, 3, 7 |
| A good click still works | `secure_press_exact`, `secure_click_counts`, `press_prompt` | met |
| 10. Schema, generator, fixtures, CI | `check-claims.py`, `security-report.py`, both test scripts, `gate.sh` | met; the report runs in the Linux gate |
| 10. Same bytes twice; proof reference, platform, stale result, denial test and dependency changed | `test-security-report*.py` | met |
| 10. Unknown is shown as unknown, links resolve, no host paths or secrets | the same | met; the five "unknown" are honest |
| 10. No inflated claim | registry | met now; findings 4, 5, 6 before a review |
| General: finite runs from the real start, with a success | the statements above | met; finding 2 |
| General: one statement and one proof, standard axioms | `check-specs.sh`; `#print axioms` | met: 76 theorems of the five groups of section 6 and `settings_never_change` |
| General: unsupported platforms refuse | [audit.md](audit.md), section 2 | not checked again |
| Release checklist | see below | the parts that I ran pass; the full gate was not run |

Property H-8 stays "partly proved", which is right.

## Faults that I planted

One at a time in the worktree, each taken back.

| No. | Fault | Caught by |
|---|---|---|
| 1 | Both X11 hosts drop `routing.secure` of the application | no proof; `x11.latencyLoop` (300), `x11.shmLoop` (3) |
| 2 | An accepted press keeps no time stamp | proofs in `App/Route.lean` (`dispatch_hold`, `native_click`) |
| 3 | The visible text forgets the own text of each view; the private lemma that repeats the definition changed too | no guarantee; `event.secureAction`, and "a longer password" in `x11.latencyLoop`, `wayland.loop`, `win.loop`, `mac.loop` |
| 4 | The picture forgets which views are just coming in | **nothing** (finding 3) |
| 5 | A review by a model counts as one by a person | `test_page`, `test_reviewer`, `test_review_by_a_model` |
| 6 | The page says that "unknown" means safe; pages written again | **nothing** (finding 6) |
| 7 | The table of the page has no exceptions; pages written again | `test_page` |
| 8 | The restricted Hello starts without restriction | `main_restricted` and `main_x11`; without these theorems `test-capability-coverage.py` |

## Earlier findings, looked at again

* `audit.md` 2 (restricted Hello): repaired. Run, fault 8.
* `audit.md` 9 (line counts) and 18 (table of launches): repaired. `check-property-map.py` and `check-launches.sh` pass. Row 4b.scoped is open.
* `audit.md` 1 (`kept_tree_depth`, `kept_hit_work`) and 4 (CI job for the sandbox): repaired. Read.
* `audit-login.md` 1 to 4 (byte limits, `Door.elsewhere`, property map, questions to polkit): repaired in the texts. Read.
* `audit-login.md` 5 (address of the bus): `systemPath`, and the suite `backend.auth-reach`, which passed.

## What was run, and what was not

Run on the unchanged code, all passed: `lake build`, `lake build tests Tests`, `lake exe tests` (456 suites), `check-specs.sh`, `check-launches.sh`,
`check-property-map.py`, `check-api.sh`, `check-claims.py`, `test-claims.py`, `test-security-report.py` (30), `test-security-report-attacks.py` (44),
`security-report.py --check`, `test-capability-coverage.py`, `gen-api-docs.py --check`, `review/Boundary.lean`.

Not done:

* The full gate, `check-hygiene.sh`, the fuzzers, the sanitizers, the sandbox attacks and everything with Docker.
* Anything on Windows, macOS, a real compositor or an X server. The loops were tested by their suites only.
* CI runs were not looked up. The real tests with polkit and GNOME Shell are quoted from the document.
* The proofs of the native drivers were not read, only their statements. Painted covers were left to the other worker.
* Requirements of sections 1 to 5 and 7 to 9, except for the samples above.
