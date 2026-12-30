# Proposals for the security claims (row 10c). Nothing here is in the registry

You decide. A sentence that you accept goes into `docs/security-claims.json`, and is then reviewed like the others.
All theorem and test names below were looked up in the sources.

## The five claims that exist

**hello.clipboard.** "Ownership request", "backend" and "Hello" say nothing to a user.
* Question: Can the restricted greeting program (`restricted-hello`) read or change my clipboard?
* Sentence: On Linux with X11, this program never asks for the text of your clipboard and never puts anything on it.
* Exception: The display still tells it about events. Other programs can do both. The C code and the display server are trusted.

**password.copy-cut.** "This password" sounds like every password in every program.
* Question: If I press Copy or Cut in a password field made with lean-gtk, does the password reach the clipboard?
* Sentence: No. In the built-in password field Copy and Cut do nothing.
* Exception: A program knows the password that you type, and can put it on the clipboard with a command of its own.
* Also add `scoped_copy_secret`, the same for restricted programs, and the test "scoped: a copy takes the slot, and never
  from a secret field" (`app.fieldClipboard`).

**pulse.recording.** A user does not know what an encoder is. The question must not become "can it listen to me".
* Question: Can the sound player of lean-gtk ask PulseAudio to record from my microphone?
* Sentence: No. The requests that it can build do not include the one that starts a recording.
* Exception: Other code of the program, other programs and the sound server itself are not covered.

**hello.camera.** The answer is "unknown" with or without a review, so the page shows the sentence as a proposal for ever.
* Question: Can the ordinary greeting program (`demo-hello`) open my camera?
* Sentence: Unknown. Nothing that we checked would stop it.
* Exception: Its code has no command for a camera, but that is no protection.

**sealed-hello.camera.** One sentence holds a "no" and an "unknown", and "verify accepts" is no word for a user.
* Question: Can the sealed greeting program (`sealed-hello`) open my camera?
* Sentence: No, not by itself, if the administrator installed it and the check of the installation accepted it.
* Exception: It could ask another program on the same X11 screen. A picture that you show it is not an opened camera.
* Open: the claim names two reviews by a person that nobody has recorded (native calls, display and other services). Until
  they are in `manual_reviews`, the answer stays "unknown", also for a good installation.

## Claims that the proofs support today and the registry lacks

Each needs a line in `TARGETS` of `scripts/security-report.py`. The names are theorems under `LeanGtk.Proofs`.

**A. Paste in a restricted program** (milestone 2)
* Question: Can a restricted program read my clipboard whenever it wants?
* Sentence: No. On Linux with X11 it gets text from the clipboard only after the paste key was pressed in one of its windows.
* Exception: Only for programs started as restricted, in the default mode. The display is trusted to report real keys.
* Theorems: `read_has_grant`, `read_at_most_once`, `read_denied_silent`. That a permitted read works: `granted_read_delivered`.
* Refusals tested, `x11.scopedClipboard`: "a paste key that another program sent asks for nothing", "a command of the program
  gets nothing after any key", "the exact deadline and one nanosecond beside it".

**B. A slow display** (milestone 7)
* Question: Can a display that stops reading make the program fill my memory?
* Sentence: On Linux with X11, the data that the driver has ready for a slow display stays under a fixed limit (16 MiB by default).
* Exception: This is not the memory of the whole program: its own data, later pictures and the socket are not counted.
* Theorems: `partial_write_bounded`, `partial_write_ordered`, `partial_write_stall` (after 10 seconds without progress the
  run ends with an error). Wider, but hard to say in one sentence: `x11_driver_total_bounded`.
* Refusals tested: "a slow and a stopped server" (`x11.display-bounds`), "a part over its bound is noticed" (`x11.total`).

**C. Protected buttons** (milestone 6)
* Question: Can something trick me into a click on a protected button?
* Sentence: A click with the pointer counts only if the pointer first rested on the visible button (0.5 seconds by default),
  and the button was released within 10 seconds with nothing of the same window drawn over it.
* Exception: The program must mark the button as protected. Windows of other programs over it are not seen. If the program
  changes what the button does while it is held, the new action is sent (6d.message is open).
* Theorems: `secure_press_reachable`, `secure_release_reachable`, `secure_hold_reachable`, `secure_uncovered`,
  `press_made`, `press_made_reachable` (X11). That real clicks pass: `secure_press_exact`.
* Refusals tested: "occlusion, clips, disabled ancestors and ambiguous identity", "a press that is older than the last sample",
  "what covers a part of the button away from the pointer" (`event.secureAction`); "a protected button waits its full delay
  after a focus change" (`x11.restingPointer`).

**D. The sign-in example** (milestone 4, **only a part is proved**)
* Question: Does the sign-in example show which characters are in my password?
* Sentence: At any one moment, two passwords that look the same in the field give the same picture, title and text for
  screen readers.
* Exception: The number of characters is visible. **Not proved: a whole session**, that is, that no sequence of keys gives
  something away. Rows 4b.route, 4b.host, 4b.turn and 4c are open. Do not shorten this to "the password is not shown".
* Theorems: `login_frame_now`, `login_frame_next`, `login_frame_views`, `login_step_changes`.
* Tests: "two passwords of one length show the same now and next" (`app.login.frame`), "a right guess looks like a wrong one"
  (`app.login.channels`), "planted: the title" (`app.login.observer`).
* Advice: wait for 4c. A better claim about the whole session would replace this one.

**E. Asking the system who you are** (milestone 5)
* Question: Can a program that uses the system's password prompt be told "yes" without an answer from the system?
* Sentence: No. It is told of a success at most once for each request, and only for an "authorized" from the service that was asked.
* Exception: **Not tried with the real service**: all tests used a stand-in for polkit. Only Wayland with GNOME Shell; elsewhere
  the answer is "unavailable". A program can still draw a window that imitates the prompt. The driver is not proved.
* Theorems: `auth_adapter_evidence`, `auth_adapter_protocol`, `auth_reply_once`, `auth_owner_live`. That a request can succeed:
  `auth_request_served`.
* Refusals tested, `app.authentication`: "a malformed reply", "a lost or replaced service", "a closed window",
  "each field of the scope". The sessions of `backend.authentication` have made-up names at run time, which a claim cannot name yet.
* Update the exception when 5c.live.service is done.

My order of use for a reader: A, C, E, B, D.
