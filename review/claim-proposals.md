# Proposals for the security claims (row 10c). Nothing here is in the registry

You decide. A sentence that you accept goes into `docs/security-claims.json`, and is then reviewed like the others.
Until a person has reviewed it, the answer on the public page is "unknown". B, C, D, E and the exception of
`sealed-hello.camera` were written again on 2026-12-30, from the statements in Lean.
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
* Exception: It could ask another program on the same X11 screen. A picture that you show it is not an opened camera. Trusted are
  the kernel, the launcher, the loader, the C library, Lean's runtime, the administrator (root) and your other programs. The file
  with the evidence has no signature.
* Open: the claim names two reviews by a person that nobody has recorded (native calls, display and other services). Until
  they are in `manual_reviews`, the answer stays "unknown", also for a good installation.

## Claims that the proofs support today and the registry lacks

Each needs a line in `TARGETS` of `scripts/security-report.py` and a list `files` (`scripts/check-claims.py` says what is missing). The names are theorems under `LeanGtk.Proofs`.

**A. Paste in a restricted program** (requirement 2)
* Question: Can a restricted program read my clipboard whenever it wants?
* Sentence: No. On Linux with X11 it gets text from the clipboard only after the paste key was pressed in one of its windows.
* Exception: Only for programs started as restricted, in the default mode. The display is trusted to report real keys.
* Theorems: `read_has_grant`, `read_at_most_once`, `read_denied_silent`. That a permitted read works: `granted_read_delivered`.
* Refusals tested, `x11.scopedClipboard`: "a paste key that another program sent asks for nothing", "a command of the program
  gets nothing after any key", "the exact deadline and one nanosecond beside it".

**B. A slow display** (requirement 7)
* Question: If the display stops reading, can the data that waits to be sent to it grow without end?
* Sentence: No. On Linux with X11, the data that lean-gtk has ready to send to the display stays under a fixed limit, 16 MiB by default.
* Exception: This is about that one waiting piece of data, not about the memory of the whole program. The program's own data, later
  pictures and what the system keeps for the connection are not counted.
* Theorems: `partial_write_bounded`, `partial_write_ordered`, `partial_write_stall` (after 10 seconds without progress the
  run ends with an error). Wider, but hard to say in one sentence: `x11_driver_total_bounded`.
* Refusals tested: "a slow and a stopped server" (`x11.display-bounds`), "a part over its bound is noticed" (`x11.total`).

**C. Protected buttons** (requirement 6)
* Question: When does a protected button accept a click?
* Sentence: On Linux with X11, only if the pointer had already stayed on the button for half a second, the press then lasted less than
  10 seconds, and during the press the program drew nothing over the part of the button that shows and changed none of its text.
* Exceptions:
  * Only protected buttons. In a program started in the usual way on X11 that is the main button of an alert, and each button that the
    program makes in the same way. Other buttons have none of these rules.
  * **A button of which only a part shows, for example one that is scrolled half out of view, can be pressed today.** Whether this
    stays so is being decided. Review this claim after that decision.
  * Windows of other programs that lie over the button are not noticed.
  * The half second counts from the moment when the program hands over the picture. On a slow display you may have seen the button
    for a shorter time, or not at all.
  * If the program was busy and all your input of the last seconds had waited equally long, it cannot tell that a click came too early.
  * A change of a picture or a colour in the button is not noticed, and neither is a changed text beside it.
  * Both times are the defaults. A program can be built with others.
* What the click then does is not in the sentence: it sends the message that the button had when you pressed it, even if the program
  changed it since (`secure_click_message`). A gesture or a drag on the button is different and sends the newest one.
* Theorems: `secure_press_reachable`, `secure_hold_reachable`, `secure_unpainted`, `secure_change_ends`, `press_made_reachable` (X11), and for
  restricted programs `scoped_secure_press_reachable`, `scoped_secure_hold_reachable`. That good clicks pass: `secure_press_exact`,
  `secure_click_counts`.
* For the reviewer: a button that is translucent, or is just fading in or out, accepts no click. The sentence does not say so, because it only
  says "only if". The statements for X11 do not say that the protected buttons are those that the program chose (finding 2 of
  `audit-final.md`). Tests show it. The main button of an alert does not depend on it.
* Refusals tested: "occlusion, clips, disabled ancestors and ambiguous identity", "a press that is older than the last sample",
  "what covers a part of the button away from the pointer" (`event.secureAction`); "a protected button waits its full delay
  after a focus change" (`x11.restingPointer`). Whole stories run in `x11.latencyLoop`, but their names are made at run time, which a claim
  cannot name.
* Wayland, Windows and macOS have statements of their own (`native_secure_press`, `native_secure_hold`). Each would be a claim of its own.

**D. The sign-in example** (requirement 4)
* Question: Can somebody who sees everything that the sign-in example shows find out which characters are in my password?
* Sentence: No. On Linux with X11, all that the example shows from its start to its end tells no more about your password than how many
  characters it has and whether it was accepted.
* Exceptions:
  * **Not for every way to start it.** It holds for the ordinary start and for the restricted start that allows kinds of requests
    (`.classOnly`). It is **not proved** for the usual restricted start, for Wayland, or for a program with one window.
  * The number of characters is visible after each key, and so are the number, the order and the kind of your inputs.
  * A limit in bytes can tell two passwords with equally many characters apart: a single character of more than 1,024 bytes is refused, and so is
    a paste of more than 16 MiB. Ordinary passwords do not come near this.
  * "Shows" means pictures, titles, texts for screen readers, the keyboard focus, errors and requests to the system. It does not mean
    time (how fast you type, how long a step takes) or the memory of the computer.
  * On X11 every other program on the same screen can watch the keyboard. This claim does not help against that.
  * The example itself and the part that checks the password know the password. The claim is about this one program, not about others with a password field.
* Theorems: `login_public_trace` (a whole session), `login_public_step` (one step). That the statement is about different passwords:
  `login_trace_inputs`.
* Refusals tested, `app.login.trace`: "without a leak both passwords look the same", and five leaks made on purpose that must be found:
  "planted: the other window shows the password", "planted: a title", "planted: an error", "planted: a scheduled action", "planted: an effect".
* For the reviewer: the statement compares two sessions with the same inputs but for the characters of the password, and the same answers of the check. It asks
  that the program around the example does not itself type into the password field (`Login.Brings`). No program in this repository starts the
  example; the tests do. That a failed paste looks the same over a whole X11 session is tested, not proved.

**E. Asking the system who you are** (requirement 5)
* Question: Can a program that asks the system to check my password be told "yes" although the system did not say so?
* Sentence: No. On Linux with GNOME Shell on Wayland, lean-gtk tells the program "yes" only after polkit, the service of the system for this,
  answered "authorized" to this very request, in time and while its window was open.
* Exceptions:
  * **The part that sends and receives the messages is not proved.** It is tested, in every full check with a stand-in for polkit. With the
    real polkit 126 and the real prompt of GNOME Shell 48.7 it was tried by hand on 2026-12-30, in a container without a screen.
  * "Yes" means that polkit agreed. It does not say who sat at the computer. The rules of the administrator decide what polkit asks for.
  * A program can draw a window that looks like the prompt of the system and ask for your password there. Nothing here prevents that.
  * Polkit, GNOME Shell and the system are trusted, and so are your other programs: one of them could answer the prompt in the place of
    GNOME Shell.
  * On X11, on other Wayland desktops, on macOS and on Windows there is no such service. The answer there is "unavailable", if the program was
    built as the guide says.
  * Whether the program learns what you type into the prompt is another question. This claim does not answer it.
* Theorems: `auth_adapter_evidence`, `auth_adapter_protocol`, `auth_owner_live`, `auth_reply_once` (at most one answer for each request). That a request
  can succeed: `auth_request_served`.
* Refusals tested, `app.authentication`: "a malformed reply", "a lost or replaced service", "a closed window",
  "each field of the scope". The sessions of `backend.authentication` have made-up names at run time, which a claim cannot name yet.

My order of use for a reader: A, C, E, B, D.
