# Audit of sections 6 and 10, and of the general requirements

Work in progress, on commit 849654b6. Notes in the order in which they were found.

* `Composition.Bare` holds for any drawing at a pixel where the button paints nothing itself. Proved in a scratch file. `Button.plain` is such a button.
* The statements about the X11 host say "protected" by settings that they quantify existentially, and never say that these are the settings of the application.
  `wayland_native`, `win_native` and `mac_native` do say it (`rc.host = cfg.backend.host`). To do: plant the fault.
* "The picture shows the whole view" (`SecureAt`, `secure_uncovered`): the check is about the visible frame. To do: a button that is mostly clipped.
* The stamp in `HeldShort` (`p.stamp`) is not tied to the event of the press.
* `review/claim-proposals.md`: C, D and E are out of date.
* All five findings of `review/audit-login.md` are repaired or named (read).
* Run: a protected button that is mostly clipped away (only "Pa" and "50" of "Pay 5000" to be seen) takes a click, and a clip that comes while it is held does not cancel. No document says so.
* All 76 theorems of PresentedInput, PresentedGrab, PresentedNative, PaintedScreen, SecureActions and `settings_never_change`: only the three standard axioms.
* Fault 1, planted: the X11 host (`State.config` in `Backend/X11/Multi.lean` and `Backend.lean`) drops `routing.secure` of the application. `lake build` passes, 3595 jobs, so **no proof notices**. The tests do: `x11.latencyLoop` (300 failures), `x11.shmLoop` (3). Taken out.
* Fault 2: an accepted press keeps no time stamp (`Route.takes`). Three proofs in `App/Route.lean` fail (`delivery_tame`, `dispatch_hold`, `native_click`). Taken out.
* Fault 3: the "visible text" of a button (`LaidOut.words`) forgets the text of each view, with the private lemma `words_eq` that repeats the definition changed too. All 3595 jobs pass, so **no guarantee notices**: they speak of `words` and trust it. Five suites do: `event.secureAction` ("the visible texts of a button") and the story "a longer password" in `x11.latencyLoop`, `wayland.loop`, `win.loop` and `mac.loop`. The text of an ordinary button is in its label too, which I had left in. Taken out.
* Fault 4: the composition forgets which views are just coming in (`moving := fun _ => false` in `State.compose`, `Tree/Transition.lean`). All 3595 jobs pass and **all 456 suites pass**. A run of mine shows the difference: a protected button that itself has `.transition .opacity` takes a click when it has faded in to 75 %. The tests only fade a view around the button. Control on the clean code: to do. Taken out.
