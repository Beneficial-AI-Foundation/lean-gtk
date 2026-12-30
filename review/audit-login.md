# Audit of sections 4 and 5

Made on 2026-12-30 on commit f2367b82 by a worker who wrote none of the proofs. It compares sections 4 (password confidentiality) and 5
(trusted authentication) of [PLAN.md](PLAN.md) with the statements, the code, the tests and the documents. "Read" means that I read the code or
the statement. "Proved" means that a small Lean file of mine checks it. "Run" means that I ran it.

**Result.** I found no run that breaks a statement, and no serious hole. The words go further than the proof in three places (findings 1, 2 and 4).
The documents for users do not yet mention either section (finding 3). One change of the driver that matters passed every test that I ran (finding 5).
What was not looked at is listed at the end.

## Serious findings

None.

## Smaller findings

1. **The two main statements about the password hide a condition on bytes.** `login_public_step` (`LeanGtk/Spec/Privacy/LoginStep.lean:325`) and
   `login_public_trace` (`LeanGtk/Spec/Privacy/SecretTrace.lean:17`) begin with "learns nothing of the password but its number of characters and the
   answers of the check". Their list of what is public has no more than that and the inputs. But related pastes must both be above
   `Limits.clipboard` in **bytes**, or neither (`Route.PasteAlike`, `LeanGtk/App/LoginRelation.lean`). Two pasted passwords with equally many characters
   can fail this, and then the statements say nothing. In the same way both edits must be refused or neither, which depends on the
   bytes of a single character (`secretCharacterBytes`), and a dead-key step must be of one kind. *How I know:* proved for the paste, with a
   limit of 40 bytes, 30 "x" and 30 "é": 30 characters each, 30 and 60 bytes, not related. Also run: a letter with 600 accents is one character, and with the
   default limits an empty field refuses it and takes a plain "e". The dead key is read. With the default limits a text that the field
   accepts is never above the limit of the clipboard (both are 2^24 bytes), so there only refused texts are concerned.
   `docs/login-observer.md` says all this, but far below its own summary, which leaves it out too.
   *Repair:* one sentence in both descriptions and in the summary at the top of the page.

2. **"Every other system answers unavailable" is the work of the host and not of the driver.** The description of `auth_result_only`
   (`LeanGtk/Spec/Privacy/AuthObservation.lean:46`) says that on X11, macOS, Windows, and on Wayland without `authentication`, "every request gets
   `unavailable` (`auth_adapter_elsewhere`)". `LeanGtk/App/Authentication.lean:12` says "Every other driver answers `unavailable`". That statement is only about the function
   `Door.elsewhere`. No driver calls it by itself: the host has to wrap its handler with it. If it does not, the request goes to the handler
   of the host like any effect, and the default handler of `Driver.run` and `Driver.Wayland.run` throws "missing app effect handler". No success can come from this
   by itself. The example in `docs/authentication.md` is right. *How I know:* read (`Driver/Run.lean`, `Driver/Wayland.lean`,
   `Backend/Authentication/Desk.lean:36`). *Repair:* write "if the host uses `Door.elsewhere`" in both places.

3. **The documents for users do not mention the results or their limits.** `docs/property-map.md` (rows X-6, C-1 and C-5), `docs/security.md` and
   `docs/security-claims.json` name no statement `login_*` or `auth_*`. X-6 says "Missing: Nothing". `docs/safety.md` has one paragraph on the
   buses of the driver (line 905) and a link. It does not say that whole sign-in runs are covered for two launches only, nor that a hostile process of the same user defeats
   the prompt. The limits are plain in `docs/login-observer.md` and `docs/authentication.md`. This is the open work of rows 4.exit and 5.exit, so it is
   expected, but the plan asks for it. *How I know:* searched. *Repair:* do it in these rows, with the limits beside the results.

4. **The statements about the adapter do not say what the two questions to polkit contain.** `auth_adapter_evidence` and `auth_adapter_question`
   (`LeanGtk/Spec/Security/AuthAdapter.lean:12` and `:53`) say in words that the first question permits no prompt, the second one does, and that they are about this
   program. In Lean they name only the function `Polkit.question` or the stage. The flag, the subject and the empty details are in that function, and no statement of the
   ones I read fixes them. A test does: the mock in `scripts/authentication-fixtures/peer.py` (`Polkit.call`) checks all of them. *How I know:* run. With a first question that permits a prompt, all these proofs still build;
   the suite `backend.authentication` and `scripts/test-authentication.sh` fail. *Repair:* a short lemma
   about the body of `Polkit.question`, or a sentence that this is tested.

5. **The addresses of the real buses are used by no test of the gate.** `Buses.system` (`LeanGtk/Driver/Authentication.lean`) decides whom the product trusts.
   `scripts/test-authentication.sh` uses `Buses.explicit`. Only `scripts/test-auth.sh`, which is run by hand, uses the fixed ones, and I found no check of the text in `scripts/`.
   *How I know:* run. With `/tmp/system_bus_socket` in place of `/run/dbus/system_bus_socket`, where any user could put a bus of his own, the library with all proofs and the
   tests build, and `scripts/test-authentication.sh`, `backend.auth-reach`, `check-property-map.py` and `gen-api-docs.py --check` pass. `scripts/check-hygiene.sh` did not finish in my limit of
   200 seconds, so I do not know what it says. *Repair:* a theorem or a digest for the two addresses.

## Question 6: what a program or a neighbour can do in section 5

By reading, with the mock test run on the unchanged code.

| Case | Answer |
|---|---|
| Success without the user | Not through the protocol: it needs an "authorized" to the second question from the owner of polkit's name. If a rule of the administrator changes between the two questions, nobody is asked. The page says so |
| Success for another window or request, a late or repeated answer | Refused: `auth_owner_live`, `auth_reply_once`, and the mock test |
| The program learns what is typed | Not while the prompt has the keyboard, which is assumed. Afterwards keys are kept away until a press of the pointer or 2 quiet seconds. The page names both limits |
| A hostile process of the same user | Defeats the claim. Assumption 2 of the page says so plainly |
| Another process takes polkit's name | The bus has to prevent that (assumption 1). A new owner during a request ends it as `unavailable` |
| A crash | An agent that crashes looks like a wrong password. The loss of polkit or the bus gives `unavailable`. The page says so |
| A second window in another thread | One that was open before the request is not protected. The page says so, and that this was not tried |

## Faults that I planted

Each alone, in the worktree, and taken out again.

| Fault | Proofs | Tests |
|---|---|---|
| The first question to polkit permits a prompt | all three modules that I built pass (`AuthAdapter`, `AuthSession`, `AuthObservation`) | `backend.authentication` and `test-authentication.sh` fail |
| The driver looks for the system bus in `/tmp` | the whole library builds | **none of those I ran** (finding 5) |
| The observer of section 4 does not see the accessibility trees | `login_frame_now` and `App/LoginChange` fail to build | not run |

## Requirements

Verdicts: **met**; **met, limit documented**; **met, limit NOT documented**; **not met**. By reading, and by the runs listed at the end.

| Requirement | Statement or test | Verdict |
|---|---|---|
| 4a. Two-window program, secret apart, routes listed | `App/Login`, `App/Login/Secret`, `docs/login-observer.md` | met |
| 4a. Edits, paste, composition: same shape, each assumption justified | `Route.TextAlike`, `PressAlike`, `PasteAlike`; `secret_pair_edits`, `secret_pair_messages`, `login_relation_plain` | met, limit documented in the page, not in the statement (finding 1) |
| 4a. Same public context; input method apart | `Login.Related`, `Login.Input.Related`, `Login.Quiet` | met, limit documented |
| 4a. Visible output, all windows, partial pictures | `login_frame_now`, `login_frame_next`, `LoginObserver` | met, limit documented (the observer ends at the driver) |
| 4a. External operations, unused channels absent | `login_channels`, `login_no_commands` | met, limit documented |
| 4a. Only the authentication result is released; length and edits declared public | `Login.Agree`, `login_answers` | met |
| 4b. Start, preservation, related inputs that differ | `login_relation_start`, `login_public_step`, `login_trace_inputs` | met, limit documented (that the edits are taken is tested) |
| 4b. Editors and old views | `editor_kept`, `editor_renewed`, `presentation_withdrawn` | met |
| 4c. Equal finite traces | `login_public_trace` | met, limit documented (two X11 launches; reports that the X11 loop adds: `x11_paste_silent`) |
| 4c. Secret and undo history cleared at logout | `login_logout_forgets`, `login_signOut_forgets` | met, limit documented |
| 4. Fixture whose second window mirrors the secret | `Tests/App/SecretTrace.lean` (`mirror`) | met |
| 4. Acceptance runs and leaks | `Tests/App/SecretTrace.lean` | met. They use the pure runtime, no X server. No executable starts the program, and the page says so |
| 5a. Service chosen, diagram, isolation reviewed | `docs/authentication.md` | met, limit documented |
| 5a. Typed `unavailable` elsewhere, no password field as fallback | `auth_adapter_elsewhere`, suite `backend.auth-elsewhere` | met, limit NOT documented (finding 2) |
| 5b. Five states, scope, deadline, one reply | `App/Authentication`; `auth_reply_once`, `auth_owner_live`, `auth_press_once` | met |
| 5b. Only agreed outcomes reach the program | `Outcome` has no data; `auth_adapter_reason` | met |
| 5c. Native reply validated and mapped | `auth_adapter_evidence`, `auth_adapter_protocol` | met, limit documented but for finding 4 |
| 5c. Equal outcomes give equal observations | `auth_result_only`, `auth_session_backend`, `auth_delivery_only` | met, limit documented (isolation assumed; streams of bytes) |
| 5c. Input during and after a prompt | `auth_keys_kept`, `auth_keys_end`, `auth_modifiers_kept`, `wayland_keys_kept` | met, limit documented |
| 5. Real service, disposable user, canary | `scripts/test-auth.sh`, with and without `--shell` | met by the record in the document; by hand, not run by me |
| 5. Acceptance: closing, time-out, lost service, order, repeats, origin, bad replies | `Tests/App/Authentication.lean`, `scripts/test-authentication.sh` | met |
| Common contract: real start, link to the running code | `multi_launch_history` for X11 (only its description was read), `auth_session_backend` for Wayland | met, limit documented |
| Release: safety, property map and report updated together | rows 4.exit and 5.exit are open | not met yet (finding 3) |

## What was run

* The tests were built. These suites passed on the unchanged code: `app.login`, `.relation`, `.frame`, `.origin`, `.trace`, `.channels`, `.observer`, `app.old-view`,
  `app.authentication`, `backend.authentication`. `backend.auth-keys`, `backend.auth-elsewhere` and `backend.auth-reach` passed while the first fault was in.
* `scripts/test-authentication.sh` passed on the unchanged code.
* Twelve main theorems, among them `login_public_step`, `login_public_trace`, both of the logout, `auth_result_only`, `auth_adapter_evidence` and `wayland_keys_kept`, depend only on
  `propext`, `Classical.choice` and `Quot.sound`.

## What was not looked at

* `scripts/test-auth.sh`, with and without GNOME Shell. The record in `docs/authentication.md` is all that I have for the real service.
* The other suites, `wayland.*` among them, the probe `docs/probes/login-observer.lean`, `test-hygiene.sh` and the full gate.
* The proofs themselves and most lemmas below the statements. The parts `login_route*` and `login_step_*` were not read, except for `login_public_step`.
* The link from the X11 loop to `Windows.History.Run`: I saw the theorems (`multi_launch_history`, `multi_host_history`) and did not check that they carry a whole run.
  The same for the Wayland loop around the backend.
* The bridges for screen readers, except for two places where AT-SPI treats a password field.
* `docs/safety.md`, `docs/security.md` and `docs/property-map.md` were searched for these two sections and not read in full.
* macOS and Windows.
