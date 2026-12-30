# Audit of sections 4 and 5

Made on 2026-12-30 on commit f2367b82 by a worker who wrote none of the proofs. It compares sections 4 (password confidentiality) and 5
(trusted authentication) of [PLAN.md](PLAN.md) with the statements, the code, the tests and the documents. "Read" means that I read the code or
the statement. "Proved" means that a small Lean file of mine checks it. "Run" means that I ran it.

**This report is being written while the audit goes on.** What is not looked at yet is listed at the end.

**Result so far.** I found no run that breaks a statement, and no statement that is empty. The main statements say in words more than they
prove in three places, and the documents for users do not yet mention either section.

## Serious findings

None so far.

## Smaller findings

1. **The two main statements about the password hide a condition on bytes.** `login_public_step` (`LeanGtk/Spec/Privacy/LoginStep.lean:325`) and
   `login_public_trace` (`LeanGtk/Spec/Privacy/SecretTrace.lean:17`) begin with "learns nothing of the password but its number of characters and the
   answers of the check". Their list of what is public has no more than that and the inputs. But related pastes must both be above
   `Limits.clipboard` in **bytes**, or neither (`Route.PasteAlike`, `LeanGtk/App/LoginRelation.lean`). Two pasted passwords with equally many characters
   can fail this, and then the statements say nothing. In the same way both edits must be refused or neither, which depends on the
   bytes of a single character (`secretCharacterBytes`), and a dead-key step must be of one kind. *How I know:* proved for the paste, with a
   limit of 40 bytes, 30 "x" and 30 "é": 30 characters each, 30 and 60 bytes, not related. The rest is read. With the default limits a text that the field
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
   ones I read fixes them. A test does: the mock in `scripts/authentication-fixtures/peer.py` (`Polkit.call`) checks all of them. *How I know:* read. *Repair:* a short lemma
   about the body of `Polkit.question`, or a sentence that this is tested.

5. **The addresses of the real buses are used by no test of the gate.** `Buses.system` (`LeanGtk/Driver/Authentication.lean`) decides whom the product trusts.
   `scripts/test-authentication.sh` uses `Buses.explicit`. Only `scripts/test-auth.sh`, which is run by hand, uses the fixed ones, and I found no check of the text in `scripts/`.
   *How I know:* read and searched; no fault was planted. *Repair:* a theorem or a digest for the two addresses.

## Requirements

Verdicts: **met**; **met, limit documented**; **met, limit NOT documented**; **not met**. All by reading, unless noted.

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
| 4. Fixture whose second window mirrors the secret | `Tests/App/SecretTrace.lean` (`mirror`) | met (read, not run) |
| 4. Acceptance runs and leaks | `Tests/App/SecretTrace.lean` | met (read, not run). They use the pure runtime, no X server. No executable starts the program, and the page says so |
| 5a. Service chosen, diagram, isolation reviewed | `docs/authentication.md` | met, limit documented |
| 5a. Typed `unavailable` elsewhere, no password field as fallback | `auth_adapter_elsewhere`, suite `backend.auth-elsewhere` | met, limit NOT documented (finding 2) |
| 5b. Five states, scope, deadline, one reply | `App/Authentication`; `auth_reply_once`, `auth_owner_live`, `auth_press_once` | met |
| 5b. Only agreed outcomes reach the program | `Outcome` has no data; `auth_adapter_reason` | met |
| 5c. Native reply validated and mapped | `auth_adapter_evidence`, `auth_adapter_protocol` | met, limit documented but for finding 4 |
| 5c. Equal outcomes give equal observations | `auth_result_only`, `auth_session_backend`, `auth_delivery_only` | met, limit documented (isolation assumed; streams of bytes) |
| 5c. Input during and after a prompt | `auth_keys_kept`, `auth_keys_end`, `auth_modifiers_kept`, `wayland_keys_kept` | met, limit documented |
| 5. Real service, disposable user, canary | `scripts/test-auth.sh`, with and without `--shell` | met by the record in the document; by hand, not run by me |
| 5. Acceptance: closing, time-out, lost service, order, repeats, origin, bad replies | `Tests/App/Authentication.lean`, `scripts/test-authentication.sh` | met (read, not run) |
| Common contract: real start, link to the running code | `multi_launch_history` for X11 (only its description was read), `auth_session_backend` for Wayland | met, limit documented |
| Release: safety, property map and report updated together | rows 4.exit and 5.exit are open | not met yet (finding 3) |

## Not looked at yet

* No suite, script or probe was run. A first build of the tests was started and had not finished.
* No fault was planted.
* The proofs themselves, their axioms, and most of the lemmas between the statements. The shared documents were searched and not read in full.
* `login_origin*`, `login_route*` and the parts `login_step_*`: only the names and `login_public_step` were read.
* The link from the X11 loop to `Windows.History.Run` was not followed to the end. Nor was `HoldHistory` or the Wayland loop.
* The bridges for screen readers, except for the two places where AT-SPI treats a password field.
* GNOME Shell, polkit, macOS and Windows themselves.
