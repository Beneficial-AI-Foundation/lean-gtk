# What can this program do to me?

<!-- Written by scripts/security-report.py --write from docs/security-claims.json. Do not edit. -->

This page answers a few questions about programs made with lean-gtk. Each answer is one sentence, with its exceptions
beside it and links to what it rests on. [security.json](security.json) says the same for programs, and
[safety.md](safety.md) says more.

## Read this first

* **An answer is about one program, one system and one kind of display.** For every other system, for a changed program
  and for a build that did not pass its checks, the answer is "unknown".
* **"Unknown" does not mean "no", and it does not mean "yes".** It means that nobody has shown it.
* **No proof certifies an English sentence.** A proof is about a statement in the language Lean. That a sentence here says
  no more than its evidence is the judgment of a person. Each answer says who made it and when. Without that person the
  answer is "unknown", and the sentence is only a proposal.
* **A review is about what the person saw.** That is the sentence with its exceptions, the statements with their
  descriptions, the definitions that they use, the files of the tests that are named, and the files that the answer lists:
  the scripts that check the code and, for a program, the file that starts it and its C code. When one of these changes,
  the answer is gone until a person looks again. A changed proof or a comment in Lean code is no such change.
* **Some things cannot be detected here.** A computer program that calls itself a person in a review looks like a person.
  Results of checks and reviews carry no signature, so somebody who invents them with care is not found out. They are worth
  as much as the people and the way by which they came.

| Word | Meaning |
|---|---|
| supported | Everything that the answer names is there, and a person reviewed the sentence. |
| supported in part | The same. But the sentence is a part of a larger promise, and the whole promise is not proved. |
| unknown | Something is missing: the review, a test, or what only your own installation can show. Or a test, a listed file or a description changed after the review. |
| refused | The evidence does not fit the sentence, or the sentence, a statement or a definition changed after the review. Do not rely on it. |

## The questions

| Question | Short answer | Exceptions |
|---|---|---|
| [Does restricted Hello request the clipboard?](#helloclipboard) | The restricted X11 backend issues no clipboard read, paste or ownership request for Hello. | Incoming selection events and protocol replies remain possible. Native code and the display server are outside the pure proof. |
| [Can Copy or Cut put this password on the clipboard?](#passwordcopy-cut) | The built-in password field issues no clipboard write for Copy or Cut. | An application that knows the text can request a separate write. Paste can request a read. |
| [Can this encoder request recording?](#pulserecording) | The PulseAudio request encoder excludes the command that creates a recording stream. | Other APIs, processes and the sound server are outside the encoder proof. |
| [Can this executable access my camera?](#hellocamera) | **Unknown.** Sentence without enough evidence: “Camera access is unknown for this unrestricted build.” | The command list cannot establish device isolation. Receiving a supplied picture is a separate operation. |
| [Can this program open my camera?](#sealed-hellocamera) | **Not reviewed yet: unknown.** Proposed sentence: “No, not by itself, for an installation that profile-evidence.py verify accepts. Otherwise unknown.” | Programs on the same X11 screen are not isolated from it. Receiving a supplied picture is a separate operation. The kernel, launcher, loader, C library, Lean runtime, root and other processes of the user are trusted. The evidence file has no signature. |

## hello.clipboard

**Does restricted Hello request the clipboard?**

The restricted X11 backend issues no clipboard read, paste or ownership request for Hello.

**Exceptions.** Incoming selection events and protocol replies remain possible. Native code and the display server are outside the pure proof.

* **Status:** supported in part. The sentence was reviewed by a person (maintainer) on 2026-12-30, at commit 26519852c734c935b5ad607c1b3291bf9cdc0ba9.
* **About:** `restricted-hello`, `hello`. Application clipboard reads and writes through the restricted backend.
* **System:** Linux, with an X11 display. Everywhere else: unknown.
* **May still differ:** The greeting and the displayed pixels can change.
* **Part of these promises** of the [property map](property-map.md): C-0, “The toolkit has no effect outside a fixed list”, only partly proved; C-5, “Nothing else leaves the process”, only partly proved.
* **A review also ends when one of these changes:** [`apps/RestrictedHello.lean`](../apps/RestrictedHello.lean), [`c/lgtk_posix.c`](../c/lgtk_posix.c), [`c/lgtk_posix_common.h`](../c/lgtk_posix_common.h), [`c/lgtk_shm.c`](../c/lgtk_shm.c), [`scripts/check-hygiene.sh`](../scripts/check-hygiene.sh), [`scripts/check-specs.sh`](../scripts/check-specs.sh), [`scripts/envscan.lean`](../scripts/envscan.lean), [`scripts/hygiene.py`](../scripts/hygiene.py), [`scripts/make_specs_csv.py`](../scripts/make_specs_csv.py), [`scripts/specgraph.lean`](../scripts/specgraph.lean), [`scripts/test-capability-coverage.py`](../scripts/test-capability-coverage.py).

| Evidence | What there is |
|---|---|
| Proof | [`hello_launch_no_clipboard`](../LeanGtk/Proofs/Privacy/Capabilities.lean), which says [this](../LeanGtk/Spec/Privacy/Capabilities.lean)<br>[`hello_launch_witness`](../LeanGtk/Proofs/Privacy/Capabilities.lean), which says [this](../LeanGtk/Spec/Privacy/Capabilities.lean) (a secondary statement, which only supports others) |
| Automatic check of the code | [A scan of the source and of the compiled code for forbidden constructs](../scripts/check-hygiene.sh)<br>[A check that each statement has exactly one proof](../scripts/check-specs.sh)<br>[A check that every kind of request is on the reviewed list](../scripts/test-capability-coverage.py) |
| Test | [`app.capabilities`](../Tests/App/Capabilities.lean); refusals tested: “render despite denied clipboard commands with and without serialization” |
| Review by a person | None. |
| Enforced by the installation | None. |

## password.copy-cut

**Can Copy or Cut put this password on the clipboard?**

The built-in password field issues no clipboard write for Copy or Cut.

**Exceptions.** An application that knows the text can request a separate write. Paste can request a read.

* **Status:** supported. The sentence was reviewed by a person (maintainer) on 2026-12-30, at commit 2c2c17c26aada5d6aba5e45fe7f5b46b2ad025b4.
* **About:** `lean-gtk`, `built-in-secure-field`. Copy and Cut in a focused secret field.
* **System:** Any system that lean-gtk supports, since this is about one part of the program code. Everywhere else: unknown.
* **May still differ:** Selection, history, composition and activation may vary.
* **Part of these promises** of the [property map](property-map.md): X-6, “A password field shows only a length”, proved.
* **A review also ends when one of these changes:** [`scripts/check-hygiene.sh`](../scripts/check-hygiene.sh), [`scripts/check-specs.sh`](../scripts/check-specs.sh), [`scripts/envscan.lean`](../scripts/envscan.lean), [`scripts/hygiene.py`](../scripts/hygiene.py), [`scripts/make_specs_csv.py`](../scripts/make_specs_csv.py), [`scripts/specgraph.lean`](../scripts/specgraph.lean), [`scripts/test-capability-coverage.py`](../scripts/test-capability-coverage.py).

| Evidence | What there is |
|---|---|
| Proof | [`field_copy_secret`](../LeanGtk/Proofs/Security/FieldClipboard.lean), which says [this](../LeanGtk/Spec/Security/FieldClipboard.lean)<br>[`secret_copy`](../LeanGtk/Proofs/Security/SecretFields.lean), which says [this](../LeanGtk/Spec/Security/SecretFields.lean) |
| Automatic check of the code | [A scan of the source and of the compiled code for forbidden constructs](../scripts/check-hygiene.sh)<br>[A check that each statement has exactly one proof](../scripts/check-specs.sh)<br>[A check that every kind of request is on the reviewed list](../scripts/test-capability-coverage.py) |
| Test | [`app.fieldClipboard`](../Tests/App/FieldClipboard.lean); refusals tested: “a secret field leaves the clipboard alone and keeps its text”<br>[`widgets.securefield`](../Tests/Widgets/SecureField.lean); refusals tested: “copy and cut issue no requests after editing” |
| Review by a person | None. |
| Enforced by the installation | None. |

## pulse.recording

**Can this encoder request recording?**

The PulseAudio request encoder excludes the command that creates a recording stream.

**Exceptions.** Other APIs, processes and the sound server are outside the encoder proof.

* **Status:** supported. The sentence was reviewed by a person (maintainer) on 2026-12-30, at commit 6fd53be80d0c9f6b608fccaeac9e5e1c909e2f69.
* **About:** `lean-gtk`, `pulse-request-encoder`. Creation of a recording stream in a successfully encoded request.
* **System:** Any system that lean-gtk supports, since this is about one part of the program code. Everywhere else: unknown.
* **May still differ:** Packet payloads and encoding limits may vary.
* **Part of these promises** of the [property map](property-map.md): M-9, “The sound client cannot record or change the server”, proved.
* **A review also ends when one of these changes:** [`scripts/check-hygiene.sh`](../scripts/check-hygiene.sh), [`scripts/check-specs.sh`](../scripts/check-specs.sh), [`scripts/envscan.lean`](../scripts/envscan.lean), [`scripts/hygiene.py`](../scripts/hygiene.py), [`scripts/make_specs_csv.py`](../scripts/make_specs_csv.py), [`scripts/specgraph.lean`](../scripts/specgraph.lean).

| Evidence | What there is |
|---|---|
| Proof | [`pulse_closed_commands`](../LeanGtk/Proofs/Privacy/AudioFootprint.lean), which says [this](../LeanGtk/Spec/Privacy/AudioFootprint.lean) |
| Automatic check of the code | [A scan of the source and of the compiled code for forbidden constructs](../scripts/check-hygiene.sh)<br>[A check that each statement has exactly one proof](../scripts/check-specs.sh) |
| Test | [`pulse.request`](../Tests/Pulse/Request.lean); refusals tested: “every fixed byte of a creation request, every command number” |
| Review by a person | None. |
| Enforced by the installation | None. |

## hello.camera

**Can this executable access my camera?**

**Unknown.** Sentence without enough evidence: “Camera access is unknown for this unrestricted build.”

**Exceptions.** The command list cannot establish device isolation. Receiving a supplied picture is a separate operation.

* **Status:** unknown. The sentence was reviewed by a person (maintainer) on 2026-12-30, at commit f8210ea33b4eb3c2de72f7b9c863858b1685b5ad.
* **About:** `demo-hello`, `unrestricted`. Opening a camera directly or through a broker.
* **System:** Linux, with an X11 display. Everywhere else: unknown.
* **Part of these promises** of the [property map](property-map.md): C-0, “The toolkit has no effect outside a fixed list”, only partly proved; C-5, “Nothing else leaves the process”, only partly proved.
* **A review also ends when one of these changes:** [`apps/DemoHello.lean`](../apps/DemoHello.lean), [`c/lgtk_posix.c`](../c/lgtk_posix.c), [`c/lgtk_posix_common.h`](../c/lgtk_posix_common.h), [`c/lgtk_shm.c`](../c/lgtk_shm.c).

| Evidence | What there is |
|---|---|
| Proof | None. |
| Automatic check of the code | None. |
| Test | None. |
| Review by a person | **Still missing:** reading what the display and other services could do for the program; reading every way into native code. |
| Enforced by the installation | **Still missing:** the installed files are exactly the tested ones; the program cannot reach another service that could open one; the system refuses to open a device; the program gets no open device from the one that starts it. |

## sealed-hello.camera

**Can this program open my camera?**

**Not reviewed yet: unknown.** Proposed sentence: “No, not by itself, for an installation that profile-evidence.py verify accepts. Otherwise unknown.”

**Exceptions.** Programs on the same X11 screen are not isolated from it. Receiving a supplied picture is a separate operation. The kernel, launcher, loader, C library, Lean runtime, root and other processes of the user are trusted. The evidence file has no signature.

* **Status:** unknown. Nobody has reviewed this sentence.
* **About:** `sealed-hello`, `pinned-installation`. Opening a camera device, reaching a camera service over a socket of its own, or receiving an open device from the display.
* **System:** Linux on a 64-bit ARM processor, with an X11 display. Everywhere else: unknown.
* **Part of these promises** of the [property map](property-map.md): C-0, “The toolkit has no effect outside a fixed list”, only partly proved; C-5, “Nothing else leaves the process”, only partly proved; S-1, “Every definition of the verified tree is total and pure”, tested or scanned, not proved.
* **A review also ends when one of these changes:** [`apps/SealedHello.lean`](../apps/SealedHello.lean), [`c/lgtk_launch.c`](../c/lgtk_launch.c), [`c/lgtk_posix.c`](../c/lgtk_posix.c), [`c/lgtk_posix_common.h`](../c/lgtk_posix_common.h), [`c/lgtk_seal.c`](../c/lgtk_seal.c), [`c/lgtk_seal.h`](../c/lgtk_seal.h), [`c/lgtk_shm.c`](../c/lgtk_shm.c), [`scripts/check-hygiene.sh`](../scripts/check-hygiene.sh), [`scripts/envscan.lean`](../scripts/envscan.lean), [`scripts/hygiene.py`](../scripts/hygiene.py), [`scripts/profile-evidence.py`](../scripts/profile-evidence.py), [`scripts/restricted-hello.sh`](../scripts/restricted-hello.sh), [`scripts/sandbox-pins.py`](../scripts/sandbox-pins.py).

| Evidence | What there is |
|---|---|
| Proof | None. |
| Automatic check of the code | [A check that the rules of the sandbox are those of the source](restricted-policy.json)<br>[A scan of the compiled code for forbidden constructs and calls](../scripts/envscan.lean) |
| Test | [Starts of the sealed program, also with each step made to fail](../scripts/test-sealed-hello.sh)<br>[Attacks on the sandbox, each with a control](../scripts/test-restricted.sh); refusals tested: “open a device”, “broker with a path”, “abstract broker”, “recvmsg”<br>[The C code under memory checks](../scripts/sanitize.sh)<br>[Exchanged files, which must be noticed](../scripts/test-profile-evidence.sh) |
| Review by a person | **Still missing:** reading what the display and other services could do for the program; reading every way into native code. |
| Enforced by the installation | Only for an installation that [this check](../scripts/profile-evidence.py) accepts, [as described here](restricted-linux.md#a-pinned-installation): the installed files are exactly the tested ones; only the administrator can change them; the system refuses to open a device; the program gets no open device from the one that starts it; the program cannot reach another service that could open one. |

## What you cannot conclude

* Nothing here is about a program that is not named, also if it uses lean-gtk. Ask its makers.
* Nothing here is about another program on your computer, or about one that somebody changed.
* A question that is not on this page has the answer "unknown".
* Lean, the operating system, the display server and the C code between them are trusted. [safety.md](safety.md) lists them.

## Ask about your own build

This page cannot know your build. In a copy of the source, after `lake build`:

```sh
python3 -I scripts/security-report.py record RESULTS tests check-specs check-hygiene
python3 -I scripts/security-report.py --results RESULTS
```

The first command runs checks and writes down what they said. The second gives the answers for that build. For the sealed
program see [a pinned installation](restricted-linux.md#a-pinned-installation), and add `--installation SET EVIDENCE`.
