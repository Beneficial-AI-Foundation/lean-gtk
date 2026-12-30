# Your review of the five security claims (about one hour)

**When:** at the very end of the campaign, after the last code change and after `main` was merged for the last time.

**Before you start** (once, on a clean checkout of the final commit)
1. Decide on the sentences in `claim-proposals.md` in this folder. Accepted ones go into `docs/security-claims.json`, then
   run `python3 -I scripts/security-report.py --write` and commit. A sentence changed after its review needs a new one.
2. `lake build && lake build tests Tests`, then `python3 -I scripts/security-report.py --check`. It must say "0 refused".
3. Read `docs/security.md` once, as a user would.

**For each claim**, in this order, the easy ones first:
`pulse.recording`, `password.copy-cut`, `hello.clipboard`, `sealed-hello.camera`, `hello.camera`
1. Run `python3 -I scripts/security-report.py review CLAIM --by maintainer --kind person`
2. Read the sentence and its exceptions. Then read the places in Lean that the output names, first the text above `def`:
   * `pulse.recording`: `pulse_closed_commands` in `LeanGtk/Spec/Privacy/AudioFootprint.lean`. Is number 5 missing from the list?
   * `password.copy-cut`: `field_copy_secret` (`Spec/Security/FieldClipboard.lean`), `secret_copy` (`Spec/Security/SecretFields.lean`).
   * `hello.clipboard`: `hello_launch_no_clipboard` and `hello_launch_witness` (`Spec/Privacy/Capabilities.lean`), and what
     these count as a request: `AuthorizedReport` in the same file, `Submission` in `LeanGtk/Backend/X11/Restricted.lean`.
   * `sealed-hello.camera`: `docs/restricted-linux.md` "The claim", "Threat model", "Enforced, proved, tested, assumed" and "A pinned installation".
   * `hello.camera`: nothing in Lean. Only: is "unknown" said clearly?
3. Ask: does the sentence say **more** than the statement? Is an exception missing that would surprise a user?
4. If no: paste the record over `"pending"` in `"text_review"` of this claim, run `security-report.py --write`, look at
   `git diff` (only this claim and the two pages), and commit it alone. If yes: change nothing and say what is wrong.

**After the five:** `--check` again, and the gate. Two answers stay "unknown", and that is right: `hello.camera` always, and
`sealed-hello.camera` until somebody records its two reviews under `manual_reviews` and checks a real installation.

**How long a record is valid:** until one of these changes. The gate then fails and names the place.

| What changes | The answer becomes |
|---|---|
| The sentence, its exceptions, its scope or its list of evidence | refused |
| A statement, a definition of this project behind it, or its axioms | refused |
| The toolchain, or the sandbox policy that the claim names | refused |
| The description of a statement (the text above `def`), or its label PRIMARY or SECONDARY | unknown |
| A file of a test that the claim names, or a helper that this file uses | unknown |
| A file in the list `files` of the claim: the scripts of its static checks and, for a program, the file that starts it and its C code | unknown |

For "unknown" `security-report.py --write` makes the gate pass again, and the page then says what changed. For "refused" only a new review
does, or a repair. A changed proof, a comment in Lean and a bound name change nothing. C code that a claim does not list, such as a new C file, ends no review: look at
`files` when you read the claim.

The counts below are from before the test files and the list `files` were part of a record, so a record now ends more often.
Of the last 300 commits of this branch, those that touched a file behind it: `pulse.recording` 6, `password.copy-cut` 30,
`hello.clipboard` 93. Not each of them changes a definition that counts.
If only code changed and not the sentence, a renewal takes minutes: the output lists what changed.

**Can the fingerprint be narrower?** Not by leaving something out. It has only definitions that the statement reaches, but the
statement for Hello is about the whole running program (271 modules). Leaving out the machinery and keeping only the words
of the statement would miss a new way out that those words do not mention. What helps without loss: a smaller theorem for a
smaller sentence (`secret_copy` alone needs far less than `field_copy_secret`).
