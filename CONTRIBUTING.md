# Contributing to lean-gtk

Thanks for your interest. lean-gtk is a GUI toolkit written in Lean 4: the GTK stack rebuilt
(not bound), a declarative API, and machine-checked safety properties. This guide covers how
to build it, the standards code is held to, and how to send a change. The design is in
[Plan.md](Plan.md); project instructions are in [CLAUDE.md](CLAUDE.md); the proof conventions
are in [docs/proof-patterns.md](docs/proof-patterns.md).

## Prerequisites

Install [`elan`](https://github.com/leanprover/elan), the Lean toolchain manager. It reads
`lean-toolchain` and fetches the exact Lean and Lake version the project uses
(`leanprover/lean4:v4.36.0`), so you do not install Lean by hand:

```sh
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
```

There is no Mathlib, no Batteries and no other Lake dependency. Python 3 (standard library
only, run with `python3 -I`) is used by the scripts. Anything that needs an X server runs
through `scripts/with-xvfb.sh`, which starts a private one; never rely on `$DISPLAY`.

## Building and testing

```sh
lake build                     # the library and executables
lake build tests               # the test executable
lake exe tests                 # the unit, property and golden suites
```

Guards (each exists once its task has landed; a guard that does not exist yet is skipped):

```sh
scripts/check-hygiene.sh       # proof hygiene, axioms, environment and capability scans
scripts/test-hygiene.sh        # the hygiene guard catches planted violations
scripts/check-specs.sh         # specs.csv and SPEC/Challenge match LeanGtk/Spec; every spec has one proof
scripts/check-probes.sh        # probes still elaborate
scripts/check-codegen.sh       # generated C has no known slow pattern
scripts/x11-smoke.sh           # X11 smoke test on a private display
scripts/gate.sh                # everything above, in order
lake env lean <path/to/File.lean>   # single-file check
```

The gate for every commit is `lake build && lake build tests && lake exe tests` plus every
guard above that exists. Make sure it passes locally and CI is green before opening a PR.

Do not run several `lake` commands at once in one checkout: concurrent builds are not safe.
Use a separate git worktree for parallel work.

Golden images live under `Tests/golden/`. `LGTK_GOLDEN_UPDATE=1` regenerates them; never
regenerate to hide a difference you cannot explain.

## Proof discipline

The verified tree is everything under `LeanGtk/` except `LeanGtk/Driver/` and
`LeanGtk/Dev/`. In it, never use `IO`, `partial`, `unsafe`, `extern`, `implemented_by`,
`axiom`, `sorry`, `panic!`, `unreachable!`, any `!` accessor (`get!`, `xs[i]!`, `.get!`,
`head!`), `native_decide`, `decide +native`, `Float`, or iteration over a hash map whose order
can reach an output. In `LeanGtk/Proofs/` also no `bv_decide`. Everywhere: no `sorry`, no
`skipKernelTC`; only the claims in `SPEC/Challenge/` leave out their proofs.
`scripts/check-hygiene.sh` enforces this.

* Top-level theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
* A requirement or theorem that cannot be met as stated is never weakened silently: leave it
  out, say why in the pull request, and split the work. Never describe a property as proved
  without a checked proof.
* **Spec first:** a simple definition is the specification; a faster one sits beside it with
  a theorem `fast = ref` and `@[csimp]`. Never delete the slow definition.
* **Guarantees:** `def <name> : Prop` in `LeanGtk/Spec/<Category>/<Group>.lean`, with a
  docstring that starts `PRIMARY SPEC` or `SECONDARY SPEC`, is written in plain language and
  cites its property ID from Plan.md §4; exactly one `theorem <name> : Spec.<name>` in
  `LeanGtk/Proofs/<Category>/<Group>.lean`. `specs.csv` is generated, never edited by hand.
* Errors are values of `LeanGtk.Error`; limits come from `LeanGtk.Limits`. Exceeding a limit
  returns an error or records a diagnostic; it never loops or truncates silently.
* Recursion is structural, or `termination_by` with an explicit measure, or fuel from
  `Limits` with a fuel-adequacy theorem. Loops over payloads are folds or tail calls
  (`LeanGtk/Core/Fold.lean`).
* Untrusted input (fonts, images, bytes from the display server, clipboard, drops, D-Bus)
  goes through a total, bounded decoder first.
* A module imports only its own layer or layers below it (Plan.md §3.1). Code imports neither
  `Spec` nor `Proofs`.
* No new Lake dependency, pinned asset or toolchain change without a recorded decision.

## Style

* Toolchain `leanprover/lean4:v4.36.0`, `autoImplicit = false`.
* Every public `def`, `structure` and `theorem` has a docstring. Each file starts with a
  `/-! -/` module doc citing the Plan.md section or property IDs it implements.
* Numbers: `Len` (1/64 logical pixel, `Int`), `Rat` for reference geometry, `Int` subpixels
  at the device stage, `Nat` nanoseconds for time. Fixed-width integers only in fast paths,
  with range lemmas.
* Tests are suites in `Tests/*.lean`, registered in `Tests/Registry.lean`. Property tests
  report their seed.
* Python scripts use only the standard library and skip cleanly when an optional external
  tool is missing. Downloads go into a fresh directory, are verified by SHA-256 against a
  committed `SHA256SUMS`, and are never executed.
* Code ported from safe-pdf (MIT) keeps its proofs and is recorded in
  [docs/ported-code.md](docs/ported-code.md).

## Submitting a change

1. Branch off `main` (or fork the repository).
2. Keep each pull request focused, and add or update a spec, theorem or test for behaviour
   you change.
3. Registry files (`LeanGtk.lean`, `Tests/Registry.lean`, `Tests/Scenes.lean`,
   `lakefile.lean`) are edited deliberately; new modules under `LeanGtk/` and `Tests/` need
   no lakefile line. Regenerate `specs.csv` with `scripts/make_specs_csv.py`.
4. Make sure the gate above passes and CI is green.
5. Write a clear PR description: what changed, why, and how you verified it.
6. By contributing, you agree your contribution is licensed under this repository's license
   (MIT; see `LICENSE`).

## Reporting issues

Open a GitHub issue with a clear title, what you expected, what happened, and the smallest
reproduction. lean-gtk decodes untrusted input (fonts, images, display-server bytes), so
please report security-relevant findings privately to the maintainers instead of in a public
issue.

## Code of conduct

Be respectful and constructive. Harassment or abuse is not tolerated. Maintainers may remove
comments, commits or contributions that do not meet this standard.
