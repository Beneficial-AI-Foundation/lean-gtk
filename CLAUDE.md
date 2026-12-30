# lean-gtk — instructions for Claude

A GUI toolkit written in Lean 4: the GTK stack rebuilt (not bound), a declarative API, and
machine-checked safety properties. The design document is [Plan.md](Plan.md); progress, tasks,
gotchas and decisions live in [progress.md](progress.md) (the ledger, maintained by
`/next-wave`).

## Commands

| What | Command |
|---|---|
| Build (library and executables) | `lake build` |
| Build the test executable | `lake build tests` |
| Tests | `lake exe tests` |
| Tests in N parallel parts (run all of them) | `lake exe tests --shard I/N` for I = 1…N |
| Guard: proof hygiene, axioms, environment and capability scans | `scripts/check-hygiene.sh` (task 0.2, 0.3) |
| Guard: the guard catches planted violations | `scripts/test-hygiene.sh` (task 0.2) |
| Guard: `specs.csv` matches `LeanGtk/Spec`, every spec has one proof, and `SPEC/Challenge` restates PRIMARY specs (needs an up-to-date `lake build`; it never builds) | `scripts/check-specs.sh` (task 0.4) |
| Guard: which launches each PRIMARY statement mentions is as in `docs/launches.tsv`; it shows what a statement mentions, not what it covers (needs an up-to-date `lake build`) | `scripts/check-launches.sh` (row 10.launches) |
| Guard: probes still elaborate | `scripts/check-probes.sh` (task 0.7) |
| Guard: a package that requires lean-gtk can have its own `Tests.*` modules (needs `lake build` and `lake build tests`) | `scripts/check-consumer.sh` (task 23.1) |
| Guard: generated C has no known slow pattern | `scripts/check-codegen.sh` (task 15.3) |
| Guard: `review/Boundary.lean` still holds, with the three standard axioms (needs `lake build`) | `scripts/check-boundary.sh` (task 10d.report) |
| X11 smoke test on a private display | `scripts/x11-smoke.sh` (task 7.11) |
| Sound end-to-end test on a private sound server | `scripts/test-audio.sh` (task 20.17) |
| Trusted authentication with a mock service on private buses | `scripts/test-authentication.sh` (review/progress.md, row 5c) |
| Guard: security claims keep their evidence and `docs/security.*` is current (`--write` regenerates; needs `lake build`) | `python3 -I scripts/security-report.py --check` (review/progress.md, rows 10b, 10c) |
| Everything above in order | `scripts/gate.sh` (task 0.7) |
| Every C shim under ASan and UBSan (separate CI step, not in the gate) | `scripts/sanitize.sh` (task 21.2) |
| Authentication with the real polkit in a container (by hand, needs Docker; exit 77 is a skip) | `scripts/test-auth.sh` (review/progress.md, row 5c.live) |
| API pages match the docstrings (`--check`); regenerate without it | `python3 -I scripts/gen-api-docs.py --check` (task 21.4) |
| Single-file check | `lake env lean <path/to/File.lean>` |

The gate for every commit is `lake build && lake build tests && lake exe tests` plus every
guard above that exists. A guard that does not exist yet is skipped, not faked.

The single-file check compiles one file against the **already built** `.olean`s of its
imports and writes nothing to `.lake/`. It can only import modules built in the main
checkout; a new file that imports another new, unbuilt file says so in its report.

## Concurrent builds

**Concurrent builds in one checkout are NOT safe.** Only the orchestrator runs `lake build`,
`lake exe …` or any executable in the main checkout. A subagent in the shared checkout uses
only the single-file check. A subagent in its own git worktree may build and test there.

This machine has 8 cores and 15 GB of memory: run **at most 3 worktree (`wt`) tasks per wave**
however high the parallel limit is; fill the rest of the wave with `new` tasks.

A fresh worktree has no `.lake/`; its first `lake build` compiles the project (there are no
Lake dependencies to fetch).

## Lean MCP server (`lean-lsp`, configured in `.mcp.json`)

**Every agent working on Lean code uses the Lean MCP tools as its primary proof loop** (load
them with ToolSearch `lean_` when they are deferred):

* **Shared checkout (`new` tasks):** develop with `lean_goal` (goal at a line),
  `lean_diagnostic_messages` (after every edit), `lean_multi_attempt` (several tactics at one
  position), `lean_hover_info`, `lean_file_outline`. Run `lake env lean <file>` once at the
  end and quote it in the report.
* **Worktree (`wt` tasks):** pass **absolute paths inside the worktree**; build and check with
  `lake` there. Use the MCP search tools and `lean_run_code` to find lemmas and try tactics.
* **Finding lemmas:** search before proving a helper: `lean_local_search` (project and core),
  `exact?` through `lean_multi_attempt`. There is no Mathlib and no Batteries. In the sandbox
  `lean_loogle`, `lean_leansearch` and `lean_leanfinder` are blocked.
* `lean_build` is disabled on purpose; building stays with the orchestrator.
* If the `lean_*` tools are missing in a session, say so in the report and fall back to
  `lake env lean`; do not stop.

Claude Code asks once per machine to approve a project's MCP servers. The tools appear only in
sessions started from the repository root after approval.

## Shared registries (subagents never edit these; report the lines to add)

* `LeanGtk.lean` — umbrella imports.
* `Tests/Registry.lean` — the list of test suites.
* `Tests/Scenes.lean` — the list of scene modules that `lgtk-snap` and the golden suite read.
* `lakefile.lean` — targets and options. Modules under `LeanGtk/` and `Tests/` are found by
  globs, so a new module needs no lakefile line; a new executable or C object does. An executable
  that imports `Tests.*` goes into the `meta if` block.
* `specs.csv` — generated by `scripts/make_specs_csv.py`; the orchestrator regenerates it.
* `progress.md` — the ledger (orchestrator only).
* `.github/workflows/` — after task 0.6, changed only by tasks that own it.

Each task adds its guarantees to the `LeanGtk/Spec/<Category>/<Group>.lean` and
`LeanGtk/Proofs/<Category>/<Group>.lean` files named in its `Owns` column. Two tasks never
share a group file.

## Layout (Plan.md §3.1, §12)

* `LeanGtk/{Core,Graphics,Audio,Text,Layout,Tree,View,Event,Anim,Style,Widgets,A11y,App,Backend,Test}/`
  — the **verified tree**. A module imports only its own layer or layers below it
  (Plan.md §3.1 lists the order).
* `LeanGtk/Spec/` — statements (`def … : Prop`). `LeanGtk/Proofs/` — one theorem per statement.
  Code imports neither.
* `SPEC/Challenge.lean`, `SPEC/Challenge/` — the claims for a VeriLib certificate: some PRIMARY specs
  under the names of their proofs, in words for users, each ending in `:= sorry`. In no Lake library
  ([docs/specs-howto.md](docs/specs-howto.md)). `veriapps-build.toml` tells VeriLib what to check.
* `LeanGtk/Driver/` — the IO loop. `LeanGtk/Dev/` — `#preview`, debug tools. Not in the
  verified tree, but still no `sorry`.
* `apps/` — executable roots only (`main` and nothing else of substance).
* `Tests/` — suites, `golden/`, `Fuzz/`, `Api/`.
* `c/` — C shims. No parsing and no policy in C.
* `scripts/`, `assets/` (pinned, hashed, with licences), `docs/`.

## Integrity rules (Plan.md §6.2)

In the verified tree, never: `IO`, `partial`, `unsafe`, `extern`, `implemented_by`, `axiom`,
`sorry`, `panic!`, `unreachable!`, any `!` accessor (`get!`, `xs[i]!`, `.get!`, `head!`),
`native_decide`, `decide +native`, `Float`, or iteration over a hash map whose order can reach
an output. In `LeanGtk/Proofs/` also no `bv_decide`. Everywhere: no `sorry`, no `skipKernelTC`.
The only exception is `SPEC/Challenge/`, where `:= sorry` stands for the proof in `LeanGtk/Proofs`.

Top-level theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

A requirement or theorem that cannot be met as stated is never weakened silently: leave it
out, record the obstacle in the ledger, split the task. Never describe a property as proved
without a checked proof.

No Lake dependency, no new pinned asset and no toolchain change without a Decisions entry in
the ledger.

## Conventions

* Toolchain `leanprover/lean4:v4.36.0`. `autoImplicit = false`.
* **Spec first** (Plan.md §6.3): a simple definition is the specification; a faster one sits
  beside it with a theorem `fast = ref` and `@[csimp]`. Never delete the slow definition.
* **Guarantees** (Plan.md §6.1): `def <name> : Prop` in `Spec` with a docstring that starts
  `PRIMARY SPEC` or `SECONDARY SPEC`, is written in plain language and cites its property ID
  from Plan.md §4; exactly one `theorem <name> : Spec.<name>` in `Proofs`.
* **Errors** are values of `LeanGtk.Error`; **limits** come from `LeanGtk.Limits`. Exceeding a
  limit returns an error or records a diagnostic; it never loops or truncates silently.
* **Recursion:** structural, or `termination_by` with an explicit measure, or fuel taken from
  `Limits` with a fuel-adequacy theorem. Loops over payloads (pixels, bytes, glyphs, children)
  are folds or tail calls, never per-element non-tail recursion.
* **Numbers:** `Len` (1/64 logical pixel, `Int`), `Rat` for reference geometry, subpixel `Int`
  at the device stage, `Nat` nanoseconds for time (Plan.md §3.5). Fixed-width integers only in
  fast paths, with range lemmas.
* **Untrusted input** (fonts, images, bytes from the display server, clipboard, drops, D-Bus)
  goes through a total, bounded decoder before any other code sees it.
* **Ported code:** when you copy proved code from safe-pdf (MIT, same organisation), keep its
  proofs, and add the source commit and file to `docs/ported-code.md`.
* **Docstrings:** every public `def`, `structure` and `theorem`; each file starts with a
  `/-! -/` module doc citing the Plan.md section or property IDs it implements.
* **Tests:** suites in `Tests/*.lean`, registered in `Tests/Registry.lean`; goldens under
  `Tests/golden/` (`LGTK_GOLDEN_UPDATE=1` regenerates; never regenerate to hide a difference
  you cannot explain). Property tests report their seed.
* **Displays:** never rely on `$DISPLAY`. Anything that needs an X server runs through
  `scripts/with-xvfb.sh`, which starts a private one.
* **Sound servers:** never rely on the user's sound server (`$PULSE_SERVER`,
  `$XDG_RUNTIME_DIR/pulse`). Anything that needs one runs through `scripts/with-pulse.sh`
  (task 20.15), which starts a private one.
* **Python scripts** use only the standard library, run with `python3 -I`, and skip cleanly
  when an optional external tool is missing.
* **Downloads** go into a fresh directory, are verified by SHA-256 against a committed
  `SHA256SUMS`, and are never executed.
* Reusable lessons go into the ledger's Gotchas; design changes into its Decisions, and into
  Plan.md only with the human's agreement.

## Attribution

Commits end with the `Co-Authored-By:` line the session gives; pull request bodies end with
`🤖 Generated with [Claude Code](https://claude.com/claude-code)`.
