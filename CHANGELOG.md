# Changelog

## 1.0.0-rc1 — not tagged yet

The first version meant for use outside this repository. There was no release before it.

### What is in it

* **Applications:** a program is a model, an update function and a view. Commands, subscriptions and
  application effects are values. [Tutorial](docs/tutorial.md), [API reference](docs/api/README.md).
* **Drawing, text and layout** written in Lean: fills, strokes, gradients, shadows, images; TrueType
  fonts with kerning, right-to-left and mixed text; stacks, grids, scroll views and virtual lists.
* **Widgets:** buttons, toggles, sliders, pickers, text fields and a text editor, lists, outlines,
  menus, dialogs, a tiled canvas and a pixel view. [Gallery](docs/gallery/README.md).
* **Systems:** Linux with X11 (several windows), Linux with Wayland (one window), macOS (one window).
* **Desktop services**, which differ between the systems: clipboard, file drops, notifications, links,
  input methods and screen readers on X11; clipboard, file dialogs, menus and accessibility on macOS.
* **Sound:** playback on Linux (PulseAudio protocol) and macOS. [Guide](docs/sound.md).
* **Tests without a display:** `Headless`, `UITest`, golden images.
* **Proofs:** 90 of the 117 properties of the design are proved, 19 partly, 7 are only tested and 1 is
  deferred. [What that means](docs/safety.md), [each property](docs/property-map.md).

### Known limits

[docs/safety.md](docs/safety.md#known-limits-of-10) has the full list. You will most likely meet
these:

* Text that wraps inside a stack is cut to one line unless it has a `.frame` with a height.
* `spacing` on a stack around `ForEach` puts no gap between the rows.
* A text field in a stack is only as wide as its text.
* There is no Windows driver, and a program is not told the scale of its screen.

### If you used a version from the repository

* The names of the 0.9 interface are all still there. Two records got new fields; see
  [the notes](docs/migration/editor-control.md).
* `LeanGtk.versionString` is now `1.0.0-rc1`. It was `0.1.0` in every earlier commit.
* Large windows update faster: with 16,000 children in 0.37 s instead of 2.3 s.
* A command that a driver has to refuse no longer ends the program. The other commands of the same
  step still run.

## How versions work

Versions follow [Semantic Versioning](https://semver.org). From 1.0.0 on:

* **The public interface** is what `import LeanGtk` gives: the names in
  [docs/api-0.9.md](docs/api-0.9.md) and [docs/api-additions.tsv](docs/api-additions.tsv).
  `scripts/check-api.sh` compares both with the code on every commit.
* **A patch** (1.0.1) corrects behaviour. **A minor version** (1.1.0) may add names. **A major version**
  (2.0.0) may remove or rename them.
* Not covered: names in `LeanGtk.Proofs`, helper lemmas, modules that `import LeanGtk` does not reach,
  the bytes of rendered images, and how fast something is.
* A new field with a default value in a record counts as an addition. Write records with named fields.
* **Lean:** each version works with the one Lean version in `lean-toolchain`, now 4.36.0. A change of it
  needs at least a new minor version.
* A preview such as `1.0.0-rc1` may still change.

The version is written in `lakefile.lean` and in `LeanGtk/Core/Basic.lean`. The suite `smoke` fails
if they differ, or if this file has no section for it.
