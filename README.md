# lean-gtk

A GUI toolkit written in Lean 4. It does not bind GTK: layout, text, drawing, widgets and the
X11 and Wayland protocols are written in Lean, with small C shims for what the operating system
offers only to C. An application describes its window as a function of its state. Many properties
of the toolkit are proved in Lean and checked with every build.

![A small program with a text field and a list](docs/gallery/notebook-light.png)

* **Learn it:** the [tutorial](docs/tutorial.md) builds the program in the picture, from an empty
  window to a test and a proof.
* **See it:** the [gallery](docs/gallery/README.md) shows the common controls with their code.
* **Protect a button** for a payment or a deletion: [how to](docs/protected-buttons.md).
* **Look it up:** the [API reference](docs/api/README.md), and [sound](docs/sound.md).

**Status:** 1.0.0-rc1, a preview of 1.0. The [changelog](CHANGELOG.md) says what is in it
and how versions work, [safety.md](docs/safety.md#known-limits-of-10) lists the known limits, and the
design is in [Plan.md](Plan.md).

## Platforms

| System | Support |
| --- | --- |
| Linux, X11 | The main platform, for programs with one or more windows. All demos below use it. |
| Linux, Wayland | Programs that use X11 need XWayland. A native driver opens one window and has the clipboard; its entry point is [`Driver.Wayland.run`](docs/api/driver.md#driverwaylandrun). |
| macOS | An AppKit driver opens one window. Programs are linked with a script, as the [tutorial](docs/tutorial.md#on-macos) shows. The X11 demos do not run without an X11 display. |
| Windows | A Win32 driver opens one window from the same program, with sound, file dialogs and drops, input methods and accessibility. It is newer than 1.0.0-rc1. The driver needs a C compiler from MSYS2. `scripts/win-program.py` makes a program without a console window, with an icon. See the [tutorial](docs/tutorial.md#on-windows) and [windows.md](docs/windows.md). |

CI builds the library and runs the tests on Linux, macOS and Windows.

## Building

You need [elan](https://github.com/leanprover/elan), a C compiler called `cc` and Python 3. The
toolchain is pinned in [lean-toolchain](lean-toolchain) (Lean 4.36.0). There are no Lake
dependencies.

```sh
lake build
lake build tests && lake exe tests
```

To use the library in a package of your own, see
[the tutorial](docs/tutorial.md#in-a-package-of-your-own). A package with its own `Tests.*` modules
needs the option `libraryOnly`.

The commands, guards and conventions are listed in [CLAUDE.md](CLAUDE.md).

## What is proved

[specs.csv](specs.csv) lists the main statements, each with the name of its theorem. A check in CI
requires a proof for every statement and allows no axioms beyond Lean's three standard ones. Four
examples:

* `render_eq_denote`: the renderer gives every pixel the color that the drawing's definition
  says, and changes no pixel outside the clip.
* `layout_containment`: layout keeps every child inside its parent, or reports it.
* `host_footprint`: one step of a program can affect the outside only through a fixed list of
  outputs. `window_runtime_footprint` says the same for the runtime with
  several windows that the X11 driver uses.
* `secret_fields`: a password field draws the same picture for any two texts with the same number of
  visible characters.

These are statements about the Lean code. The C shims, the drivers that call the operating system,
Lean itself and the display server are outside them. [docs/safety.md](docs/safety.md) says what is
proved, what is only tested and what has to be reviewed by hand.
[docs/property-map.md](docs/property-map.md) gives a verdict for every property of the design:
proved, partly proved, only tested, or deferred.
The [safety review](review/README.md) explains which guarantees apply to passwords, clipboard
access and recording. The [implementation plan](review/PLAN.md) lists ten proposed improvements.

## Try Field Notes

On a local X11 display, run `lake exe demo-notes`. The document and library
windows share the current notebook. Press Ctrl+N to create a note, Ctrl+R to
rename it, or Ctrl+O to choose a built-in sample. Ctrl+Shift+C copies the
whole note to the system clipboard and Ctrl+Shift+V appends the clipboard
text. Drop a local file on **Drop files here** to attach its path.

Notes live in memory and disappear on exit. The demo never opens dropped
files. See [the X11 trust boundary](docs/safety.md) for clipboard and
file-drop behavior.

Run `scripts/x11-notes.sh` to exercise both windows on a private Xvfb
display. The script starts a separate Lean client to verify clipboard
contents and an independent X11 client to send the file drop.

## Try the Letterpress editor

Run `lake exe demo-editor` on a local X11 display. Drag across the Hebrew
greeting, type a replacement, and press Ctrl+Z to undo. Use F3 and Shift+F3
to cycle through search results. Page Up and Page Down move through longer
documents. Edits stay in memory until you close the window.

The demo includes five custom Hebrew letter shapes for its sample text.
Other letters outside the available fonts may show missing-glyph boxes.

## Try the sound board

Run `lake exe demo-sound` on a local X11 display or on Windows. Keys 1 to 8, the mouse, or Tab and
Space play the pads; **Drone** and **Tick** loop until they are pressed again; Escape stops
everything. The sounds are computed in Lean and go to your sound server, or to your sound device on Windows. Without one
the window says why it is silent. `demo-sound --mute` opens no sound session.
[docs/sound.md](docs/sound.md) explains sound for applications.

## Licence

MIT — see [LICENSE](LICENSE).
