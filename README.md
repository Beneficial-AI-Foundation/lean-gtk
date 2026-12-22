# lean-gtk

A GUI toolkit written in Lean 4: the GTK stack rebuilt (not bound), a declarative API, and
machine-checked safety properties. Early development; see [Plan.md](Plan.md) for the design
and [progress.md](progress.md) for where the work stands.

## Building

Requires [elan](https://github.com/leanprover/elan); the toolchain is pinned in
`lean-toolchain` (Lean 4.36.0). There are no Lake dependencies.

```
lake build
lake build tests && lake exe tests
```

The commands, guards and conventions are listed in [CLAUDE.md](CLAUDE.md).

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

Run `lake exe demo-sound` on a local X11 display. Keys 1 to 8, the mouse, or Tab and
Space play the pads; **Drone** and **Tick** loop until they are pressed again; Escape stops
everything. The sounds are computed in Lean and go to your sound server. Without one
the window says why it is silent. `demo-sound --mute` opens no sound session.
[docs/sound.md](docs/sound.md) explains sound for applications.

## Licence

MIT — see [LICENSE](LICENSE).
