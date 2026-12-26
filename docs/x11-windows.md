# Native X11 window checks

Run `scripts/x11-windows.sh` for the automated test. It builds `demo-counter`
and starts the two-window fixture on a private authenticated display through
`scripts/with-xvfb.sh`. The test needs Xvfb, xauth, Python 3, libX11,
xdotool and ImageMagick. The external Python peer uses libX11 to request a
WM close. The application uses the [Lean driver](safety.md).

The smoke test compares whole RGBA captures for two client areas. It checks
shared title changes, a deferred reply from the right pane, an independent
resize, full-screen strip pixels and click isolation, WM close, redeclaration of the same key, keyboard close of the
primary, continued input on the survivor and successful last-window exit. It reads the icon and the
class of both windows back from the server, also after a window was closed and opened again.
The full gate runs this alongside the ordinary Counter and RGB24 smoke tests.
Run `scripts/idle-test.sh` separately for the five-second idle check.

## Manual window manager matrix

Xvfb alone cannot exercise a window manager's policy. These are manual
checks. Record a result per row for a floating EWMH manager, a tiling
manager and XWayland. Include manager and server versions, DPI, monitor
layout and focus policy. Record a declined size or full-screen request
separately from incorrect handling of the geometry actually granted.

In a dedicated test session with the desired manager running, build
`lake build demo-counter` and start
`.lake/build/bin/demo-counter --windows-test`. Separate the panes if they
overlap. The titles show the left and right click counts and whether the
model declares the right pane. Use `xprop` on a client window to inspect
`WM_PROTOCOLS`, `WM_NORMAL_HINTS`, `_NET_WM_NAME` and `_NET_WM_STATE`.

| Exercise | Expected result | Floating | Tiling | XWayland |
| --- | --- | --- | --- | --- |
| Map at 96 DPI, then repeat at higher DPI | At 96 DPI the requested client sizes are 320×198 and 144×96. Both panes fill their granted areas. Check the right size hints at the negotiated scale. | Pending | Pending | Pending |
| Alternate pointer clicks and switch focus | Left toggles blue/green, right toggles red/purple. Both titles update. A click changes only its own counter. | Pending | Pending | Pending |
| Resize and move each pane, obscure and reveal | Right advertises limits of 100×60 to 220×160 logical pixels. Resizes and exposures repaint the addressed window. | Pending | Pending | Pending |
| Press F3 twice | Right requests full screen, then leaves it. Check actual placement and repaint after each decision. Left stays usable when visible. | Pending | Pending | Pending |
| Close right with the WM, then click left | Left keeps working and right remains absent even though the title says on. | Pending | Pending | Pending |
| Focus left and press F2 twice, waiting for off then on | Omitting then redeclaring the right key creates a fresh client with the shared count retained. Try F3 while absent to request full screen at creation. | Pending | Pending | Pending |
| Focus left, press Escape and click right | Only left closes. Right still accepts input and completes its task. | Pending | Pending | Pending |
| Close the last pane with the WM | Process exits successfully. Repeat in the opposite close order. | Pending | Pending | Pending |
