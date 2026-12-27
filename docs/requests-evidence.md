# What each issue of phase 23 asked for, and what shows it

One table for each issue of [requests-plan.md](requests-plan.md) §2. Names like `mac_drop_followed` are
theorems of `LeanGtk/Proofs/`, each with its statement in `LeanGtk/Spec/`. "Suite" is a suite of `lake exe tests`. `AppKit.c` and the
other programs in `Tests/Backend/` for macOS and Windows run only in the CI jobs `macos` and `windows`. They
often use a stand-in for what a person does. **By hand** means that a person still has to look; the list is
in [safety.md](safety.md#never-tried).

## #24, macOS: a file opened with the app

| Asked | Shown by |
|---|---|
| A message with the path, through the same path checks | `mac_files_opened`, `mac_files_exact`; suite `mac.files` |
| Works when the file starts the app, and when the app runs | `mac_opened_followed`; `scripts/macos-smoke.sh` runs `open -a` on a small app, closed and running |
| Several files in order, within a bound | `mac_messages_kept`, `mac_files_bounded`; the smoke test opens three at once |
| A refused path does not end the program | `mac_files_noted`; the smoke test opens a name with a line break |

## #26, the system's file dialog

| Asked | Shown by |
|---|---|
| macOS: a choice in the menu can open the panel | `menu_activation_mint`, `menu_choice`, `menu_record`, `menu_activation_trace`; `causes` in `AppKit.c`, with made events. By hand |
| The same from the shortcut | `menu_keys_shortcut`, `menu_keys_row_key`, `menu_keys_row_button`; suite `app.menuActivationKeys` |
| A filter for file types | `dialog_types_checked`, `dialog_types_packet`, `dialog_types_grant`, `win_dialog_filter`; `panel_types` in `AppKit.c`; `WinDialog.c`. By hand |
| A refused path answers `.failed` | suite `mac.transfers` |
| Linux: the dialog of the desktop | X11 only: `portal_dialog_sent`, `portal_dialog_answered`; `scripts/test-portal.sh` chooses a file through a private test portal |
| `zenity` or `kdialog` as a fallback | Not built, a known limit: no driver may start another program |

## #31, the pointer shape of a view

| Asked | Shown by |
|---|---|
| A shape for a view, the innermost one wins; a function of the position | suite `app.pointerShape`; nine statements `pointer_shape_*` |
| Found again after every frame | the case "the shape follows a new view under a resting pointer" of that suite |
| X11 | `scripts/x11-pointer.sh` reads the cursor back from the server; `x11_cursor_*` |
| Windows | `win_cursor_*`; `WinPointer.c`, up to the call that sets the cursor. By hand |
| macOS | `mac_cursor_*`; `pointer_shapes` in `AppKit.c` reads `NSCursor` back. By hand |
| Wayland | `wayland_cursor_*`; `scripts/test-wayland-driver.sh` with our own peer. Without `wp_cursor_shape_v1` nothing is sent, a known limit |

## #32, which window an event came from

| Asked | Shown by |
|---|---|
| A subscription for one window; existing programs do not change | `Sub.inWindow`; `window_subs_events`, `window_subs_plain`; suite `app.windowSubs`; `scripts/x11-windows.sh` with two real windows |

## #33, macOS: the application menu

| Asked | Shown by |
|---|---|
| Hide, Hide Others, Show All and Quit; Quit asks like the red button | `app_menu` in `AppKit.c`; the program of the issue in `scripts/macos-fixtures/Smoke.lean`. By hand |
| A message for About | `mac_about_record`; suite `mac.loop` |

## #39, a package with its own `Tests` modules

| Asked | Shown by |
|---|---|
| The example of the issue builds and runs, as a CI job | `scripts/check-consumer.sh`, in the gate and in the jobs `macos` and `windows`; it also shows the failure without the option |

## #40, an effect answered later

| Asked | Shown by |
|---|---|
| The handler says "later", the reply comes under the same id | `late_effect_issue`, `late_effect_arrival`, `late_effect_once`; suite `app.lateEffects` |
| The loop wakes without polling | `late_only_bell`, `late_waiting_no_timeout`, `late_no_lost_wake`, `mac_late_waiting`, `win_late_waiting`, `win_late_kept` |
| Part of the `Ops` records of the X11, macOS and Windows loops | `Jobs.Ops.defer` and `arrived`; suites `x11.late-loop`, `mac.loop`, `win.loop` |
| A fixed limit; unknown and repeated replies are refused; late ones after the end are dropped | `late_effect_bounded`, `late_effect_end`, `late_queue_exact`, `late_one_run` |
| Other programs behave as before, with no wake-ups while idle | `late_effect_unused`, `late_plan_unchanged`; `scripts/idle-test.sh` counts 0 frames in 5 s |
| An answer from another thread after 200 ms arrives once | X11: `scripts/x11-late-effect.sh`; macOS: `scripts/macos-fixtures/Late.lean`; Windows: `tests --win-late` |

Not on Wayland, a known limit; the issue does not need it.

## #41, macOS: full screen

| Asked | Shown by |
|---|---|
| The window follows the view in both directions | `mac_full_screen_asked`; the real change in `AppKit.c` and `Smoke.lean` |
| The program is told what the user did, and the loop does not undo it | `mac_full_screen_told`, `mac_full_screen_wish`; suite `mac.loop`. The green button by hand |
| The earlier size and place come back | `screen` in `AppKit.c` compares the frame before and after; `mac_full_screen_size` |
| A change asked for during the animation is not lost | `mac_full_screen_followed` |

## #42, macOS: files dropped on the window

| Asked | Shown by |
|---|---|
| `onFileDrop` gets the paths, with the same checks and limits | `mac_files_target`, `mac_files_exact`, `mac_files_bounded`, `mac_drop_followed`; suite `mac.files`; `drops` in `AppKit.c`, with a stand-in for the drag. By hand |
| The pointer shows whether the view takes them | `mac_files_answer`, `mac_drag_answered`. By hand |
| A refused path does not end the program | `mac_files_noted` |

## #43, macOS: input methods

| Asked | Shown by |
|---|---|
| Composition in `TextField` and `TextEditor` | `mac_input_once`, `mac_input_same_editor`, `mac_input_given`; suites `mac.ime` and `mac.loop`; `input` in `AppKit.c`, with a stand-in for the input method. By hand |
| The candidate window beside the caret | `mac_input_told`; `input` in `AppKit.c` compares the rectangle that AppKit is told. By hand |
| Return and the arrows stay with the input method | the Japanese sequence of `input` in `AppKit.c` |
| Losing the focus or closing ends the composition | the steps after "The loss of the focus" of `input` in `AppKit.c` |
| Secure fields stay without it | `mac_input_public` |
| Dead keys, the accent menu, the emoji picker | a dead key and the calls of the accent menu in `AppKit.c`; `text_replace_field`, `text_replace_editor`, `text_replace_once`, `text_replace_record`. For a key held by made events the real input context of macOS repeated the letter and brought no menu. All three by hand |

## #44, the scale of a window

| Asked | Shown by |
|---|---|
| A message at the start and at every change, for each window | `scale_report_first`, `scale_report_messages`, `scale_report_window`; suite `app.scaleReport` |
| The scale that the window is drawn with | `scale_report_view` |
| Every driver, `Headless` and `UITest` | The statements are about the runtime that the drivers share; `UITest` in the suite. A change on a live screen: `scripts/x11-scale.sh`. Between two monitors by hand |
| No new size with the old scale, or the documentation says so | `scale_resize_order`; that the first view has images for the old scale is a known limit |
| The sample at 1, 3/2 and 2 | suite `apps.pdfShell` |

## #45, the pinch

| Asked | Shown by |
|---|---|
| An event with the place, the change and the phase | `mac_magnify_record`, `mac_magnify_factor`, `mac_magnify_given`; `pinches` in `AppKit.c`, with a stand-in for the event |
| A gesture always ends or is cancelled | `magnify_paired`, `magnify_owner`, `mac_magnify_cancel` |
| What the other systems send | a known limit: only macOS sends it; on Windows it often comes as a wheel step with Control |
| `Headless` and `UITest` can send it | suite `app.magnify` |
| Bad numbers and phases do not end the program | `magnify_bounded`, `mac_magnify_phases`; `fuzz macpinch` |
| Zoom a `TiledCanvas` about the pointer | the cases "the document viewer zooms …" of suite `app.magnify`. By hand |
