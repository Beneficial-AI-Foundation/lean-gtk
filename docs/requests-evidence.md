# What each issue of phases 23 and 24 asked for, and what shows it

One table for each issue of [requests-plan.md](requests-plan.md) §2 and [requests-plan-2.md](requests-plan-2.md) §2. Names like `mac_drop_followed` are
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

## #47, X11: a program that closes during a transfer

| Asked | Shown by |
|---|---|
| An error for a request that only answers a window of another program ends that one transfer; the text can still be asked for | `x11_peer_error_survives`, `x11_peer_subject`; `scripts/x11-clipboard.sh`: 40 programs that vanish, then a real paste |
| The same in the middle of a long transfer | `scripts/x11-requestor.py` with `part`, in the same script; suite `x11.selectionPeer` |
| Errors for the program's own windows can stay terminal | `x11_peer_error_only`; suites `x11.selectionWire`, `x11.selectionPeer` |
| A drag source that closes after the drop | `scripts/x11-drop.sh`: 20 sources that vanish; suite `x11.xdndPeer` |
| How to check it: the script of the issue, several times | Run five times on 2026-12-27 after a copy in `demo-notes`: the program went on, and a second program pasted the whole note |

## #48, X11: AltGr

| Asked | Shown by |
|---|---|
| `ISO_Level3_Shift` selects columns 4 and 5, with Shift between them | `x11_keymap_level3`; suite `x11.keymap`; `scripts/x11-keys.sh`: AltGr with Q, E, 7 and Shift+Q on `de` |
| `Mode_switch` keeps columns 2 and 3 | `x11_keymap_core`, for a server without XKB, where both keys do this |
| A key without a third level is as without AltGr | `x11_keymap_plain`; the script: AltGr+Q on `us` types `q` |
| Nice to have: the third level of the second layout | `x11_xkb_keys`, `x11_xkb_keys_all`; the script: `us,de`, second layout, AltGr+Q types `@` |
| `de,ru` | The script: the first layout types `@`, the second `й` |
| A change of the layout while the program runs | Not asked. `x11_xkb_notice`, `x11_xkb_reload`; the script changes `us` to `de` and back |
| By hand, a real keyboard | By hand. Known limits are in [safety.md](safety.md#screens-windows-and-input) |

## #49, copy, cut and paste in a live text field

| Asked | Shown by |
|---|---|
| The editor does it itself, through the activation check of `Cmd.clipboardWrite` | `field_copy_gate`, `field_copy_once`, `field_cut_once`, `field_paste_private` |
| One paste is one undo step | `field_paste_once`; suite `app.fieldClipboard` |
| A paste over a limit changes nothing, and the refusal does not tell the size of the text | `field_paste_refused`, `x11_paste_silent`, `wayland_paste_checked`, `win_field_paste_read` |
| An empty selection leaves the clipboard alone | `field_copy_empty` |
| A `SecureField` never puts its text on the clipboard | `field_copy_secret`; on real clipboards: `scripts/x11-fields.sh`, `scripts/test-macos-driver.sh` (job `macos`) and `scripts/test-win.sh` (job `windows`) |
| Fields of one line and of several | Suite `app.fieldClipboard` runs both; `scripts/x11-fields.sh` too |
| All three systems | X11: `x11_paste_text`, `x11_paste_no_text`, `scripts/x11-fields.sh` with two programs. macOS, for a program that sets `Mac.Service.Config.pasteboard`: `mac_field_paste_read`, `mac_field_paste_once`, job `macos` with the real clipboard. Windows: `win_field_paste_read`, `win_field_paste_once`, job `windows`. Wayland is a known limit |
| How to check it: a `UITest` that selects a word, copies it, moves the caret and pastes | Suite `app.fieldClipboard` |
| By hand between two programs | `scripts/x11-fields.sh` does it with made key presses. By hand |
