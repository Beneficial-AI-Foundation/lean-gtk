# Handover: row 6d.message (branch v89-pressed-message, worktree worker-60-frames)

Delete this file when the row is finished.

**Done.** Code, statements, proofs, tests, documents. f2367b82 is merged. `lake build LeanGtk tests Tests.App.Frames` passes
on edfabfb0. The suites `app.frames` and `event.secureAction` pass there.

**Running.** The final checks: `/tmp/claude-1000/s/091646632741/scratchpad/v81-audit-fixes/pressed/checks3.sh`, logs in
`/tmp/claude-1000/s/091646632741/scratchpad/v81-audit-fixes/checks/`. Before them `docs/launches.tsv` is written anew by
`scripts/check-launches.sh --update`: look at the diff and commit it.

**Untested until those logs say so.** The other suites, all guards, `Tests/Api`, probes, the four fuzz targets (wayland, win,
x11ext, dbus, 20000 cases each), hygiene.

**Next.** Read the logs, repair, commit, delete this file, report to the coordinator.

**Left to the coordinator.** `specs.csv` and `docs/api-additions.tsv`: six new statements (`secure_click_message`,
`secure_click_counts`, `secure_message_kept`, `secure_change_ends`, `secure_press_kept`, `scoped_secure_press_kept`), so
check-specs and check-api complain until then.

**Statements that changed.** `HeldShort` (used by `secure_hold_reachable`, `_single`, `scoped_secure_hold_reachable`,
`native_secure_hold`), `grab_ends`, `grab_heard`, `routing_grab`, `menu_keys_row_button`, `login_step_level`, `login_step_run`.

**Limit that stays.** Equal text and another message in `onGesture` or a drag: the message of now is sent (docs/safety.md, H-8).
