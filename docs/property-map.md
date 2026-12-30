# Property map

[Plan.md §4](../Plan.md#4-the-properties-what-verified-means-here) lists the properties that
lean-gtk promises. This page says, for each one, what is proved, what is only tested and what is
missing. It was made by reading the statements (task 21.3a), not only their descriptions.

## How to read it

A **statement** is a definition in `LeanGtk/Spec`. Each has a theorem of the same name in
`LeanGtk/Proofs`. To check a claim, search for the name:

```sh
grep -rn "layout_containment" LeanGtk/Spec LeanGtk/Proofs
```

The tables name the statements that carry the property. Others may cite the same ID; to see all of
them, search `LeanGtk/Spec` for the ID.

The verdicts are:

* **PROVED**: the named statements together say what the property says, about the code that runs.
* **PARTLY PROVED**: statements cover a part. The last column says which part is missing.
* **TESTED ONLY**: no statement says it. A test or a guard checks it.
* **DEFERRED**: nothing sufficient exists yet.
* **NOT APPLICABLE**: the property no longer has a meaning.

Where there was doubt, the lower verdict was taken. "Tested only" includes three rules (S-1 to S-3)
that a guard enforces for all of the code on every commit. That is more than a test, but it is not
a theorem.

`suite app.windows` names a test suite run by `lake exe tests`, and `fuzz wav` a target of
`lake exe fuzz`. "Nothing" in the last column means that this reading found no gap.
`scripts/check-property-map.py` checks that this page has every ID and that every name exists. It
cannot check that a verdict is right.

**Outside all of these**: Lean itself, the C shims (`docs/shims.md`), the code in `LeanGtk/Driver/`,
the operating system and the display and sound servers.

## Gap W: the window runtime

The X11 driver (`Driver.run`) runs every program, also one with a single window, through
`LeanGtk/App/Windows.lean`. The macOS, Wayland, embedding and headless code uses
`Runtime.stepWith`. Both use the same parts, but put them together differently, so a statement about
a **whole step** of one says nothing about the other.

Since task 21.3c there are statements about both. Those about the window runtime start with
`window_runtime_`. They are about `Windows.start`, `Windows.step` and `Windows.resume`, the
functions that the driver calls, for any number of windows. They cover the order of messages and
commands, for a step and for a whole run (`window_runtime_order`, `window_runtime_run`), the budget
(`window_runtime_budget`, `window_runtime_kept`, `window_runtime_progress`), the check of protected
commands (`window_runtime_authority`), frames (`window_runtime_frame`, `window_runtime_source`), the
plan (`window_runtime_schedule`) and the origin of each output (`window_runtime_footprint`).
`window_runtime_matches` says that a turn processes the same messages, with the same new model and
commands, as `Runtime.stepWith` does for that window.

What is left of the gap:

* **The two runtimes differ for a clock input.** If one clock input finds a delayed message
  (`Cmd.after`) and a periodic one (`Sub.every`) due, `Runtime.stepWith` delivers them by their due
  time. The window runtime delivers all delayed messages first. `suite app.windowRuntime` has the
  smallest example. So there is no statement that both give the same result for every input.
* They execute commands at different moments: the window runtime after the last message of an input,
  the other after each budget. No statement compares the frames of the two.
* The statements about scrolling, animations and transitions in a whole step (`runtime_scroll`,
  `animation_runtime_frame`, `transition_runtime_isolation` and others) and about the size of the
  stored state (`runtime_bounds`) are about `Runtime.stepWith` only.
* That nothing replaces the tree for input between two frames is stated for neither runtime.

For activation, `live_ledger_replay` reconstructs each ledger from the initialized
window history. `scoped_ledger_replay` does the same for the default restricted launch on X11, and
`restricted_runtime_run` has the order of messages, commands and answers for both restricted launches.
`handoff_has_mint` extends this result to X11 portal starts and
privileged clipboard claims. `single_receipt_history` and `single_token_history`
cover the single-window runtime and its deferred command suffix. The
embedding and single-window X11 results cover their respective outputs.
Later execution needs a separate check.

`suite app.windows`, `suite app.windowRuntime`, `suite x11.multi` and `suite x11.multiSession` test
the window runtime.

## Summary

| Verdict | Count |
|---|---:|
| PROVED | 90 |
| PARTLY PROVED | 20 |
| TESTED ONLY | 7 |
| DEFERRED | 0 |
| NOT APPLICABLE | 0 |
| **Total** | **117** |


## 4.1 S — structural integrity

| ID | Property | Verdict | Statements | Left out, or how it is tested |
|---|---|---|---|---|
| S-1 | Every definition of the verified tree is total and pure | TESTED ONLY | none | Kind C. A guard scans sources and the environment on every commit: `scripts/check-hygiene.sh`; `scripts/test-hygiene.sh` shows that it catches planted violations. No theorem. |
| S-2 | Theorems use only the three standard axioms | TESTED ONLY | none | Kind C. `scripts/check-specs.sh` and `scripts/check-hygiene.sh` read the axioms of every theorem. No theorem. |
| S-3 | No index can fail | TESTED ONLY | none | Kind C, by the scan of S-1: no accessor with `!` is allowed in the verified tree. No theorem. |
| S-4 | Recursion depth is bounded | PARTLY PROVED | `deep_tree_refused`, `reconcile_depth`, `layout_depth`, `paint_depth`, `hit_depth`, `accepted_tree_depth`, `accepted_tree_depth_hosts`, `kept_tree_depth`, `headless_windows_kept`, `hit_work_reachable`, `kept_hit_work` | `Limits.treeDepth` is checked when a view is built, laid out or painted: `suite view.basic`, `suite view.stateful`. The tree of each window has at most that depth in every state that a host reaches: X11 after every start, also the restricted ones, Wayland, Windows and macOS (`kept_tree_depth`), embedded and without a display (`accepted_tree_depth_hosts`). A test with several windows that changes the mode of the runtime between two calls is not covered. [resource-bounds.md](resource-bounds.md#every-way-to-start-a-program-7cdepthhosts) lists every start. And a view that is too deep is refused before anything descends into it. What an application calls before the check, such as `View.map`, and what walks keys, outlines and stored frames use no stack for each level (`unchecked_walks`, `mapped_view_refused`, `value_walks`, `library_loops`). Recursion in text, fonts, pictures, sound, D-Bus and the display protocols has a bound from the limits (`text_units_bounded`, `outline_levels_suffice`, `codec_rounds_suffice`, `sound_reply_rounds_suffice`, `bus_values_bounded`, `mac_wait_bounded`). `suite core.recursion` lists every function that recurses other than by a tail call, with the reason why this is bounded, and fails for a function or a module that is in no list. The loops of the drivers are checked in the same way, not proved. `suite core.stress` runs the loops over pixels, bytes, glyphs and children on a stack of 1 MiB, with 10⁷ elements where time and memory allow it. The loops that it found first, over the children of a stack, the clusters of a line and the rounds of a `for` in a view, are tail calls since task 21.9. |
| S-5 | Same input, same output, on every platform | TESTED ONLY | none | `suite golden scenes` runs in CI on Linux x86-64, macOS arm64 and Windows x86-64. On Linux arm64 CI runs no suite, only the tests of the sandbox and of the C shims. That no hash map order reaches an output is left to review. |
| S-6 | Each stage does a bounded number of steps | PARTLY PROVED | `randr_reply_work`, `fill_work_bound`, `render_work_bound`, `stroke_work_bound`, `inflate_work_bounded`, `layout_linear`, `reconcile_linear`, `reconcile_steps`, `dispatch_route`, `wav_decode_work_bounded`, `hit_work_bound`, `hit_work_reachable`, `kept_hit_work`, `tree_hit_work` | `reconcile_linear` is for views in which no block mixes children with and without a key; for the others `reconcile_steps` has a factor of two for each nested mixed block. Both count a hash table operation as one step and rely on the compiler to prepare a block once, which `suite core.stress` tests. A hit test takes at most (levels + 2) steps for each node (`hit_work_bound`). Not every protocol decoder has a step count. |
| S-7 | Surfaces, queues and caches have a size limit | PARTLY PROVED | `mac_menu_delivery_history`, `surface_new_respects_side_limit`, `surface_size_bounded`, `surface_ops_keep_size`, `event_queue`, `message_queue`, `runtime_bounds`, `tile_cache_bounds`, `layer_frame_bound`, `audio_session_is_bounded`, `pulse_client_bounded`, `multi_input_initial`, `multi_input_admission`, `multi_pending_input_bounded`, `menu_same_rows`, `menu_older_bounded`, `menu_choice_late`, `mac_menu_delivered`, `mac_menu_quiet`, `mac_ax_late`, `mac_merge_bounded`, `mac_loop_merges`, `turn_admission`, `window_backlog_bounded`, `activation_ledger_bounded`, `window_backlog_progress`, `late_queue_bounded`, `service_queue_bounded`, `native_turn_admission`, `native_turn_checked`, `native_backlog_bounded`, `native_activation_ledger_bounded`, `native_backlog_progress`, `win_messages_bounded`, `display_changes_bounded`, `display_changes_ordered`, `display_changes_progress`, `display_output_bounded`, `display_output_waits`, `frame_pixels_bounded`, `partial_write_bounded`, `partial_write_ordered`, `partial_write_stall`, `partial_write_reads`, `shared_memory_bounded`, `shared_memory_step`, `shared_memory_unanswered`, `embed_step_admission`, `embed_backlog_bounded`, `embed_backlog_progress`, `headless_admission`, `headless_backlog_bounded`, `field_pastes_bounded`, `window_lists_bounded`, `native_lists_bounded`, `windows_kept_bounded`, `field_texts_bounded`, `x11_contents_bounded`, `bus_connection_bounded`, `audio_queues_bounded`, `x11_request_bytes_bounded`, `x11_frame_pixels_bounded`, `x11_unread_bounded`, `x11_driver_input_bounded`, `last_output_final`, `kept_screen_bounded`, `program_total_bounded` | X11 counts pending expanded inputs across all windows through every successful step. What a program leaves waiting is bounded on X11, Wayland, Win32 and AppKit, and so are the queues, the output and the shared memory of X11. Embed and Headless have the same limits. The lists that a program returns, the queues of Wayland, what X11 has read and not handed on, and all turns but the one with the exit code have limits too. The sum of the counted parts is bounded for a whole program with the default limits (`program_total_bounded`). That number is far above any real use and says nothing about the size of the process. Not in the sum: the parts in the table "Rows without a bound or without a statement" of [resource-bounds.md](resource-bounds.md), and what the program itself allocates. `runtime_bounds` is about `Runtime.stepWith` (Gap W). |

## 4.2 G — geometry and numbers

| ID | Property | Verdict | Statements | Left out, or how it is tested |
|---|---|---|---|---|
| G-1 | Rectangles and regions obey set algebra | PROVED | `rect_inter_contains`, `rect_inter_comm`, `rect_inter_assoc`, `rect_inter_idempotent`, `rect_subset_union`, `rect_empty_normal_form`, `region_union_contains`, `region_inter_contains`, `region_diff_contains` | Nothing. |
| G-2 | Affine maps compose and invert exactly | PROVED | `aff_apply_comp`, `aff_comp_assoc`, `aff_id_comp`, `aff_comp_id`, `aff_inv_apply_apply`, `aff_apply_inv_apply` | Nothing. |
| G-3 | Snapping to pixels is monotone and leaves no gap or overlap | PROVED | `snap_monotone`, `snap_shift_whole_pixels`, `snap_adjacent_no_gap`, `snap_adjacent_no_overlap` | Nothing. |
| G-4 | Lengths are exact, device conversion errs by at most ½ subpixel, no overflow | PARTLY PROVED | `len_add_exact`, `len_sub_exact`, `len_neg_exact`, `len_mul_int_exact`, `len_round_trip`, `device_conversion_error_le_half_subpixel`, `fast_int_row_range`, `fast_int_sample_range`, `fast_int_coord_range` | Overflow has range statements for row offsets, sampling and coordinates only. Other fast paths are covered only by an equation with their reference (P-1). |
| G-5 | A flattened curve stays within the tolerance | PARTLY PROVED | `flatten_within_tol`, `flatten_within_cap`, `flatten_size_bound`, `flatten_seg_count`, `flatten_vertex_rounding` | A curve that needs more than 512 chords is not within the tolerance. For it `flatten_within_cap` gives the exact number of chords and the larger error bound. With the default limits this starts when a second difference of the control points is above about 35 000 pixels. Rounding a vertex adds up to ½ subpixel. |

## 4.3 R — rendering

| ID | Property | Verdict | Statements | Left out, or how it is tested |
|---|---|---|---|---|
| R-0 | The renderer computes what the drawing means | PROVED | `render_eq_denote` | Nothing. |
| R-1 | No pixel outside the clip changes | PROVED | `render_outside_clip`, `paint_raster` | Nothing. |
| R-2 | A drawing changes nothing outside its bounds | PROVED | `bounds_sound` | Nothing. |
| R-3 | Culling does not change the picture | PROVED | `render_cull` | Nothing. |
| R-4 | Repainting the damaged part gives the whole new frame | PROVED | `damage_sound`, `frame_equation`, `incremental_frame_present`, `layer_frame_present`, `scroll_frame_present`, `mac_present_same` | That each backend sends these frames is B-8. |
| R-5 | Covered drawings may be skipped | PROVED | `opaque_region`, `occlusion_select`, `occlusion_render` | Nothing. |
| R-6 | Blending is the correctly rounded formula | PROVED | `over8_correctly_rounded`, `over8_preserves_premultiplied`, `over8_transparent_source`, `over8_opaque_source`, `opacity_group_layer` | Nothing. |
| R-7 | Anti-aliased coverage is the exact area, rounded | PROVED | `fill_eq_coverage_spec`, `coverage_in_range`, `coverage_rect_exact`, `coverage_translate`, `coverage_disjoint_areas_add`, `path_outline_closed`, `path_areas_add` | "Exact" refers to the flattened outline (G-5) on the sample lines, with crossings rounded to a subpixel. The areas of two shapes add up exactly; the sum of their rounded bytes may differ from the byte of the union by 1. |
| R-8 | Image scaling reads the right pixels and stays between them | PROVED | `scale_nearest_samples_source`, `letterbox_maps_to_source_or_border`, `bilinear_weights_sum`, `bilinear_within_taps`, `resampling_respects_side_limit` | Nothing. |
| R-9 | Text stays in its ink bounds; a cached glyph equals a fresh one | PROVED | `text_ink_bounds`, `glyph_cache_lookup`, `glyph_cache_get`, `atlas_cache_get`, `atlas_render` | The glyph caches are proved but no widget uses them (P-3). |
| R-10 | Pixels reach the server format unchanged | PROVED | `surface_row_server_round_trip`, `surface_rect_bytes_exact`, `transfer_fast`, `packed_transfer` | Opaque pixels, as the property says. |
| R-11 | A box shadow is three box filters | PROVED | `blur_eq_three_box_filters`, `blur_values_in_range`, `blur_zero_outside_grown_bounds` | Nothing. |

## 4.4 T — text

| ID | Property | Verdict | Statements | Left out, or how it is tested |
|---|---|---|---|---|
| T-1 | Decoding text bytes is total and follows WHATWG | PROVED | `utf8_preservation`, `utf8_replacement` | Nothing. Examples: `suite Unicode.Utf8`. |
| T-2 | Grapheme clusters partition the text | PROVED | `grapheme_partition`, `fast_grapheme_clusters` | The Unicode file is a test: `suite Unicode.GraphemeConformance`. |
| T-3 | Editing never splits a character; undo and redo are exact | PROVED | `editor_invariants`, `editing_boundaries`, `editing_history`, `editor_undo`, `editor_coalescing`, `editor_input_history`, `text_replace_field`, `text_replace_editor`, `field_paste_once`, `field_paste_refused` | Nothing. |
| T-4 | Lines partition the paragraph and take the longest fit | PROVED | `line_break_partition`, `line_break_valid`, `line_break_longest` | The Unicode file is a test: `suite Unicode.LineBreakConformance`. |
| T-5 | A hostile font gives an error or a valid outline | PARTLY PROVED | `font_directory_bounds`, `font_table_bounds`, `font_tables_bounds`, `font_tables_glyphs`, `font_cmap_glyphs`, `font_cmap_bounds`, `font_kerning_glyphs`, `font_kerning_offsets`, `font_metric_count`, `font_name_bounds`, `glyph_record_valid`, `glyph_slice_bounds`, `outline_bounds`, `outline_visit` | No statement for ligature and mark tables (`LeanGtk/Text/Font/Gsub.lean`, `LeanGtk/Text/Font/GposMarks.lean`). The normal text path does not read them. |
| T-6 | Each character is in exactly one cluster; carets round-trip | PROVED | `shaping_partition`, `caret_roundtrip`, `advanced_shaping` | `advanced_shaping` is about `Shape2`, which no widget uses. |
| T-7 | Measured width is painted width | PROVED | `paragraph_advance`, `text_paint_advance`, `text_ink_bounds` | Nothing. |
| T-8 | Bidirectional reordering is a permutation | PROVED | `bidi_reordering` | The Unicode files are a test: `suite unicode.bidiConformance`. |
| T-9 | A truncated line is a prefix, an ellipsis, and fits | PROVED | `truncation_fit`, `truncation_text` | No built-in widget truncates; the function is for apps. |

## 4.5 L — layout

| ID | Property | Verdict | Statements | Left out, or how it is tested |
|---|---|---|---|---|
| L-1 | Sizes obey their constraints | PROVED | `layout_size` | Nothing. |
| L-2 | Children stay in their parent, or the overflow is reported | PROVED | `layout_containment`, `paint_containment`, `paint_raster`, `paint_ancestor`, `snapping_inside` | Nothing. |
| L-3 | Siblings do not overlap and have the asked spacing | PROVED | `stack_order`, `stack_spacing`, `grid_disjoint`, `grid_gaps` | `ForEach` is one child, so `VStack` puts no space between its rows. |
| L-4 | No space is lost in a stack | PROVED | `distribution_fit`, `distribution_children`, `distribution_remainder`, `stack_grants`, `stack_fill` | Nothing. |
| L-5 | Cached layout equals fresh layout | PROVED | `layout_cache`, `layoutCache_hit`, `layoutCache_access`, `relayout_full`, `relayout_invalidation`, `layoutSession_resize` | The incremental session (`layoutSession_resize`) is not used by the drivers. |
| L-6 | One layout call for each node | PROVED | `layout_linear` | Nothing. |
| L-7 | Right-to-left layout is the mirror image | PROVED | `mirror_layout`, `mirror_geometry`, `mirror_native_stack` | Nothing. |
| L-8 | Layout laws hold at every text scale; labels are not cut at natural size | PARTLY PROVED | `control_natural`, `control_presentation`, `text_layout`, `text_natural`, `layout_size`, `layout_containment`, `stack_spacing` | `control_natural` covers buttons and text fields only. |
| L-9 | Controls are at least 24×24 | PARTLY PROVED | `control_targets`, `target_layout`, `target_incompatible`, `target_audit` | `control_targets` covers buttons and text fields, when the parent has room. Other controls: `suite widgets.controlLayout`. |
| L-10 | Scroll offset and thumb stay in range | PROVED | `scroll_offset`, `scroll_thumb`, `scroll_mono`, `physics_offset`, `physics_thumb`, `animated_scroll` | `runtime_scroll` says it again for a whole step (Gap W). |
| L-11 | Insets are not negative | PROVED | `frame_insets`, `frame_placement` | Nothing. |
| L-12 | Grid spans are exact and disjoint | PROVED | `grid_budget`, `grid_span`, `grid_disjoint` | Nothing. |
| L-13 | Snapping keeps containment and order | PROVED | `snapping_tree`, `snapping_inside`, `snapping_siblings`, `snapping_spacing` | Nothing. |
| L-14 | A custom layout is lawful or clamped | PROVED | `layout_custom` | Nothing. |

## 4.6 H — input, hit testing, focus, gestures

| ID | Property | Verdict | Statements | Left out, or how it is tested |
|---|---|---|---|---|
| H-1 | What you see is what you click | PARTLY PROVED | `hit_geometry`, `hit_topmost`, `place_inside`, `animated_hit`, `layer_hits`, `runtime_scroll`, `window_runtime_frame`, `pointer_shape_source`, `pointer_shape_innermost`, `pointer_shape_arrow`, `pointer_shape_passive`, `pointer_shape_fast`, `magnify_choice`, `magnify_passive`, `x11_cursor_last`, `win_cursor_followed`, `wayland_cursor_request`, `wayland_cursor_last`, `mac_cursor_followed`, `route_last_publication`, `route_last_publication_hosts`, `fresh_hit_presented`, `fresh_press_presented`, `grab_trace`, `native_publication`, `native_fresh_hit`, `scoped_last_publication` | Over every whole run a new hit is tested against the view that was published last, on X11, Wayland, macOS and Windows. A held button keeps its events. No display system says when the user sees that view, so the picture on the screen can be older (docs/publications.md §8). |
| H-2 | Events travel down, then up, once per handler | PROVED | `dispatch_route`, `window_subs_events`, `window_subs_installed`, `scale_resize_window` | Nothing. |
| H-3 | Any raw event stream becomes a well-formed one | PROVED | `event_alternation`, `event_validation`, `event_reset`, `coalescing_valid`, `latency_stream`, `magnify_paired`, `magnify_bounded`, `magnify_owner`, `mac_magnify_phases`, `mac_magnify_factor`, `mac_magnify_cancel`, `mac_magnify_given`, `mac_loop_merges` | Nothing. |
| H-4 | Every press gets one release or cancel | PROVED | `dispatch_grab`, `dispatch_pairing`, `dispatch_repair`, `dispatch_pointer`, `routing_present`, `routing_grab`, `control_pressed_while_held`, `control_press_ends`, `pointer_shape_source`, `pointer_shape_grab`, `pointer_shape_fresh`, `magnify_owner`, `magnify_alone` | The statements are about the flags that the painter reads. That a new frame is asked for when they change is in the code (`Runtime.publish`), not in a statement. |
| H-5 | One focus, no keyboard trap | PROVED | `focus_ownership`, `focus_repair`, `focus_cycle`, `modal_focus`, `modal_present`, `routing_present`, `pointer_shape_source`, `pointer_shape_arrow`, `magnify_choice` | Nothing. |
| H-6 | Gestures end, and at most one wins | PROVED | `gesture_completion`, `gesture_exclusive`, `press_terminal`, `press_timing`, `press_excursion`, `drag_displacement`, `dispatch_tap_bounds` | `LongPress`, `DoubleTap` and `Magnify` of Plan.md §5.6 do not exist as view modifiers. |
| H-7 | One consumer for each key | PROVED | `shortcut_resolution`, `shortcut_consumer`, `shortcut_conflicts`, `menu_consumer`, `field_keys_same`, `menu_same_rows`, `menu_choice_late` | Nothing. |
| H-8 | A secure button works only after it was visible long enough | PARTLY PROVED | `secure_press`, `secure_replacement`, `alert_secure`, `host_native`, `latency_exact`, `press_made`, `press_made_reachable`, `native_press_made`, `wayland_made`, `win_made`, `mac_made`, `press_prompt`, `gate_from_presentations`, `gate_from_presentations_hosts`, `secure_press_reachable`, `secure_press_exact`, `secure_release_reachable`, `scoped_secure_press_reachable`, `native_gate`, `native_secure_press`, `mac_merge_restarts`, `secure_hold_reachable`, `scoped_secure_hold_reachable`, `native_secure_hold`, `secure_click_message`, `secure_click_counts`, `secure_stamps_short`, `native_stamps_short`, `secure_message_kept`, `secure_change_ends`, `secure_press_kept`, `scoped_secure_press_kept`, `secure_unpainted`, `screen_composed` | Over every whole run the rest is that of the views that were published, and a press that waited in a busy program counts from when it was made. The rest counts from the publication, not from when the user saw the button: no display system says that. The first stamped event of a run, and a wait that all events of 10 seconds shared, cannot be judged (docs/publications.md §4). An embedding host has its own duties (docs/embedding.md). |
| H-9 | Coalescing keeps the last position and all presses | PROVED | `coalescing_order`, `coalescing_position`, `coalescing_valid`, `coalescing_exact`, `latency_loop_exact`, `latency_loop_pointer`, `magnify_kept`, `mac_merge_moves`, `mac_merge_scroll`, `mac_merge_pinch`, `mac_merge_order`, `mac_merge_bounded`, `mac_loop_merges`, `mac_loop_ahead`, `mac_loop_unmerged` | Nothing. |
| H-10 | Text input commits once | PROVED | `text_input_commit`, `text_input_cancel`, `editor_input_commit`, `editor_input_cancel`, `win_input_whole`, `win_input_same_editor`, `win_input_public`, `mac_input_same_editor`, `mac_input_public`, `mac_input_once`, `mac_input_told`, `mac_input_taken`, `mac_input_given`, `text_replace_field`, `text_replace_editor`, `text_replace_once`, `text_replace_record`, `field_copy_empty`, `field_copy_once`, `field_cut_once`, `field_keys_same`, `field_paste_asks`, `field_paste_held`, `field_paste_private`, `field_paste_once`, `field_paste_refused`, `field_paste_stale`, `x11_paste_text`, `x11_paste_no_text`, `mac_field_paste_read`, `mac_field_paste_once`, `win_field_paste_read`, `win_field_paste_once`, `embed_field_paste_asks`, `embed_field_paste_reply`, `editor_kept`, `scoped_editor_kept`, `editor_renewed`, `scoped_editor_renewed`, `single_line_text`, `single_line_editor`, `scoped_line_editor`, `single_line_seated`, `scoped_line_seated` | Nothing. |

## 4.7 V — views, state, runtime

| ID | Property | Verdict | Statements | Left out, or how it is tested |
|---|---|---|---|---|
| V-1 | The retained tree has the shape of the view | PROVED | `reconcile_view` | Nothing. |
| V-2 | State and lifetime follow identity | PROVED | `reconcile_keep`, `reconcile_replace`, `local_state_preserved`, `lifecycle_events`, `lifecycle_alternates`, `lifecycle_tasks`, `host_tasks` | Nothing. The window runtime calls the same functions. |
| V-3 | Keyed rows keep their state | PROVED | `keyed_keep`, `keyed_duplicate` | Nothing. |
| V-4 | Bindings are lawful lenses | PROVED | `binding_laws`, `binding_composition`, `binding_checked` | Nothing. |
| V-5 | A frame shows one model value | PROVED | `snapshot_frame`, `snapshot_updates`, `runtime_snapshot`, `animation_runtime_frame`, `window_runtime_frame`, `window_runtime_source`, `restricted_runtime_source`, `window_runtime_order`, `scale_report_view`, `scale_report_messages`, `pointer_shape_fresh`, `pointer_shape_once`, `x11_cursor_loop`, `wayland_cursor_loop`, `scale_resize_messages`, `scale_resize_order`, `scale_resize_failed` | In the window runtime, a frame drawn while the application ends may show an earlier model value. |
| V-6 | Memoised views equal rebuilt ones | PROVED | `memo_sound`, `incremental_reconcile_memo` | Nothing. |
| V-7 | A node reads the nearest environment value | PROVED | `environment_nearest`, `environment_modifier` | Nothing. |
| V-8 | Mapping messages is functorial | PROVED | `view_map` | Nothing. |
| V-9 | Bounded messages for each step, none lost; an idle app rests | PARTLY PROVED | `runtime_budget`, `runtime_schedule`, `runtime_progress`, `scheduler_idle`, `host_idle`, `message_queue`, `message_drain`, `vsync_loop_idle`, `window_runtime_budget`, `window_runtime_kept`, `window_runtime_progress`, `window_runtime_schedule`, `x11_cursor_change`, `x11_cursor_silent`, `wayland_cursor_once`, `wayland_cursor_absent`, `wayland_key_repeat_wakes`, `wayland_repeat_waits` | A hidden Wayland window with an animation keeps drawing. Tests: `suite app.windows`, `scripts/idle-test.sh`. |
| V-10 | Commands go out exactly once and in order | PROVED | `runtime_order`, `commands_batch`, `commands_channels`, `tasks_distinct`, `tasks_cancellation`, `refusals_and_failures`, `window_runtime_order`, `window_runtime_run`, `restricted_runtime_run`, `window_subs_plain`, `scale_report_once`, `scale_report_plain`, `pointer_shape_once`, `pointer_shape_plain`, `magnify_silent`, `win_cursor_once`, `scale_resize_messages`, `scale_resize_window`, `scale_resize_failed`, `scale_resize_plain`, `mac_cursor_once`, `mac_cursor_unnamed` | A refused command does not end a native loop: stated for one step (`x11_refusals_harmless`, `wayland_refusals_harmless`, `mac_refusals_harmless`, `win_refusals_harmless`), not for a whole run. `suite backend.refusal`. |
| V-11 | A lazy list paints like the full list | PROVED | `lazy_pixels`, `lazyWork_draw`, `lazyWork_bound` | Rows of fixed height, as the property says. |

## 4.8 A — animation

| ID | Property | Verdict | Statements | Left out, or how it is tested |
|---|---|---|---|---|
| A-1 | Interpolation and curves stay in range | PROVED | `lerp_range`, `curve_range` | Nothing. |
| A-2 | Every animation ends at its target | PROVED | `timeline_endpoints`, `spring_deadline`, `physics_motion`, `track_sample` | Nothing. |
| A-3 | Changing the target makes no jump | PROVED | `timeline_retarget`, `spring_retarget`, `track_retarget` | Nothing. |
| A-4 | Animation time never runs back | PROVED | `animation_advance`, `animation_trace`, `scheduler_clock`, `vsync_loop_time` | Nothing. |
| A-5 | A frame is asked for only when needed | PARTLY PROVED | `runtime_schedule`, `scheduler_frame`, `animation_runtime_plan`, `animation_demand`, `track_demand`, `physics_demand`, `vsync_loop_progress`, `window_runtime_schedule`, `win_wait_exact`, `win_late_plan_unchanged`, `win_late_only_asked`, `win_late_waiting`, `mac_late_plan_unchanged`, `mac_late_only_asked`, `mac_late_waiting` | A hidden Wayland window asks for frames that nobody sees. |
| A-6 | `withAnimation` animates only what changed | PROVED | `transaction_channels`, `transaction_scope`, `track_updates`, `window_tracks` | `animation_runtime_tracks` and `animation_runtime_pending` say it for a whole step (Gap W). |
| A-7 | Animated frames obey the same laws | PROVED | `animated_layout`, `animated_paint`, `animated_hit`, `animated_scroll`, `track_sample` | For every sample of a tree. That the runtime shows such a sample: `animation_runtime_frame` (Gap W). |
| A-8 | A leaving node cannot be hit, and goes away | PROVED | `transition_isolation`, `transition_deadline`, `transition_commit` | For a whole step: `transition_runtime_isolation` (Gap W). |

## 4.9 X — accessibility

| ID | Property | Verdict | Statements | Left out, or how it is tested |
|---|---|---|---|---|
| X-1 | The accessibility tree is derived from the shown tree | PROVED | `accessibility_order`, `accessibility_actions`, `incremental_accessibility`, `incrementalA11y_update`, `win_uia_asked`, `win_uia_fresh` | The code that sends it to AT-SPI, AppKit and UI Automation has tests only: `suite atspi.bridge`, `suite mac.ax`, `scripts/test-win.sh`. |
| X-2 | Every control has a name | PROVED | `control_names` | The name can be a general one such as "Button". |
| X-3 | Accessible bounds are the shown frame | PROVED | `accessibility_geometry` | Nothing. |
| X-4 | Accessible state is the painted state | PROVED | `accessibility_state`, `accessibility_actions` | Nothing. |
| X-5 | Built-in themes have enough contrast | PROVED | `wcag_channels`, `wcag_luminance`, `theme_contrast` | Decided for the declared colour pairs (kind D). An app's own colours are outside. |
| X-6 | A password field shows only a length | PROVED | `secret_fields`, `secret_values`, `secret_copy`, `field_copy_secret`, `single_line_password`, `scoped_line_password`, `x11_paste_silent`, `login_public_step`, `login_public_trace`, `login_logout_forgets`, `login_signOut_forgets`, `editor_kept`, `editor_renewed`, `scoped_editor_renewed`, `presentation_withdrawn` | Nothing for the field. For a whole sign-in program (docs/login-observer.md) two runs that differ in the characters alone are proved to look the same on X11, in the ordinary launch and the one that allows kinds of requests. The default restricted launch, Wayland and a host with one window are not covered by that, and freed memory is not overwritten. |
| X-7 | Reduced motion makes every animation instant | PROVED | `reduce_descriptor`, `reduce_schedules`, `reduce_inflight`, `track_updates`, `win_appearance_exact` | Nothing. |
| X-8 | Pointer, keyboard and assistive tools do the same | PROVED | `control_activation`, `control_steps`, `control_samples`, `control_edit`, `win_uia_actions` | `control_samples` is about the role slider, which the scroll bar also has. |

## 4.10 B — display protocols and backends

| ID | Property | Verdict | Statements | Left out, or how it is tested |
|---|---|---|---|---|
| B-1 | Decoders are total and never read too far | PARTLY PROVED | `randr_reply_work`, `randr_monitor_reachable`, `randr_wire_agreement`, `randr_stream_framing`, `randr_session_reply`, `randr_negotiation`, `randr_monitor_ticket`, `randr_monitor_installation`, `randr_monitor_invalidation`, `randr_monitor_initial`, `randr_ticket_consistency`, `randr_poll_consistency`, `randr_read_consistency`, `randr_backend_reply`, `randr_reply_consumed`, `randr_monitor_fields`, `xsettings_property_consumed`, `x11_inspect`, `x11_reply`, `x11_error`, `x11_event`, `x11_setup_decode`, `x11_authority`, `x11_present_ext_replies`, `x11_shm_replies`, `wayland_frame_progress`, `wayland_codec_progress`, `dbus_message_progress`, `dbus_value_progress`, `mac_event_progress`, `win_event_progress`, `win_utf16_roundtrip`, `win_utf16_bounded`, `win_keys_joined`, `mac_about_record`, `mac_files_notice`, `mac_files_bounded`, `mac_input_decode`, `portal_dialog_decode`, `mac_magnify_record`, `mac_magnify_phases`, `text_replace_record`, `x11_xkbmap_bounds`, `x11_xkbmap_counts`, `x11_xkbmap_exact`, `x11_xkbmap_symbol`, `x11_xkb_reply`, `x11_xkb_events`, `x11_xkb_event_parts`, `x11_xkb_keys_refused`, `xsettings_session_answer`, `xsettings_published`, `wayland_keymap_checked`, `wayland_keymap_framed`, `seat_event_checked`, `seat_stream_read`, `seat_stream_refused`, `ibus_text_bounded`, `ibus_signal_checked`, `ibus_reply_checked`, `mac_pasteboard_bounded`, `mac_service_records`, `mac_ax_request_checked` | The readers that this column named as open have statements now: XSETTINGS with its owner, the Wayland key map and seat, IBus, and the AppKit pasteboard, service and accessibility records. It stays partly proved: that each decoder takes at least one unit on success and allocates at most `Limits.displayReply` was not confirmed for every one of them. Tests: `fuzz x11ext`, `fuzz wayland`, `fuzz desktop`, `fuzz macwire`. |
| B-2 | Requests are well formed | PROVED | `x11_request_roundtrip`, `x11_request_fields`, `x11_request_payload`, `x11_windows_roundtrip`, `x11_graphics_roundtrip`, `x11_put_image`, `x11_shm_requests`, `x11_present_ext_requests`, `x11_randr_requests`, `x11_setup_request`, `wayland_codec_roundtrip`, `dbus_message_roundtrip`, `portal_dialog_call`, `wayland_cursor_value`, `x11_xkb_requests`, `x11_xkb_request_bytes` | Nothing. |
| B-3 | Each reply belongs to its request | PROVED | `randr_monitor_reachable`, `randr_session_reply`, `randr_negotiation`, `randr_monitor_ticket`, `randr_monitor_installation`, `randr_monitor_invalidation`, `randr_monitor_initial`, `randr_ticket_consistency`, `randr_poll_consistency`, `randr_read_consistency`, `randr_backend_reply`, `x11_sequence_issue`, `x11_sequence_response`, `x11_client_read`, `x11_client_write`, `x11_peer_error_survives`, `x11_peer_error_only`, `x11_peer_subject`, `dbus_client_replies`, `x11_cursor_refused`, `x11_cursor_loop`, `x11_xkb_apart`, `x11_xkb_off`, `x11_xkb_refused`, `x11_xkb_notice`, `x11_xkb_keys_request` | X11 and D-Bus. Wayland has no numbered replies. |
| B-4 | Resource ids are distinct and not reused early | PROVED | `x11_ids_create`, `x11_ids_live`, `x11_ids_held`, `x11_client_lifetime`, `wayland_registry_ids`, `wayland_registry_retirement`, `x11_cursor_once`, `x11_cursor_last`, `x11_cursor_freed`, `wayland_cursor_closed`, `wayland_cursor_enter`, `wayland_cursor_absent` | Nothing. |
| B-5 | A destroyed resource is not used | PROVED | `x11_ids_destroy`, `x11_ids_revoked`, `x11_client_lifetime`, `x11_resources_lifetime`, `wayland_registry_retirement`, `x11_cursor_freed`, `wayland_cursor_request` | Nothing. Also tested for pointer shapes on Wayland: `fuzz wayland`. |
| B-6 | Events are checked before use | PARTLY PROVED | `x11_events`, `x11_events_reject`, `x11_present_ext_events`, `mac_event_progress`, `win_event_progress`, `event_validation`, `mac_about_record`, `mac_files_noted`, `mac_opened_followed`, `x11_cursor_refused`, `wayland_cursor_enter`, `wayland_cursor_loop`, `mac_input_taken`, `mac_magnify_record`, `mac_magnify_only`, `x11_keymap_core`, `x11_keymap_level3`, `x11_keymap_plain`, `x11_xkb_apart`, `x11_xkb_off`, `x11_xkb_refused`, `x11_xkb_notice`, `x11_xkb_reload`, `x11_xkb_keys`, `x11_xkb_keys_all`, `x11_xkb_keys_refused`, `x11_xkb_keys_table`, `wayland_key_repeat_exact`, `wayland_key_repeat_interval`, `wayland_repeat_held`, `wayland_repeat_quiet`, `seat_event_checked`, `seat_event_delivered`, `seat_state_checked`, `ibus_signal_origin`, `ibus_adapter_checked`, `ibus_text_delivery`, `win_event_stamp`, `mac_event_stamp`, `mac_record_delivered` | X11, Wayland, AppKit, Win32 and IBus. It stays partly proved: that sizes and coordinates are clamped to `Limits` and strings checked was not confirmed for every kind of event. All input still goes through H-3. |
| B-7 | Clipboard transfers are finite and bounded | PARTLY PROVED | `wayland_loop_history`, `wayland_loop_read`, `wayland_loop_paste`, `wayland_loop_write`, `wayland_loop_progress`, `wayland_loop_cleanup`, `selection_offer`, `selection_send`, `selection_receive`, `win_clipboard_roundtrip`, `win_clipboard_bounded`, `x11_paste_text`, `x11_paste_no_text`, `wayland_offers_bounded`, `wayland_copy_requests`, `wayland_send_answered`, `wayland_read_type`, `wayland_transfer_bounded`, `wayland_transfer_ends`, `wayland_sink_prefix`, `wayland_copy_gate`, `wayland_paste_checked`, `wayland_paste_ticket`, `wayland_peer_harmless`, `wayland_descriptor_once`, `mac_pasteboard_bounded`, `mac_pasteboard_caller`, `mac_transfer_time` | X11, Win32, Wayland and the macOS pasteboard. On macOS the time of a transfer is bounded only if the system answers within a fixed time (`mac_transfer_time`). |
| B-8 | What is sent is what was drawn | PROVED | `x11_present`, `x11_present_damage`, `x11_shm_loop_frame`, `wayland_pool_contents`, `wayland_backlog_sent`, `mac_present_contents`, `win_rows_rebuild`, `win_frame_first`, `mac_present_due`, `mac_present_same` | Up to the C shims, which copy the pixels. |
| B-9 | All backends show the same frames | TESTED ONLY | none, `mac_cursor_followed`, `mac_cursor_once`, `mac_cursor_unnamed`, `mac_cursor_shown`, `mac_cursor_driven`, `mac_cursor_harmless`, `mac_cursor_numbers`, `mac_magnify_given` | No statement compares two backends. For AppKit: `mac_settings_followed` (title, size bounds) and, for full screen, `mac_full_screen_asked`, `mac_full_screen_wish`, `mac_full_screen_followed`, `mac_full_screen_told`, `mac_full_screen_size`, `mac_full_screen_record`; for input methods, `mac_input_told`, `mac_input_given`. For Win32: `win_frame_first`, `win_end_shown`, `win_closes_once`, `win_settings_followed` (title, size bounds, full screen), `win_cursor_driven`, `win_cursor_harmless`, `win_cursor_numbers` (mouse pointer), `win_appearance_first`, `suite win.loop`. `suite backend.conformance` runs one program and one script on simulated displays, the Win32 path included. Real ones: `scripts/x11-smoke.sh`, `scripts/wayland-smoke.sh`, `scripts/macos-smoke.sh`, `scripts/win-smoke.sh`. |

## 4.11 C — capabilities and information flow

| ID | Property | Verdict | Statements | Left out, or how it is tested |
|---|---|---|---|---|
| C-0 | The toolkit has no effect outside a fixed list | PARTLY PROVED | `single_initial_history`, `single_retry_history`, `headless_write_history`, `wayland_loop_write`, `wayland_privileged_history`, `wayland_offer_history`, `wayland_source_history`, `win_transfer_history`, `mac_transfer_history`, `win_transfer_execution`, `mac_transfer_execution`, `mac_panel_history`, `mac_transfer_controls`, `single_receipt_history`, `embedded_handoff_history`, `single_x11_handoff_history`, `handoff_has_mint`, `portal_handoff_coverage`, `clipboard_handoff_prefix`, `restricted_drop_denied`, `xdnd_maintenance_packet`, `passive_drop_receive`, `profile_paste_input`, `profile_paste_completion`, `profile_clipboard_callback`, `launch_handoff_allowed`, `launch_drop_denied`, `hello_launch_no_clipboard`, `hello_no_clipboard`, `hello_startup_witness`, `profile_handoff_allowed`, `selection_observation`, `x11_profile_step_allowed`, `x11_profile_prefix_allowed`, `profile_start_allowed`, `x11_profile_start_allowed`, `profile_resume_allowed`, `profile_cancellations`, `restricted_queue_order`, `host_footprint`, `host_authority`, `display_footprint`, `multi_display_footprint`, `window_runtime_footprint`, `embedded_footprint`, `embedded_effects`, `embed_field_paste_asks`, `embed_field_paste_reply` | `display_footprint` and the first part of `multi_display_footprint` only list the fields of a record. They hold for any value of it. Where the outputs come from is said by `host_footprint`, `host_authority` and `window_runtime_footprint`. The rest is a scan: `scripts/check-hygiene.sh`. The drivers offer more than the plan lists. |
| C-1 | Clipboard, links, dialogs and drags need a real user action | PARTLY PROVED | `single_initial_history`, `single_retry_history`, `headless_write_history`, `headless_exhaustion_history`, `wayland_loop_history`, `wayland_loop_read`, `wayland_loop_paste`, `wayland_loop_write`, `wayland_loop_progress`, `wayland_loop_cleanup`, `serialized_paste_input`, `wayland_privileged_history`, `wayland_offer_history`, `wayland_source_history`, `wayland_paste_history`, `mac_menu_activation_history`, `mac_menu_admission`, `mac_menu_delivery_history`, `win_transfer_history`, `mac_transfer_history`, `win_transfer_execution`, `mac_transfer_execution`, `mac_panel_history`, `mac_transfer_controls`, `single_token_history`, `single_key_witness`, `single_receipt_history`, `embedded_handoff_history`, `single_x11_handoff_history`, `handoff_has_mint`, `x11_claim_write_history`, `x11_claim_refusal_history`, `x11_claim_slot_history`, `scoped_claim_write_history`, `scoped_claim_refusal_history`, `scoped_claim_slot_history`, `x11_claims_marked`, `native_paste_key`, `wayland_paste_key`, `win_paste_key`, `mac_paste_key`, `native_paste_answers`, `scoped_handoff_has_mint`, `portal_write_history`, `portal_write_refused`, `portal_write_permitted`, `wayland_selection_write`, `wayland_selection_bytes`, `wayland_selection_denied`, `wayland_selection_permitted`, `wayland_claims_marked`, `portal_handoff_coverage`, `clipboard_handoff_prefix`, `live_ledger_replay`, `scoped_ledger_replay`, `scoped_serial_unique`, `scoped_host_ledgers`, `scoped_history_prefix`, `scoped_mint_scope`, `serial_unique_across_windows`, `window_history_prefix`, `window_mint_scope`, `window_history_projection`, `window_host_ledgers`, `window_host_counterexample`, `activation_mint`, `activation_gate`, `activation_trace`, `commands_authority`, `host_authority`, `selection_write`, `win_clipboard_asked`, `win_dialog_asked`, `dialog_types_checked`, `portal_source`, `portal_first_byte`, `refusals_and_failures`, `window_runtime_authority`, `menu_activation_mint`, `menu_choice`, `menu_record`, `menu_activation_trace`, `magnify_alone`, `menu_keys_shortcut`, `menu_keys_row_key`, `menu_keys_row_button`, `menu_keys_plain`, `menu_keys_table`, `win_dialog_typed`, `portal_dialog_sent`, `portal_dialog_permit`, `field_copy_gate`, `field_paste_private`, `mac_field_paste_read`, `mac_field_paste_once`, `win_field_paste_read`, `win_field_paste_once`, `menu_choice_late`, `mac_menu_delivered`, `auth_reply_once`, `auth_owner_live`, `auth_press_once`, `auth_adapter_evidence` | On X11 and Wayland the first byte of a protected request leaves only with an approval that is valid at that write and traces to a validated mint in the same window generation. A prompt for authentication needs a press of its own, and one press gives one prompt. The writers of the sockets are `IO` code and are reviewed. Windows and macOS protected callbacks carry checked deadlines; the native call after them is C. A write that expires inside the macOS shim is tested only: `suite mac.transfers`. |
| C-2 | The built-in commands are a closed list | PROVED | `hello_no_commands`, `commands_closed`, `commands_channels`, `late_effect_once`, `late_effect_bounded`, `late_effect_arrival`, `late_queue_exact`, `late_one_run`, `late_no_lost_wake`, `late_plan_unchanged`, `win_late_plan_unchanged`, `win_late_only_asked`, `win_late_waiting`, `win_late_kept`, `mac_late_plan_unchanged`, `mac_late_only_asked`, `mac_late_waiting`, `mac_late_heard` | Nothing. |
| C-3 | A chosen file is a grant; the toolkit does not open it | PARTLY PROVED | `chooser_grant`, `chooser_path`, `win_dialog_grant`, `dialog_types_packet`, `dialog_types_grant`, `portal_dialog_grant`, `portal_dialog_outcomes`, `win_dialog_filter`, `win_dialog_typed`, `portal_dialog_origin`, `portal_dialog_once`, `portal_dialog_answered`, `portal_dialog_unhurried`, `portal_dialog_lost` | The built-in chooser and the dialogs of Windows. For the macOS panels only the file types of a grant are proved; the rest has tests: `suite mac.transfers`. |
| C-4 | Only a completed drop delivers data | PROVED | `internal_drop`, `drop_geometry`, `xdnd_completed`, `xdnd_stale`, `win_drop_exact`, `win_drop_target`, `mac_files_target`, `mac_files_answer`, `mac_files_exact`, `mac_files_serial`, `mac_drop_followed`, `mac_drag_answered`, `mac_opened_followed`, `mac_messages_kept` | X11, Win32, AppKit and drags inside a window. Wayland takes no drops from outside. That Windows and macOS report only a finished drop is an assumption. |
| C-5 | Nothing else leaves the process | PARTLY PROVED | `serialized_paste_input`, `scoped_paste_input`, `serialized_paste_slot`, `direct_paste_admission`, `profile_paste_input`, `profile_paste_completion`, `profile_clipboard_callback`, `hello_launch_no_clipboard`, `hello_no_clipboard`, `selection_observation`, `restricted_paste_denied`, `host_footprint`, `commands_closed`, `secret_copy`, `win_clipboard_asked`, `login_channels`, `auth_result_only`, `auth_keys_kept`, `auth_modifiers_kept`, `wayland_keys_kept` | The restricted paste result covers the automatic ticket stage only. These say which outputs a step has; that the drivers send nothing more is review and `scripts/check-hygiene.sh`. What is typed into the prompt of the system is kept from the program until a pause of 2 seconds or a press of the pointer. A hostile process of the same user is not stopped (docs/authentication.md). |

## 4.12 P — refinement (the licence to optimise)

| ID | Property | Verdict | Statements | Left out, or how it is tested |
|---|---|---|---|---|
| P-1 | Each fast path equals its simple version | PARTLY PROVED | `fast_blend_over`, `fast_blend_rows`, `sparse_fill_mask`, `fast_flatten_cubic`, `fast_path_stroke`, `fast_paint_sample`, `fast_image_scale_nearest`, `fast_inflate_decode`, `fastSegments_eq`, `paint_frame_render`, `span_render`, `keyed_moves_replay`, `fast_mix_eq_reference`, `fast_resample_eq_reference` | One exception: the fast PNG compressor (`Deflate.deflateFixed`) is compared with its simple version by a test: `suite Graphics.Png`. Many more statements cite P-1. |
| P-2 | Each new data structure simulates the old one | PROVED | `arena_tree`, `columns_roundtrip`, `fastRegion_ofRegion`, `fastRegion_ops`, `rope_simulation`, `tiles_partition`, `tiles_coherent` | The drivers do not use the arena, the rope or the fast regions. |
| P-3 | A cache returns what a fresh computation would | PROVED | `atlas_cache_get`, `glyph_cache_lookup`, `shape_cache_lookup`, `paragraph_cache_lookup`, `tiles_coherent`, `layoutCache_hit`, `layers_hit`, `incremental_paint_lookup` | The glyph, shape and paragraph caches are not used by the drivers. |
| P-4 | Parallel painting equals sequential painting | PROVED | `parallel_sequential`, `parallel_spans`, `cover_band` | Opt-in; no driver calls it. |
| P-5 | A stale handle finds nothing | PROVED | `arena_checked`, `arena_handles`, `columns_handles`, `columns_checked` | The drivers do not use the arena. |
| P-6 | Glyph boxes in the atlas are disjoint | PROVED | `atlas_contained`, `atlas_disjoint` | The drivers do not use the atlas. |
| P-7 | Optimising changes no golden image | TESTED ONLY | none | `suite golden scenes`, `suite Graphics.Png`, `fuzz diff`. |

## 4.15 M — sound

| ID | Property | Verdict | Statements | Left out, or how it is tested |
|---|---|---|---|---|
| M-1 | Formats and time are exact | PROVED | `audio_bytes_eq_frames_channels_width`, `pcm_decode_then_encode_is_identity`, `pcm_widen_then_narrow_is_identity`, `pcm_mono_stereo_mono_is_identity`, `audio_clock_no_drift`, `audio_clock_any_split_agrees` | Nothing. |
| M-2 | Gain and mixing never wrap | PROVED | `audio_mix_is_exact_sum_saturated_once`, `audio_mix_order_independent`, `audio_gain_never_wraps`, `audio_gain_unity_is_identity`, `audio_gain_zero_is_silence`, `audio_fade_monotone`, `audio_fade_reaches_target_at_last_frame` | Nothing. |
| M-3 | Resampling is exact in count and bounded in value | PROVED | `resample_count_exact`, `resample_chunks_equal_whole`, `resample_output_is_weighted_average`, `resample_output_between_inputs`, `resample_ratio_one_is_identity`, `resample_constant_is_constant` | Nothing. |
| M-4 | A sound file is untrusted | PROVED | `wav_decode_bounded`, `wav_clip_is_a_data_chunk`, `wav_decode_work_bounded`, `wav_unknown_chunks_skipped`, `wav_roundtrip` | Changed files are a test: `fuzz wav`. |
| M-5 | Sound queues account for every frame | PROVED | `audio_queue_accounts_for_every_frame`, `audio_queue_delivers_in_order`, `audio_queue_without_drop_is_lossless`, `audio_queue_overflow_policy`, `audio_queue_demand_pads_with_silence`, `audio_stream_one_underrun_per_gap` | One underrun is counted for each gap, not for each demand. The words of the plan leave this open. |
| M-6 | The sound-server codec is total and well formed | PROVED | `pulse_frame_progress`, `pulse_message_bounded`, `pulse_value_progress`, `pulse_value_wellformed`, `pulse_request_length`, `pulse_request_roundtrip` | Changed streams are a test: `fuzz pulse`. |
| M-7 | The sound client keeps to the protocol | PROVED | `pulse_client_reply_attributed`, `pulse_client_bounded`, `pulse_stream_credit`, `pulse_stream_writes_whole_frames`, `pulse_stream_lifetime`, `pulse_client_total` | Nothing. |
| M-8 | The bytes sent are the frames queued | PROVED | `audio_stream_sends_what_was_queued`, `pulse_stream_sends_session_bytes`, `pulse_loop_writes_in_order`, `audio_mac_writes_what_the_session_sent` | Real servers are a test: `scripts/test-audio.sh`. |
| M-9 | The sound client cannot record or change the server | PROVED | `pulse_closed_commands`, `pulse_create_plain_playback`, `pulse_server_address`, `pulse_cookie_paths` | What the driver may call is a scan: `scripts/check-hygiene.sh`. |
| M-10 | No sound, no work | PROVED | `audio_session_is_quiet_when_nothing_plays`, `audio_session_wakes_only_for_sound`, `pulse_stream_quiescent`, `pulse_loop_quiescent`, `audio_mac_rests_when_nothing_plays` | No wake-up in 5 s on a real server is a test: `scripts/test-audio.sh`. |
| M-11 | All sound backends play the same bytes | TESTED ONLY | `audio_credit_and_demand_agree` | The statement covers the two kinds of device, not the backends. Tests: `scripts/test-audio.sh`, `suite backend.audioNull`, and `suite backend.macAudio` for the machine that macOS and Windows share. |

## Deferred and partly proved

Each entry says what is missing, why, and what protects us meanwhile.

* **S-1** (tested only). Missing: a theorem. Why: Lean cannot state this about its own definitions; the plan chose a guard. Meanwhile: The scan of sources and environment on every commit.
* **S-2** (tested only). Missing: a theorem. Why: Same as S-1. Meanwhile: The axioms of every theorem are read on every commit.
* **S-3** (tested only). Missing: a theorem. Why: Same as S-1. Meanwhile: The scan of S-1.
* **S-4** (partly proved). Missing: one theorem for all compiled code, and the drivers. Why: A theorem speaks about functions of Lean and not about the stack that compiled code uses. Meanwhile: `suite core.recursion` reads the compiled definitions and fails for a recursion that is in no list. Trees deeper than 256 levels are refused with an error at run time. On a stack of 1 MiB `suite core.stress` lays out stacks of 2²⁰ children, the limit, and a line of 200 000 clusters. That no other loop over a payload recurses is tested for the loops listed there, not proved.
* **S-5** (tested only). Missing: a run of the suites on Linux arm64, and a check of hash map order. Why: the CI job on that system builds three programs and tests the sandbox and the C shims only. Order cannot be decided from source text. Meanwhile: No `Float` in the verified tree; golden images on three platforms.
* **S-6** (partly proved). Missing: step counts for some protocol decoders, and a linear bound for reconciling views that mix children with and without a key in nested blocks. Why: Each count needs a counted twin of the code; it was not planned as a task. In a mixed block two new children can take the same old child, one by its key and one by its position, so the plan's bound is false there. Meanwhile: Limits on nodes, depth and message size. Decoders have statements that they advance.
* **S-7** (partly proved). Missing: a bound for some lists that live until the next turn on Wayland and AppKit, for the lists of the Win32 and AppKit drivers, for the queue to the bus service in the one step that exceeds its budget, for the timers of the sound loop, and for native memory of the platforms. Why: Each is small in the code or belongs to the platform; the others were done first. Meanwhile: [resource-bounds.md](resource-bounds.md) lists them, the limits are checked at run time, and `scripts/mem-test.sh` measures the process on Linux.
* **G-4** (partly proved). Missing: range statements for the other fixed-width fast paths. Why: They were proved equal to their reference instead, which excludes a wrong result. Meanwhile: The equations of P-1.
* **G-5** (partly proved). Missing: the tolerance itself for curves that need more than 512 chords. Why: The property as the plan words it is false for them: the number of chords is limited on purpose. Meanwhile: `flatten_within_cap` says how large the error of such a curve can be. Only very large curves are affected.
* **T-5** (partly proved). Missing: statements for ligature, class and mark tables. Why: They came with the advanced shaper, which has one statement, about text (`advanced_shaping`). Meanwhile: Offsets and glyph ids carry proofs in their types; `suite font.gposMarks`. No widget uses these tables.
* **L-8** (partly proved). Missing: `control_natural` for the other controls with a label. Why: Only the shared button and field layout was stated. Meanwhile: `suite widgets.controlLayout`.
* **L-9** (partly proved). Missing: the 24 pixel minimum for toggles, sliders, scroll bars, lists and the rest. Why: Same as L-8. Meanwhile: `suite widgets.controlLayout` checks each control in the built-in themes.
* **H-1** (partly proved). Missing: that the user sees the published view. Why: No display system acknowledges it. Meanwhile: docs/publications.md §8 lists the runs in which the two differ, with a test for all but one.
* **H-8** (partly proved). Missing: a rest that counts from the display. Why: No display system acknowledges a picture. Meanwhile: The rest counts from the publication, and docs/publications.md §8 has the tests.
* **V-9** (partly proved). Missing: no drawing for a hidden Wayland window. Why: Pausing a hidden window changes the scheduler and was put off. Meanwhile: `suite app.scheduler`, `scripts/idle-test.sh`. Nothing is sent for a hidden window (`wayland_backlog_hidden`).
* **A-5** (partly proved). Missing: rest while a Wayland window is hidden. Why: As V-9. Meanwhile: `suite app.scheduler`, `suite x11.vsyncLoop`.
* **B-1** (partly proved). Missing: for every decoder, that it takes at least one unit on success and allocates at most `Limits.displayReply`. Why: Each of the readers in the table has a statement, but these two points were not confirmed for all of them. Meanwhile: They return an error value and are total by S-1. `fuzz x11ext`, `fuzz wayland`, `fuzz desktop`, `fuzz macwire`.
* **B-6** (partly proved). Missing: for every kind of event, that sizes and coordinates are clamped to `Limits` and strings are checked. Why: Each display and IBus has statements, but this was not confirmed for every kind. Meanwhile: The validator of H-3 checks all input again. `suite wayland.seat`.
* **B-7** (partly proved). Missing: that a transfer on macOS ends if the system does not answer. Why: `mac_transfer_time` assumes that the driver and its clock are on time, and no theorem speaks about the calls of the system. Meanwhile: `suite mac.transfers`. The answer itself is bounded (`mac_pasteboard_bounded`).
* **B-9** (tested only). Missing: a proof is not planned (kind T). The suite is small: one program, one script. Why: The real displays are outside Lean. Meanwhile: The smoke scripts, in CI on Linux, macOS and Windows.
* **C-0** (partly proved). Missing: a statement that the drivers have no other effect. Why: "No other effect" is about `IO` code, which only a scan can cover. Meanwhile: The capability scan, and for `sealed-hello` on aarch64 Linux the sandbox of `docs/restricted-linux.md`, which is tested and not proved. The plan does not name the extra grants a driver can be given: the desktop bus, IBus, portals, AT-SPI, shared memory and font folders. `docs/safety.md` describes them.
* **C-1** (partly proved). Missing: the last step of each system, a write to a socket or a native call.
  Why: It is `IO` or C code. On X11 and Wayland the check is made at the first byte of each clipboard claim and
  portal request, inside the write itself. On macOS the shim reads the clock after Lean has given the order, and if the
  deadline passes in the middle of a write the pasteboard can stay empty. Windows and macOS worker attempts trace to a
  checked command. Also only read, not proved: that no other queue of the X11 or Wayland client builds such a request.
  Meanwhile: An [audit](history-sites.md) of every writer, the scripted loops, and a check in the ordinary X11 queue.
* **C-3** (partly proved). Missing: a statement for the origin of grants from the native macOS panels; only their file types have one. Also one that the drivers do not open a file chosen in a dialog of the system; `chooser_grant` says it for the built-in chooser, which only asks for directory listings. Why: The panel is AppKit code, and a driver is `IO` and C code. Meanwhile: `suite mac.transfers`, and for opening files the capability scan and review.
* **C-5** (partly proved). Missing: a statement of its own. Why: It is kind C: it follows from the closed outputs of a step, not from one theorem. Meanwhile: The capability scan and review of the drivers.
* **P-1** (partly proved). Missing: that the fast compressor gives the same bytes as the simple one, or that its output decompresses to the input. `png_default_of_zlib` assumes the second. Why: The proof was left out when the code was ported. Meanwhile: `suite Graphics.Png` compares both on random inputs; `fuzz png`. Stored PNG files have a full proof (`png_stored_round_trip`). It affects written PNG files, not the screen.
* **P-7** (tested only). Missing: a proof is not planned (kind T). Why: It is a comparison of files. Meanwhile: P-1 proves equality for each fast path but one.
* **M-11** (tested only). Missing: a proof is not planned (kind T). Why: The servers, AudioToolbox and WASAPI are outside Lean. Meanwhile: All paths use the same session (M-8).

## Other known limits

These are not properties of Plan.md §4, but a reader of this page may expect them to work.

* `Cmd.announce` does nothing in the native drivers. Only a program that embeds the toolkit gets it.
* Frame pacing by the display (`vsync`) and late input sampling (`latching`) have proofs, but are off
  unless the app turns them on.
* If the compositor closes a Wayland window before its first configure event, the program ends
  cleanly. That is tested (`suite wayland.loop`), not proved.
* Plan.md §5.4 and §5.6 show `.aspectRatio`, `.alignmentGuide` and `.layoutPriority` on views, and
  the gestures `LongPress`, `DoubleTap` and `Magnify`. Views do not have them.
* Text that wraps in a stack is cut to one line, a `Spacer` in an `HStack` also grows the row
  vertically, `ForEach` is one child of a stack with spacing, and a `TextField` in a stack is as wide
  as its text. [safety.md](safety.md#layout) has the ways around them. None contradicts a statement
  above.
