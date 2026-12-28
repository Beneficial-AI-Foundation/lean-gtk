/* The Lean side of BurstInput.h, for Bursts.lean (docs/macos-frames-plan.md §5.5). */
#include "BurstInput.h"
#include <errno.h>
#include <lean/lean.h>
#include <stdlib.h>
#include <string.h>

_Static_assert(sizeof(lgtk_burst_step) == 20, "Bursts.lean writes five words for a step");

LEAN_EXPORT lean_obj_res lgtk_burst_lean_real(void) {
    return lean_io_result_mk_ok(lean_box(lgtk_burst_real() != 0));
}

LEAN_EXPORT lean_obj_res lgtk_burst_lean_front(void) {
    return lean_io_result_mk_ok(lean_box(lgtk_burst_front() == 1));
}

LEAN_EXPORT lean_obj_res lgtk_burst_lean_send(b_lean_obj_arg bytes) {
    size_t size = lean_sarray_size(bytes);
    int code = EINVAL;
    if (size && size % sizeof(lgtk_burst_step) == 0) {
        lgtk_burst_step *steps = malloc(size);
        code = ENOMEM;
        if (steps) {
            memcpy(steps, lean_sarray_cptr(bytes), size);
            code = lgtk_burst_send(steps, size / sizeof(*steps));
            free(steps);
        }
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)code));
}

LEAN_EXPORT lean_obj_res lgtk_burst_lean_distance(void) {
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)lgtk_burst_distance()));
}

LEAN_EXPORT lean_obj_res lgtk_burst_lean_said(void) {
    char text[2048] = "";
    lgtk_burst_said(text, sizeof(text));
    return lean_io_result_mk_ok(lean_mk_string(text));
}

LEAN_EXPORT lean_obj_res lgtk_burst_lean_state(void) {
    char line[512] = "";
    lgtk_burst_state(line, sizeof(line));
    return lean_io_result_mk_ok(lean_mk_string(line));
}
