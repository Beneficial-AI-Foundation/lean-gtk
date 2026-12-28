/* The Lean side of FieldKeys.h, for Field.lean. */
#include "FieldKeys.h"
#include <lean/lean.h>

LEAN_EXPORT lean_obj_res lgtk_field_lean_key(uint32_t code, uint32_t flags, b_lean_obj_arg text) {
    int way = lgtk_field_key((uint16_t)code, flags, lean_string_cstr(text));
    if (way < 0)
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("no window for a key")));
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)way));
}

LEAN_EXPORT lean_obj_res lgtk_field_lean_front(void) {
    return lean_io_result_mk_ok(lean_box(lgtk_field_front() == 1));
}

LEAN_EXPORT lean_obj_res lgtk_field_lean_state(void) {
    char line[1024] = "";
    lgtk_field_state(line, sizeof(line));
    return lean_io_result_mk_ok(lean_mk_string(line));
}
