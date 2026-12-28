/* The Lean side of MenuChoice.h, for Menus.lean (docs/menu-choice-plan.md §5.5). */
#include "MenuChoice.h"
#include <lean/lean.h>

LEAN_EXPORT lean_obj_res lgtk_menu_lean_real(void) {
    return lean_io_result_mk_ok(lean_box(lgtk_menu_real() != 0));
}

LEAN_EXPORT lean_obj_res lgtk_menu_lean_choose(b_lean_obj_arg title) {
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)lgtk_menu_choose(lean_string_cstr(title))));
}

LEAN_EXPORT lean_obj_res lgtk_menu_lean_state(void) {
    char line[1024] = "";
    lgtk_menu_state(line, sizeof(line));
    return lean_io_result_mk_ok(lean_mk_string(line));
}
