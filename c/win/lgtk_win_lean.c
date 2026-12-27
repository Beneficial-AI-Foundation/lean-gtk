/* Plan.md §3.4, §4.10 B-9. Lean 4.36 declarations: LeanGtk/Driver/Win.lean.

   The calls keep no borrowed Lean storage. An error carries the Win32 code. The bytes of a record
   are untrusted until LeanGtk.Win.Event.decode has read them.

   With LGTK_WIN_NATIVE this is the glue to lgtk_win.c. Without it every function refuses, so that
   a program that chooses its display at run time links on every system, and on Windows also
   without the compiler and headers that lgtk_win.c needs (docs/windows.md). */
#include <lean/lean.h>

#ifdef LGTK_WIN_NATIVE
#include <stdlib.h>
#include <string.h>
#include "lgtk_win.h"

static lean_obj_res fail(const char *op, int code) {
    return lean_io_result_mk_error(
        lean_mk_io_error_other_error((uint32_t)code, lean_mk_string(op)));
}

static lean_obj_res status(const char *op, int code) {
    return code ? fail(op, code) : lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lgtk_win_lean_open(uint32_t w, uint32_t h, b_lean_obj_arg title) {
    /* The size counts the final zero. */
    return status("Win32 open",
        lgtk_win_open(w, h, lean_string_cstr(title), lean_string_size(title) - 1));
}

LEAN_EXPORT lean_obj_res lgtk_win_lean_configure(b_lean_obj_arg title, uint32_t min_w, uint32_t min_h,
                                                 uint32_t max_w, uint32_t max_h, uint8_t full) {
    return status("Win32 configure",
        lgtk_win_configure(lean_string_cstr(title), lean_string_size(title) - 1,
                           min_w, min_h, max_w, max_h, full));
}

LEAN_EXPORT lean_obj_res lgtk_win_lean_room(void) {
    uint32_t w = 0, h = 0;
    int code = lgtk_win_room(&w, &h);
    if (code) return fail("Win32 monitor", code);
    return lean_io_result_mk_ok(lean_box_uint64((uint64_t)w << 32 | h));
}

LEAN_EXPORT lean_obj_res lgtk_win_lean_close(void) { return status("Win32 close", lgtk_win_close()); }

LEAN_EXPORT lean_obj_res lgtk_win_lean_next(uint64_t ns) {
    lgtk_win_event event = {0};
    int found = 0, code = lgtk_win_next(&event, ns, &found);
    if (code) return fail("Win32 next", code);
    if (!found) return lean_io_result_mk_ok(lean_box(0));
    lean_object *bytes = lean_alloc_sarray(1, sizeof(event), sizeof(event));
    memcpy(lean_sarray_cptr(bytes), &event, sizeof(event));
    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, bytes);
    return lean_io_result_mk_ok(some);
}

LEAN_EXPORT lean_obj_res lgtk_win_lean_wake(void) {
    lgtk_win_wake();
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lgtk_win_lean_present(uint32_t w, uint32_t h, uint32_t row,
                                               b_lean_obj_arg rows) {
    return status("Win32 present",
        lgtk_win_present(w, h, row, lean_sarray_cptr(rows), lean_sarray_size(rows)));
}

LEAN_EXPORT lean_obj_res lgtk_win_lean_readback(uint32_t w, uint32_t h) {
    size_t n = lgtk_win_frame_size(w, h);
    if (!n) return fail("Win32 readback dimensions", 87);
    lean_object *bytes = lean_alloc_sarray(1, n, n);
    int code = lgtk_win_readback(w, h, lean_sarray_cptr(bytes), n);
    if (code) {
        lean_dec(bytes);
        return fail("Win32 readback", code);
    }
    return lean_io_result_mk_ok(bytes);
}

LEAN_EXPORT lean_obj_res lgtk_win_lean_copy(b_lean_obj_arg units, uint64_t deadline) {
    int done = 0;
    int code = lgtk_win_copy(lean_sarray_cptr(units), lean_sarray_size(units), deadline, &done);
    return code ? fail("Win32 copy", code) : lean_io_result_mk_ok(lean_box(done != 0));
}

/* `none` for NULL, otherwise the bytes, which are freed. */
static lean_obj_res owned(uint8_t *text, size_t length) {
    if (!text) return lean_io_result_mk_ok(lean_box(0));
    lean_object *bytes = lean_alloc_sarray(1, length, length);
    memcpy(lean_sarray_cptr(bytes), text, length);
    free(text);
    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, bytes);
    return lean_io_result_mk_ok(some);
}

LEAN_EXPORT lean_obj_res lgtk_win_lean_paste(uint32_t most) {
    uint8_t *text = NULL;
    size_t length = 0;
    int code = lgtk_win_paste(most, &text, &length);
    return code ? fail("Win32 paste", code) : owned(text, length);
}

LEAN_EXPORT lean_obj_res lgtk_win_lean_files(uint32_t serial) {
    uint8_t *names = NULL;
    size_t length = 0;
    int code = lgtk_win_files(serial, &names, &length);
    return code ? fail("Win32 files", code) : owned(names, length);
}

LEAN_EXPORT lean_obj_res lgtk_win_lean_dialog(uint32_t serial, uint32_t mode, b_lean_obj_arg title,
                                              b_lean_obj_arg types, b_lean_obj_arg extension,
                                              uint64_t deadline) {
    return status("Win32 dialog", lgtk_win_dialog(serial, mode, lean_string_cstr(title),
                                                  lean_string_size(title) - 1, lean_string_cstr(types),
                                                  lean_string_cstr(extension), deadline));
}

LEAN_EXPORT lean_obj_res lgtk_win_lean_chosen(void) {
    uint8_t *path = NULL;
    size_t length = 0;
    int code = lgtk_win_chosen(&path, &length);
    return code ? fail("Win32 chosen", code) : owned(path, length);
}

LEAN_EXPORT lean_obj_res lgtk_win_lean_appearance(void) {
    lgtk_win_event event;
    int code = lgtk_win_appearance(&event);
    if (code) return fail("Win32 appearance", code);
    lean_object *bytes = lean_alloc_sarray(1, sizeof(event), sizeof(event));
    memcpy(lean_sarray_cptr(bytes), &event, sizeof(event));
    return lean_io_result_mk_ok(bytes);
}

LEAN_EXPORT lean_obj_res lgtk_win_lean_ime(uint32_t serial, uint32_t x0, uint32_t y0, uint32_t x1,
                                           uint32_t y1) {
    int code = lgtk_win_ime(serial, (int32_t)x0, (int32_t)y0, (int32_t)x1, (int32_t)y1);
    return code ? fail("Win32 input method", code) : lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lgtk_win_lean_pointer(uint32_t shape) {
    return status("Win32 pointer", lgtk_win_pointer(shape));
}

/* Rows of `Mac.Ax.Rows`: the fixed part, then the name and the value. */
LEAN_EXPORT lean_obj_res lgtk_win_lean_publish(uint64_t revision, b_lean_obj_arg rows) {
    size_t count = lean_array_size(rows);
    lgtk_uia_row *items = count ? calloc(count, sizeof(*items)) : NULL;
    if (count && !items) return fail("Win32 accessibility", 8); /* ERROR_NOT_ENOUGH_MEMORY */
    int code = 0;
    for (size_t i = 0; i < count && !code; ++i) {
        lean_object *row = lean_array_get_core(rows, i);
        lean_object *fixed = lean_ctor_get(row, 0), *strings = lean_ctor_get(row, 1);
        if (lean_sarray_size(fixed) != sizeof(items[i].fields)) {
            code = 87; /* ERROR_INVALID_PARAMETER */
            break;
        }
        memcpy(&items[i].fields, lean_sarray_cptr(fixed), sizeof(items[i].fields));
        items[i].label = lean_string_cstr(lean_ctor_get(strings, 0));
        items[i].value = lean_string_cstr(lean_ctor_get(strings, 1));
    }
    if (!code) code = lgtk_win_publish(revision, items, count);
    free(items);
    return status("Win32 accessibility", code);
}

LEAN_EXPORT lean_obj_res lgtk_win_lean_request(void) {
    uint8_t *bytes = NULL;
    size_t length = 0;
    int code = lgtk_win_request(&bytes, &length);
    return code ? fail("Win32 accessibility request", code) : owned(bytes, length);
}

LEAN_EXPORT lean_obj_res lgtk_win_lean_now(void) {
    return lean_io_result_mk_ok(lean_uint64_to_nat(lgtk_win_now()));
}

#else

static lean_obj_res refuse(void) {
#ifdef _WIN32
    const char *why = "Win32 window: this build has no window code, because CLANG64 of MSYS2 was "
                      "not found (docs/windows.md)";
#else
    const char *why = "Win32 window: needs Windows";
#endif
    return lean_io_result_mk_error(lean_mk_io_error_unsupported_operation(129, lean_mk_string(why)));
}

LEAN_EXPORT lean_obj_res lgtk_win_lean_open(uint32_t w, uint32_t h, b_lean_obj_arg title) {
    (void)w; (void)h; (void)title;
    return refuse();
}
LEAN_EXPORT lean_obj_res lgtk_win_lean_configure(b_lean_obj_arg title, uint32_t min_w, uint32_t min_h,
                                                 uint32_t max_w, uint32_t max_h, uint8_t full) {
    (void)title; (void)min_w; (void)min_h; (void)max_w; (void)max_h; (void)full;
    return refuse();
}
LEAN_EXPORT lean_obj_res lgtk_win_lean_room(void) { return refuse(); }
LEAN_EXPORT lean_obj_res lgtk_win_lean_close(void) { return refuse(); }
LEAN_EXPORT lean_obj_res lgtk_win_lean_next(uint64_t ns) {
    (void)ns;
    return refuse();
}
LEAN_EXPORT lean_obj_res lgtk_win_lean_wake(void) { return refuse(); }
LEAN_EXPORT lean_obj_res lgtk_win_lean_present(uint32_t w, uint32_t h, uint32_t row,
                                               b_lean_obj_arg rows) {
    (void)w; (void)h; (void)row; (void)rows;
    return refuse();
}
LEAN_EXPORT lean_obj_res lgtk_win_lean_readback(uint32_t w, uint32_t h) {
    (void)w; (void)h;
    return refuse();
}
LEAN_EXPORT lean_obj_res lgtk_win_lean_copy(b_lean_obj_arg units, uint64_t deadline) {
    (void)units; (void)deadline;
    return refuse();
}
LEAN_EXPORT lean_obj_res lgtk_win_lean_paste(uint32_t most) {
    (void)most;
    return refuse();
}
LEAN_EXPORT lean_obj_res lgtk_win_lean_files(uint32_t serial) {
    (void)serial;
    return refuse();
}
LEAN_EXPORT lean_obj_res lgtk_win_lean_dialog(uint32_t serial, uint32_t mode, b_lean_obj_arg title,
                                              b_lean_obj_arg types, b_lean_obj_arg extension,
                                              uint64_t deadline) {
    (void)serial; (void)mode; (void)title; (void)types; (void)extension; (void)deadline;
    return refuse();
}
LEAN_EXPORT lean_obj_res lgtk_win_lean_chosen(void) { return refuse(); }
LEAN_EXPORT lean_obj_res lgtk_win_lean_appearance(void) { return refuse(); }
LEAN_EXPORT lean_obj_res lgtk_win_lean_ime(uint32_t serial, uint32_t x0, uint32_t y0, uint32_t x1,
                                           uint32_t y1) {
    (void)serial, (void)x0, (void)y0, (void)x1, (void)y1;
    return refuse();
}
LEAN_EXPORT lean_obj_res lgtk_win_lean_pointer(uint32_t shape) {
    (void)shape;
    return refuse();
}
LEAN_EXPORT lean_obj_res lgtk_win_lean_publish(uint64_t revision, b_lean_obj_arg rows) {
    (void)revision, (void)rows;
    return refuse();
}
LEAN_EXPORT lean_obj_res lgtk_win_lean_request(void) { return refuse(); }
LEAN_EXPORT lean_obj_res lgtk_win_lean_now(void) { return refuse(); }

#endif
