/* Plan.md §3.4. c/win/lgtk_win_lean.c with Lean's real runtime (task 22.6), run twice by
   scripts/test-win.sh: as the glue to a real window (LGTK_WIN_NATIVE), and as the refusals that
   other systems get. Lean's own clang compiles this file and has no C library headers, so what
   it needs is declared here. */
#include <lean/lean.h>

int printf(const char *format, ...);
extern void lean_initialize_runtime_module(void);

extern lean_obj_res lgtk_win_lean_open(uint32_t, uint32_t, b_lean_obj_arg);
extern lean_obj_res lgtk_win_lean_configure(b_lean_obj_arg, uint32_t, uint32_t, uint32_t, uint32_t, uint8_t);
extern lean_obj_res lgtk_win_lean_copy(b_lean_obj_arg, uint64_t);
extern lean_obj_res lgtk_win_lean_paste(uint32_t);
extern lean_obj_res lgtk_win_lean_files(uint32_t);
extern lean_obj_res lgtk_win_lean_dialog(uint32_t, uint32_t, b_lean_obj_arg, b_lean_obj_arg, b_lean_obj_arg, uint64_t);
extern lean_obj_res lgtk_win_lean_chosen(void);
extern lean_obj_res lgtk_win_lean_appearance(void);
extern lean_obj_res lgtk_win_lean_ime(uint32_t, uint32_t, uint32_t, uint32_t, uint32_t);
extern lean_obj_res lgtk_win_lean_pointer(uint32_t);
extern lean_obj_res lgtk_win_lean_publish(uint64_t, b_lean_obj_arg);
extern lean_obj_res lgtk_win_lean_request(void);
extern lean_obj_res lgtk_win_lean_room(void);
extern lean_obj_res lgtk_win_lean_close(void);
extern lean_obj_res lgtk_win_lean_next(uint64_t);
extern lean_obj_res lgtk_win_lean_wake(void);
extern lean_obj_res lgtk_win_lean_present(uint32_t, uint32_t, uint32_t, b_lean_obj_arg);
extern lean_obj_res lgtk_win_lean_readback(uint32_t, uint32_t);
extern lean_obj_res lgtk_win_lean_now(void);

static int failures, checks;

static void expect(const char *name, int ok) {
    checks++;
    if (!ok) {
        printf("test-win: %s\n", name);
        failures++;
    }
}

static void refuses(const char *name, lean_obj_res r) {
    expect(name, lean_io_result_is_error(r));
    lean_dec(r);
}

int main(void) {
    lean_initialize_runtime_module();
    lean_object *title = lean_mk_string("glue"), *bytes = lean_alloc_sarray(1, 0, 0);
    /* Without a window, both builds refuse. */
    refuses("next without a window", lgtk_win_lean_next(0));
    refuses("present without a window", lgtk_win_lean_present(1, 1, 0, bytes));
    refuses("readback without a window", lgtk_win_lean_readback(1, 1));
    refuses("readback of nothing", lgtk_win_lean_readback(0, 1));
    refuses("configure without a window", lgtk_win_lean_configure(title, 0, 0, 0, 0, 0));
    lean_object *empty = lean_mk_empty_byte_array(lean_box(0));
    refuses("copy without a window", lgtk_win_lean_copy(empty, 0));
    refuses("paste without a window", lgtk_win_lean_paste(2));
    lean_dec(empty);
    refuses("files without a window", lgtk_win_lean_files(1));
    refuses("dialog without a window", lgtk_win_lean_dialog(1, 0, title, title, title, UINT64_MAX));
    refuses("chosen without a window", lgtk_win_lean_chosen());
    refuses("appearance without a window", lgtk_win_lean_appearance());
    refuses("input method without a window", lgtk_win_lean_ime(1, 2, 3, 4, 5));
    refuses("pointer without a window", lgtk_win_lean_pointer(0));
    lean_object *views = lean_mk_empty_array();
    refuses("tree without a window", lgtk_win_lean_publish(1, views));
    lean_dec(views);
    refuses("request without a window", lgtk_win_lean_request());
    refuses("close without a window", lgtk_win_lean_close());
    refuses("open without a size", lgtk_win_lean_open(0, 1, title));
#ifndef LGTK_WIN_NATIVE
    refuses("open", lgtk_win_lean_open(100, 100, title));
    refuses("now", lgtk_win_lean_now());
    refuses("room", lgtk_win_lean_room());
    refuses("wake", lgtk_win_lean_wake());
#else
    lean_obj_res r = lgtk_win_lean_wake();
    expect("wake without a window", lean_io_result_is_ok(r));
    lean_dec(r);
    r = lgtk_win_lean_now();
    expect("now", lean_io_result_is_ok(r));
    lean_dec(r);
    r = lgtk_win_lean_room();
    expect("room", lean_io_result_is_ok(r) && lean_unbox_uint64(lean_io_result_get_value(r)) >> 32 >= 640);
    lean_dec(r);
    r = lgtk_win_lean_open(100, 100, title);
    expect("open", lean_io_result_is_ok(r));
    lean_dec(r);
    /* The geometry: some 128 bytes, tag 1. */
    uint32_t w = 0, h = 0;
    r = lgtk_win_lean_next(2000000000u);
    expect("next", lean_io_result_is_ok(r) && !lean_is_scalar(lean_io_result_get_value(r)));
    if (!failures) {
        lean_object *record = lean_ctor_get(lean_io_result_get_value(r), 0);
        const uint32_t *fields = (const uint32_t *)lean_sarray_cptr(record);
        expect("record", lean_sarray_size(record) == 128 && fields[0] == 1);
        w = fields[4];
        h = fields[5];
    }
    lean_dec(r);
    r = lgtk_win_lean_configure(title, 50, 50, 0, 0, 0);
    expect("configure", lean_io_result_is_ok(r));
    lean_dec(r);
    r = lgtk_win_lean_pointer(1);
    expect("pointer", lean_io_result_is_ok(r));
    lean_dec(r);
    refuses("a pointer that does not exist", lgtk_win_lean_pointer(11));
    size_t n = (size_t)w * h * 4;
    lean_object *rows = lean_alloc_sarray(1, n, n);
    for (size_t i = 0; i < n; ++i) lean_sarray_cptr(rows)[i] = (uint8_t)(i * 31);
    refuses("present with a size that does not fit", lgtk_win_lean_present(w + 1, h, 0, rows));
    r = lgtk_win_lean_present(w, h, 0, rows);
    expect("present", lean_io_result_is_ok(r));
    lean_dec(r);
    r = lgtk_win_lean_readback(w, h);
    int same = lean_io_result_is_ok(r) && lean_sarray_size(lean_io_result_get_value(r)) == n;
    for (size_t i = 0; same && i < n; ++i)
        same = lean_sarray_cptr(lean_io_result_get_value(r))[i] == (uint8_t)(i * 31);
    expect("readback", same);
    lean_dec(r);
    refuses("readback of another size", lgtk_win_lean_readback(w, h + 1));
    lean_dec(rows);
    /* Nothing left: a wait that ends without a record gives `none`. */
    int none = 0;
    for (int i = 0; i < 100 && !none; ++i) {
        r = lgtk_win_lean_next(20000000);
        none = lean_io_result_is_ok(r) && lean_is_scalar(lean_io_result_get_value(r));
        lean_dec(r);
    }
    expect("a wait that ends", none);
    r = lgtk_win_lean_wake();
    expect("wake", lean_io_result_is_ok(r));
    lean_dec(r);
    none = 0;
    for (int i = 0; i < 100 && !none; ++i) {
        r = lgtk_win_lean_next(UINT64_MAX);
        none = lean_io_result_is_ok(r) && lean_is_scalar(lean_io_result_get_value(r));
        lean_dec(r);
    }
    expect("a wait that is ended", none);
    r = lgtk_win_lean_close();
    expect("close", lean_io_result_is_ok(r));
    lean_dec(r);
#endif
    lean_dec(title);
    lean_dec(bytes);
    if (!failures) printf("test-win: glue ok, %d checks\n", checks);
    return failures != 0;
}
