/* Plan.md §3.4, §4.10. Portable Lean ABI fixture with synchronous shim
   substitutes. No window or Apple SDK required. See scripts/macos-lean.sh. */
#include "lgtk_appkit.h"
#include <lean/lean.h>
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern void lean_initialize_runtime_module(void);
extern lean_obj_res lgtk_mac_lean_open(uint32_t, uint32_t, b_lean_obj_arg);
extern lean_obj_res lgtk_mac_lean_close(void);
extern lean_obj_res lgtk_mac_lean_next(uint32_t);
extern lean_obj_res lgtk_mac_lean_present(uint32_t, uint32_t, b_lean_obj_arg);
extern lean_obj_res lgtk_mac_lean_readback(uint32_t, uint32_t, uint32_t);

extern lean_obj_res lgtk_mac_lean_transfer(uint32_t, uint64_t, uint64_t, b_lean_obj_arg, uint32_t);
extern lean_obj_res lgtk_mac_lean_surface_busy(void);
extern lean_obj_res lgtk_mac_lean_surface_create(uint32_t, uint32_t, uint32_t);
extern lean_obj_res lgtk_mac_lean_surface_write(uint32_t, uint32_t, b_lean_obj_arg);
extern lean_obj_res lgtk_mac_lean_surface_show(uint32_t);
extern lean_obj_res lgtk_mac_lean_surface_clear(void);
static int opens, presents, reads, clears;
static const uint8_t pixel[] = {1, 2, 3, 4};

int lgtk_mac_open(uint32_t w, uint32_t h, const uint8_t *title, size_t size) {
    ++opens;
    return w == 100 && h == 80 && size == 2 && !memcmp(title, "\xc3\xa9", 2) ? 0 : EINVAL;
}

int lgtk_mac_close(void) { return ENOTCONN; }

int lgtk_mac_next(lgtk_mac_event *event, uint32_t ms) {
    if (!ms) return EAGAIN;
    if (ms != 7) return ENOBUFS;
    event->tag = LGTK_MAC_KEY_DOWN;
    event->text_size = 1;
    event->text[0] = 'a';
    return 0;
}

int lgtk_mac_present(uint32_t w, uint32_t h, const uint8_t *data, size_t size) {
    ++presents;
    return w == 1 && h == 1 && size == 4 && !memcmp(data, pixel, 4) ? 0 : EINVAL;
}

int lgtk_mac_readback(uint32_t w, uint32_t h, uint8_t *out, size_t size) {
    ++reads;
    if (w != 1 || h != 1 || size != 4) return EIO;
    memcpy(out, pixel, 4);
    return 0;
}

int lgtk_mac_surface_busy(uint32_t *mask) {
    if (clears) return ENOTCONN;
    *mask = 0x80000005;
    return 0;
}
int lgtk_mac_surface_create(uint32_t slot, uint32_t w, uint32_t h) {
    return slot == 2 && w == 7 && h == 9 ? 0 : EEXIST;
}
int lgtk_mac_surface_write(uint32_t slot, uint32_t row, const uint8_t *rows, size_t size) {
    return slot == 1 && row == 8 && size == 4 && !memcmp(rows, pixel, 4) ? 0 : EIO;
}
int lgtk_mac_surface_show(uint32_t slot) { return slot == 1 ? 0 : ENOENT; }
int lgtk_mac_surface_clear(void) { return clears++ ? ENOTCONN : 0; }

/* An unsigned result, which must not be an error. */
static uint32_t word(lean_obj_arg result) {
    uint32_t n = lean_io_result_is_ok(result) ? lean_unbox_uint32(lean_io_result_get_value(result)) : 0xdead;
    lean_dec(result);
    return n;
}

static int ok(lean_obj_arg result) {
    int success = lean_io_result_is_ok(result);
    lean_dec(result);
    return success;
}

#define CHECK(test) do { if (!(test)) { \
    fprintf(stderr, "AppKit Lean ABI failure at %d: %s\n", __LINE__, #test); return 1; \
} } while (0)

int main(void) {
    lean_initialize_runtime_module();
    lean_object *title = lean_mk_string("\xc3\xa9");
    CHECK(!ok(lgtk_mac_lean_open(0, 80, title)));
    CHECK(ok(lgtk_mac_lean_open(100, 80, title)) && opens == 1);
    lean_dec(title);
    CHECK(!ok(lgtk_mac_lean_close()));
    CHECK(!ok(lgtk_mac_lean_next(1)));
    lean_object *poll = lgtk_mac_lean_next(0);
    CHECK(lean_io_result_is_ok(poll) && lean_io_result_get_value(poll) == lean_box(0));
    lean_dec(poll);
    lean_object *result = lgtk_mac_lean_next(7);
    CHECK(lean_io_result_is_ok(result));
    lean_object *some = lean_io_result_get_value(result);
    CHECK(!lean_is_scalar(some) && lean_obj_tag(some) == 1);
    lean_object *data = lean_ctor_get(some, 0);
    CHECK(lean_sarray_size(data) == 128 && lean_sarray_cptr(data)[48] == 'a');
    CHECK(lean_sarray_cptr(data)[0] == 14 && lean_sarray_cptr(data)[127] == 0);
    lean_dec(result);
    CHECK(!ok(lgtk_mac_lean_next(9)));
    result = lgtk_mac_lean_next(8);
    CHECK(lean_io_result_is_ok(result));
    data = lean_ctor_get(lean_io_result_get_value(result), 0);
    CHECK(lean_sarray_size(data) == 128 && !memcmp(lean_sarray_cptr(data), "LAA1", 4));
    lean_dec(result);
    CHECK(!ok(lgtk_mac_lean_readback(UINT32_MAX, 1, UINT32_MAX)));
    CHECK(!ok(lgtk_mac_lean_readback(1, 1, 3)) && reads == 0);
    CHECK(!ok(lgtk_mac_lean_readback(2, 1, 8)));
    result = lgtk_mac_lean_readback(1, 1, 4);
    CHECK(lean_io_result_is_ok(result) && reads == 2);
    data = lean_io_result_get_value(result);
    CHECK(lean_sarray_size(data) == 4 && !memcmp(lean_sarray_cptr(data), pixel, 4));
    CHECK(!ok(lgtk_mac_lean_present(0, 1, data)));
    CHECK(!ok(lgtk_mac_lean_present(2, 1, data)));
    CHECK(ok(lgtk_mac_lean_present(1, 1, data)) && presents == 1);
    CHECK(word(lgtk_mac_lean_surface_busy()) == 0x80000005);
    CHECK(word(lgtk_mac_lean_surface_create(2, 7, 9)) == 0);
    CHECK(word(lgtk_mac_lean_surface_create(2, 9, 7)) == EEXIST);
    CHECK(word(lgtk_mac_lean_surface_write(1, 8, data)) == 0);
    CHECK(word(lgtk_mac_lean_surface_write(8, 1, data)) == EIO);
    CHECK(word(lgtk_mac_lean_surface_show(1)) == 0 && word(lgtk_mac_lean_surface_show(0)) == ENOENT);
    CHECK(ok(lgtk_mac_lean_surface_clear()) && !ok(lgtk_mac_lean_surface_clear()));
    CHECK(!ok(lgtk_mac_lean_surface_busy()));
    CHECK(!ok(lgtk_mac_lean_transfer(LGTK_WRITE, 9, lgtk_mac_now(), data, 32)));
    CHECK(!ok(lgtk_mac_lean_transfer(LGTK_WRITE, 9, lgtk_mac_now(), data, UINT32_MAX)));
    lean_dec(result);
    return 0;
}

int lgtk_mac_service(uint64_t revision, const lgtk_mac_group *groups, size_t count) {
    (void)revision; (void)groups; (void)count;
    return ENOTSUP;
}

uint64_t lgtk_mac_now(void) { return UINT64_C(5000000000); }

int lgtk_mac_transfer(uint32_t op, uint64_t serial, uint64_t expiry,
                      const uint8_t *data, size_t length, uint32_t cap,
                      uint8_t **out, size_t *size) {
    if (op != LGTK_WRITE || serial != 9 || expiry != lgtk_mac_now() ||
        length != 4 || memcmp(data, pixel, 4)) return EINVAL;
    *out = NULL;
    *size = (size_t)cap + 1;
    return 0;
}

int lgtk_mac_record(lgtk_mac_event *event, uint32_t ms, uint8_t **action, size_t *size) {
    *action = NULL;
    *size = 0;
    if (ms != 8 && ms != 9) return lgtk_mac_next(event, ms);
    *size = ms == 8 ? 128 : 23;
    *action = calloc(*size, 1);
    if (!*action) return ENOMEM;
    memcpy(*action, "LAA1", 4);
    return 0;
}

int lgtk_mac_ax(uint64_t revision, const lgtk_ax_row *rows, size_t count) {
    (void)revision; (void)rows; (void)count;
    return EINVAL;
}
