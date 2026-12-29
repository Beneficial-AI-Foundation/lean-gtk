/* Plan.md §3.4, §4.10. Portable Lean ABI fixture with synchronous shim
   substitutes. No window or Apple SDK required. See scripts/macos-lean.sh. */
#include "lgtk_appkit.h"
#include <lean/lean.h>
#include <errno.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern void lean_initialize_runtime_module(void);
extern lean_obj_res lgtk_mac_lean_open(uint32_t, uint32_t, b_lean_obj_arg, uint8_t);
extern lean_obj_res lgtk_mac_lean_close(void);
extern lean_obj_res lgtk_mac_lean_room(void);
extern lean_obj_res lgtk_mac_lean_configure(b_lean_obj_arg, uint32_t, uint32_t, uint32_t, uint32_t);
extern lean_obj_res lgtk_mac_lean_next(uint32_t);
extern lean_obj_res lgtk_mac_lean_wake(void);
extern lean_obj_res lgtk_mac_lean_present(uint32_t, uint32_t, b_lean_obj_arg);
extern lean_obj_res lgtk_mac_lean_readback(uint32_t, uint32_t, uint32_t);

extern lean_obj_res lgtk_mac_lean_service(uint64_t, b_lean_obj_arg);
extern lean_obj_res lgtk_mac_lean_ax(uint64_t, b_lean_obj_arg);
extern lean_obj_res lgtk_mac_lean_now(void);
extern lean_obj_res lgtk_mac_lean_transfer(uint32_t, uint64_t, uint64_t, b_lean_obj_arg, uint32_t);
extern lean_obj_res lgtk_mac_lean_surface_busy(void);
extern lean_obj_res lgtk_mac_lean_surface_create(uint32_t, uint32_t, uint32_t);
extern lean_obj_res lgtk_mac_lean_surface_write(uint32_t, uint32_t, b_lean_obj_arg);
extern lean_obj_res lgtk_mac_lean_surface_show(uint32_t);
extern lean_obj_res lgtk_mac_lean_surface_clear(void);
extern lean_obj_res lgtk_mac_lean_drag_answer(uint8_t);
extern lean_obj_res lgtk_mac_lean_fullscreen(uint8_t);
extern lean_obj_res lgtk_mac_lean_ime(uint32_t, uint32_t, uint32_t, uint32_t, uint32_t);
extern lean_obj_res lgtk_mac_lean_pointer(uint32_t);
static int opens, abouts, presents, reads, clears;
static const uint8_t pixel[] = {1, 2, 3, 4};

int lgtk_mac_open(uint32_t w, uint32_t h, const uint8_t *title, size_t size, int about) {
    ++opens;
    abouts += about;
    return w == 100 && h == 80 && size == 2 && !memcmp(title, "\xc3\xa9", 2) ? 0 : EINVAL;
}

int lgtk_mac_close(void) { return ENOTCONN; }

static int wakes;
void lgtk_mac_wake(void) { ++wakes; }

int lgtk_mac_drag_answer(int takes) { return takes ? 0 : ENOTCONN; }

/* Asked, then two times under way already, then no window. */
static int wishes;
int lgtk_mac_fullscreen(int on) {
    static const int codes[] = {0, EALREADY, EALREADY, ENOTCONN};
    return on == (wishes != 2) ? codes[wishes++] : EINVAL;
}

int lgtk_mac_ime(uint32_t editor, int32_t x0, int32_t y0, int32_t x1, int32_t y1) {
    return editor == UINT32_MAX && x0 == -1 && y0 == INT32_MIN && x1 == INT32_MAX && y1 == 4 ? 0 : ENOTCONN;
}

static uint32_t shape = 99;
int lgtk_mac_pointer(uint32_t n) {
    if (n >= LGTK_MAC_SHAPES) return EINVAL;
    shape = n;
    return 0;
}

static int screens;
int lgtk_mac_room(uint32_t *w, uint32_t *h) {
    if (!screens++) return ENODEV;
    *w = 1440;
    *h = 0x80000001;
    return 0;
}

int lgtk_mac_configure(const uint8_t *title, size_t size, uint32_t min_w, uint32_t min_h,
                       uint32_t max_w, uint32_t max_h) {
    return size == 2 && !memcmp(title, "\xc3\xa9", 2) && min_w == 1 && min_h == 2 && max_w == 3 && max_h == 4
        ? 0 : ENOTSUP;
}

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

/* 0 or 1 for an answer, 2 for an error. */
static unsigned answer(lean_obj_arg r) {
    unsigned n = lean_io_result_is_ok(r) ? (unsigned)lean_unbox(lean_io_result_get_value(r)) : 2;
    lean_dec(r);
    return n;
}

/* The errno of a refusal, 0 for a success. */
static int code(lean_obj_arg r) {
    int n = lean_io_result_is_ok(r) ? 0
        : (int)lean_ctor_get_uint32(lean_io_result_get_error(r), sizeof(void *));
    lean_dec(r);
    return n;
}

static lean_object *pair(lean_obj_arg a, lean_obj_arg b) {
    lean_object *p = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p, 0, a);
    lean_ctor_set(p, 1, b);
    return p;
}

/* n times the same value. */
static lean_object *repeat(size_t n, lean_obj_arg v) {
    lean_object *a = lean_alloc_array(n, n);
    for (size_t i = 0; i < n; ++i) { lean_inc(v); lean_array_set_core(a, i, v); }
    lean_dec(v);
    return a;
}

static lean_object *item(const char *title, uint32_t tag, int enabled) {
    return pair(lean_mk_string(title), pair(lean_box_uint32(tag), lean_box((size_t)enabled)));
}

#ifdef LGTK_FAULTS
extern void lgtk_fault(const char *, int, int);
extern int lgtk_faults_left(void);
#endif

/* Rows come as Lean values, and are borrowed. */
static int menus(void) {
    lean_object *rows = lean_alloc_array(2, 2), *items = lean_alloc_array(2, 2);
    lean_array_set_core(items, 0, item("Run \xce\xbb", UINT32_MAX, 1));
    lean_array_set_core(items, 1, item("Stop", 0, 0));
    lean_array_set_core(rows, 0, pair(lean_mk_string("File"), items));
    lean_array_set_core(rows, 1, pair(lean_mk_string("Empty"), lean_mk_empty_array()));
    CHECK(code(lgtk_mac_lean_service(UINT64_C(1) << 40, rows)) == 0);
    CHECK(code(lgtk_mac_lean_service(1, rows)) == ENOTSUP);
#ifdef LGTK_FAULTS
    for (int nth = 1; nth <= 2; ++nth) { /* the groups, the items of the first one */
        lgtk_fault("calloc", nth, ENOMEM);
        CHECK(code(lgtk_mac_lean_service(1, rows)) == ENOMEM && !lgtk_faults_left());
    }
#endif
    lean_dec(rows);
    rows = lean_mk_empty_array();
    CHECK(code(lgtk_mac_lean_service(0, rows)) == 0);
    lean_dec(rows);
    /* At most 2^20 nodes, groups included. */
    rows = repeat((1u << 20) + 1, lean_box(0));
    CHECK(code(lgtk_mac_lean_service(1, rows)) == EFBIG);
    lean_dec(rows);
    rows = repeat(1, pair(lean_mk_string("Big"), repeat(1u << 20, item("x", 1, 1))));
    CHECK(code(lgtk_mac_lean_service(1, rows)) == EFBIG);
    lean_dec(rows);
    return 0;
}

static lean_object *node(size_t size, const char *label, const char *value) {
    lean_object *fixed = lean_alloc_sarray(1, size, size);
    memset(lean_sarray_cptr(fixed), 7, size);
    return pair(fixed, pair(lean_mk_string(label), lean_mk_string(value)));
}

static int trees(void) {
    lean_object *rows = lean_alloc_array(2, 2);
    lean_array_set_core(rows, 0, node(sizeof(lgtk_ax_fields), "Name", "\xce\xbb"));
    lean_array_set_core(rows, 1, node(sizeof(lgtk_ax_fields), "", ""));
    CHECK(code(lgtk_mac_lean_ax(5, rows)) == 0 && code(lgtk_mac_lean_ax(6, rows)) == EINVAL);
#ifdef LGTK_FAULTS
    lgtk_fault("calloc", 1, ENOMEM);
    CHECK(code(lgtk_mac_lean_ax(5, rows)) == ENOMEM && !lgtk_faults_left());
#endif
    lean_dec(rows);
    rows = lean_mk_empty_array();
    CHECK(code(lgtk_mac_lean_ax(7, rows)) == 0);
    lean_dec(rows);
    for (size_t wrong = 55; wrong < 58; wrong += 2) {
        rows = repeat(1, node(wrong, "", ""));
        CHECK(code(lgtk_mac_lean_ax(5, rows)) == EINVAL);
        lean_dec(rows);
    }
    rows = repeat((LGTK_TRANSFER_CAP - 16) / 64 + 1, lean_box(0));
    CHECK(code(lgtk_mac_lean_ax(5, rows)) == EFBIG);
    lean_dec(rows);
    return 0;
}

static int transfers(void) {
    lean_object *none = lean_alloc_sarray(1, 0, 0), *r;
    static const struct { uint64_t serial; int want; size_t size; } plan[] = {
        {10, 0, 32}, {11, 0, 0}, {12, EPROTO, 0}, {13, EIO, 0} };
    for (size_t i = 0; i < sizeof(plan) / sizeof(*plan); ++i) {
        r = lgtk_mac_lean_transfer(LGTK_READ, plan[i].serial, 0, none, 32);
        if (!plan[i].want)
            CHECK(lean_io_result_is_ok(r) && lean_sarray_size(lean_io_result_get_value(r)) == plan[i].size);
        CHECK(code(r) == plan[i].want);
    }
    lean_object *big = lean_alloc_sarray(1, LGTK_TRANSFER_CAP - 31, LGTK_TRANSFER_CAP - 31);
    CHECK(code(lgtk_mac_lean_transfer(LGTK_WRITE, 9, 0, big, 32)) == EFBIG);
    lean_dec(big);
    lean_dec(none);
    r = lgtk_mac_lean_now();
    CHECK(lean_io_result_is_ok(r) && lean_unbox(lean_io_result_get_value(r)) == 5000000000);
    lean_dec(r);
    return 0;
}

/* The time of an event, at the ends of what fits. UBSan sees a conversion that does not. */
static int stamps(void) {
    static const struct { double seconds; uint32_t stamped, stamp; } tries[] = {
        {0.0, 2, 0}, {-0.0, 2, 0}, {-1.0, 2, 0}, {-INFINITY, 2, 0}, {INFINITY, 2, 0}, {NAN, 2, 0},
        {1e300, 2, 0}, {1.7976931348623157e308, 2, 0}, {9007199254740.992, 2, 0}, {1e16, 2, 0},
        {0.0005, 1, 0}, {0.0015, 1, 1}, {1.0, 1, 1000}, {12.3456, 1, 12345},
        /* The wrap after 49.7 days, and the last whole number. */
        {4294967.2955, 1, UINT32_MAX}, {4294967.2965, 1, 0}, {4294968.2965, 1, 1000}, {9007199254740.990, 1, UINT32_MAX - 1}
    };
    for (size_t i = 0; i < sizeof tries / sizeof *tries; ++i) {
        lgtk_mac_event e = {.tag = LGTK_MAC_MOVE, .x = 5, .stamped = 77, .stamp = 88};
        lgtk_mac_stamp(tries[i].seconds, &e);
        if (e.stamped != tries[i].stamped || e.stamp != tries[i].stamp || e.x != 5 || e.precise || e.text[0]) {
            fprintf(stderr, "time %zu: %u %u\n", i, e.stamped, e.stamp);
            return 0;
        }
    }
    return 1;
}

int main(void) {
    lean_initialize_runtime_module();
    CHECK(menus() == 0 && trees() == 0 && transfers() == 0 && stamps());
    lean_object *lengthy = lean_alloc_string(LGTK_MAC_TITLE_BYTES + 2, LGTK_MAC_TITLE_BYTES + 2,
                                             LGTK_MAC_TITLE_BYTES + 1);
    memset((char *)lean_string_cstr(lengthy), 'a', LGTK_MAC_TITLE_BYTES + 1);
    ((char *)lean_string_cstr(lengthy))[LGTK_MAC_TITLE_BYTES + 1] = 0;
    CHECK(code(lgtk_mac_lean_open(100, 80, lengthy, 1)) == EINVAL && !opens);
    lean_dec(lengthy);
    lean_object *title = lean_mk_string("\xc3\xa9");
    CHECK(!ok(lgtk_mac_lean_open(0, 80, title, 1)));
    CHECK(ok(lgtk_mac_lean_open(100, 80, title, 0)) && opens == 1 && !abouts);
    CHECK(ok(lgtk_mac_lean_open(100, 80, title, 1)) && opens == 2 && abouts == 1);
    CHECK(ok(lgtk_mac_lean_configure(title, 1, 2, 3, 4)));
    CHECK(code(lgtk_mac_lean_configure(title, 2, 1, 3, 4)) == ENOTSUP);
    lean_dec(title);
    CHECK(ok(lgtk_mac_lean_drag_answer(1)) && code(lgtk_mac_lean_drag_answer(0)) == ENOTCONN);
    CHECK(answer(lgtk_mac_lean_fullscreen(1)) == 1 && answer(lgtk_mac_lean_fullscreen(1)) == 0);
    CHECK(answer(lgtk_mac_lean_fullscreen(0)) == 0 && code(lgtk_mac_lean_fullscreen(1)) == ENOTCONN);
    CHECK(ok(lgtk_mac_lean_ime(UINT32_MAX, UINT32_MAX, 0x80000000, INT32_MAX, 4)));
    CHECK(code(lgtk_mac_lean_ime(0, 0, 0, 0, 0)) == ENOTCONN);
    CHECK(ok(lgtk_mac_lean_pointer(12)) && shape == 12);
    CHECK(code(lgtk_mac_lean_pointer(13)) == EINVAL && code(lgtk_mac_lean_pointer(UINT32_MAX)) == EINVAL && shape == 12);
    CHECK(!ok(lgtk_mac_lean_close()));
    CHECK(code(lgtk_mac_lean_room()) == ENODEV);
    lean_object *space = lgtk_mac_lean_room();
    CHECK(lean_io_result_is_ok(space) &&
          lean_unbox_uint64(lean_io_result_get_value(space)) == ((uint64_t)1440 << 32 | 0x80000001));
    lean_dec(space);
    lean_object *woken = lgtk_mac_lean_wake();
    CHECK(lean_io_result_is_ok(woken) && lean_io_result_get_value(woken) == lean_box(0) && wakes == 1);
    lean_dec(woken);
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
    result = lgtk_mac_lean_next(10); /* the shortest text of an input method */
    CHECK(lean_io_result_is_ok(result));
    data = lean_ctor_get(lean_io_result_get_value(result), 0);
    CHECK(lean_sarray_size(data) == 24 && !memcmp(lean_sarray_cptr(data), "LTX1", 4));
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
    if (!revision) return groups || count ? EINVAL : 0;
    if (revision != UINT64_C(1) << 40) return ENOTSUP;
    return count == 2 && !strcmp(groups[0].title, "File") && groups[0].count == 2 &&
        !strcmp(groups[0].items[0].title, "Run \xce\xbb") && groups[0].items[0].tag == UINT32_MAX &&
        groups[0].items[0].enabled && !strcmp(groups[0].items[1].title, "Stop") &&
        !groups[0].items[1].tag && !groups[0].items[1].enabled &&
        !strcmp(groups[1].title, "Empty") && !groups[1].items && !groups[1].count ? 0 : EINVAL;
}

uint64_t lgtk_mac_now(void) { return UINT64_C(5000000000); }

int lgtk_mac_transfer(uint32_t op, uint64_t serial, uint64_t expiry,
                      const uint8_t *data, size_t length, uint32_t cap,
                      uint8_t **out, size_t *size) {
    if (op == LGTK_READ && serial >= 10) {
        /* An answer, a pending one, a size without bytes, and bytes beside an error. */
        *size = serial == 11 ? 0 : 32;
        *out = serial == 10 || serial == 13 ? calloc(1, 32) : NULL;
        return serial == 13 ? EIO : 0;
    }
    if (op != LGTK_WRITE || serial != 9 || expiry != lgtk_mac_now() ||
        length != 4 || memcmp(data, pixel, 4)) return EINVAL;
    *out = NULL;
    *size = (size_t)cap + 1;
    return 0;
}

int lgtk_mac_record(lgtk_mac_event *event, uint32_t ms, uint8_t **action, size_t *size) {
    *action = NULL;
    *size = 0;
    if (ms < 8 || ms > 10) return lgtk_mac_next(event, ms);
    *size = ms == 8 ? 128 : ms == 9 ? 23 : 24;
    *action = calloc(*size, 1);
    if (!*action) return ENOMEM;
    memcpy(*action, ms == 10 ? "LTX1" : "LAA1", 4);
    return 0;
}

int lgtk_mac_ax(uint64_t revision, const lgtk_ax_row *rows, size_t count) {
    if (revision == 7) return rows || count ? EINVAL : 0;
    return revision == 5 && count == 2 && rows[0].fields.role == 0x07070707 &&
        rows[1].fields.visible[3] == 0x07070707 && !strcmp(rows[0].label, "Name") &&
        !strcmp(rows[0].value, "\xce\xbb") && !*rows[1].label && !*rows[1].value ? 0 : EINVAL;
}
