/* Plan.md §3.4 B-9, R-NES-6. Portable ABI checks:
   cc -std=c11 -Wall -Wextra -Werror -Ic/macos Tests/Backend/AppKit.c -o /tmp/appkit-abi
   On macOS use scripts/macos-build.sh --test /tmp/appkit-test instead. */
#include "lgtk_appkit.h"
#include <errno.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef __APPLE__
#include <dispatch/dispatch.h>
#include <pthread.h>
#include <stdatomic.h>
#include <unistd.h>
extern int lgtk_test_select(void);
extern int lgtk_test_select_with(int type, double age);
extern int lgtk_test_bounds(uint32_t *out, int *resizable, const char *title);
extern int lgtk_test_zoom(void);
extern const void *lgtk_test_menu(void);
extern int lgtk_test_flags(uint16_t key);
extern int lgtk_test_app_row(int i, char *out, size_t size);
extern int lgtk_test_app_choose(int i);
extern int lgtk_test_command_q(void);
extern int lgtk_test_drag(char step, double x, double y, uint32_t mask, const char *const *names, size_t count);
extern int lgtk_test_drag_types(void);
extern int lgtk_test_opened(const char *const *names, size_t count);
extern int lgtk_test_screen(char step);
extern int lgtk_test_frame(int *full, int *able, double frame[4]);
extern int lgtk_test_type(uint16_t key, const char *chars, uint32_t flags, int repeat, const char *script);
extern int lgtk_test_release(uint16_t key);
extern int lgtk_test_leave(char step);
extern int lgtk_test_client(int *context, long ranges[4], double caret[4]);
extern int lgtk_test_typed(char *out, size_t size);
extern int lgtk_test_pointer(char step);
extern double lgtk_test_uptime(void);
extern int lgtk_test_shape(uint32_t *shape, uint32_t *own);
extern int lgtk_test_warp(double x, double y);
extern int lgtk_test_over(double x, double y, int *over, int *real);
extern int lgtk_test_front(int *whose, char *name, size_t size);
extern int lgtk_test_pinch(uint32_t phase, double x, double y, double magnification);
#endif

_Static_assert(sizeof(lgtk_mac_event) == 128, "event size");
_Static_assert(offsetof(lgtk_mac_event, x) == 16, "geometry offset");
_Static_assert(offsetof(lgtk_mac_event, scale64) == 32, "scale offset");
_Static_assert(offsetof(lgtk_mac_event, editor) == 44, "editor offset");
_Static_assert(offsetof(lgtk_mac_event, text) == 48, "key bytes offset");
_Static_assert(offsetof(lgtk_mac_event, stamped) == 40 && offsetof(lgtk_mac_event, stamp) == 44, "time offsets");
_Static_assert(LGTK_MAC_FLAGS == 16 && LGTK_MAC_APPEARANCE == 18 && LGTK_MAC_FULLSCREEN == 19 && LGTK_MAC_ABOUT == 23, "event tags");
_Static_assert(LGTK_MAC_FILES == 20 && LGTK_MAC_DRAG == 21 && LGTK_FILES == 8, "Mac.Files");
_Static_assert(LGTK_MAC_MAGNIFY == 22 && offsetof(lgtk_mac_event, dx) == 24, "Mac.Magnify");
_Static_assert(LGTK_MAC_SHAPES == 13, "Mac.Pointer.count");
_Static_assert(LGTK_CAUSE_MOUSE == 1 && LGTK_CAUSE_KEY == 2, "Mac.Service.causeCode");

#define CHECK(test) do { if (!(test)) { \
    fprintf(stderr, "AppKit test failed at %d: %s\n", __LINE__, #test); return 1; \
} } while (0)

#ifdef __APPLE__
extern int lgtk_test_cancel(uint32_t op);
extern int lgtk_test_types(char *out, size_t size);
/* Close the open panel as a user does, and wait for its answer. */
static int user_cancels(uint32_t op, uint64_t serial) {
    uint8_t *bytes = NULL;
    size_t size = 0;
    lgtk_mac_reply reply;
    CHECK(lgtk_test_cancel(op) == 0);
    for (int i = 0; i < 600; ++i) {
        lgtk_mac_event event;
        int code = lgtk_mac_next(&event, 10);
        CHECK(!code || code == EAGAIN);
        CHECK(lgtk_mac_transfer(LGTK_POLL, serial, 0, NULL, 0, 128, &bytes, &size) == 0);
        if (size) break;
    }
    CHECK(size == 32);
    memcpy(&reply, bytes, 32);
    free(bytes);
    CHECK(reply.serial == serial && reply.operation == op-2 && reply.status == 3);
    return 0;
}

/* Panels with a list of file types: what the panel allows, and lists that the shim refuses. */
static int panel_types(void) {
    static const struct { uint32_t op; const char *text; size_t length; const char *allowed; } good[] = {
        {LGTK_OPEN, "Open\0nes", 8, "nes"}, {LGTK_OPEN, "\0png\0pdf\0lgtkx9", 15, "png/pdf/lgtkx9"},
        {LGTK_SAVE, "Save\0nes", 8, "nes"}
    };
    static const struct { const char *text; size_t length; } bad[] = {
        {"Open\0", 5}, {"Open\0\0nes", 9}, {"Open\0nes\0", 9}, {"\0" "0123456789abcdefg", 18},
        {"\0a\0a\0a\0a\0a\0a\0a\0a\0a\0a\0a\0a\0a\0a\0a\0a\0a", 34}
    };
    uint8_t *bytes = NULL;
    size_t size = 0;
    char allowed[64];
    for (size_t i = 0; i < sizeof(good)/sizeof(*good); ++i) {
        uint64_t expiry = lgtk_mac_now() + UINT64_C(10000000000);
        CHECK(lgtk_mac_transfer(good[i].op, 20+i, expiry, (const uint8_t *)good[i].text, good[i].length, 32,
                                &bytes, &size) == 0 && !size && !bytes);
        CHECK(lgtk_test_types(allowed, sizeof allowed) == 0);
        if (strcmp(allowed, good[i].allowed)) fprintf(stderr, "panel allows %s\n", allowed);
        CHECK(!strcmp(allowed, good[i].allowed));
        CHECK(user_cancels(good[i].op, 20+i) == 0);
    }
    for (size_t i = 0; i < sizeof(bad)/sizeof(*bad); ++i)
        for (uint32_t op = LGTK_OPEN; op <= LGTK_DIRECTORY; ++op)
            CHECK(lgtk_mac_transfer(op, 90, lgtk_mac_now() + UINT64_C(10000000000),
                                    (const uint8_t *)bad[i].text, bad[i].length, 32,
                                    &bytes, &size) == EINVAL && !size && !bytes);
    CHECK(lgtk_test_types(allowed, sizeof allowed) == EINVAL); /* no panel is left */
    puts("AppKit panel file types OK");
    return 0;
}

static int transfers(void) {
    uint8_t *bytes = NULL;
    size_t size = 0;
    const uint8_t sample[] = "Private \xce\xbb";
    char allowed[8];
    lgtk_mac_reply reply;
    uint64_t expiry = lgtk_mac_now() + UINT64_C(10000000000);
    CHECK(lgtk_mac_transfer(LGTK_WRITE, 1, expiry, sample, sizeof(sample)-1, 32, &bytes, &size) == 0);
    CHECK(size == 32);
    memcpy(&reply, bytes, 32);
    free(bytes);
    CHECK(reply.status == 2 && reply.serial == 1 && reply.operation == 2);
    CHECK(lgtk_mac_transfer(LGTK_WRITE, 2, 0, NULL, 0, 32, &bytes, &size) == 0 && size == 32);
    memcpy(&reply, bytes, 32);
    free(bytes);
    CHECK(reply.status == 4);
    CHECK(lgtk_mac_transfer(LGTK_READ, 3, 0, NULL, 0, 32, &bytes, &size) == 0 && size == 32);
    memcpy(&reply, bytes, 32);
    free(bytes);
    CHECK(reply.status == 4 && !reply.length);
    CHECK(lgtk_mac_transfer(LGTK_READ, 4, 0, NULL, 0, 128, &bytes, &size) == 0);
    CHECK(size == 32+sizeof(sample)-1 && !memcmp(bytes+32, sample, sizeof(sample)-1));
    free(bytes);
    CHECK(lgtk_mac_transfer(LGTK_SAVE, 1, 0, NULL, 0, 128, &bytes, &size) == 0 && size == 32);
    memcpy(&reply, bytes, 32);
    free(bytes);
    CHECK(reply.status == 4 && reply.magic == 0x314e504c);
    for (uint32_t op = LGTK_OPEN; op <= LGTK_DIRECTORY; ++op) {
        expiry = lgtk_mac_now() + UINT64_C(10000000000);
        CHECK(lgtk_mac_transfer(op, op, expiry, sample, sizeof(sample)-1, 128, &bytes, &size) == 0);
        CHECK(!size && !bytes);
        CHECK(lgtk_mac_transfer(LGTK_REVOKE, op-1, 0, NULL, 0, 0, &bytes, &size) == ENOENT);
        CHECK(lgtk_test_types(allowed, sizeof allowed) == 0 && !strcmp(allowed, "*"));
        CHECK(user_cancels(op, op) == 0);
    }
    puts("AppKit private pasteboard, expiry, open/save/directory sheet cancellation OK");
    return 0;
}
#endif

#ifdef __APPLE__
extern int lgtk_test_ax(int installed);
static int bad_trees(uint64_t revision);
/* lgtk_test_ax(1) acts on it three times: press, focus and a new value. */
static const lgtk_ax_row rows[] = {
    {{.handle=1, .role=1, .children=3}, "Root", ""},
    {{.handle=2, .role=4, .mask=1, .bounds={0,0,2560,1280}}, "Go", ""},
    {{.handle=3, .role=6, .mask=6}, "Name", ""},
    {{.handle=4, .role=7, .mask=2, .flags=128}, "Secret", "•••"}
};
static int accessibility(void) {
    uint64_t revision = UINT64_C(0x100000001);
    CHECK(lgtk_mac_ax(revision, rows, 4) == 0);
    CHECK(lgtk_test_ax(1) == 0);
    CHECK(lgtk_mac_ax(revision+1, NULL, 0) == 0);
    CHECK(lgtk_test_ax(0) == 0);
    unsigned found = 0;
    for (size_t i = 0; i < LGTK_MAC_EVENTS; ++i) {
        lgtk_mac_event e;
        uint8_t *action = NULL;
        size_t n = 0;
        int code = lgtk_mac_record(&e, 0, &action, &n);
        if (code == EAGAIN) break;
        CHECK(code == 0);
        if (!action) continue;
        CHECK(found < 3 && n == (found == 2 ? 30 : 24));
        struct { uint32_t magic, bit; uint64_t revision, handle; } header;
        memcpy(&header, action, sizeof(header));
        CHECK(header.magic == 0x3141414c && header.revision == revision);
        CHECK(header.bit == (1u << found) && header.handle == (found ? 3 : 2));
        if (found == 2) CHECK(!memcmp(action+24, "\2\0\0\0\xce\xbb", 6));
        free(action);
        ++found;
    }
    CHECK(found == 3);
    CHECK(lgtk_mac_ax(revision+2, rows, 4) == 0 && lgtk_test_ax(1) == 0);
    CHECK(bad_trees(revision+2) == 0);
    CHECK(lgtk_mac_ax(revision+4, rows, 4) == 0 && lgtk_test_ax(1) == 0);
    return 0;
}
#endif

#ifdef __APPLE__
/* Every call, with arguments that are right: `want` is the answer without a window (ENOTCONN), or
   on the main thread, where waiting for the main queue would never end (EDEADLK). */
static int everywhere(int want) {
    uint8_t pixels[4] = {0}, *bytes = NULL;
    size_t size = 0;
    uint32_t mask = 0;
    lgtk_mac_event e;
    const lgtk_mac_item item = {"Run",1,1};
    const lgtk_mac_group group = {"File",&item,1};
    const lgtk_ax_row row = {{.handle=1}, "", ""};
    int slots = want == ENOTCONN ? ENOENT : want;
    CHECK(lgtk_mac_next(&e, 0) == want);
    CHECK(lgtk_mac_record(&e, 1000, &bytes, &size) == want && !bytes && !size);
    CHECK(lgtk_mac_close() == want && lgtk_mac_configure(NULL, 0, 0, 0, 0, 0) == want);
    CHECK(lgtk_mac_service(0, NULL, 0) == want && lgtk_mac_service(1, &group, 1) == want);
    CHECK(lgtk_mac_transfer(LGTK_READ, 1, 0, NULL, 0, 32, &bytes, &size) == want && !bytes && !size);
    CHECK(lgtk_mac_transfer(LGTK_FILES, 1, 0, NULL, 0, 32, &bytes, &size) == want && !bytes && !size);
    CHECK(lgtk_mac_drag_answer(1) == want);
    CHECK(lgtk_mac_fullscreen(1) == want && lgtk_mac_fullscreen(0) == want);
    CHECK(lgtk_mac_ime(1, 0, 0, 0, 0) == want && lgtk_mac_ime(0, 0, 0, 0, 0) == want);
    CHECK(lgtk_mac_pointer(0) == want && lgtk_mac_pointer(LGTK_MAC_SHAPES-1) == want);
    CHECK(lgtk_mac_ax(1, &row, 1) == want);
    CHECK(lgtk_mac_present(1, 1, pixels, 4) == want && lgtk_mac_readback(1, 1, pixels, 4) == want);
    CHECK(lgtk_mac_surface_busy(&mask) == want && lgtk_mac_surface_create(0, 1, 1) == want);
    CHECK(lgtk_mac_surface_write(0, 0, pixels, 4) == slots && lgtk_mac_surface_show(0) == want);
    CHECK(lgtk_mac_surface_clear() == (want == ENOTCONN ? 0 : want));
    return 0;
}

static void on_main(void *failed) {
    *(int *)failed = everywhere(EDEADLK) || lgtk_mac_open(1, 1, NULL, 0, 0) != EDEADLK;
}

/* Refused before anything is asked of the main thread, whether or not a window is open. */
static int arguments(void) {
    static const uint8_t lengthy[LGTK_MAC_TITLE_BYTES + 1];
    uint8_t byte[4] = {0}, *bytes = NULL;
    size_t size = 0;
    lgtk_mac_event e;
    const lgtk_mac_group group = {"File",NULL,0};
    const lgtk_ax_row row = {{.handle=1}, "", ""};
    CHECK(lgtk_mac_open(0, 1, NULL, 0, 0) == EINVAL && lgtk_mac_open(1, LGTK_MAC_SIDE+1, NULL, 0, 0) == EINVAL);
    CHECK(lgtk_mac_open(1, 1, NULL, 1, 0) == EINVAL && lgtk_mac_open(1, 1, lengthy, sizeof lengthy, 0) == EINVAL);
    CHECK(lgtk_mac_configure(NULL, 1, 0, 0, 0, 0) == EINVAL);
    CHECK(lgtk_mac_configure(lengthy, sizeof lengthy, 0, 0, 0, 0) == EINVAL);
    CHECK(lgtk_mac_configure(NULL, 0, LGTK_MAC_SIDE+1, 0, 0, 0) == EINVAL);
    CHECK(lgtk_mac_configure(NULL, 0, 0, 0, 0, LGTK_MAC_SIDE+1) == EINVAL);
    CHECK(lgtk_mac_configure(NULL, 0, 9, 0, 8, 0) == EINVAL && lgtk_mac_configure(NULL, 0, 0, 9, 0, 8) == EINVAL);
    CHECK(lgtk_mac_next(NULL, 0) == EINVAL && lgtk_mac_record(&e, 0, NULL, &size) == EINVAL);
    CHECK(lgtk_mac_record(&e, 0, &bytes, NULL) == EINVAL);
    CHECK(lgtk_mac_service(1, NULL, 1) == EINVAL && lgtk_mac_service(0, &group, 1) == EINVAL);
    CHECK(lgtk_mac_present(1, 1, NULL, 4) == EINVAL && lgtk_mac_present(0, 1, byte, 0) == EINVAL);
    CHECK(lgtk_mac_present(UINT32_MAX, UINT32_MAX, byte, 4) == EINVAL);
    CHECK(lgtk_mac_readback(1, 1, NULL, 4) == EINVAL && lgtk_mac_readback(0, 1, byte, 0) == EINVAL);
    CHECK(lgtk_mac_pointer(LGTK_MAC_SHAPES) == EINVAL && lgtk_mac_pointer(UINT32_MAX) == EINVAL);
    CHECK(lgtk_mac_ax(0, NULL, 0) == EINVAL && lgtk_mac_ax(1, NULL, 1) == EINVAL);
    CHECK(lgtk_mac_ax(1, &row, SIZE_MAX) == EINVAL);
    const struct { uint32_t op; uint64_t serial; const uint8_t *data; size_t length; uint32_t cap; } bad[] = {
        {0, 1, NULL, 0, 32}, {LGTK_FILES+1, 1, NULL, 0, 32}, {UINT32_MAX, 1, NULL, 0, 32}, /* no such call */
        {LGTK_READ, 0, NULL, 0, 32},                          /* no serial */
        {LGTK_WRITE, 1, NULL, 1, 32},                         /* a length without bytes */
        {LGTK_WRITE, 1, byte, LGTK_TRANSFER_CAP-31, 32},      /* too much */
        {LGTK_READ, 1, NULL, 0, 31}, {LGTK_READ, 1, NULL, 0, 0}, /* no room for the header */
        {LGTK_READ, 1, NULL, 0, LGTK_TRANSFER_CAP+1}, {LGTK_REVOKE, 1, NULL, 0, 32}
    };
    for (size_t i = 0; i < sizeof(bad)/sizeof(*bad); ++i)
        CHECK(lgtk_mac_transfer(bad[i].op, bad[i].serial, 0, bad[i].data, bad[i].length, bad[i].cap,
                                &bytes, &size) == EINVAL);
    CHECK(lgtk_mac_transfer(LGTK_READ, 1, 0, NULL, 0, 32, NULL, &size) == EINVAL);
    CHECK(lgtk_mac_transfer(LGTK_READ, 1, 0, NULL, 0, 32, &bytes, NULL) == EINVAL);
    CHECK(!bytes && !size);
    return 0;
}

/* Text that is not UTF-8. The menu that was there stays. */
static int encodings(void) {
    static const char *const bad[] = {"\xff", "a\xce", "\xed\xa0\x80", "\xc0\xaf"};
    const lgtk_mac_item items[] = {{"Run",3,1},{"Stop",1,0}};
    const lgtk_mac_group good = {"File",items,2};
    uint8_t *bytes = NULL;
    size_t size = 0;
    uint64_t expiry = lgtk_mac_now() + UINT64_C(10000000000);
    CHECK(lgtk_mac_service(6, &good, 1) == 0);
    for (size_t i = 0; i < sizeof(bad)/sizeof(*bad); ++i) {
        const lgtk_mac_item item = {bad[i],1,1};
        const lgtk_mac_group title = {bad[i],items,2}, label[] = {good, {"Edit",&item,1}};
        const uint8_t *text = (const uint8_t *)bad[i];
        CHECK(lgtk_mac_service(7, &title, 1) == EILSEQ && lgtk_mac_service(7, label, 2) == EILSEQ);
        for (uint32_t op = LGTK_WRITE; op <= LGTK_DIRECTORY; ++op)
            CHECK(lgtk_mac_transfer(op, 9, expiry, text, strlen(bad[i]), 32, &bytes, &size) == EILSEQ);
        CHECK(!bytes && !size);
    }
    CHECK(lgtk_test_select() == 0);
    return 0;
}

/* The queue holds this choice from the menu. */
static int chosen(uint32_t tag, uint32_t revision) {
    lgtk_mac_event e;
    while (lgtk_mac_next(&e, 0) == 0)
        if (e.tag == LGTK_MAC_MENU && e.code == tag && e.modifiers == revision && !e.repeat) return 1;
    return 0;
}

/* A new revision of the same rows keeps the menu, which may be open. Other rows replace it.
   The title is not "Edit", because macOS adds rows of its own there. */
static int same_menu(void) {
    const lgtk_mac_item items[] = {{"Run",3,1},{"Stop",1,0}}, other[] = {{"Run",4,1},{"Stop",1,0}};
    const lgtk_mac_group group = {"File",items,2}, title = {"Play",items,2}, tag = {"Play",other,2};
    CHECK(lgtk_mac_service(10, &group, 1) == 0);
    const void *menu = lgtk_test_menu();
    CHECK(menu && lgtk_test_select() == 0);
    CHECK(lgtk_mac_service(11, &group, 1) == 0 && lgtk_test_menu() == menu);
    CHECK(chosen(3, 10)); /* Chosen before the new revision. */
    CHECK(lgtk_test_select() == 0 && chosen(3, 11));
    CHECK(lgtk_mac_service(12, &title, 1) == 0 && lgtk_test_menu() != menu);
    menu = lgtk_test_menu();
    CHECK(lgtk_mac_service(13, &tag, 1) == 0 && lgtk_test_menu() != menu);
    CHECK(lgtk_test_select() == 0 && chosen(4, 13));
    puts("AppKit menu that stays OK");
    return 0;
}

/* What a menu record says about its cause, for made events: the numbers are of NSEventType. That
   AppKit has the click or the key as its current event is not shown here. */
static int causes(void) {
    const struct { int type; double age; int32_t cause; } tries[] = {
        {2, 0, LGTK_CAUSE_MOUSE}, {4, 0, LGTK_CAUSE_MOUSE},      /* left and right button up */
        {10, 0, LGTK_CAUSE_KEY},                                 /* key down */
        {1, 0, LGTK_CAUSE_OTHER}, {3, 0, LGTK_CAUSE_OTHER},      /* left and right button down */
        {5, 0, LGTK_CAUSE_OTHER}, {11, 0, LGTK_CAUSE_OTHER},     /* moved, key up */
        {2, 1.5, LGTK_CAUSE_MOUSE}, {10, 1.5, LGTK_CAUSE_KEY},   /* the menu takes a moment */
        {2, 2.5, LGTK_CAUSE_OTHER}, {10, 2.5, LGTK_CAUSE_OTHER}  /* too long ago */
    };
    const lgtk_mac_item items[] = {{"Run",3,1},{"Stop",1,0}};
    const lgtk_mac_group group = {"File",items,2};
    CHECK(lgtk_mac_service(14, &group, 1) == 0);
    for (size_t i = 0; i < sizeof(tries)/sizeof(*tries); ++i) {
        const lgtk_mac_event want = {.tag = LGTK_MAC_MENU, .code = 3, .modifiers = 14, .x = tries[i].cause};
        lgtk_mac_event e;
        int seen = 0;
        CHECK(lgtk_test_select_with(tries[i].type, tries[i].age) == 0);
        while (lgtk_mac_next(&e, 0) == 0)
            if (e.tag == LGTK_MAC_MENU) {
                if (memcmp(&e, &want, sizeof e)) {
                    fprintf(stderr, "AppKit cause %zu is %d, not %d\n", i, e.x, want.x);
                    return 1;
                }
                ++seen;
            }
        CHECK(seen == 1);
    }
    puts("AppKit cause of a menu choice OK");
    return 0;
}

/* The modifier keys are told. A change of flags without one is not, because the decoder refuses it. */
static int modifier_keys(void) {
    lgtk_mac_event e;
    int seen = 0;
    while (lgtk_mac_next(&e, 0) == 0) {}
    CHECK(lgtk_test_flags(0) == 0 && lgtk_test_flags(53) == 0 && lgtk_test_flags(64) == 0);
    CHECK(lgtk_test_flags(54) == 0 && lgtk_test_flags(63) == 0);
    while (lgtk_mac_next(&e, 0) == 0)
        if (e.tag == LGTK_MAC_FLAGS) {
            CHECK(e.code == (seen ? 63 : 54) && e.modifiers & 0x100000);
            ++seen;
        }
    CHECK(seen == 2);
    return 0;
}

/* The answer of a transfer without text, or 0 for anything else. */
static uint32_t status(uint32_t op, uint64_t serial, uint64_t expiry, uint32_t cap) {
    uint8_t *bytes = NULL;
    size_t size = 0;
    lgtk_mac_reply reply = {0};
    if (lgtk_mac_transfer(op, serial, expiry, (const uint8_t *)"ab", op == LGTK_READ ? 0 : 2, cap, &bytes, &size)
        || size != sizeof reply) { free(bytes); return 0; }
    memcpy(&reply, bytes, sizeof reply);
    free(bytes);
    return reply.serial == serial && !reply.length ? reply.status : 0;
}

/* A text that does not fit, an answer nobody waits for, and a panel taken back. */
static int transfer_order(void) {
    uint8_t *bytes = NULL;
    size_t size = 0;
    uint64_t expiry = lgtk_mac_now() + UINT64_C(10000000000);
    CHECK(status(LGTK_WRITE, 1, expiry, 32) == 2);
    CHECK(status(LGTK_READ, 2, 0, 33) == 4);
    CHECK(lgtk_mac_transfer(LGTK_READ, 3, 0, NULL, 0, 34, &bytes, &size) == 0 && size == 34);
    CHECK(!memcmp(bytes+32, "ab", 2));
    free(bytes);
    CHECK(status(LGTK_WRITE, 4, expiry, 32) == 2);
    CHECK(lgtk_mac_transfer(LGTK_WRITE, 5, expiry, NULL, 0, 32, &bytes, &size) == 0);
    free(bytes);
    CHECK(status(LGTK_READ, 6, 0, 32) == 2); /* empty text is text */
    CHECK(lgtk_mac_transfer(LGTK_POLL, 7, 0, NULL, 0, 32, &bytes, &size) == ENOENT);
    CHECK(lgtk_mac_transfer(LGTK_REVOKE, 7, 0, NULL, 0, 0, &bytes, &size) == ENOENT);
    CHECK(lgtk_mac_transfer(LGTK_SAVE, 7, expiry, NULL, 0, 32, &bytes, &size) == 0 && !size);
    CHECK(status(LGTK_OPEN, 8, expiry, 32) == 4); /* one panel at a time */
    CHECK(lgtk_mac_transfer(LGTK_POLL, 8, 0, NULL, 0, 32, &bytes, &size) == ENOENT);
    CHECK(lgtk_mac_transfer(LGTK_REVOKE, 7, 0, NULL, 0, 0, &bytes, &size) == 0 && !size);
    CHECK(lgtk_mac_transfer(LGTK_POLL, 7, 0, NULL, 0, 32, &bytes, &size) == ENOENT);
    return 0;
}

/* Rows that are no preorder of one tree, or not UTF-8. Nothing of them is installed. */
static int bad_trees(uint64_t revision) {
    const lgtk_ax_row
        no_handle[] = {{{.children=1}, "", ""}, {{.handle=2}, "", ""}},
        two_roots[] = {{{.handle=1}, "", ""}, {{.handle=2}, "", ""}},
        too_few[] = {{{.handle=1, .children=2}, "", ""}, {{.handle=2}, "", ""}},
        huge[] = {{{.handle=1, .children=UINT32_MAX}, "", ""}},
        /* Each count is possible where it stands, but the root never gets its second child. */
        unfinished[] = {{{.handle=1, .children=2}, "", ""}, {{.handle=2, .children=1}, "", ""},
                        {{.handle=3}, "", ""}},
        label[] = {{{.handle=1, .children=1}, "", ""}, {{.handle=2}, "\xff", ""}},
        value[] = {{{.handle=1, .flags=128}, "", "a\xce"}},
        fine[] = {{{.handle=1, .role=UINT32_MAX, .flags=4}, "", "\xff"}};
    const struct { const lgtk_ax_row *rows; size_t count; int code; } bad[] = {
        {no_handle, 2, EINVAL}, {two_roots, 2, EINVAL}, {too_few, 2, EINVAL}, {huge, 1, EINVAL},
        {unfinished, 3, EINVAL}, {label, 2, EILSEQ}, {value, 1, EILSEQ}
    };
    CHECK(lgtk_mac_ax(revision, fine, 1) == EINVAL && lgtk_mac_ax(revision-1, fine, 1) == EINVAL);
    for (size_t i = 0; i < sizeof(bad)/sizeof(*bad); ++i)
        CHECK(lgtk_mac_ax(revision+1, bad[i].rows, bad[i].count) == bad[i].code);
    CHECK(lgtk_test_ax(1) == 0); /* the tree before them is still there */
    /* An unknown role, and a value that no flag announces and nobody reads. */
    CHECK(lgtk_mac_ax(revision+1, fine, 1) == 0);
    return 0;
}

/* The size that the last geometry event reports, 0 if there is none. */
static uint32_t resized(void) {
    lgtk_mac_event e;
    uint32_t size = 0;
    while (!lgtk_mac_next(&e, 200))
        if (e.tag == LGTK_MAC_GEOMETRY) size = (uint32_t)(e.x / 64) << 16 | (uint32_t)(e.y / 64);
    return size;
}

/* A window of the largest size keeps it and lies between the menu bar and the Dock. */
static int room(void) {
    uint32_t w = 0, h = 0;
    CHECK(lgtk_mac_room(NULL, &h) == EINVAL && lgtk_mac_room(&w, &h) == 0);
    CHECK(w >= 640 && h >= 400 && w <= LGTK_MAC_SIDE && h <= LGTK_MAC_SIDE);
    CHECK(lgtk_mac_open(w, h, NULL, 0, 0) == 0);
    CHECK(resized() == (w << 16 | h));
    CHECK(lgtk_mac_close() == 0);
    printf("AppKit room for a window OK: %ux%u\n", w, h);
    return 0;
}

/* Title and bounds, on a window of its own. */
static int settings(void) {
    static const uint8_t bad[] = {255}, name[] = "Game \xce\xbb";
    const size_t length = sizeof(name) - 1;
    uint32_t b[4];
    int resizable = 0;
    CHECK(lgtk_mac_open(300, 200, NULL, 0, 0) == 0 && resized() == (300u << 16 | 200));
    CHECK(lgtk_mac_configure(bad, 1, 0, 0, 0, 0) == EILSEQ);
    CHECK(lgtk_test_bounds(b, &resizable, "") == 0 && resizable && b[0] == 10000 && b[1] == 10000);
    /* Bounds around the size change nothing but the bounds. */
    CHECK(lgtk_mac_configure(name, length, 250, 150, 400, 320) == 0);
    CHECK(lgtk_test_bounds(b, &resizable, (const char *)name) == 0 && resizable);
    CHECK(b[0] == 400 && b[1] == 320 && b[2] == 250 && b[3] == 150 && !resized());
    /* The zoom button stays inside them. */
    CHECK(lgtk_test_zoom() == 0 && resized() == (400u << 16 | 320));
    /* A window of one size. The content moves to it, and zooming does nothing. */
    CHECK(lgtk_mac_configure(name, length, 280, 160, 280, 160) == 0 && resized() == (280u << 16 | 160));
    CHECK(lgtk_test_bounds(b, &resizable, (const char *)name) == 0 && !resizable);
    CHECK(lgtk_test_zoom() == 0 && !resized());
    /* And back. */
    CHECK(lgtk_mac_configure(NULL, 0, 320, 0, 0, 0) == 0 && resized() == (320u << 16 | 160));
    CHECK(lgtk_test_bounds(b, &resizable, "") == 0 && resizable && b[0] == 10000 && b[2] == 320);
    CHECK(lgtk_mac_close() == 0);
    puts("AppKit title and size bounds OK");
    return 0;
}

/* The first menu: its rows, the keys with their modifiers, and what each row calls on whom. */
static int app_rows(const char *name, int about) {
    char want[7][300], row[300];
    snprintf(want[0], sizeof *want, "About %s||0|%s", name,
             about ? "tellAbout:|item" : "orderFrontStandardAboutPanel:|app");
    snprintf(want[1], sizeof *want, "-");
    snprintf(want[2], sizeof *want, "Hide %s|h|100000|hide:|app", name);
    snprintf(want[3], sizeof *want, "Hide Others|h|180000|hideOtherApplications:|app");
    snprintf(want[4], sizeof *want, "Show All||0|unhideAllApplications:|app");
    snprintf(want[5], sizeof *want, "-");
    snprintf(want[6], sizeof *want, "Quit %s|q|100000|requestClose:|item", name);
    for (int i = 0; i < 7; ++i) {
        CHECK(lgtk_test_app_row(i, row, sizeof row) == 0);
        if (strcmp(row, want[i])) {
            fprintf(stderr, "AppKit application menu: row %d is %s, not %s\n", i, row, want[i]);
            return 1;
        }
    }
    CHECK(lgtk_test_app_row(7, row, sizeof row) == ENOENT);
    return 0;
}

/* The queue holds a record with this tag and nothing else in it. */
static int told(uint32_t tag) {
    const lgtk_mac_event want = {.tag = tag};
    lgtk_mac_event e;
    while (lgtk_mac_next(&e, 200) == 0)
        if (e.tag == tag) return !memcmp(&e, &want, sizeof e);
    return 0;
}

/* The application menu is there from the start, without a menu of the program and beside one. Quit only
   asks, so the window stays. After closing, the bar is the one from before. The row that opens the
   standard panel is not chosen here. */
static int app_menu(const char *program) {
    const char *slash = strrchr(program, '/'), *name = slash ? slash + 1 : program;
    const lgtk_mac_item items[] = {{"Run",3,1},{"Stop",1,0}};
    const lgtk_mac_group group = {"File",items,2};
    const void *before = lgtk_test_menu();
    for (int about = 0; about < 2; ++about) {
        CHECK(lgtk_mac_open(120, 90, NULL, 0, about) == 0 && app_rows(name, about) == 0);
        const void *bar = lgtk_test_menu();
        CHECK(bar != before && lgtk_test_select() == ENOENT);
        CHECK(lgtk_mac_service(1, NULL, 0) == 0 && lgtk_test_menu() == bar); /* it looks the same */
        CHECK(lgtk_test_app_choose(6) == 0 && told(LGTK_MAC_CLOSE_REQUEST));
        CHECK(lgtk_test_command_q() == 0 && told(LGTK_MAC_CLOSE_REQUEST));
        CHECK(lgtk_mac_service(2, &group, 1) == 0 && lgtk_test_menu() != bar);
        CHECK(app_rows(name, about) == 0 && lgtk_test_select() == 0 && chosen(3, 2));
        bar = lgtk_test_menu();
        CHECK(lgtk_mac_service(3, &group, 1) == 0 && lgtk_test_menu() == bar);
        CHECK(lgtk_test_app_choose(6) == 0 && told(LGTK_MAC_CLOSE_REQUEST));
        if (about) CHECK(lgtk_test_app_choose(0) == 0 && told(LGTK_MAC_ABOUT));
        CHECK(lgtk_mac_service(4, NULL, 0) == 0 && lgtk_test_menu() != bar);
        CHECK(app_rows(name, about) == 0 && lgtk_test_select() == ENOENT);
        CHECK(lgtk_mac_close() == 0 && lgtk_test_menu() == before);
    }
    puts("AppKit application menu OK");
    return 0;
}

/* Files over the window. */

/* The next record about files, which must be all that is in the queue about them. Others are passed over. */
static int noticed(lgtk_mac_event want) {
    lgtk_mac_event e;
    int seen = 0;
    while (lgtk_mac_next(&e, 0) == 0)
        if (e.tag == LGTK_MAC_FILES || e.tag == LGTK_MAC_DRAG) {
            if (memcmp(&e, &want, sizeof e)) {
                fprintf(stderr, "AppKit files: tag %u code %u kind %u at %d,%d\n", e.tag, e.code, e.repeat, e.x, e.y);
                return 0;
            }
            ++seen;
        }
    if (seen != (want.tag != 0)) fprintf(stderr, "AppKit files: %d records\n", seen);
    return seen == (want.tag != 0);
}

static int over(int x, int y) {
    return noticed((lgtk_mac_event){.tag = LGTK_MAC_DRAG, .code = 1, .x = 64*x, .y = 64*y});
}

static int dropped(uint32_t serial, int x, int y) {
    return noticed((lgtk_mac_event){.tag = LGTK_MAC_FILES, .code = serial, .repeat = 1, .x = 64*x, .y = 64*y});
}

/* The status of the reply for this drop, 0 for a wrong one. The end of each name, after the last separator,
   goes to `ends`, one per line. */
static uint32_t names_of(uint32_t serial, uint32_t cap, char *ends) {
    uint8_t *bytes = NULL;
    size_t size = 0;
    lgtk_mac_reply r;
    *ends = 0;
    if (lgtk_mac_transfer(LGTK_FILES, serial, 0, NULL, 0, cap, &bytes, &size) || size < 32) return 0;
    memcpy(&r, bytes, 32);
    int good = r.magic == 0x3146504c && r.operation == 1 && r.serial == serial && !r.reserved &&
        size == 32 + (size_t)r.length && (r.status == 2 || (r.status == 4 && !r.length));
    for (size_t at = 32, start = 32; good && at < size; ++at)
        if (bytes[at] == '\n') {
            size_t end = at;
            good = at - start > 8 && !memcmp(bytes + start, "file:///", 8);
            while (good && end > start && bytes[end - 1] != '/') --end;
            if (good) strncat(ends, (const char *)bytes + end, at + 1 - end);
            start = at + 1;
        } else if (at + 1 == size) good = 0;
    if (!good && size > 32) fprintf(stderr, "AppKit names: %.*s\n", (int)(size - 32), (const char *)bytes + 32);
    free(bytes);
    return good ? r.status : 0;
}

/* A drag from the beginning up to an answer for its place. */
static int offered(int x, int y, int takes) {
    CHECK(lgtk_test_drag('e', x, y, 1, NULL, 0) == 0); /* nothing before the first answer */
    CHECK(over(x, y) && lgtk_mac_drag_answer(takes) == 0);
    CHECK(lgtk_test_drag('u', x, y, 1, NULL, 0) == takes && over(x, y));
    return 0;
}

static int drops(void) {
    static const char *const files[] = {"a b.pdf", "\xc3\xb8\xe6\x97\xa5.pdf", "a\nb"};
    char dir[] = "/tmp/lgtk-drop.XXXXXX", path[3][64], ref[70], ends[4096];
    const char *names[100];
    const uint32_t cap = LGTK_TRANSFER_CAP;
    CHECK(mkdtemp(dir));
    for (int i = 0; i < 3; ++i) {
        snprintf(path[i], sizeof path[i], "%s/%s", dir, files[i]);
        FILE *f = fopen(path[i], "w");
        CHECK(f && !fclose(f));
        names[i] = path[i];
    }
    CHECK(lgtk_mac_open(200, 100, NULL, 0, 0) == 0 && lgtk_test_drag_types() == 0);
    CHECK(noticed((lgtk_mac_event){0}));

    /* Without an answer nothing is taken, whatever AppKit calls. */
    CHECK(lgtk_test_drag('e', 10, 20, 1, names, 1) == 0 && lgtk_test_drag('u', 11, 20, 1, names, 1) == 0);
    CHECK(lgtk_test_drag('d', 11, 20, 1, names, 1) == 0 && lgtk_test_drag('p', 11, 20, 1, names, 1) == 0);
    CHECK(over(11, 20));
    /* A view that takes no files. */
    CHECK(offered(10, 20, 0) == 0 && lgtk_test_drag('d', 10, 20, 1, names, 1) == 0 && noticed((lgtk_mac_event){0}));

    /* One file, right after a refused drag. Its names are given once. */
    CHECK(offered(10, 20, 1) == 0 && lgtk_test_drag('d', 12, 21, 1, names, 1) == 1);
    CHECK(dropped(1, 12, 21) && names_of(1, cap, ends) == 2);
    if (strcmp(ends, "a%20b.pdf\n")) fprintf(stderr, "AppKit names end in %s\n", ends);
    CHECK(!strcmp(ends, "a%20b.pdf\n") && names_of(1, cap, ends) == 4);
    /* The drop ended the drag. */
    CHECK(lgtk_mac_drag_answer(1) == 0 && lgtk_test_drag('u', 10, 20, 1, names, 1) == 0 && over(10, 20));

    /* Several, in order. These characters have one spelling only, so the file system keeps them. */
    CHECK(offered(10, 20, 1) == 0 && lgtk_test_drag('d', 10, 20, 1, names, 3) == 1);
    CHECK(dropped(2, 10, 20) && names_of(2, cap, ends) == 2);
    if (strcmp(ends, "a%20b.pdf\n%C3%B8%E6%97%A5.pdf\na%0Ab\n")) fprintf(stderr, "AppKit names end in %s\n", ends);
    CHECK(!strcmp(ends, "a%20b.pdf\n%C3%B8%E6%97%A5.pdf\na%0Ab\n"));

    /* A reference URL comes as a path. */
    snprintf(ref, sizeof ref, "ref:%s", path[0]);
    names[0] = ref;
    CHECK(offered(10, 20, 1) == 0 && lgtk_test_drag('d', 10, 20, 1, names, 1) == 1);
    CHECK(dropped(3, 10, 20) && names_of(3, cap, ends) == 2 && !strcmp(ends, "a%20b.pdf\n"));
    names[0] = path[0];

    /* A later drop takes the place of one that was not fetched. */
    CHECK(offered(10, 20, 1) == 0 && lgtk_test_drag('d', 10, 20, 1, names, 1) == 1 && dropped(4, 10, 20));
    CHECK(offered(10, 20, 1) == 0 && lgtk_test_drag('d', 10, 20, 1, names + 1, 1) == 1 && dropped(5, 10, 20));
    CHECK(names_of(4, cap, ends) == 4 && names_of(6, cap, ends) == 4);
    CHECK(names_of(5, cap, ends) == 2 && !strcmp(ends, "%C3%B8%E6%97%A5.pdf\n"));

    /* No room for the names, no file URL, too many files, too many bytes. */
    CHECK(offered(10, 20, 1) == 0 && lgtk_test_drag('d', 10, 20, 1, names, 1) == 1 && dropped(6, 10, 20));
    CHECK(names_of(6, 40, ends) == 4);
    names[0] = "https://example.org/a";
    CHECK(offered(10, 20, 1) == 0 && lgtk_test_drag('d', 10, 20, 1, names, 1) == 0 && dropped(7, 10, 20));
    CHECK(names_of(7, cap, ends) == 4);
    for (int i = 0; i < 100; ++i) names[i] = path[0];
    CHECK(offered(10, 20, 1) == 0 && lgtk_test_drag('d', 10, 20, 1, names, 65) == 0 && dropped(8, 10, 20));
    CHECK(names_of(8, cap, ends) == 4);
    char lengthy[64 + 200];
    snprintf(lengthy, sizeof lengthy, "%s/%0200d", dir, 0);
    FILE *f = fopen(lengthy, "w");
    CHECK(f && !fclose(f));
    for (int i = 0; i < 64; ++i) names[i] = lengthy;
    CHECK(offered(10, 20, 1) == 0 && lgtk_test_drag('d', 10, 20, 1, names, 64) == 0 && dropped(9, 10, 20));
    CHECK(names_of(9, cap, ends) == 4);

    /* A drag that leaves. An answer to one of its places does not count for the next drag. */
    CHECK(offered(10, 20, 1) == 0 && lgtk_test_drag('x', 0, 0, 1, NULL, 0) == 0);
    CHECK(noticed((lgtk_mac_event){.tag = LGTK_MAC_DRAG}));
    CHECK(lgtk_mac_drag_answer(1) == 0 && lgtk_test_drag('d', 10, 20, 1, names, 1) == 0);
    CHECK(lgtk_test_drag('e', 10, 20, 1, NULL, 0) == 0 && over(10, 20));
    CHECK(lgtk_test_drag('x', 0, 0, 1, NULL, 0) == 0 && lgtk_test_drag('e', 30, 40, 1, NULL, 0) == 0);
    CHECK(lgtk_mac_drag_answer(1) == 0 && lgtk_test_drag('u', 30, 40, 1, NULL, 0) == 0);
    CHECK(over(30, 40) && lgtk_mac_drag_answer(1) == 0 && lgtk_test_drag('u', 30, 40, 1, NULL, 0) == 1);
    /* A source that only allows to move the file (16) gets no copy. */
    CHECK(lgtk_test_drag('u', 30, 40, 16, NULL, 0) == 0);

    /* Only the newest place waits, and a drop does not wait behind it. */
    for (int i = 0; i < LGTK_MAC_EVENTS + 10; ++i) CHECK(lgtk_test_drag('u', i % 50, 40, 1, NULL, 0) == 1);
    CHECK(over((LGTK_MAC_EVENTS + 9) % 50, 40));
    CHECK(lgtk_test_drag('u', 1, 1, 1, NULL, 0) == 1 && lgtk_test_drag('d', 2, 2, 1, names, 1) == 1);
    CHECK(dropped(10, 2, 2));

    /* The place is from the top, also when the window has another height. */
    CHECK(lgtk_mac_configure(NULL, 0, 200, 160, 200, 160) == 0 && resized() == (200u << 16 | 160));
    CHECK(lgtk_test_drag('e', 10, 20, 1, NULL, 0) == 0 && over(10, 20));

    /* Closing drops the names and the answer. */
    CHECK(lgtk_mac_drag_answer(1) == 0 && lgtk_test_drag('d', 10, 20, 1, names, 1) == 1);
    CHECK(lgtk_mac_close() == 0 && lgtk_mac_drag_answer(1) == ENOTCONN);
    CHECK(lgtk_mac_open(200, 100, NULL, 0, 0) == 0 && noticed((lgtk_mac_event){0}));
    CHECK(names_of(11, cap, ends) == 4 && lgtk_test_drag('p', 10, 20, 1, names, 1) == 0);
    CHECK(lgtk_mac_close() == 0);
    for (int i = 0; i < 3; ++i) CHECK(unlink(path[i]) == 0);
    CHECK(unlink(lengthy) == 0 && rmdir(dir) == 0);
    puts("AppKit file drops OK");
    return 0;
}

/* The serial of the next batch of files opened with the app, 0 if there is none. Nothing else about files may
   wait. `first` is set if the geometry of the window came in the same wait, which must be before the batch. */
static uint32_t waiting(int *first) {
    lgtk_mac_event e;
    uint32_t serial = 0;
    *first = 0;
    while (lgtk_mac_next(&e, 0) == 0) {
        if (e.tag == LGTK_MAC_GEOMETRY && !serial) *first = 1;
        if (e.tag != LGTK_MAC_FILES && e.tag != LGTK_MAC_DRAG) continue;
        const lgtk_mac_event want = {.tag = LGTK_MAC_FILES, .code = e.code, .repeat = 2};
        if (serial || !e.code || memcmp(&e, &want, sizeof e)) {
            fprintf(stderr, "AppKit opened: tag %u code %u kind %u\n", e.tag, e.code, e.repeat);
            return 0;
        }
        serial = e.code;
    }
    return serial;
}

/* The next batch has this status and these names, and is given once. */
static int batch(uint32_t status, const char *want) {
    char ends[8192];
    int first;
    uint32_t serial = waiting(&first), code = names_of(serial, LGTK_TRANSFER_CAP, ends);
    if (code != status || strcmp(ends, want)) fprintf(stderr, "AppKit opened: status %u, names\n%s", code, ends);
    return serial && code == status && !strcmp(ends, want) && names_of(serial, LGTK_TRANSFER_CAP, ends) == 4;
}

/* Files opened with the app, as AppKit tells the delegate. The files need not exist. */
static int opened(void) {
    static const char *const three[] = {"/tmp/z.lgtk", "/tmp/a b.lgtk", "/tmp/m.lgtk"};
    static const char *const alone[] = {"/tmp/\xc3\xb8\xe6\x97\xa5.lgtk"}, *const broken[] = {"/tmp/a\nb.lgtk"};
    static char paths[70][24], all[70 * 24], lengthy[3000];
    const char *many[70], *big[2] = {lengthy, lengthy};
    char ends[4096];
    int first;
    for (int i = 0; i < 70; ++i) {
        snprintf(paths[i], sizeof paths[i], "/nowhere/%d", i);
        many[i] = paths[i];
        if (i < 64) snprintf(all + strlen(all), sizeof all - strlen(all), "%d\n", i);
    }

    /* Before there is a window: two batches wait in order, and the first one comes after the geometry. */
    CHECK(lgtk_test_opened(three, 3) == 0 && lgtk_test_opened(alone, 1) == 0);
    CHECK(lgtk_mac_open(200, 100, NULL, 0, 0) == 0);
    uint32_t serial = waiting(&first);
    CHECK(serial && first);
    CHECK(waiting(&first) == 0); /* the second waits until the first is fetched */
    CHECK(names_of(serial, LGTK_TRANSFER_CAP, ends) == 2 && !strcmp(ends, "z.lgtk\na%20b.lgtk\nm.lgtk\n"));
    CHECK(names_of(serial, LGTK_TRANSFER_CAP, ends) == 4);
    CHECK(batch(2, "%C3%B8%E6%97%A5.lgtk\n") && waiting(&first) == 0);

    /* In a window. The line break stays escaped, and so does not end a line. */
    CHECK(lgtk_test_opened(broken, 1) == 0 && lgtk_test_opened(three, 3) == 0 && lgtk_test_opened(alone, 1) == 0);
    CHECK(batch(2, "a%0Ab.lgtk\n") && batch(2, "z.lgtk\na%20b.lgtk\nm.lgtk\n") && batch(2, "%C3%B8%E6%97%A5.lgtk\n"));
    CHECK(waiting(&first) == 0);

    /* What is no file goes to the client too, whose decoder refuses it. */
    static const char *const site[] = {"lgtk://example.org/a"};
    uint8_t *bytes = NULL;
    size_t size = 0;
    CHECK(lgtk_test_opened(site, 1) == 0 && (serial = waiting(&first)));
    CHECK(lgtk_mac_transfer(LGTK_FILES, serial, 0, NULL, 0, LGTK_TRANSFER_CAP, &bytes, &size) == 0);
    CHECK(size == 32 + 21 && !memcmp(bytes + 32, "lgtk://example.org/a\n", 21));
    free(bytes);

    /* 64 fit, and one batch without names tells of all the others. Then there is room again. */
    CHECK(lgtk_test_opened(many, 70) == 0 && lgtk_test_opened(three, 3) == 0);
    CHECK(batch(2, all) && batch(4, "") && waiting(&first) == 0);
    CHECK(lgtk_test_opened(many, 60) == 0 && lgtk_test_opened(many + 60, 4) == 0 && lgtk_test_opened(many, 1) == 0);
    CHECK(waiting(&first) != 0);

    /* The files outlive a window that did not fetch them. */
    CHECK(lgtk_mac_close() == 0 && lgtk_mac_open(200, 100, NULL, 0, 0) == 0);
    all[strlen(all) - strlen("60\n61\n62\n63\n")] = 0;
    CHECK(batch(2, all) && batch(2, "60\n61\n62\n63\n") && batch(4, "") && waiting(&first) == 0);

    /* Too many bytes: the test build keeps 4096. */
    snprintf(lengthy, sizeof lengthy, "lgtk:///%02900d", 7);
    CHECK(lgtk_test_opened(big, 2) == 0 && (serial = waiting(&first)));
    CHECK(lgtk_mac_transfer(LGTK_FILES, serial, 0, NULL, 0, LGTK_TRANSFER_CAP, &bytes, &size) == 0);
    CHECK(size == 32 + strlen(lengthy) + 1);
    free(bytes);
    CHECK(batch(4, "") && waiting(&first) == 0);
    CHECK(lgtk_mac_close() == 0);
    puts("AppKit files opened with the app OK");
    return 0;
}

/* The next report about full screen, which must be the only one that waits: 0 or 1, -1 if none comes in
   `ms`, and -2 for anything else. `sized` is set if a geometry came before it. */
static int reported(uint32_t ms, int *sized) {
    const uint64_t end = lgtk_mac_now() + ms * UINT64_C(1000000);
    lgtk_mac_event e;
    int found = -1, code;
    *sized = 0;
    do {
        while (!(code = lgtk_mac_next(&e, found < 0 && ms ? 50 : 0))) {
            if (e.tag == LGTK_MAC_GEOMETRY && found < 0) *sized = 1;
            if (e.tag != LGTK_MAC_FULLSCREEN) continue;
            const lgtk_mac_event want = {.tag = LGTK_MAC_FULLSCREEN, .code = e.code};
            if (found >= 0 || e.code > 1 || memcmp(&e, &want, sizeof e)) return -2;
            found = (int)e.code;
        }
        if (code != EAGAIN) return -2;
    } while (found < 0 && lgtk_mac_now() < end);
    return found;
}

/* AppKit's calls to the delegate, made by hand. Nothing here asks AppKit for anything: during a change, and
   for the state that was told last, the shim refuses. */
static int screen_calls(void) {
    static const struct { const char *steps; int told; } tries[] = {
        {"eE", 1}, {"lF", 1}, {"lL", 0}, {"ef", 0}, {"E", 1}, {"L", 0}, {"o", -1}
    };
    int sized;
    CHECK(lgtk_test_screen('e') == ENOTCONN);
    CHECK(lgtk_mac_open(200, 100, NULL, 0, 0) == 0 && lgtk_mac_fullscreen(0) == EALREADY);
    for (size_t i = 0; i < sizeof(tries)/sizeof(*tries); ++i) {
        const char *step = tries[i].steps;
        if (step[1]) {
            CHECK(lgtk_test_screen(*step++) == 0 && reported(0, &sized) == -1);
            CHECK(lgtk_mac_fullscreen(0) == EALREADY && lgtk_mac_fullscreen(1) == EALREADY);
        }
        CHECK(lgtk_test_screen(*step) == 0);
        int told = reported(0, &sized);
        if (told != tries[i].told) fprintf(stderr, "AppKit full screen: %s tells %d\n", tries[i].steps, told);
        CHECK(told == tries[i].told);
        CHECK(lgtk_mac_fullscreen(told > 0) == EALREADY);
    }
    /* A new window knows nothing of the change that the old one was in. */
    CHECK(lgtk_test_screen('e') == 0 && lgtk_mac_close() == 0 && lgtk_mac_fullscreen(1) == ENOTCONN);
    puts("AppKit full screen records OK");
    return 0;
}

/* The real change, at most 10 s each way. A machine without a user's session may refuse it, which is no
   failure. A report that does not fit the window is one. */
static int screen(void) {
    double before[4], now[4];
    int full, able, sized, told;
    CHECK(lgtk_mac_open(240, 160, NULL, 0, 0) == 0);
    CHECK(lgtk_mac_configure(NULL, 0, 0, 0, 300, 200) == 0 && lgtk_test_frame(&full, &able, before) == 0);
    CHECK(!full && !able);
    CHECK(lgtk_mac_configure(NULL, 0, 0, 0, 0, 0) == 0 && lgtk_test_frame(&full, &able, before) == 0);
    CHECK(!full && able && reported(200, &sized) == -1);
    CHECK(lgtk_mac_fullscreen(1) == 0);
    told = reported(10000, &sized);
    CHECK(told >= -1 && lgtk_test_frame(&full, &able, now) == 0);
    if (told < 1) {
        CHECK(told < 0 || !full);
        printf("AppKit full screen: not possible here (%s)\n", told ? "no report" : "it failed");
        CHECK(lgtk_mac_close() == 0);
        return 0;
    }
    CHECK(full && sized && now[2] > before[2] && now[3] > before[3]);
    /* A least size may be given meanwhile, as the loop does. */
    CHECK(lgtk_mac_configure(NULL, 0, 100, 50, 0, 0) == 0);
    CHECK(lgtk_mac_fullscreen(1) == EALREADY && lgtk_mac_fullscreen(0) == 0);
    told = reported(10000, &sized);
    CHECK(told >= -1 && lgtk_test_frame(&full, &able, now) == 0);
    if (told) {
        CHECK(told < 0 || full);
        puts("AppKit full screen: entered, but leaving is not possible here");
        CHECK(lgtk_mac_close() == 0);
        return 0;
    }
    CHECK(!full && sized);
    for (int i = 0; i < 4; ++i)
        if (now[i] - before[i] > 1 || before[i] - now[i] > 1) {
            fprintf(stderr, "AppKit full screen: frame %d was %g and is %g\n", i, before[i], now[i]);
            return 1;
        }
    /* Closed in full screen. The next window hears nothing of it. */
    CHECK(lgtk_mac_fullscreen(1) == 0);
    told = reported(10000, &sized);
    CHECK(told >= -1 && lgtk_mac_close() == 0 && lgtk_mac_open(200, 100, NULL, 0, 0) == 0);
    CHECK(lgtk_test_frame(&full, &able, now) == 0 && !full && reported(1000, &sized) == -1 && sized);
    CHECK(lgtk_mac_close() == 0);
    puts("AppKit full screen, back and closed in it OK");
    return 0;
}

/* Everything that waits about keys and text, each with a ';' behind it. A key press is "k", its number and its
   characters, a release "u" and its number. A text is its number, 'c'ommit, 'p'reedit, 'x' for a cancel or
   'r'eplace, the text, for a pre-edit the selection, and for a replacement, whose text is the old and then the new
   one, the size of the old one. "!" is a text that was lost, and "#" a long one with its size. 'd' is a
   button and 'b' a lost focus. */
static const char *said(void) {
    static char out[4096];
    lgtk_mac_event e;
    uint8_t *text = NULL;
    size_t size = 0, n = 0;
    int code;
    out[0] = 0;
    while (!(code = lgtk_mac_record(&e, 0, &text, &size))) {
        if (text) {
            uint32_t head[6] = {0};
            if (size >= 24) memcpy(head, text, 24);
            const int lost = size == 24 && head[5] == 1;
            if (head[0] != 0x3158544c || head[2] < 1 || head[2] > 4 || (size != 24 + (size_t)head[5] && !lost) ||
                (head[2] != 2 && head[2] != 4 && (head[3] || head[4]))) { free(text); return "bad record"; }
            n += (size_t)snprintf(out + n, sizeof out - n, "%u%c", head[1], "cpxr"[head[2] - 1]);
            if (lost) n += (size_t)snprintf(out + n, sizeof out - n, "!");
            else if (head[5] > 64) n += (size_t)snprintf(out + n, sizeof out - n, "#%u", head[5]);
            else n += (size_t)snprintf(out + n, sizeof out - n, "%.*s", (int)head[5], (const char *)text + 24);
            if (!(head[2] & 1) && !lost) n += (size_t)snprintf(out + n, sizeof out - n, "@%u+%u", head[3], head[4]);
            n += (size_t)snprintf(out + n, sizeof out - n, ";");
            free(text);
        } else if (e.tag == LGTK_MAC_KEY_DOWN)
            n += (size_t)snprintf(out + n, sizeof out - n, "k%u%.*s;", e.editor, (int)e.text_size, (const char *)e.text);
        else if (e.tag == LGTK_MAC_KEY_UP) n += (size_t)snprintf(out + n, sizeof out - n, "u%u;", e.editor);
        else if (e.tag == LGTK_MAC_DOWN && (e.stamped != LGTK_MAC_UNSTAMPED || e.stamp)) return "a time";
        else if (e.tag == LGTK_MAC_DOWN) n += (size_t)snprintf(out + n, sizeof out - n, "d;");
        else if (e.tag == LGTK_MAC_BLUR) n += (size_t)snprintf(out + n, sizeof out - n, "b;");
        if (n > sizeof out - 256) return "too much";
    }
    return code == EAGAIN ? out : "a fault";
}

static int says(const char *want) {
    const char *got = said();
    if (!strcmp(got, want)) return 1;
    fprintf(stderr, "AppKit input: got %s, expected %s\n", got, want);
    return 0;
}

/* The client methods on the view of a real window. A script stands in for the input method, so that no
   installed one matters. */
static int input(void) {
    enum { RETURN = 36, COMMAND = 1 << 20 };
    static const struct { uint16_t key; const char *chars; uint32_t flags; int repeat; const char *script, *want, *up; } keys[] = {
        /* A letter by itself, held, and a shortcut, which the input method is not asked about. */
        {0, "a", 0, 0, "ia", "k7a;7ca;", "u0;"}, {0, "a", 0, 1, "ia", "k7a;7ca;", "u0;"},
        {1, "s", COMMAND, 0, "is", "k7s;", "u0;"},
        /* Japanese: the keys are used up, and so is the Return that commits. The next one is not. */
        {45, "n", 0, 0, "m\xef\xbd\x8e", "7p\xef\xbd\x8e@1+0;", ""},
        {34, "i", 0, 0, "m\xe3\x81\xab", "7p\xe3\x81\xab@1+0;", ""},
        {49, " ", 0, 0, "M\xe4\xba\x8c\xe6\x9c\xac", "7p\xe4\xba\x8c\xe6\x9c\xac@0+1;", ""},
        {RETURN, "\r", 0, 0, "i\xe6\x97\xa5\xe6\x9c\xac", "7c\xe6\x97\xa5\xe6\x9c\xac;", ""},
        {RETURN, "\r", 0, 0, "c", "k7\r;", "u0;"},
        /* Text and a command, two commands, neither, and a key that was not used. */
        {RETURN, "\r", 0, 0, "ix\nc", "7cx;k7\r;", "u0;"}, {RETURN, "\r", 0, 0, "c\nc", "k7\r;", "u0;"},
        {RETURN, "\r", 0, 0, "", "", ""}, {RETURN, "\r", 0, 0, "n", "k7\r;", "u0;"},
        /* A dead key. */
        {14, "", 0, 0, "m\xc2\xb4", "7p\xc2\xb4@1+0;", ""}, {14, "e", 0, 0, "i\xc3\xa9", "7c\xc3\xa9;", ""},
        /* Unfinished text that is accepted, that is deleted, and that a shortcut meets. */
        {7, "x", 0, 0, "mx\nu\nu", "7px@1+0;7cx;", ""}, {7, "x", 0, 0, "mx\nm\nm", "7px@1+0;7x;", ""},
        {7, "x", 0, 0, "mx", "7px@1+0;", ""}, {1, "s", COMMAND, 0, "u\nc", "7cx;k7s;", "u0;"},
        /* The accent menu without a letter that is known here. That letter stays, once. */
        {14, "e", 0, 0, "r\xc3\xa9", "", ""},
        /* A held key: the letter, repeats that the menu takes, and the choice with a digit. Escape and no choice. */
        {14, "e", 0, 0, "ie", "k7e;7ce;", "u0;"}, {14, "e", 0, 1, "", "", "u0;"},
        {18, "2", 0, 0, "r\xc3\xa9", "7re\xc3\xa9@1+0;", ""}, {53, "\x1b", 0, 0, "", "", ""},
        /* Ranges behind the caret and without an end, and one that ends before the caret. */
        {0, "a", 0, 0, "ia", "k7a;7ca;", "u0;"}, {14, "e", 0, 0, "q\xc3\xa9", "", ""}, {14, "e", 0, 0, "Qx", "", ""},
        {14, "e", 0, 0, "wo", "7r\xc3\xa9" "aoa@2+0;", ""},
        /* Choices that are marked first. Only the last one is told, and none after a command. */
        {124, "", 0, 0, "h\xc3\xa2", "", ""}, {124, "", 0, 0, "h\xc3\xa4", "", ""},
        {RETURN, "\r", 0, 0, "i\xc3\xa4", "7ra\xc3\xa4@1+0;", ""}, {124, "", 0, 0, "h\xc3\xa2\nu", "7r\xc3\xa4\xc3\xa2@1+0;", ""},
        {124, "", 0, 0, "hx\nm", "", ""}, {RETURN, "\r", 0, 0, "hx\nc", "k7\r;", "u0;"}, {14, "e", 0, 0, "rx", "", ""},
        /* A shortcut may move the caret. */
        {14, "e", 0, 0, "ie", "k7e;7ce;", "u0;"}, {1, "s", COMMAND, 0, "", "k7s;", "u0;"}, {14, "e", 0, 0, "rx", "", ""},
        /* Unfinished text and a replacement do not mix. */
        {7, "x", 0, 0, "ie\nmx\nw\xc3\xa9\nu", "7ce;7px@1+0;7cx;", ""}, {1, "s", COMMAND, 0, "", "k7s;", "u0;"},
        /* The number changes while the input method has the key: what it still says is for the old one. */
        {7, "y", 0, 0, "mx\n8\niz\nmw", "7px@1+0;7x;7cz;7pw@1+0;", ""}, {0, "a", 0, 0, "ia", "k8a;8ca;", "u0;"}
    };
    int context;
    long at[4];
    double caret[4];
    CHECK(lgtk_mac_open(200, 100, NULL, 0, 0) == 0 && lgtk_test_client(&context, at, caret) == 0);
    said();
    /* No editor, or a secure field: no input context, and a key with its own text. */
    CHECK(!context && at[0] == -1 && at[2] == -1);
    CHECK(lgtk_test_type(0, "a", 0, 0, "ix\nmy") == 0 && lgtk_test_release(0) == 0 && says("k0a;u0;"));
    CHECK(lgtk_test_type(0, NULL, 0, 0, "ix\nmy\nu\nc") == 0 && says(""));
    CHECK(lgtk_mac_ime(7, 640, 320, 704, 1280) == 0 && lgtk_test_client(&context, at, caret) == 0);
    CHECK(context && at[0] == -1 && at[2] == 0 && at[3] == 0);
    const double place[4] = {10, 5, 1, 15};
    for (int i = 0; i < 4; ++i) {
        if (caret[i] - place[i] > 0.01 || place[i] - caret[i] > 0.01)
            fprintf(stderr, "AppKit input: caret %d is %g and not %g\n", i, caret[i], place[i]);
        CHECK(caret[i] - place[i] <= 0.01 && place[i] - caret[i] <= 0.01);
    }
    for (size_t i = 0; i < sizeof(keys)/sizeof(*keys); ++i) {
        const int ok = lgtk_test_type(keys[i].key, keys[i].chars, keys[i].flags, keys[i].repeat, keys[i].script) == 0 &&
            says(keys[i].want) && lgtk_test_release(keys[i].key) == 0 && says(keys[i].up);
        if (!ok) fprintf(stderr, "AppKit input: key %zu\n", i);
        CHECK(ok);
    }
    CHECK(lgtk_test_client(&context, at, caret) == 0 && at[0] == -1);
    /* Outside of a key, as the emoji picker does. A command alone is no key. */
    CHECK(lgtk_test_type(0, NULL, 0, 0, "i\xf0\x9f\x99\x82\nc") == 0 && says("8c\xf0\x9f\x99\x82;"));
    /* The ranges are those of the unfinished text, in UTF-16 units. */
    CHECK(lgtk_test_type(0, NULL, 0, 0, "mab\xf0\x9f\x99\x82") == 0 && lgtk_test_client(&context, at, caret) == 0);
    CHECK(at[0] == 0 && at[1] == 4 && at[2] == 4 && at[3] == 0 && says("8pab\xf0\x9f\x99\x82@4+0;"));
    /* A click accepts it. The loss of the focus, a new number and none cancel it, and a new caret does nothing. */
    CHECK(lgtk_test_leave('p') == 0 && says("8cab\xf0\x9f\x99\x82;d;"));
    CHECK(lgtk_test_type(0, NULL, 0, 0, "mx") == 0 && lgtk_mac_ime(8, 0, 0, 0, 640) == 0 && says("8px@1+0;"));
    CHECK(lgtk_test_leave('b') == 0 && says("8x;b;") && lgtk_test_client(&context, at, caret) == 0 && at[0] == -1);
    CHECK(lgtk_test_type(0, NULL, 0, 0, "mx") == 0 && lgtk_mac_ime(9, 0, 0, 0, 640) == 0 && says("8px@1+0;8x;"));
    CHECK(lgtk_test_client(&context, at, caret) == 0 && context && at[0] == -1);
    CHECK(lgtk_test_type(0, NULL, 0, 0, "mx") == 0 && lgtk_mac_ime(0, 0, 0, 0, 0) == 0 && says("9px@1+0;9x;"));
    CHECK(lgtk_test_client(&context, at, caret) == 0 && !context && at[0] == -1);
    CHECK(lgtk_test_type(0, "a", 0, 0, "ix") == 0 && says("k0a;") && lgtk_mac_ime(10, 0, 0, 0, 640) == 0);

    /* AppKit is told the letters that came through it, until a click, the loss of the focus or a new number. */
    char typed[64];
    CHECK(lgtk_test_type(0, "a", 0, 0, "ia") == 0 && lgtk_test_type(14, "e", 0, 0, "ie") == 0);
    CHECK(says("k10a;10ca;k10e;10ce;") && lgtk_test_client(&context, at, caret) == 0 && at[2] == 2 && at[3] == 0);
    CHECK(lgtk_test_typed(typed, sizeof typed) == 0 && !strcmp(typed, "ae"));
    CHECK(lgtk_test_type(0, NULL, 0, 0, "h\xc3\xa9") == 0 && lgtk_test_client(&context, at, caret) == 0);
    CHECK(at[0] == 1 && at[1] == 1 && at[2] == 2 && lgtk_test_typed(typed, sizeof typed) == 0 && !strcmp(typed, "ae"));
    CHECK(lgtk_test_leave('p') == 0 && says("10re\xc3\xa9@1+0;d;"));
    for (int i = 0; i < 3; ++i) {
        CHECK(lgtk_test_typed(typed, sizeof typed) == 0 && !*typed);
        CHECK(lgtk_test_type(0, NULL, 0, 0, "rx\nie") == 0 && says(i < 2 ? "10ce;" : "11ce;"));
        CHECK(lgtk_test_typed(typed, sizeof typed) == 0 && !strcmp(typed, "e"));
        if (i == 0) CHECK(lgtk_test_leave('b') == 0 && says("b;"));
        if (i == 1) CHECK(lgtk_mac_ime(11, 0, 0, 0, 640) == 0);
    }
    CHECK(lgtk_mac_ime(10, 0, 0, 0, 640) == 0 && lgtk_test_typed(typed, sizeof typed) == 0 && !*typed);

    /* The longest text, and one byte more. */
    char *lengthy = malloc(LGTK_TEXT_CAP + 3);
    CHECK(lengthy);
    memset(lengthy, 'a', LGTK_TEXT_CAP + 2);
    lengthy[0] = 'm';
    lengthy[LGTK_TEXT_CAP + 2] = 0;
    CHECK(lgtk_test_type(0, NULL, 0, 0, lengthy) == 0 && lgtk_test_client(&context, at, caret) == 0 && at[0] == -1);
    CHECK(says("10p!;"));
    lengthy[0] = 'i';
    lengthy[LGTK_TEXT_CAP + 1] = 0;
    CHECK(lgtk_test_type(0, NULL, 0, 0, lengthy) == 0 && says("10c#1048576;"));
    free(lengthy);

    /* Text alone does not fill the queue up. The first half of the places takes it, and the next quarter tells
       that there was more. A few events may be the system's own. */
    lgtk_mac_event e;
    uint8_t *text = NULL;
    size_t size = 0;
    int whole = 0, lost = 0, code;
    for (int i = 0; i < LGTK_MAC_EVENTS + 9; ++i) CHECK(lgtk_test_type(0, NULL, 0, 0, "ix") == 0);
    while (!(code = lgtk_mac_record(&e, 0, &text, &size))) {
        if (text && size == 25) ++whole;
        else if (text && size == 24) ++lost;
        free(text);
    }
    CHECK(code == EAGAIN && whole <= LGTK_MAC_EVENTS/2 && whole > LGTK_MAC_EVENTS/2 - 20);
    CHECK(whole + lost <= LGTK_MAC_EVENTS/4*3 && whole + lost > LGTK_MAC_EVENTS/4*3 - 20);
    CHECK(lgtk_test_type(0, "a", 0, 0, "ia") == 0 && says("k10a;10ca;"));

    /* The input context of this machine. What it makes of the key is its own affair. */
    CHECK(lgtk_test_type(0, "a", 0, 0, NULL) == 0);
    const char *real = said();
    printf("AppKit input: the system's input context says %s\n", real);
    CHECK(strcmp(real, "a fault") && strcmp(real, "bad record"));
    for (int i = 0; i < 4; ++i) CHECK(lgtk_test_type(14, "e", 0, i > 0, NULL) == 0);
    real = said();
    printf("AppKit input: for a key that is held in an editor it says %s\n", real);
    CHECK(strcmp(real, "a fault") && strcmp(real, "bad record"));

    /* A new window knows neither the text nor the number of the last one. */
    CHECK(lgtk_test_type(0, NULL, 0, 0, "mx") == 0 && lgtk_mac_close() == 0 && lgtk_mac_ime(1, 0, 0, 0, 0) == ENOTCONN);
    CHECK(lgtk_mac_open(200, 100, NULL, 0, 0) == 0 && lgtk_test_client(&context, at, caret) == 0);
    CHECK(!context && at[0] == -1 && lgtk_test_type(0, "a", 0, 0, "ix") == 0);
    CHECK(!strncmp(said(), "k0a;", 4) && lgtk_mac_close() == 0);
    puts("AppKit input method client OK");
    return 0;
}

/* The shape that the current cursor of the process belongs to, 98 for the foreign one, 99 for any other. */
static uint32_t shape_now(void) {
    uint32_t shape = 99, own = 0;
    return lgtk_test_shape(&shape, &own) ? 99 : shape;
}

/* The next record of this kind has a time between `from` and now, by the clock of the events. The event was
   made with systemUptime. */
static int timed(uint32_t tag, uint32_t from) {
    lgtk_mac_event e, now;
    do {
        if (lgtk_mac_next(&e, 0)) return 0;
    } while (e.tag != tag);
    lgtk_mac_stamp(lgtk_test_uptime(), &now);
    if (e.stamped == LGTK_MAC_STAMPED && now.stamped == LGTK_MAC_STAMPED && e.stamp - from <= now.stamp - from) return 1;
    fprintf(stderr, "AppKit time: %u, %u between %u and %u\n", e.stamped, e.stamp, from, now.stamp);
    return 0;
}

/* One shape through every event. 0, or the number of the first step whose cursor is wrong, and the shape of that. */
static int shape_steps(uint32_t i, uint32_t want, uint32_t *seen) {
#define STEP(n, call, shape) do { if ((call) || (*seen = shape_now()) != (shape)) return n; } while (0)
    STEP(1, lgtk_mac_pointer(i), want);                          /* at once */
    STEP(2, lgtk_test_pointer('f'), 98);
    STEP(3, lgtk_test_pointer('u'), want);                       /* cursorUpdate: */
    STEP(4, lgtk_test_pointer('l'), 0);                          /* leaving */
    STEP(5, lgtk_test_pointer('e'), want);                       /* entering */
    STEP(6, lgtk_mac_pointer(LGTK_MAC_SHAPES) != EINVAL, want);
    STEP(7, lgtk_test_pointer('u'), want);
#undef STEP
    return 0;
}

/* Every shape, read back from NSCursor. The events of AppKit are sent to the view, and a stand-in says whether the
   pointer is over the content. The real pointer still sends its own events to a window that it enters or leaves, and
   leaving brings the arrow back. So it is moved away first, if this machine lets us, and a shape gets three tries. */
static int pointer_shapes(void) {
    uint32_t shape = 99, own = 0;
    CHECK(lgtk_mac_open(200, 100, NULL, 0, 0) == 0);
    if (lgtk_test_warp(-60, 50)) puts("AppKit pointer: the real pointer cannot be moved away here");
    usleep(200000);
    CHECK(lgtk_test_pointer('o') == 0);
    lgtk_mac_event start;
    while (!lgtk_mac_next(&start, 0)) {} /* The real pointer may have been here. */
    lgtk_mac_stamp(lgtk_test_uptime(), &start);
    CHECK(start.stamped == LGTK_MAC_STAMPED && lgtk_test_pointer('e') == 0 && timed(LGTK_MAC_ENTER, start.stamp));
    CHECK(lgtk_test_pointer('l') == 0 && timed(LGTK_MAC_LEAVE, start.stamp));
    CHECK(lgtk_test_pointer('f') == 0 && shape_now() == 98);
    CHECK(lgtk_test_pointer('u') == 0 && lgtk_test_shape(&shape, &own) == 0 && shape == 0); /* a new window */
    /* No cursor for waiting and for help. The corners have theirs from macOS 15 on, all of them. */
    CHECK((own & 0x1ff) == 0x19f && ((own >> 9) == 0 || (own >> 9) == 15));
    printf("AppKit pointer: the corners have %s\n", own >> 9 ? "their own cursors" : "the arrow on this macOS");
    for (uint32_t i = 0; i < LGTK_MAC_SHAPES; ++i) {
        const uint32_t want = own >> i & 1 ? i : 0;
        int failed = 1;
        for (int tries = 0; tries < 3 && failed; ++tries) {
            uint32_t seen = 99;
            failed = shape_steps(i, want, &seen);
            if (failed) fprintf(stderr, "AppKit pointer: shape %u, step %d, try %d: the cursor is that of %u\n",
                                i, failed, tries + 1, seen);
        }
        CHECK(!failed);
    }
    /* Not over the content: a shape waits, and the cursor of somebody else stays. */
    CHECK(lgtk_mac_pointer(0) == 0 && lgtk_test_pointer('x') == 0 && lgtk_test_pointer('f') == 0);
    CHECK(lgtk_mac_pointer(2) == 0 && shape_now() == 98 && lgtk_test_pointer('l') == 0 && shape_now() == 98);
    CHECK(lgtk_mac_pointer(0) == 0 && shape_now() == 98 && lgtk_mac_pointer(2) == 0);
    CHECK(lgtk_test_pointer('o') == 0 && lgtk_test_pointer('u') == 0 && shape_now() == 2);
    /* A drag goes on outside and keeps its shape there. When it ends there, the arrow is back. */
    CHECK(lgtk_test_pointer('x') == 0 && lgtk_mac_pointer(1) == 0 && shape_now() == 2);
    CHECK(lgtk_mac_pointer(0) == 0 && shape_now() == 0);
    /* The window is minimized, and loses the keyboard. */
    CHECK(lgtk_test_pointer('o') == 0 && lgtk_mac_pointer(2) == 0 && shape_now() == 2);
    CHECK(lgtk_test_pointer('m') == 0 && shape_now() == 0);
    CHECK(lgtk_test_pointer('e') == 0 && shape_now() == 2 && lgtk_test_leave('b') == 0 && shape_now() == 0);
    /* During a change of full screen the shape waits for the end. */
    CHECK(lgtk_test_screen('e') == 0 && lgtk_mac_pointer(3) == 0 && shape_now() == 0);
    CHECK(lgtk_test_screen('E') == 0 && shape_now() == 3);
    CHECK(lgtk_test_screen('l') == 0 && lgtk_test_screen('L') == 0 && shape_now() == 3);
    /* Closing takes it back, and a new window has the arrow. */
    CHECK(lgtk_mac_close() == 0 && shape_now() == 0 && lgtk_mac_pointer(1) == ENOTCONN && shape_now() == 0);
    CHECK(lgtk_mac_open(200, 100, NULL, 0, 0) == 0 && lgtk_test_pointer('f') == 0);
    CHECK(lgtk_test_pointer('u') == 0 && shape_now() == 0);
    CHECK(lgtk_test_pointer('s') == 0 && lgtk_mac_close() == 0);
    puts("AppKit pointer shapes, cursorUpdate:, leaving, minimizing, full screen and closing OK");
    return 0;
}

/* Whether the next record of a pinch, among those of the system, is this one and has no other field. */
static int pinched(uint32_t phase, int32_t x, int32_t y, int32_t change) {
    const lgtk_mac_event want = {.tag = LGTK_MAC_MAGNIFY, .code = phase, .x = x, .y = y, .dx = change};
    lgtk_mac_event e;
    do {
        if (lgtk_mac_next(&e, 0)) return 0;
    } while (e.tag != LGTK_MAC_MAGNIFY);
    if (!memcmp(&e, &want, sizeof(e))) return 1;
    fprintf(stderr, "AppKit pinch: phase %u at %d, %d by %d\n", e.code, (int)e.x, (int)e.y, (int)e.dx);
    return 0;
}

/* No record of a pinch waits. */
static int unpinched(void) {
    lgtk_mac_event e;
    int code;
    while (!(code = lgtk_mac_next(&e, 0))) if (e.tag == LGTK_MAC_MAGNIFY) return 0;
    return code == EAGAIN;
}

/* magnifyWithEvent: with an object in the place of the event, because AppKit cannot make one. */
static int pinches(void) {
    CHECK(lgtk_test_pinch(1, 0, 0, 0) == ENOTCONN && lgtk_mac_open(200, 100, NULL, 0, 0) == 0);
    /* A window without a gesture before has nothing to end. */
    CHECK(lgtk_test_screen('e') == 0 && lgtk_test_screen('E') == 0 && unpinched());
    /* A whole gesture, in points from the top left, also outside. */
    CHECK(lgtk_test_pinch(1, 10, 20, 0) == 0 && lgtk_test_pinch(4, 10.5, 20, 0.25) == 0);
    CHECK(lgtk_test_pinch(4, -3, 120, -0.5) == 0 && lgtk_test_pinch(8, 10, 20, 0) == 0);
    CHECK(pinched(1, 640, 1280, 0) && pinched(4, 672, 1280, 16384));
    CHECK(pinched(4, -192, 7680, -32768) && pinched(8, 640, 1280, 0) && unpinched());
    /* Every phase as it is. */
    const uint32_t phases[] = {0, 2, 9, 16, 32, 64, UINT32_MAX};
    for (size_t i = 0; i < sizeof(phases) / sizeof(*phases); ++i)
        CHECK(lgtk_test_pinch(phases[i], 1, 1, 0) == 0 && pinched(phases[i], 64, 64, 0));
    /* Numbers that do not fit, and none. The window goes on. */
    CHECK(lgtk_test_pinch(4, 1, 1, NAN) == 0 && pinched(4, 64, 64, 0));
    CHECK(lgtk_test_pinch(4, 1, 1, INFINITY) == 0 && pinched(4, 64, 64, INT32_MAX));
    CHECK(lgtk_test_pinch(4, 1, 1, -INFINITY) == 0 && pinched(4, 64, 64, INT32_MIN));
    CHECK(lgtk_test_pinch(4, 1, 1, 1e300) == 0 && pinched(4, 64, 64, INT32_MAX));
    CHECK(lgtk_test_pinch(4, 1, 1, -40000) == 0 && pinched(4, 64, 64, INT32_MIN));
    CHECK(lgtk_test_pinch(4, 1e30, 1, 0) == 0 && pinched(4, INT32_MAX, 64, 0));
    /* A change of full screen begins, in both directions: the last record comes again, once, as cancelled. */
    CHECK(lgtk_test_pinch(4, 5, 6, 0.5) == 0 && lgtk_test_screen('l') == 0 && lgtk_test_screen('L') == 0);
    CHECK(pinched(4, 320, 384, 32768) && pinched(16, 320, 384, 0) && unpinched());
    CHECK(lgtk_test_pinch(1, 5, 6, 0) == 0 && lgtk_test_screen('e') == 0 && lgtk_test_screen('f') == 0);
    CHECK(pinched(1, 320, 384, 0) && pinched(16, 320, 384, 0) && unpinched());
    CHECK(lgtk_test_screen('e') == 0 && lgtk_test_screen('f') == 0 && unpinched());
    /* A new window knows nothing of the gesture of the last one. */
    CHECK(lgtk_test_pinch(1, 5, 6, 0) == 0 && lgtk_mac_close() == 0 && lgtk_mac_open(200, 100, NULL, 0, 0) == 0);
    CHECK(lgtk_test_screen('e') == 0 && lgtk_test_screen('f') == 0 && unpinched());
    CHECK(lgtk_mac_close() == 0);
    puts("AppKit pinch: places, changes, phases, numbers that do not fit and full screen OK");
    return 0;
}

/* Move the real pointer to this place of a key window and wait for this answer: 1 for over the content, 0 for not.
   The last answer, -1 if this machine does not let us, or -2 if at the end a window of another program is in front
   of ours, where "not over the content" is the right answer. The window server may report the pointer at its new place
   before it reports a window that has just been opened as the one in front, so the first answer is not the last word. */
static int real_over(double x, double y, int want) {
    int over = 0, real = 0, seen = -1, whose = 3;
    char name[64] = "";
    if (lgtk_test_warp(x, y)) return -1;
    for (int i = 0; i < 50 && seen != want; ++i) {
        usleep(20000);
        if (lgtk_test_over(x, y, &over, &real)) return -1;
        if (real) seen = over;
    }
    if (seen < 0 || seen == want || lgtk_test_front(&whose, name, sizeof(name))) return seen;
    if (whose == 1 && !seen) {
        printf("AppKit real pointer: SKIPPED, a window of another program (%s) covers ours at %g, %g\n", name, x, y);
        return -2;
    }
    static const char *const owners[] = {"ours", "of another program", "another one of this program", "none"};
    fprintf(stderr, "AppKit real pointer: at %g, %g the window in front is %s (%s)\n", x, y, owners[whose], name);
    return seen;
}

/* The only step with the real pointer: whether the shim knows that it is over the content. */
static int real_pointer(void) {
    CHECK(lgtk_mac_open(200, 100, NULL, 0, 0) == 0);
    /* The window has a layer-hosting view. Give it an opaque frame before asking
       WindowServer which window is in front at a point in the content. */
    uint8_t frame[200 * 100 * 4];
    memset(frame, 255, sizeof(frame));
    CHECK(lgtk_mac_present(200, 100, frame, sizeof(frame)) == 0);
    const int inside = real_over(100, 50, 1), above = real_over(100, -10, 0);
    /* Close even on a mismatch. An unavailable second sample must never
       mask a wrong first sample, or vice versa. */
    (void)lgtk_test_warp(-60, 50); /* Never leave it on a title bar: see main. */
    const int closed = lgtk_mac_close();
    if (inside == 0 || above == 1)
        fprintf(stderr, "AppKit real pointer: after 1 s %d over the content, %d over the title bar\n", inside, above);
    CHECK(inside != 0 && above != 1);
    CHECK(closed == 0);
    if (inside == -1 || above == -1)
        puts("AppKit real pointer: SKIPPED, the window is not the key window or the pointer cannot be moved here");
    else if (inside != -2) {
        CHECK(inside == 1 && above == 0);
        puts("AppKit real pointer: over the content, and not over the title bar OK");
    }
    return 0;
}

/* Read records until a wait of at most `ms` ends without one. How long that wait took, in ns, 0 for an error. */
static uint64_t until_empty(uint32_t ms, int *records) {
    for (*records = 0;; ++*records) {
        lgtk_mac_event e;
        uint64_t start = lgtk_mac_now();
        int code = lgtk_mac_next(&e, ms);
        uint64_t took = lgtk_mac_now() - start;
        if (code == EAGAIN) return took ? took : 1;
        if (code) return 0;
    }
}

/* Whether nothing ends a wait early. Records of the system may come first. */
static int idle(void) {
    int records;
    return until_empty(30, &records) >= UINT64_C(28000000);
}

static atomic_int called, waking, main_busy;

static void *wake_later(void *unused) {
    (void)unused;
    usleep(60000);
    atomic_store(&called, 1);
    lgtk_mac_wake();
    return NULL;
}

static void *wake_always(void *unused) {
    (void)unused;
    while (atomic_load(&waking)) {
        for (int i = 0; i < 64; ++i) lgtk_mac_wake();
        usleep(100);
    }
    return NULL;
}

/* Another thread ends a wait of at most `ms`, and nothing else does. */
static int woken(uint32_t ms) {
    int records;
    pthread_t thread;
    atomic_store(&called, 0);
    if (pthread_create(&thread, NULL, wake_later, NULL)) return 0;
    uint64_t took = until_empty(ms, &records);
    int good = atomic_load(&called) && took && took < UINT64_C(5000000000);
    if (pthread_join(thread, NULL)) return 0;
    printf("AppKit wake: a wait of at most %u ms ended after %u us\n", ms, (unsigned)(took / 1000));
    return good;
}

static void busy(void *unused) {
    (void)unused;
    usleep(1000000);
    atomic_store(&main_busy, 0);
}

static void wake_here(void *unused) {
    (void)unused;
    lgtk_mac_wake();
}

/* lgtk_mac_wake: before, during and after a wait, without a window, on and beside a main thread that is busy,
   and while windows come and go. */
static int wakes(void) {
    lgtk_mac_event e;
    int records = 0;
    lgtk_mac_wake(); /* No window yet. The first window has the wake-up. */
    CHECK(lgtk_mac_next(&e, 0) == ENOTCONN);
    CHECK(lgtk_mac_open(200, 100, NULL, 0, 0) == 0);
    CHECK(until_empty(UINT32_MAX, &records) && records >= 1 && idle());
    /* Before the wait. Two are one. */
    lgtk_mac_wake();
    lgtk_mac_wake();
    CHECK(until_empty(UINT32_MAX, &records) && idle());
    /* Records come first, and the wake-up stays for the wait after them. */
    CHECK(lgtk_test_flags(55) == 0);
    lgtk_mac_wake();
    CHECK(lgtk_test_flags(55) == 0);
    CHECK(until_empty(UINT32_MAX, &records) && records >= 2 && idle());
    /* A look without waiting uses it up too. */
    lgtk_mac_wake();
    CHECK(until_empty(0, &records) && idle());
    /* During the wait, with the longest limit and with another. */
    CHECK(woken(UINT32_MAX) && woken(10000) && idle());
    /* The main thread may call it, and it needs nothing of a main thread that is busy. */
    dispatch_sync_f(dispatch_get_main_queue(), NULL, wake_here);
    CHECK(until_empty(UINT32_MAX, &records) && idle());
    atomic_store(&main_busy, 1);
    dispatch_async_f(dispatch_get_main_queue(), NULL, busy);
    CHECK(woken(UINT32_MAX) && atomic_load(&main_busy));
    /* Still pending when the window closes, and again after that. */
    lgtk_mac_wake();
    CHECK(lgtk_mac_close() == 0);
    lgtk_mac_wake();
    CHECK(lgtk_mac_next(&e, 0) == ENOTCONN);
    /* All the time while windows open and close. */
    atomic_store(&waking, 1);
    pthread_t thread;
    CHECK(pthread_create(&thread, NULL, wake_always, NULL) == 0);
    int good = 1;
    for (int i = 0; i < 5 && good; ++i) {
        good = lgtk_mac_open(96, 80, NULL, 0, 0) == 0;
        /* Records come before the wake-up, and the geometry is there when the window is open. */
        good = good && lgtk_mac_next(&e, 1000) == 0 && e.tag == LGTK_MAC_GEOMETRY;
        good = good && until_empty(1000, &records) && lgtk_mac_close() == 0;
    }
    atomic_store(&waking, 0);
    CHECK(pthread_join(thread, NULL) == 0 && good);
    /* Nothing is left for the tests after this one. */
    CHECK(lgtk_mac_open(96, 80, NULL, 0, 0) == 0 && until_empty(0, &records) && idle() && lgtk_mac_close() == 0);
    puts("AppKit wake-ups from other threads OK");
    return 0;
}

/* More events than the ring holds, with the first place in its middle: the client is told, by
   every later call too, and only a new window ends it. Actions fill it, because AppKit delays a
   menu item that is chosen again and again. */
static int full_queue(void) {
    lgtk_mac_event e;
    uint8_t *action = NULL;
    size_t n = 0;
    int code, rounds = 0;
    CHECK(lgtk_mac_ax(1, rows, 4) == 0);
    for (int i = 0; i < 40; ++i) CHECK(lgtk_test_ax(1) == 0);
    while (!(code = lgtk_mac_record(&e, 0, &action, &n))) { free(action); ++rounds; }
    CHECK(code == EAGAIN && rounds >= 120);
    CHECK(lgtk_test_ax(1) == 0 && lgtk_mac_next(&e, 0) == EPROTO); /* an action is no event */
    for (rounds = 0; rounds < LGTK_MAC_EVENTS && !(code = lgtk_test_ax(1)); ++rounds) {}
    /* The first press that is refused; a few events may be the system's own. */
    CHECK(code == EPROTO && rounds > LGTK_MAC_EVENTS/3 - 20 && rounds <= LGTK_MAC_EVENTS/3);
    CHECK(lgtk_mac_next(&e, 0) == ENOBUFS && lgtk_mac_next(&e, 1000) == ENOBUFS);
    CHECK(lgtk_mac_close() == 0 && lgtk_mac_next(&e, 0) == ENOTCONN);
    CHECK(lgtk_mac_open(96, 80, NULL, 0, 0) == 0);
    CHECK(lgtk_mac_next(&e, 0) == 0 && e.tag == LGTK_MAC_GEOMETRY);
    return 0;
}
#endif

int main(int argc, char **argv) {
    CHECK(argc >= 1 && argv && argv[0]);
    CHECK(lgtk_mac_frame_size(0, 1) == 0);
    CHECK(lgtk_mac_frame_size(1, 0) == 0);
    CHECK(lgtk_mac_frame_size(16385, 1) == 0);
    CHECK(lgtk_mac_frame_size(UINT32_MAX, UINT32_MAX) == 0);
    CHECK(lgtk_mac_frame_size(16384, 16384) == 1073741824);
    CHECK(lgtk_mac_frame_size(3, 2) == 24);
#ifdef __APPLE__
    CHECK(!pthread_main_np());
    (void)setvbuf(stdout, NULL, _IOLBF, 0); /* A program that is stopped at its time limit loses no line. */
    lgtk_mac_event e;
    const uint8_t title[] = "LeanGtk";
    const uint8_t invalid[] = {255};
    int failed = 1;
    CHECK(everywhere(ENOTCONN) == 0 && arguments() == 0);
    dispatch_sync_f(dispatch_get_main_queue(), &failed, on_main);
    CHECK(!failed);
    CHECK(lgtk_mac_open(128, 64, invalid, 1, 0) == EILSEQ);
    CHECK(lgtk_mac_open(128, 64, title, sizeof(title)-1, 0) == 0);
    /* A pointer that rests on the green button opens the system's menu for tiling, which covers the windows
       of these tests. An earlier program may have left the pointer there. */
    (void)lgtk_test_warp(-60, 50);
    CHECK(lgtk_mac_open(128, 64, NULL, 0, 0) == EBUSY);
    CHECK(lgtk_mac_next(&e, 0) == 0 && e.tag == LGTK_MAC_GEOMETRY);
    CHECK(e.x > 0 && e.y > 0 && e.scale64 > 0);
    const lgtk_mac_item items[] = {{"Run",3,1},{"Stop",1,0}};
    const lgtk_mac_group group = {"File",items,2};
    CHECK(lgtk_mac_service(0, NULL, 0) == 0);
    CHECK(lgtk_mac_service(0, NULL, 0) == EALREADY);
    CHECK(lgtk_mac_service(UINT64_C(0x200000001), &group, 1) == 0);
    CHECK(lgtk_test_select() == 0);
    CHECK(lgtk_mac_service(UINT64_C(0x200000002), NULL, 0) == 0);
    CHECK(lgtk_test_select() == ENOENT);
    int appearance = 0, selected = 0;
    for (int i = 0; i < LGTK_MAC_EVENTS && !selected; ++i) {
        CHECK(lgtk_mac_next(&e, 0) == 0);
        if (e.tag == LGTK_MAC_APPEARANCE)
            appearance = e.code <= 7 && e.modifiers > 0 && e.modifiers <= 512 && !e.repeat;
        if (e.tag == LGTK_MAC_MENU)
            selected = e.code == 3 && e.modifiers == 1 && e.repeat == 2;
    }
    CHECK(appearance && selected);
    CHECK(transfers() == 0 && panel_types() == 0);
    CHECK(lgtk_mac_service(5, &group, 1) == 0);
    CHECK(arguments() == 0 && encodings() == 0 && same_menu() == 0 && causes() == 0 && modifier_keys() == 0 && transfer_order() == 0);
    puts("AppKit refused arguments, UTF-8 and transfers OK");
    dispatch_sync_f(dispatch_get_main_queue(), &failed, on_main);
    CHECK(!failed);
    const uint8_t expected[] = {
        255,0,0,255, 0,255,0,255, 0,0,255,255,
        32,16,8,64, 0,0,0,0, 20,40,60,255
    };
    uint8_t frame[sizeof(expected)], out[sizeof(expected)];
    memcpy(frame, expected, sizeof(frame));
    CHECK(lgtk_mac_readback(3, 2, out, sizeof(out)) == ENOENT);
    CHECK(lgtk_mac_present(3, 2, frame, sizeof(frame)-1) == EINVAL);
    CHECK(lgtk_mac_present(3, 2, frame, sizeof(frame)) == 0);
    memset(frame, 0, sizeof(frame));
    memset(out, 0, sizeof(out));
    CHECK(lgtk_mac_readback(3, 2, out, sizeof(out)-1) == EINVAL);
    CHECK(lgtk_mac_readback(2, 3, out, sizeof(out)) == EMSGSIZE);
    CHECK(out[0] == 0);
    CHECK(lgtk_mac_readback(3, 2, out, sizeof(out)) == 0);
    CHECK(memcmp(out, expected, sizeof(out)) == 0);
    CHECK(accessibility() == 0);
    CHECK(lgtk_mac_close() == 0);
    CHECK(lgtk_mac_next(&e, 0) == ENOTCONN);
    CHECK(lgtk_mac_open(96, 80, NULL, 0, 0) == 0);
    CHECK(lgtk_test_ax(0) == 0);
    CHECK(lgtk_mac_next(&e, 0) == 0 && e.tag == LGTK_MAC_GEOMETRY);
    CHECK(lgtk_mac_readback(3, 2, out, sizeof(out)) == ENOENT);
    CHECK(lgtk_test_select() == ENOENT);
    CHECK(lgtk_mac_service(0, NULL, 0) == 0);
    CHECK(full_queue() == 0);
    CHECK(lgtk_mac_close() == 0);
    CHECK(room() == 0);
    CHECK(settings() == 0);
    CHECK(app_menu(argv[0]) == 0);
    CHECK(drops() == 0 && opened() == 0);
    CHECK(input() == 0);
    CHECK(pointer_shapes() == 0 && real_pointer() == 0);
    CHECK(pinches() == 0);
    CHECK(wakes() == 0);
    CHECK(screen_calls() == 0 && screen() == 0);
    puts("AppKit full event queue, main thread and malformed trees OK");
#endif
    return 0;
}
