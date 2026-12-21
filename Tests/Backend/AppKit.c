/* Plan.md §3.4 B-9, R-NES-6. Portable ABI checks:
   cc -std=c11 -Wall -Wextra -Werror -Ic/macos Tests/Backend/AppKit.c -o /tmp/appkit-abi
   On macOS use scripts/macos-build.sh --test /tmp/appkit-test instead. */
#include "lgtk_appkit.h"
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef __APPLE__
#include <pthread.h>
extern int lgtk_test_select(void);
#endif

_Static_assert(sizeof(lgtk_mac_event) == 128, "event size");
_Static_assert(offsetof(lgtk_mac_event, x) == 16, "geometry offset");
_Static_assert(offsetof(lgtk_mac_event, scale64) == 32, "scale offset");
_Static_assert(offsetof(lgtk_mac_event, text) == 48, "key bytes offset");
_Static_assert(LGTK_MAC_FLAGS == 16, "event tags");

#define CHECK(test) do { if (!(test)) { \
    fprintf(stderr, "AppKit test failed at %d: %s\n", __LINE__, #test); return 1; \
} } while (0)

#ifdef __APPLE__
extern int lgtk_test_cancel(uint32_t op);
static int transfers(void) {
    uint8_t *bytes = NULL;
    size_t size = 0;
    const uint8_t sample[] = "Private \xce\xbb";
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
        CHECK(lgtk_test_cancel(op) == 0);
        for (int i = 0; i < 600; ++i) {
            lgtk_mac_event event;
            int code = lgtk_mac_next(&event, 10);
            CHECK(!code || code == EAGAIN);
            CHECK(lgtk_mac_transfer(LGTK_POLL, op, 0, NULL, 0, 128, &bytes, &size) == 0);
            if (size) break;
        }
        CHECK(size == 32);
        memcpy(&reply, bytes, 32);
        free(bytes);
        CHECK(reply.serial == op && reply.operation == op-2 && reply.status == 3);
    }
    puts("AppKit private pasteboard, expiry, open/save/directory sheet cancellation OK");
    return 0;
}
#endif

#ifdef __APPLE__
extern int lgtk_test_ax(int installed);
static int accessibility(void) {
    const lgtk_ax_row rows[] = {
        {{.handle=1, .role=1, .children=3}, "Root", ""},
        {{.handle=2, .role=4, .mask=1, .bounds={0,0,2560,1280}}, "Go", ""},
        {{.handle=3, .role=6, .mask=6}, "Name", ""},
        {{.handle=4, .role=7, .mask=2, .flags=128}, "Secret", "•••"}
    };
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
    lgtk_mac_event e;
    const uint8_t title[] = "LeanGtk";
    const uint8_t invalid[] = {255};
    CHECK(lgtk_mac_next(&e, 0) == ENOTCONN);
    CHECK(lgtk_mac_open(128, 64, invalid, 1) == EILSEQ);
    CHECK(lgtk_mac_open(128, 64, title, sizeof(title)-1) == 0);
    CHECK(lgtk_mac_open(128, 64, NULL, 0) == EBUSY);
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
    CHECK(transfers() == 0);
    CHECK(lgtk_mac_service(5, &group, 1) == 0);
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
    CHECK(lgtk_mac_open(96, 80, NULL, 0) == 0);
    CHECK(lgtk_test_ax(0) == 0);
    CHECK(lgtk_mac_next(&e, 0) == 0 && e.tag == LGTK_MAC_GEOMETRY);
    CHECK(lgtk_mac_readback(3, 2, out, sizeof(out)) == ENOENT);
    CHECK(lgtk_test_select() == ENOENT);
    CHECK(lgtk_mac_service(0, NULL, 0) == 0);
    CHECK(lgtk_mac_close() == 0);
#endif
    return 0;
}
