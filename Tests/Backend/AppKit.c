/* Plan.md §3.4 B-9, R-NES-6. Portable ABI checks:
   cc -std=c11 -Wall -Wextra -Werror -Ic/macos Tests/Backend/AppKit.c -o /tmp/appkit-abi
   On macOS use scripts/macos-build.sh --test /tmp/appkit-test instead. */
#include "lgtk_appkit.h"
#include <errno.h>
#include <stdio.h>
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
    CHECK(lgtk_mac_close() == 0);
    CHECK(lgtk_mac_next(&e, 0) == ENOTCONN);
    CHECK(lgtk_mac_open(96, 80, NULL, 0) == 0);
    CHECK(lgtk_mac_next(&e, 0) == 0 && e.tag == LGTK_MAC_GEOMETRY);
    CHECK(lgtk_mac_readback(3, 2, out, sizeof(out)) == ENOENT);
    CHECK(lgtk_test_select() == ENOENT);
    CHECK(lgtk_mac_service(0, NULL, 0) == 0);
    CHECK(lgtk_mac_close() == 0);
#endif
    return 0;
}
