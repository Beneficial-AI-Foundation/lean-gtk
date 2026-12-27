/* Plan.md §3.4, §4.10 B-8, R-10. The surface primitives of the AppKit shim
   against a real layer: exact readback of whole and partial writes, reuse, a
   change of size, the image path in between, and refused calls. Built by
   scripts/macos-smoke.sh as the client of the shim. With LGTK_FAKE the same
   program runs on SurfaceFake.h, which only checks this program. Every line
   says what was found, so that the log explains a failure. */
#ifdef LGTK_FAKE
#define _DEFAULT_SOURCE
#include "SurfaceFake.h"
int lgtk_mac_open(uint32_t w, uint32_t h, const uint8_t *title, size_t size, int about) {
    (void)w; (void)h; (void)title; (void)size; (void)about;
    fake_open = 1;
    fake_held = 2;
    return 0;
}
int lgtk_mac_close(void) { fake_reset(); fake_open = 0; return fake_faults ? EPROTO : 0; }
#else
#include "lgtk_appkit.h"
#include <errno.h>
#include <string.h>
#endif
#include <stdio.h>
#include <unistd.h>

enum { W = 61, H = 40, FRAMES = 40, NONE = LGTK_MAC_SURFACES };

/* The current frame in BGRA, with no two channels alike. */
static uint8_t frame[4 * W * H], seen[4 * W * H], swapped[4 * W * H];
/* What the layer should hold. */
static const uint8_t *last;
/* Rows that each surface has missed. */
static uint32_t from[LGTK_MAC_SURFACES], to[LGTK_MAC_SURFACES];

static void paint(uint32_t w, uint32_t y0, uint32_t y1, uint32_t seed) {
    for (uint32_t i = 4 * w * y0; i < 4 * w * y1; ++i)
        frame[i] = i % 4 == 3 ? 255 : (uint8_t)(i * 7 + i % 4 * 60 + seed * 31);
}

static int expect(const char *what, int got, int want) {
    if (got == want) return 0;
    printf("  FAILED %s: %d (%s), expected %d\n", what, got, strerror(got), want);
    return 1;
}

static int same(const char *what, const uint8_t *want, uint32_t w, uint32_t h) {
    size_t n = lgtk_mac_frame_size(w, h);
    memset(seen, 0, sizeof seen);
    if (expect(what, lgtk_mac_readback(w, h, seen, n), 0)) return 1;
    for (size_t i = 0; i < n; ++i)
        if (seen[i] != want[i]) {
            printf("  FAILED %s: byte %zu (row %zu) is %02x, expected %02x\n",
                   what, i, i / (4 * w), seen[i], want[i]);
            return 1;
        }
    return 0;
}

static int image(uint32_t w, uint32_t h) {
    size_t n = lgtk_mac_frame_size(w, h);
    for (size_t i = 0; i < n; ++i) swapped[i] = frame[i % 4 == 0 ? i + 2 : i % 4 == 2 ? i - 2 : i];
    last = swapped;
    return expect("image", lgtk_mac_present(w, h, swapped, n), 0) || same("image readback", swapped, w, h);
}

static int refused(void) {
    uint32_t mask = 0;
    int bad = expect("busy", lgtk_mac_surface_busy(&mask), 0);
    bad |= expect("empty slots", (int)mask, 7);
    bad |= expect("readback of nothing", lgtk_mac_readback(W, H, seen, sizeof seen), ENOENT);
#ifndef LGTK_FAKE
    bad |= expect("no surface to write", lgtk_mac_surface_write(0, 0, frame, 4 * W), ENOENT);
    bad |= expect("no surface to show", lgtk_mac_surface_show(0), ENOENT);
    bad |= expect("slot", lgtk_mac_surface_create(LGTK_MAC_SURFACES, W, H), EINVAL);
    bad |= expect("size", lgtk_mac_surface_create(0, 0, H), EINVAL);
#endif
    bad |= expect("create", lgtk_mac_surface_create(0, W, H), 0);
    bad |= expect("busy", lgtk_mac_surface_busy(&mask), 0);
    bad |= expect("other slots", (int)(mask & 6), 6);
    printf("  a new surface is %s\n", mask & 1 ? "IN USE, not expected" : "not in use");
#ifndef LGTK_FAKE
    bad |= expect("occupied slot", lgtk_mac_surface_create(0, W, H), EEXIST);
    bad |= expect("partial row", lgtk_mac_surface_write(0, 0, frame, 4 * W - 1), EINVAL);
    bad |= expect("one row too many", lgtk_mac_surface_write(0, 1, frame, sizeof frame), EINVAL);
    bad |= expect("row outside", lgtk_mac_surface_write(0, UINT32_MAX, frame, 4 * W), EINVAL);
#endif
    return bad;
}

/* The rule of Mac.Surfaces in a few lines: neither shown nor in use. */
static uint32_t choose(uint32_t shown, uint32_t live, uint32_t mask) {
    for (uint32_t k = 1; k <= live; ++k) {
        uint32_t i = ((shown == NONE ? live - 1 : shown) + k) % live;
        if (i != shown && !(mask >> i & 1)) return i;
    }
    return NONE;
}

static int animate(uint32_t w, uint32_t h, uint32_t live, int count) {
    uint32_t shown = NONE;
    int reused = 0, created = 0, images = 0;
    paint(w, 0, h, 0);
    for (uint32_t i = 0; i < live; ++i) { from[i] = 0; to[i] = h; }
    for (int n = 0; n < count; ++n) {
        /* Change a few rows, sometimes the last ones. */
        uint32_t y0 = (uint32_t)n * 5 % h, y1 = y0 + 3 < h ? y0 + 3 : h, mask = 0;
        paint(w, y0, y1, (uint32_t)n + 1);
        for (uint32_t i = 0; i < live; ++i) {
            if (from[i] == to[i]) { from[i] = y0; to[i] = y1; }
            if (y0 < from[i]) from[i] = y0;
            if (y1 > to[i]) to[i] = y1;
        }
        if (expect("busy", lgtk_mac_surface_busy(&mask), 0)) return 1;
        uint32_t i = live ? choose(shown, live, mask) : NONE;
        printf("  frame %d: in use %u%u%u", n, mask & 1, mask >> 1 & 1, mask >> 2 & 1);
        if (i != NONE) ++reused;
        else if (live < LGTK_MAC_SURFACES) {
            i = live;
            if (expect("create", lgtk_mac_surface_create(i, w, h), 0)) return 1;
            from[i] = 0; to[i] = h;
            ++live; ++created;
        }
        if (i == NONE || n % 11 == 10) {
            puts(", image");
            if (image(w, h)) return 1;
            ++images;
            shown = NONE;
        } else {
            printf(", surface %u, rows %u to %u\n", i, from[i], to[i]);
            size_t line = 4 * (size_t)w;
            if (expect("write", lgtk_mac_surface_write(i, from[i], frame + from[i] * line,
                                                       (to[i] - from[i]) * line), 0) ||
                expect("show", lgtk_mac_surface_show(i), 0)) return 1;
            from[i] = to[i] = 0;
            shown = i;
            last = frame;
            if (same("surface readback", frame, w, h)) return 1;
        }
        usleep(20000);
    }
    printf("  %d created, %d reused, %d images\n", created, reused, images);
    if (reused) return 0;
    puts("  FAILED: no surface was ever free for reuse");
    return 1;
}

#ifdef LGTK_FAKE
int main(void) {
#else
int main(int argc, char **argv) {
    (void)argc; (void)argv;
#endif
    setvbuf(stdout, NULL, _IOLBF, 0);
    if (expect("open", lgtk_mac_open(W, H, NULL, 0, 0), 0)) return 1;
    puts("refused calls");
    int bad = refused();
    if (!bad) { puts("one size"); bad = animate(W, H, 1, FRAMES); }
    if (!bad) {
        puts("another size");
        bad = expect("clear", lgtk_mac_surface_clear(), 0) ||
              same("contents after the release", last, W, H) ||
              animate(W - 20, H - 9, 0, 12);
    }
    bad |= expect("close", lgtk_mac_close(), 0);
    uint32_t mask;
    bad |= expect("busy after close", lgtk_mac_surface_busy(&mask), ENOTCONN);
    puts(bad ? "layer surfaces: FAILED" : "layer surfaces: OK");
    return bad;
}
