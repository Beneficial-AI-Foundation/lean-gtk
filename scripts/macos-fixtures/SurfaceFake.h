/* Plan.md §3.4, §4.10 B-8. Portable stand-in for the layer of
   c/macos/lgtk_appkit.m, included by one test translation unit. Rows are
   padded, surfaces are shared by reference with the layer, and the fake
   window server holds the last few surfaces shown. It counts every call that
   Mac.Surfaces promises never to make. It says nothing about AppKit. */
#ifndef LGTK_SURFACE_FAKE_H
#define LGTK_SURFACE_FAKE_H
#include "lgtk_appkit.h"
#include <errno.h>
#include <stdlib.h>
#include <string.h>

typedef struct { uint32_t w, h, refs; size_t stride; uint8_t *bytes; int image; } fake_plane;

static fake_plane *fake_slots[LGTK_MAC_SURFACES], *fake_layer, *fake_recent[LGTK_MAC_SURFACES];
static int fake_open, fake_faults, fake_live;
static int fake_images, fake_shows, fake_creates, fake_reads;
static size_t fake_rows;
/* How many of the last shown surfaces are in use, and calls to fail once. */
static unsigned fake_held;
static int fake_create_error, fake_write_error, fake_show_error, fake_corrupt;

static fake_plane *fake_retain(fake_plane *p) { if (p) ++p->refs; return p; }

static void fake_release(fake_plane *p) {
    if (!p || --p->refs) return;
    free(p->bytes);
    free(p);
    --fake_live;
}

static fake_plane *fake_plane_new(uint32_t w, uint32_t h, size_t stride, int image) {
    fake_plane *p = calloc(1, sizeof(*p));
    if (!p) abort();
    *p = (fake_plane){w, h, 1, stride, malloc(stride * h), image};
    if (!p->bytes) abort();
    memset(p->bytes, 0xa5, stride * h);
    ++fake_live;
    return p;
}

static void fake_assign(fake_plane *p) {
    fake_release(fake_layer);
    fake_layer = fake_retain(p);
    fake_release(fake_recent[LGTK_MAC_SURFACES - 1]);
    for (int i = LGTK_MAC_SURFACES - 1; i > 0; --i) fake_recent[i] = fake_recent[i - 1];
    fake_recent[0] = fake_retain(p);
}

static int fake_in_use(const fake_plane *p) {
    for (unsigned i = 0; i < fake_held && i < LGTK_MAC_SURFACES; ++i)
        if (fake_recent[i] == p) return 1;
    return 0;
}

static int fake_once(int *error) { int code = *error; *error = 0; return code; }
static int fake_fault(void) { ++fake_faults; return EPROTO; }

int lgtk_mac_surface_clear(void) {
    for (int i = 0; i < LGTK_MAC_SURFACES; ++i) {
        fake_release(fake_slots[i]);
        fake_slots[i] = NULL;
    }
    return 0;
}

/* For lgtk_mac_close. Afterwards no pixels may be left. */
static void fake_reset(void) {
    lgtk_mac_surface_clear();
    fake_release(fake_layer);
    fake_layer = NULL;
    for (int i = 0; i < LGTK_MAC_SURFACES; ++i) {
        fake_release(fake_recent[i]);
        fake_recent[i] = NULL;
    }
    if (fake_live) fake_fault();
}

int lgtk_mac_surface_busy(uint32_t *mask) {
    if (!mask) return EINVAL;
    if (!fake_open) return ENOTCONN;
    *mask = 0;
    for (uint32_t i = 0; i < LGTK_MAC_SURFACES; ++i)
        if (!fake_slots[i] || fake_in_use(fake_slots[i])) *mask |= 1u << i;
    return 0;
}

int lgtk_mac_surface_create(uint32_t slot, uint32_t w, uint32_t h) {
    if (slot >= LGTK_MAC_SURFACES || !lgtk_mac_frame_size(w, h)) { fake_fault(); return EINVAL; }
    if (!fake_open) return ENOTCONN;
    if (fake_slots[slot]) { fake_fault(); return EEXIST; }
    int code = fake_once(&fake_create_error);
    if (code) return code;
    fake_slots[slot] = fake_plane_new(w, h, (size_t)w * 4 + 48, 0);
    ++fake_creates;
    return 0;
}

int lgtk_mac_surface_write(uint32_t slot, uint32_t row, const uint8_t *rows, size_t size) {
    fake_plane *p = slot < LGTK_MAC_SURFACES ? fake_slots[slot] : NULL;
    if (!rows || !size) { fake_fault(); return EINVAL; }
    if (!p) { fake_fault(); return ENOENT; }
    size_t line = (size_t)p->w * 4, count = size / line;
    if (size % line || count > p->h || row > p->h - count) { fake_fault(); return EINVAL; }
    if (p == fake_layer || fake_in_use(p)) fake_fault();
    int code = fake_once(&fake_write_error);
    for (size_t i = 0; i < (code ? count / 2 : count); ++i)
        memcpy(p->bytes + (row + i) * p->stride, rows + i * line, line);
    fake_rows += count;
    return code;
}

int lgtk_mac_surface_show(uint32_t slot) {
    fake_plane *p = slot < LGTK_MAC_SURFACES ? fake_slots[slot] : NULL;
    if (!fake_open) return ENOTCONN;
    if (!p) { fake_fault(); return ENOENT; }
    int code = fake_once(&fake_show_error);
    if (code) return code;
    fake_assign(p);
    ++fake_shows;
    return 0;
}

int lgtk_mac_present(uint32_t w, uint32_t h, const uint8_t *pixels, size_t size) {
    if (!pixels || !size || lgtk_mac_frame_size(w, h) != size) return EINVAL;
    if (!fake_open) return ENOTCONN;
    fake_plane *p = fake_plane_new(w, h, (size_t)w * 4, 1);
    memcpy(p->bytes, pixels, size);
    fake_assign(p);
    fake_release(p);
    ++fake_images;
    return 0;
}

int lgtk_mac_readback(uint32_t w, uint32_t h, uint8_t *out, size_t size) {
    if (!out || !size || lgtk_mac_frame_size(w, h) != size) return EINVAL;
    if (!fake_open) return ENOTCONN;
    if (!fake_layer) return ENOENT;
    if (fake_layer->w != w || fake_layer->h != h) return EMSGSIZE;
    for (size_t i = 0; i < h; ++i)
        memcpy(out + i * w * 4, fake_layer->bytes + i * fake_layer->stride, (size_t)w * 4);
    ++fake_reads;
    if (fake_once(&fake_corrupt)) out[0] ^= 1;
    return 0;
}
#endif
