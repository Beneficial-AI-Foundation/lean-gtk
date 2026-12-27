/* A stand-in for the AppKit shim, for Field.lean on systems without AppKit. One window, a queue of events and a
   clipboard that is the file LGTK_FAKE_BOARD, which the stand-ins for pbcopy and pbpaste use too. It checks the
   test program and the Lean side of a paste, not the shim. */
#define _GNU_SOURCE
#include "lgtk_appkit.h"
#include "FieldKeys.h"
#include <errno.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t more = PTHREAD_COND_INITIALIZER;
static lgtk_mac_event queue[256];
static size_t head, tail;
static int active, woken, reads, writes;
static uint32_t editor;

static void push(lgtk_mac_event e) {
    pthread_mutex_lock(&lock);
    if (tail - head == 256) abort();
    queue[tail++ % 256] = e;
    pthread_cond_broadcast(&more);
    pthread_mutex_unlock(&lock);
}

uint64_t lgtk_mac_now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
}

int lgtk_mac_open(uint32_t w, uint32_t h, const uint8_t *title, size_t size, int about) {
    if (active || about || size != 13 || memcmp(title, "LeanGtk field", 13)) return EINVAL;
    active = 1;
    editor = 0;
    push((lgtk_mac_event){.tag = LGTK_MAC_GEOMETRY, .x = (int32_t)w * 64, .y = (int32_t)h * 64, .scale64 = 64});
    push((lgtk_mac_event){.tag = LGTK_MAC_FOCUS});
    return 0;
}

int lgtk_mac_close(void) {
    if (!active) return ENOTCONN;
    active = 0;
    head = tail;
    return 0;
}

int lgtk_mac_next(lgtk_mac_event *event, uint32_t ms) {
    struct timespec end;
    clock_gettime(CLOCK_REALTIME, &end);
    end.tv_sec += ms == UINT32_MAX ? 3600 : ms / 1000;
    end.tv_nsec += ms == UINT32_MAX ? 0 : (long)(ms % 1000) * 1000000;
    if (end.tv_nsec >= 1000000000) { end.tv_nsec -= 1000000000; ++end.tv_sec; }
    int code = 0;
    pthread_mutex_lock(&lock);
    while (head == tail && !woken && ms && code != ETIMEDOUT) code = pthread_cond_timedwait(&more, &lock, &end);
    if (head != tail) { *event = queue[head++ % 256]; code = 0; }
    else { woken = 0; code = EAGAIN; }
    pthread_mutex_unlock(&lock);
    return code;
}

int lgtk_mac_record(lgtk_mac_event *event, uint32_t ms, uint8_t **action, size_t *size) {
    *action = NULL;
    *size = 0;
    return lgtk_mac_next(event, ms);
}

void lgtk_mac_wake(void) {
    pthread_mutex_lock(&lock);
    woken = 1;
    pthread_cond_broadcast(&more);
    pthread_mutex_unlock(&lock);
}

int lgtk_mac_transfer(uint32_t op, uint64_t serial, uint64_t expiry, const uint8_t *data, size_t length,
                      uint32_t cap, uint8_t **out, size_t *size) {
    static uint8_t text[4096];
    size_t n = 0;
    uint32_t status = 2;
    const char *board = getenv("LGTK_FAKE_BOARD");
    if (!board) return ENOENT;
    if (op == LGTK_READ) {
        ++reads;
        FILE *f = expiry || length ? NULL : fopen(board, "rb");
        if (!f) return EINVAL;
        n = fread(text, 1, sizeof(text), f);
        fclose(f);
        if (n > cap - 32) { n = 0; status = 4; }
    } else if (op == LGTK_WRITE) {
        ++writes;
        /* Written beside it and renamed, so that a reader never sees half of it. */
        char part[4096];
        if (!expiry || lgtk_mac_now() > expiry) return ETIME;
        if ((size_t)snprintf(part, sizeof(part), "%s.shim", board) >= sizeof(part)) return ENAMETOOLONG;
        FILE *f = fopen(part, "wb");
        if (!f) return EIO;
        size_t done = fwrite(data, 1, length, f);
        if (fclose(f) || done != length || rename(part, board)) return EIO;
    } else return EINVAL;
    lgtk_mac_reply reply = {0x3142504c, op, status, (uint32_t)n, serial, 0};
    *out = malloc(sizeof(reply) + n);
    if (!*out) return ENOMEM;
    memcpy(*out, &reply, sizeof(reply));
    memcpy(*out + sizeof(reply), text, n);
    *size = sizeof(reply) + n;
    return 0;
}

int lgtk_mac_ime(uint32_t number, int32_t x0, int32_t y0, int32_t x1, int32_t y1) {
    (void)x0; (void)y0; (void)x1; (void)y1;
    pthread_mutex_lock(&lock);
    editor = number;
    pthread_mutex_unlock(&lock);
    return 0;
}

int lgtk_mac_configure(const uint8_t *title, size_t size, uint32_t a, uint32_t b, uint32_t c, uint32_t d) {
    (void)title; (void)size; (void)a; (void)b; (void)c; (void)d;
    return 0;
}
int lgtk_mac_service(uint64_t revision, const lgtk_mac_group *groups, size_t count) {
    return revision && count == 1 && groups[0].count == 3 ? 0 : EINVAL;
}
int lgtk_mac_present(uint32_t w, uint32_t h, const uint8_t *pixels, size_t size) {
    return pixels && size == lgtk_mac_frame_size(w, h) ? 0 : EINVAL;
}
int lgtk_mac_pointer(uint32_t shape) { return shape < LGTK_MAC_SHAPES ? 0 : EINVAL; }
/* Field.lean uses none of these. */
int lgtk_mac_room(uint32_t *w, uint32_t *h) { (void)w; (void)h; return ENODEV; }
int lgtk_mac_fullscreen(int on) { (void)on; return ENOTSUP; }
int lgtk_mac_drag_answer(int takes) { (void)takes; return ENOTSUP; }
int lgtk_mac_ax(uint64_t r, const lgtk_ax_row *rows, size_t n) { (void)r; (void)rows; (void)n; return ENOTSUP; }
int lgtk_mac_readback(uint32_t w, uint32_t h, uint8_t *out, size_t n) { (void)w; (void)h; (void)out; (void)n; return ENOTSUP; }
int lgtk_mac_surface_busy(uint32_t *mask) { (void)mask; return ENOTSUP; }
int lgtk_mac_surface_create(uint32_t s, uint32_t w, uint32_t h) { (void)s; (void)w; (void)h; return ENOTSUP; }
int lgtk_mac_surface_write(uint32_t s, uint32_t r, const uint8_t *p, size_t n) { (void)s; (void)r; (void)p; (void)n; return ENOTSUP; }
int lgtk_mac_surface_show(uint32_t s) { (void)s; return ENOTSUP; }
int lgtk_mac_surface_clear(void) { return ENOTSUP; }

int lgtk_field_front(void) { return active; }

int lgtk_field_key(uint16_t code, uint32_t flags, const char *text) {
    if (!active) return -1;
    lgtk_mac_event e = {.tag = LGTK_MAC_KEY_DOWN, .code = code, .modifiers = flags,
                        .text_size = (uint32_t)strlen(text)};
    memcpy(e.text, text, e.text_size);
    pthread_mutex_lock(&lock);
    e.editor = editor;
    pthread_mutex_unlock(&lock);
    push(e);
    e.tag = LGTK_MAC_KEY_UP;
    e.editor = 0;
    push(e);
    return 0;
}

void lgtk_field_state(char *out, size_t size) {
    snprintf(out, size, "a stand-in for AppKit: window %d, %zu records waiting, %d reads and %d writes", active,
             tail - head, reads, writes);
}

extern int lgtk_appkit_client_main(int argc, char **argv);
int main(int argc, char **argv) {
    int code = lgtk_appkit_client_main(argc, argv);
    return code ? code : active;
}
