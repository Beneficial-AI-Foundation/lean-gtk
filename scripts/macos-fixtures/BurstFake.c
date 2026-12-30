/* A stand-in for the AppKit shim and for BurstInput.m, for Bursts.lean on every system (docs/macos-frames-plan.md
   §5.5). One window and a ring as in the shim (c/macos/lgtk_appkit.m, lgtkPush and lgtk_mac_record): 4096 places,
   and one record too many is a fault that stays until the window is closed. It checks the test program and the Lean
   side of the merging, and nothing of AppKit. */
#define _GNU_SOURCE
#include "lgtk_appkit.h"
#include "BurstInput.h"
#include <errno.h>
#include <pthread.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t more = PTHREAD_COND_INITIALIZER;
static lgtk_mac_event ring[LGTK_MAC_EVENTS];
static size_t head, used;
static int fault = ENOTCONN;
static int active, woken, presents;

static char said[2048];
static uint32_t said_kinds;
static int32_t distance;

static void put(lgtk_mac_event e) {
    pthread_mutex_lock(&lock);
    if (!fault) {
        if (used == LGTK_MAC_EVENTS) fault = ENOBUFS;
        else ring[(head + used++) % LGTK_MAC_EVENTS] = e;
        pthread_cond_signal(&more);
    }
    pthread_mutex_unlock(&lock);
}

static void reset(int error) {
    pthread_mutex_lock(&lock);
    head = used = 0;
    fault = error;
    pthread_mutex_unlock(&lock);
}

uint64_t lgtk_mac_now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
}

int lgtk_mac_open(uint32_t w, uint32_t h, const uint8_t *title, size_t size, int about) {
    if (active || about || size != 14 || memcmp(title, "LeanGtk bursts", 14)) return EINVAL;
    active = 1;
    presents = 0;
    reset(0);
    put((lgtk_mac_event){.tag = LGTK_MAC_GEOMETRY, .x = (int32_t)w * 64, .y = (int32_t)h * 64, .scale64 = 64});
    put((lgtk_mac_event){.tag = LGTK_MAC_FOCUS});
    return 0;
}

int lgtk_mac_close(void) {
    if (!active) return ENOTCONN;
    active = 0;
    reset(ENOTCONN);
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
    if (!used && !fault && !woken && ms) (void)pthread_cond_timedwait(&more, &lock, &end);
    if (fault) code = fault;
    else if (used) {
        *event = ring[head];
        head = (head + 1) % LGTK_MAC_EVENTS;
        --used;
    } else { woken = 0; code = EAGAIN; }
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
    pthread_cond_signal(&more);
    pthread_mutex_unlock(&lock);
}

int lgtk_mac_present(uint32_t w, uint32_t h, const uint8_t *pixels, size_t size) {
    ++presents;
    return pixels && size == lgtk_mac_frame_size(w, h) ? 0 : EINVAL;
}
int lgtk_mac_configure(const uint8_t *title, size_t size, uint32_t a, uint32_t b, uint32_t c, uint32_t d) {
    (void)title; (void)size; (void)a; (void)b; (void)c; (void)d;
    return 0;
}
int lgtk_mac_pointer(uint32_t shape) { return shape < LGTK_MAC_SHAPES ? 0 : EINVAL; }
int lgtk_mac_ime(uint32_t number, int32_t x0, int32_t y0, int32_t x1, int32_t y1) {
    (void)x0; (void)y0; (void)x1; (void)y1;
    return number ? EINVAL : 0;
}
/* Bursts.lean uses none of these. */
int lgtk_mac_transfer(uint32_t op, uint64_t serial, uint64_t expiry, const uint8_t *data, size_t length,
                      uint32_t cap, uint8_t **out, size_t *size) {
    (void)op; (void)serial; (void)expiry; (void)data; (void)length; (void)cap; (void)out; (void)size;
    return ENOTSUP;
}
int lgtk_mac_room(uint32_t *w, uint32_t *h) { (void)w; (void)h; return ENODEV; }
int lgtk_mac_fullscreen(int on) { (void)on; return ENOTSUP; }
int lgtk_mac_drag_answer(int takes) { (void)takes; return ENOTSUP; }
int lgtk_mac_ax(uint64_t r, const lgtk_ax_row *a, size_t n) { (void)r; (void)a; (void)n; return ENOTSUP; }
int lgtk_mac_readback(uint32_t w, uint32_t h, uint8_t *out, size_t n) { (void)w; (void)h; (void)out; (void)n; return ENOTSUP; }
int lgtk_mac_surface_busy(uint32_t *mask) { (void)mask; return ENOTSUP; }
int lgtk_mac_surface_create(uint32_t s, uint32_t w, uint32_t h) { (void)s; (void)w; (void)h; return ENOTSUP; }
int lgtk_mac_surface_write(uint32_t s, uint32_t r, const uint8_t *p, size_t n) { (void)s; (void)r; (void)p; (void)n; return ENOTSUP; }
int lgtk_mac_surface_show(uint32_t s) { (void)s; return ENOTSUP; }
int lgtk_mac_surface_clear(void) { return ENOTSUP; }
int lgtk_mac_service(uint64_t r, const lgtk_mac_group *g, size_t n) { (void)r; (void)g; (void)n; return ENOTSUP; }

int lgtk_burst_real(void) { return 0; }
int lgtk_burst_front(void) { return active; }

int lgtk_burst_send(const lgtk_burst_step *steps, size_t count) {
    static const uint32_t tags[LGTK_BURST_KINDS] = {
        LGTK_MAC_ENTER, LGTK_MAC_MOVE, LGTK_MAC_MOVE, LGTK_MAC_DOWN, LGTK_MAC_UP, LGTK_MAC_KEY_DOWN, LGTK_MAC_KEY_UP,
        LGTK_MAC_SCROLL, LGTK_MAC_SCROLL, LGTK_MAC_MAGNIFY};
    static const char *const names[LGTK_BURST_KINDS] = {
        "enter", "move", "drag", "press", "release", "key", "key up", "scroll", "wheel", "pinch"};
    distance = 0;
    if (!active) return ENOENT;
    for (size_t i = 0; i < count; ++i) {
        const lgtk_burst_step *s = &steps[i];
        if (s->kind < 0 || s->kind >= LGTK_BURST_KINDS) return EINVAL;
        lgtk_mac_event e = {.tag = tags[s->kind], .x = s->x * 64, .y = s->y * 64};
        switch (s->kind) {
        case LGTK_BURST_KEY_DOWN: case LGTK_BURST_KEY_UP:
            e.x = e.y = 0;
            e.code = (uint32_t)s->a;
            e.text[0] = (uint8_t)s->b;
            e.text_size = 1;
            break;
        case LGTK_BURST_SCROLL: case LGTK_BURST_WHEEL:
            e.dx = s->a * 64;
            e.dy = s->b * 64;
            e.precise = s->kind == LGTK_BURST_SCROLL;
            distance += e.dy;
            break;
        case LGTK_BURST_PINCH:
            e.code = (uint32_t)s->a;
            e.dx = s->b;
            break;
        default: break;
        }
        // A record about the pointer says that it has no time.
        if (e.tag >= LGTK_MAC_ENTER && e.tag <= LGTK_MAC_SCROLL) e.stamped = LGTK_MAC_UNSTAMPED;
        if (!(said_kinds & (1u << s->kind)) && (s->kind != LGTK_BURST_PINCH || s->b)) {
            said_kinds |= 1u << s->kind;
            size_t n = strlen(said);
            snprintf(said + n, sizeof(said) - n, "%s%s: a made record, tag %u, code %u, at %d %d, distances %d %d, "
                     "precise %u", n ? "\n" : "", names[s->kind], e.tag, e.code, e.x, e.y, e.dx, e.dy, e.precise);
        }
        put(e);
    }
    return 0;
}

int32_t lgtk_burst_distance(void) { return distance; }

void lgtk_burst_said(char *out, size_t size) {
    snprintf(out, size, "%s", said);
    *said = 0;
    said_kinds = 0;
}

void lgtk_burst_state(char *out, size_t size) {
    pthread_mutex_lock(&lock);
    snprintf(out, size, "a stand-in for AppKit: window %d, %zu records waiting, fault %d, %d frames", active, used,
             fault, presents);
    pthread_mutex_unlock(&lock);
}

extern int lgtk_appkit_client_main(int argc, char **argv);
int main(int argc, char **argv) {
    int code = lgtk_appkit_client_main(argc, argv);
    return code ? code : active;
}
