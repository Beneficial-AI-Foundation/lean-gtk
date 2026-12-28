/* A stand-in for the AppKit shim and for MenuChoice.m, for Menus.lean on every system (docs/menu-choice-plan.md
   §5.5). One window, a queue of events and one menu bar. As in the shim, a choice has the revision that the last
   call of lgtk_mac_service gave to the rows, also when that call had the same rows, and a disabled row cannot be
   chosen. It checks the test program and the Lean side of a choice, not the shim. */
#define _GNU_SOURCE
#include "lgtk_appkit.h"
#include "MenuChoice.h"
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
static int active, woken, calls, presents;

/* The rows of the menu bar, without their headings. */
enum { ROWS = 16 };
static struct { char title[32]; uint32_t tag; int enabled; } bar[ROWS];
static size_t rows;
static uint64_t shown;

/* With the lock. */
static void put(lgtk_mac_event e) {
    if (tail - head == 256) abort();
    queue[tail++ % 256] = e;
    pthread_cond_broadcast(&more);
}

uint64_t lgtk_mac_now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
}

int lgtk_mac_open(uint32_t w, uint32_t h, const uint8_t *title, size_t size, int about) {
    if (active || about || size != 13 || memcmp(title, "LeanGtk menus", 13)) return EINVAL;
    pthread_mutex_lock(&lock);
    active = 1;
    calls = presents = 0;
    put((lgtk_mac_event){.tag = LGTK_MAC_GEOMETRY, .x = (int32_t)w * 64, .y = (int32_t)h * 64, .scale64 = 64});
    put((lgtk_mac_event){.tag = LGTK_MAC_FOCUS});
    pthread_mutex_unlock(&lock);
    return 0;
}

int lgtk_mac_close(void) {
    if (!active) return ENOTCONN;
    pthread_mutex_lock(&lock);
    active = 0;
    head = tail;
    rows = 0;
    shown = 0;
    pthread_mutex_unlock(&lock);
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

int lgtk_mac_service(uint64_t revision, const lgtk_mac_group *groups, size_t count) {
    if (!active) return ENOTCONN;
    if (!revision || !groups) return EINVAL; /* Menus.lean always has a menu and asks for nothing else. */
    int code = 0;
    pthread_mutex_lock(&lock);
    ++calls;
    shown = revision;
    rows = 0;
    for (size_t i = 0; i < count && !code; ++i)
        for (size_t j = 0; j < groups[i].count && !code; ++j) {
            const lgtk_mac_item *row = &groups[i].items[j];
            if (rows == ROWS || strlen(row->title) >= sizeof(bar[rows].title)) { code = EINVAL; break; }
            strcpy(bar[rows].title, row->title);
            bar[rows].tag = row->tag;
            bar[rows++].enabled = row->enabled;
        }
    pthread_mutex_unlock(&lock);
    return code;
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
/* Menus.lean uses none of these. */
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

int lgtk_menu_real(void) { return 0; }

int lgtk_menu_choose(const char *title) {
    int code = ENOENT;
    pthread_mutex_lock(&lock);
    for (size_t i = 0; i < rows && code == ENOENT; ++i) {
        if (strcmp(bar[i].title, title)) continue;
        code = bar[i].enabled ? 0 : EACCES;
        if (!code)
            put((lgtk_mac_event){.tag = LGTK_MAC_MENU, .code = bar[i].tag, .modifiers = (uint32_t)shown,
                                 .repeat = (uint32_t)(shown >> 32), .x = LGTK_CAUSE_OTHER});
    }
    pthread_mutex_unlock(&lock);
    return code;
}

void lgtk_menu_state(char *out, size_t size) {
    pthread_mutex_lock(&lock);
    int n = snprintf(out, size, "a stand-in for AppKit: window %d, %zu records waiting, %d frames, %d menu requests, "
                     "revision %llu, rows:", active, tail - head, presents, calls, (unsigned long long)shown);
    for (size_t i = 0; i < rows && n >= 0 && (size_t)n < size; ++i)
        n += snprintf(out + n, size - (size_t)n, " %s%s", bar[i].title, bar[i].enabled ? "" : " (disabled)");
    pthread_mutex_unlock(&lock);
}

extern int lgtk_appkit_client_main(int argc, char **argv);
int main(int argc, char **argv) {
    int code = lgtk_appkit_client_main(argc, argv);
    return code ? code : active;
}
