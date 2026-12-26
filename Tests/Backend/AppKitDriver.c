/* Plan.md §3.4, §4.10 B-9. Substitute only the window operations and
   process entry. Link the real Lean driver and C ABI bridge. */
#include "../../scripts/macos-fixtures/SurfaceFake.h"
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern int lgtk_appkit_client_main(int argc, char **argv);

static int configured, asked, active, opens, closes, geometry, watched, transfers;
static uint64_t menus, trees;

/* The third window runs many frames through reused surfaces. */
enum { STRESS = 3, RESIZE = 14 };
#define frames (fake_images + fake_shows)

/* Change what the window server holds, and let calls fail, as frames go by. */
static void stress(void) {
    static int done = -1;
    if (done == frames) return;
    done = frames;
    fake_held = frames < 4 ? 1 : frames < 7 ? 2 : frames < 9 ? 3 : frames < 20 ? 1 : 2;
    if (frames == 10) fake_write_error = EIO;
    if (frames == 12) fake_show_error = EIO;
    if (frames == RESIZE) fake_create_error = ENOMEM;
}

int lgtk_mac_open(uint32_t w, uint32_t h, const uint8_t *title, size_t n, int about) {
    /* Only the last window has a message for About. */
    if (about != (opens == 4)) return EPROTO;
    if (active || w != 32 || h != 32 || n != 6 || memcmp(title, "Mac \xce\xbb", n))
        return EINVAL;
    active = fake_open = 1;
    geometry = fake_images = fake_shows = fake_creates = 0;
    fake_rows = 0;
    fake_corrupt = !opens;
    fake_held = 1;
    ++opens;
    return 0;
}

int lgtk_mac_room(uint32_t *w, uint32_t *h) {
    *w = 1440;
    *h = 800;
    return 0;
}

/* The fourth window asks for bounds, once, and only after its first frame. */
int lgtk_mac_configure(const uint8_t *title, size_t n, uint32_t min_w, uint32_t min_h,
                       uint32_t max_w, uint32_t max_h) {
    if (!active || opens != 4 || frames != 1 || n != 6 || memcmp(title, "Mac \xce\xbb", n)) return EPROTO;
    ++configured;
    return min_w == 20 && min_h == 8 && max_w == 32 && max_h == 48 ? 0 : EINVAL;
}

int lgtk_mac_close(void) {
    if (!active) return EINVAL;
    /* 6 of the 28 writes are whole surfaces of at most 64 rows, the others are partial. */
    if (opens == STRESS) {
        printf("AppKit driver: %d surfaces took %zu rows\n", fake_shows, fake_rows);
        if (fake_rows > (size_t)fake_shows * 48) fake_fault();
    }
    fake_reset();
    active = fake_open = 0;
    ++closes;
    return 0;
}

int lgtk_mac_next(lgtk_mac_event *event, uint32_t ms) {
    if (!active) return EINVAL;
    if (!geometry) {
        *event = (lgtk_mac_event){.tag = LGTK_MAC_GEOMETRY,
                                  .x = 32 * 64, .y = 32 * 64, .scale64 = 128};
        geometry = 1;
    } else if (opens == STRESS) {
        stress();
        if (geometry == 1 && frames >= RESIZE) {
            *event = (lgtk_mac_event){.tag = LGTK_MAC_GEOMETRY,
                                      .x = 40 * 64, .y = 28 * 64, .scale64 = 128};
            geometry = 2;
        } else if (!ms) return EAGAIN;
        else *event = (lgtk_mac_event){.tag = LGTK_MAC_CLOSE_REQUEST};
    } else if ((opens == 5 && frames == 1) || (opens == 4 && frames == 2 && !asked)) {
        /* One is answered with a message, the other was not asked for. */
        *event = (lgtk_mac_event){.tag = LGTK_MAC_ABOUT};
        ++asked;
    } else if (frames == 1 && !ms) {
        return EAGAIN; /* Let the queued effect response run. */
    } else if (frames == 2) {
        *event = (lgtk_mac_event){.tag = LGTK_MAC_CLOSE_REQUEST};
    } else return EPROTO;
    return 0;
}

int main(int argc, char **argv) {
    int code = lgtk_appkit_client_main(argc, argv);
    if (code || active || configured != 1 || asked != 2 || opens != 5 || closes != 5 || fake_faults || frames != 2 || fake_images != 2 || transfers != 1 || watched != 1 || menus != 2 || trees != 3 || fake_reads < 20) {
        fprintf(stderr, "AppKit driver failed: exit=%d active=%d opens=%d closes=%d frames=%d reads=%d faults=%d\n",
                code, active, opens, closes, frames, fake_reads, fake_faults);
        return 1;
    }
    puts("AppKit driver: checked accessibility publish and clear, cancelled paste, menu, appearance registration, frames, reused and refused surfaces, resize, image path, reply, About, failed readback and cleanup OK");
    return 0;
}

int lgtk_mac_service(uint64_t revision, const lgtk_mac_group *groups, size_t count) {
    if (!active) return ENOTCONN;
    if (!revision) return !count && !groups && !watched++ ? 0 : EINVAL;
    if (!watched || revision != ++menus || count != 1 || strcmp(groups[0].title, "File") ||
        groups[0].count != 2) return EINVAL;
    const lgtk_mac_item *items = groups[0].items;
    if (strcmp(items[0].title, "Run λ") || items[0].tag != 1 || !items[0].enabled ||
        strcmp(items[1].title, "Stop") || items[1].tag != 2 || items[1].enabled) return EINVAL;
    return 0;
}

uint64_t lgtk_mac_now(void) { return UINT64_C(5000000000); }

int lgtk_mac_transfer(uint32_t op, uint64_t serial, uint64_t expiry,
                      const uint8_t *data, size_t length, uint32_t cap,
                      uint8_t **out, size_t *size) {
    (void)data;
    if (!active || op != LGTK_READ || serial != 1 || expiry || length ||
        cap != LGTK_TRANSFER_CAP || transfers++) return EINVAL;
    lgtk_mac_reply reply = {0x3142504c, 1, 3, 0, serial, 0};
    *out = malloc(sizeof(reply));
    if (!*out) return ENOMEM;
    memcpy(*out, &reply, sizeof(reply));
    *size = sizeof(reply);
    return 0;
}

int lgtk_mac_record(lgtk_mac_event *event, uint32_t ms, uint8_t **action, size_t *size) {
    *action = NULL;
    *size = 0;
    return lgtk_mac_next(event, ms);
}

int lgtk_mac_ax(uint64_t revision, const lgtk_ax_row *rows, size_t count) {
    if (!active || revision != ++trees) return EPROTO;
    if (revision == 3) return !count && !rows ? 0 : EINVAL;
    if (!count || !rows || !rows[0].fields.handle) return EINVAL;
    for (size_t i = 0; i < count; ++i)
        if (rows[i].fields.role == 2 && !strcmp(rows[i].label, revision == 1 ? "0" : "7"))
            return 0;
    return EPROTO;
}
