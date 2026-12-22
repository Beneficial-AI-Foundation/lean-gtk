/* Plan.md §3.4, §4.10 B-9. Substitute only the window operations and
   process entry. Link the real Lean driver and C ABI bridge. */
#include "lgtk_appkit.h"
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern int lgtk_appkit_client_main(int argc, char **argv);

static int active, opens, closes, geometry, frames, reads, watched, transfers;
static uint64_t menus, trees;
static uint8_t layer[64 * 64 * 4];

int lgtk_mac_open(uint32_t w, uint32_t h, const uint8_t *title, size_t n) {
    if (active || w != 32 || h != 32 || n != 6 || memcmp(title, "Mac \xce\xbb", n))
        return EINVAL;
    active = 1;
    geometry = frames = 0;
    ++opens;
    return 0;
}

int lgtk_mac_close(void) {
    if (!active) return EINVAL;
    active = 0;
    ++closes;
    return 0;
}

int lgtk_mac_next(lgtk_mac_event *event, uint32_t ms) {
    if (!active) return EINVAL;
    if (!geometry) {
        *event = (lgtk_mac_event){.tag = LGTK_MAC_GEOMETRY,
                                  .x = 32 * 64, .y = 32 * 64, .scale64 = 128};
        geometry = 1;
    } else if (frames == 1 && !ms) {
        return EAGAIN; /* Let the queued effect response run. */
    } else if (frames == 2) {
        *event = (lgtk_mac_event){.tag = LGTK_MAC_CLOSE_REQUEST};
    } else return EPROTO;
    return 0;
}

int lgtk_mac_present(uint32_t w, uint32_t h, const uint8_t *data, size_t n) {
    if (!active || !geometry || w != 64 || h != 64 || n != sizeof(layer)) return EINVAL;
    if (frames && !memcmp(data, layer, n)) return EPROTO;
    memcpy(layer, data, n);
    ++frames;
    return 0;
}

int lgtk_mac_readback(uint32_t w, uint32_t h, uint8_t *out, size_t n) {
    if (!active || !frames || w != 64 || h != 64 || n != sizeof(layer)) return EINVAL;
    memcpy(out, layer, n);
    if (++reads == 1) out[0] ^= 1;
    return 0;
}

int main(int argc, char **argv) {
    int code = lgtk_appkit_client_main(argc, argv);
    if (code || active || opens != 2 || closes != 2 || frames != 2 || transfers != 1 || watched != 1 || menus != 2 || trees != 3 || reads != 3) {
        fprintf(stderr, "AppKit driver failed: exit=%d active=%d opens=%d closes=%d frames=%d reads=%d\n",
                code, active, opens, closes, frames, reads);
        return 1;
    }
    puts("AppKit driver: checked accessibility publish and clear, cancelled paste, menu, appearance registration, frames, reply, failed readback and cleanup OK");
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
