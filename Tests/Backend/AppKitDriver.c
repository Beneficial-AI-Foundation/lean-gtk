/* Plan.md §3.4, §4.10 B-9. Substitute only the window operations and
   process entry. Link the real Lean driver and C ABI bridge. */
#include "../../c/macos/lgtk_appkit.h"
/* The calls that show a frame or read it back go through `shows` below, for the fifteenth window. */
#define lgtk_mac_surface_busy fake_surface_busy
#define lgtk_mac_surface_create fake_surface_create
#define lgtk_mac_surface_write fake_surface_write
#define lgtk_mac_surface_show fake_surface_show
#define lgtk_mac_present fake_present
#define lgtk_mac_readback fake_readback
#include "../../scripts/macos-fixtures/SurfaceFake.h"
#undef lgtk_mac_surface_busy
#undef lgtk_mac_surface_create
#undef lgtk_mac_surface_write
#undef lgtk_mac_surface_show
#undef lgtk_mac_present
#undef lgtk_mac_readback
#include <errno.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

extern int lgtk_appkit_client_main(int argc, char **argv);

static int configured, asked, active, opens, closes, geometry, watched, transfers;
static uint64_t menus, trees;

/* The rows of the menu that is installed in this window. A frame alone must not ask for a menu again. */
static char installed[256];

/* The sixth window opens a panel from its menu. */
enum { PANELS = 6 };
static int chosen, submitted;

/* The seventh window takes files in its left half. These records come in order. */
enum { DROPS = 7 };
#define PLACE(px) .x = (px) * 64, .y = 4 * 64
/* Of a pointer event. Nobody made these at a time. */
#define AT(px) PLACE(px), .stamped = LGTK_MAC_UNSTAMPED
static const lgtk_mac_event files[] = {
    {.tag = LGTK_MAC_DRAG, .code = 1, PLACE(4)}, {.tag = LGTK_MAC_DRAG, .code = 1, PLACE(28)},
    {.tag = LGTK_MAC_DRAG}, {.tag = LGTK_MAC_DRAG, .code = 2}, /* no such state */
    {.tag = LGTK_MAC_FILES, .code = 9, .repeat = 1, PLACE(4)},
    {.tag = LGTK_MAC_FILES, .code = 10, .repeat = 1, PLACE(4)}, /* gone */
    {.tag = LGTK_MAC_FILES, .code = 11, .repeat = 1, PLACE(4)}, /* a line break in a name */
    {.tag = LGTK_MAC_FILES, .code = 12, .repeat = 1, PLACE(4)}, /* the reply is for another drop */
    {.tag = LGTK_MAC_FILES, .code = 13, .repeat = 1, PLACE(28)}, /* nobody takes them there */
    {.tag = LGTK_MAC_FILES, .code = 14, .repeat = 2}, /* opened with the app */
    {.tag = LGTK_MAC_CLOSE_REQUEST}
};
enum { FILES = sizeof(files) / sizeof(*files) };
static int reported, answers, fetched;

/* The eighth window has a message for files opened with the app. Each batch is told when the names of the one
   before were fetched. */
enum { OPENS = 8 };
static const char *const batches[] = {
    "file:///z.nes\nfile:///%C3%B8.nes\nfile:///a%20b.nes\n", "file:///a%0Ab\n", NULL /* gone */, "file:///last.nes\n"
};
enum { BATCHES = sizeof(batches) / sizeof(*batches) };
static int told, given;

/* One answer for each place and one for the leave, before the next record. */
int lgtk_mac_drag_answer(int takes) {
    if (!active || opens != DROPS || ++answers != reported || answers > 3) return EPROTO;
    return takes == (answers == 1) ? 0 : EPROTO;
}

/* The ninth window wants full screen from the start, and none when it hears that it has it. It has a largest
   size otherwise. At first the user is faster, but that change fails. */
enum { SCREEN = 9 };
static const struct { int asked; lgtk_mac_event record; } changes[] = {
    {1, {.tag = LGTK_MAC_FULLSCREEN}}, {2, {.tag = LGTK_MAC_FULLSCREEN, .code = 1}},
    {3, {.tag = LGTK_MAC_FULLSCREEN}}, {3, {.tag = LGTK_MAC_FULLSCREEN, .code = 2}}, /* no such state */
    {3, {.tag = LGTK_MAC_CLOSE_REQUEST}}
};
enum { CHANGES = sizeof(changes) / sizeof(*changes) };
static int changed, wishes, bounded;

int lgtk_mac_fullscreen(int on) {
    if (!active || opens != SCREEN || changed != wishes || on != (wishes < 2) || !fake_images) return EPROTO;
    return wishes++ ? 0 : EALREADY;
}

/* The tenth window has a text field, which gets the focus from the Tab key. */
enum { TYPING = 10 };
#define PART(number, kind, part, content, size) "LTX1" number "\0\0\0" kind "\0\0\0" part "\0\0\0" "\0\0\0\0" size "\0\0\0" content
#define TEXT(number, kind, content, size) PART(number, kind, "\0", content, size)
#define A_TEXT(...) .text = TEXT(__VA_ARGS__), .size = sizeof(TEXT(__VA_ARGS__)) - 1
static const struct { lgtk_mac_event record; const char *text; size_t size; } typed[] = {
    {.record = {.tag = LGTK_MAC_FOCUS}},
    {.record = {.tag = LGTK_MAC_KEY_DOWN, .code = 48, .text_size = 1, .text = "\t"}},
    {.record = {.tag = LGTK_MAC_KEY_DOWN, .editor = 1, .text_size = 1, .text = "a"}},
    {A_TEXT("\1", "\1", "a", "\1")}, {A_TEXT("\1", "\2", "\xe3\x81\xab", "\3")},
    {A_TEXT("\1", "\1", "\xe6\x97\xa5", "\3")},
    /* The last letter exchanged, as the accent menu does. */
    {.text = PART("\1", "\4", "\1", "\xe6\x97\xa5\xe6\x9c\xac", "\6"), .size = 30},
    {A_TEXT("\1", "\1", "", "\1")}, /* a text that was lost */
    {A_TEXT("\2", "\1", "b", "\1")}, /* for another editor */
    {.record = {.tag = LGTK_MAC_BLUR}}, {A_TEXT("\1", "\3", "", "\0")},
    {.record = {.tag = LGTK_MAC_CLOSE_REQUEST}}
};
enum { TYPED = sizeof(typed) / sizeof(*typed) };
static int types, editor, editors;

/* Told after the frame that shows the focus or a new text, and before the next wait. */
int lgtk_mac_ime(uint32_t number, int32_t x0, int32_t y0, int32_t x1, int32_t y1) {
    static int32_t last;
    if (!active || opens != TYPING || types < 2 || number > 1 || number != (types < 10)) return EPROTO;
    if (number && (x0 < 0 || x1 < x0 || x1 > 32 * 64 || y0 < 0 || y1 <= y0 || y1 > 32 * 64 || x0 < last)) return EPROTO;
    if (!number && (x0 || y0 || x1 || y1)) return EPROTO;
    if (editors && (uint32_t)editor == number && x0 == last) return EALREADY;
    last = x0;
    editor = (int)number;
    ++editors;
    return 0;
}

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

/* The eleventh window has two shapes for the mouse pointer beside each other. A shape comes once, before the next
   wait, and not while the window is minimized. The third one is refused. No other window has a call. */
enum { SHAPES = 11 };
static const struct { lgtk_mac_event record; int shape; } moves[] = {
    {{.tag = LGTK_MAC_ENTER, AT(4)}, 2}, {{.tag = LGTK_MAC_MOVE, AT(5)}, -1},
    {{.tag = LGTK_MAC_MOVE, AT(20)}, 9}, {{.tag = LGTK_MAC_LEAVE, AT(33)}, 0},
    {{.tag = LGTK_MAC_ENTER, AT(20)}, 9}, {{.tag = LGTK_MAC_UNMAPPED}, -1}, {{.tag = LGTK_MAC_EXPOSE}, -1},
    {{.tag = LGTK_MAC_MAPPED}, 0}, {{.tag = LGTK_MAC_ENTER, AT(4)}, 2}, {{.tag = LGTK_MAC_CLOSE_REQUEST}, -1}
};
enum { MOVES = sizeof(moves) / sizeof(*moves), SHAPE_CALLS = 6 };
static int moved, shapes, shaped;

int lgtk_mac_pointer(uint32_t shape) {
    if (!active || opens != SHAPES || !moved || shaped != moved - 1 || moves[moved - 1].shape != (int)shape) {
        fake_fault();
        return EPROTO;
    }
    shaped = moved;
    return ++shapes == 3 ? EIO : 0;
}

/* The twelfth window has effects that are answered later: one by the handler itself before the loop waits, the
   next by another thread during a wait, together with a second answer and an unknown id. No other window has
   a call of lgtk_mac_wake. As in the shim, a wait remembers it. */
enum { LATE = 12, WAKES = 4 };
static pthread_mutex_t bell = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t rang = PTHREAD_COND_INITIALIZER;
static int rung, wakes, slept;

void lgtk_mac_wake(void) {
    pthread_mutex_lock(&bell);
    if (!active || opens != LATE) fake_fault();
    rung = 1;
    ++wakes;
    pthread_cond_signal(&rang);
    pthread_mutex_unlock(&bell);
}

/* A wait that only lgtk_mac_wake ends. Ten seconds without one are a failure. */
static int late(lgtk_mac_event *event, uint32_t ms) {
    struct timespec end;
    int code = 0;
    timespec_get(&end, TIME_UTC);
    end.tv_sec += 10;
    pthread_mutex_lock(&bell);
    int last = !rung && wakes == WAKES && frames == 3;
    if (ms && !last) {
        if (ms != UINT32_MAX) code = EPROTO; /* nothing else limits the wait */
        ++slept;
        while (!rung && !code) code = pthread_cond_timedwait(&rang, &bell, &end);
    }
    rung = 0;
    pthread_mutex_unlock(&bell);
    if (code) return code;
    if (!ms || !last) return EAGAIN;
    *event = (lgtk_mac_event){.tag = LGTK_MAC_CLOSE_REQUEST};
    return 0;
}

/* The thirteenth window has two views for a pinch beside each other. The second gesture is cut by minimizing, and
   its rest comes after that. The last record but one is a whole gesture. */
enum { PINCH = 13 };
#define FINGERS(phase, px, change) {.tag = LGTK_MAC_MAGNIFY, .code = phase, PLACE(px), .dx = change}
static const lgtk_mac_event pinch[] = {
    FINGERS(32, 4, 0), FINGERS(1, 4, 0), FINGERS(4, 28, 6554), FINGERS(8, 28, 0),
    FINGERS(1, 20, 0), FINGERS(4, 21, INT32_MIN), {.tag = LGTK_MAC_UNMAPPED}, FINGERS(4, 20, 9), FINGERS(8, 20, 0),
    {.tag = LGTK_MAC_MAPPED}, {.tag = LGTK_MAC_MAGNIFY, .code = 1, .modifiers = 1}, /* not zero */
    FINGERS(9, 4, 655), {.tag = LGTK_MAC_CLOSE_REQUEST}
};
enum { PINCHES = sizeof(pinch) / sizeof(*pinch) };
static int fingers;

/* The fourteenth window draws frame after frame by itself, and a choice in its menu is read one frame late, three
   times: it has the revision that the menu had after frame k and comes only once frame k+1 is there. Another row
   changes its flag with the pictures, but not with the first one. */
enum { BEHIND = 14, BEHINDS = 3 };
static int behind, chosen_at;
static uint64_t stamp;

/* The fifteenth window has a timer, and the clock moves in its waits. The message of every odd tick changes
   nothing in view. Until the next tick each call for a surface, an image or a readback is refused. */
enum { STILL = 15, TICKS = 7 };
static int ticks;
static uint64_t elapsed;

/* In the sixteenth window 200 precise scrolls of a point each wait when the first
   is read, with a press and a release after 120 of them. In the seventeenth the same is done by 20 clicks of a
   wheel, and the press comes after 12. Each window counts its looks with 0 ms and its frames. */
enum { BURST = 16, CLICKS = 17 };
static int waited, looks, burst_frames, burst_looks, click_frames, click_looks;

static int waits(lgtk_mac_event *event, uint32_t ms) {
    const int all = opens == BURST ? 200 : 20, part = all * 3 / 5, i = waited;
    looks += !ms;
    if (i > all + 3) return EPROTO; /* The close was read. */
    ++waited;
    if (i == 0) *event = (lgtk_mac_event){.tag = LGTK_MAC_ENTER, AT(8)};
    else if (i == part + 1) *event = (lgtk_mac_event){.tag = LGTK_MAC_DOWN, AT(8)};
    else if (i == part + 2) *event = (lgtk_mac_event){.tag = LGTK_MAC_UP, AT(8)};
    else if (i == all + 3) *event = (lgtk_mac_event){.tag = LGTK_MAC_CLOSE_REQUEST};
    else *event = (lgtk_mac_event){.tag = LGTK_MAC_SCROLL, AT(8), .dy = -64, .precise = opens == BURST};
    return 0;
}

static int shows(const char *call) {
    if (opens != STILL || ticks % 2 == 0) return 1;
    fprintf(stderr, "AppKit driver: window %d calls %s after tick %d, which changed no pixel\n", opens, call, ticks);
    fake_fault();
    return 0;
}

int lgtk_mac_surface_busy(uint32_t *mask) {
    return shows("surface_busy") ? fake_surface_busy(mask) : EPROTO;
}
int lgtk_mac_surface_create(uint32_t slot, uint32_t w, uint32_t h) {
    return shows("surface_create") ? fake_surface_create(slot, w, h) : EPROTO;
}
int lgtk_mac_surface_write(uint32_t slot, uint32_t row, const uint8_t *rows, size_t size) {
    return shows("surface_write") ? fake_surface_write(slot, row, rows, size) : EPROTO;
}
int lgtk_mac_surface_show(uint32_t slot) {
    return shows("surface_show") ? fake_surface_show(slot) : EPROTO;
}
int lgtk_mac_present(uint32_t w, uint32_t h, const uint8_t *pixels, size_t size) {
    return shows("present") ? fake_present(w, h, pixels, size) : EPROTO;
}
int lgtk_mac_readback(uint32_t w, uint32_t h, uint8_t *out, size_t size) {
    return shows("readback") ? fake_readback(w, h, out, size) : EPROTO;
}

int lgtk_mac_open(uint32_t w, uint32_t h, const uint8_t *title, size_t n, int about) {
    /* Only the fifth window has a message for About. */
    if (about != (opens == 4)) return EPROTO;
    if (active || w != 32 || h != 32 || n != 6 || memcmp(title, "Mac \xce\xbb", n))
        return EINVAL;
    active = fake_open = 1;
    geometry = fake_images = fake_shows = fake_creates = 0;
    fake_rows = 0;
    installed[0] = 0;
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
    if (active && opens == SCREEN) /* The largest size comes back with the last report. */
        return max_w == (++bounded < 5 ? 0 : 32) && max_h == (bounded < 5 ? 0 : 48) && bounded <= 5 &&
            (bounded < 5) == (changed < 3) && !min_w && !min_h ? 0 : EPROTO;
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
    if (opens == OPENS && (frames != 5 || fake_images != 5)) fake_fault();
    if (opens == LATE && (frames != 3 || fake_images != 3)) fake_fault();
    if (opens == BURST) burst_frames = frames, burst_looks = looks;
    if (opens == CLICKS) click_frames = frames, click_looks = looks;
    waited = looks = 0;
    if (opens == PANELS && (frames != 6 || fake_images != 6)) fake_fault();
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
    } else if (opens == DROPS) {
        if (reported == FILES) return EPROTO;
        *event = files[reported++];
    } else if (opens == OPENS) {
        if (told != given) return EPROTO;
        if (told < BATCHES) *event = (lgtk_mac_event){.tag = LGTK_MAC_FILES, .code = (uint32_t)++told + 20, .repeat = 2};
        else if (!ms) return EAGAIN; /* messages wait */
        else *event = (lgtk_mac_event){.tag = LGTK_MAC_CLOSE_REQUEST};
    } else if (opens == SCREEN) {
        if (changed == CHANGES || changes[changed].asked != wishes) return ms ? EPROTO : EAGAIN;
        *event = changes[changed++].record;
    } else if (opens == TYPING) {
        if (types == TYPED || typed[types].text) return EPROTO;
        /* A number is told before the first key that comes after the focus. */
        if (typed[types].record.editor != (uint32_t)editor && typed[types].record.tag == LGTK_MAC_KEY_DOWN) return EPROTO;
        *event = typed[types++].record;
    } else if (opens == SHAPES) {
        if (!ms) return EAGAIN;
        if (moved == MOVES || (moved && moves[moved - 1].shape >= 0 && shaped != moved)) return EPROTO;
        if (!moved || moves[moved - 1].shape < 0) shaped = moved;
        *event = moves[moved++].record;
    } else if (opens == LATE) {
        return late(event, ms);
    } else if (opens == BURST || opens == CLICKS) {
        return waits(event, ms);
    } else if (opens == PINCH) {
        if (fingers == PINCHES) return EPROTO;
        *event = pinch[fingers++];
    } else if (opens == PANELS) {
        /* A script chooses, then the mouse, then a key. Each choice changes the model, and so does each
           panel that ends. The rows stay the same, so there is one menu, with the revision 1, and every
           choice reaches the message of its row. The two records in between are refused and counted: one has
           an unknown cause, the other the revision before, which is 0, and no menu ever had that one. */
        const lgtk_mac_event choice = {.tag = LGTK_MAC_MENU, .code = 1, .modifiers = (uint32_t)menus};
        *event = choice;
        if (chosen == 0 && frames == 1) event->x = LGTK_CAUSE_OTHER;
        else if (chosen == 1 && frames == 2) event->x = LGTK_CAUSE_KEY + 1;
        else if (chosen == 2 && frames == 2) { event->x = LGTK_CAUSE_MOUSE; --event->modifiers; }
        else if (chosen == 3 && frames == 2) event->x = LGTK_CAUSE_MOUSE;
        else if (chosen == 4 && frames == 4) event->x = LGTK_CAUSE_KEY;
        else if (chosen == 5 && frames == 6) *event = (lgtk_mac_event){.tag = LGTK_MAC_CLOSE_REQUEST};
        else return EAGAIN;
        ++chosen;
    } else if (opens == BEHIND) {
        if (behind < BEHINDS && !chosen_at) {
            chosen_at = frames;
            stamp = menus;
            return ms ? EPROTO : EAGAIN; /* the next frame is on its way */
        }
        if (behind < BEHINDS && frames > chosen_at) {
            /* One frame came in between. It left the menu alone for the first choice only. */
            if (frames != chosen_at + 1 || (stamp == menus) != !behind) return EPROTO;
            chosen_at = 0;
            ++behind;
            *event = (lgtk_mac_event){.tag = LGTK_MAC_MENU, .code = 2, .modifiers = (uint32_t)stamp,
                                      .x = LGTK_CAUSE_MOUSE};
        } else if (!ms) return EAGAIN;
        else *event = (lgtk_mac_event){.tag = LGTK_MAC_CLOSE_REQUEST};
    } else if (opens == STILL) {
        if (!ms) return EAGAIN;
        if (ticks < TICKS) {
            if (ms == UINT32_MAX) return EPROTO; /* the timer limits every wait */
            elapsed += (uint64_t)ms * 1000000;
            ++ticks;
            return EAGAIN;
        }
        *event = (lgtk_mac_event){.tag = LGTK_MAC_CLOSE_REQUEST};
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
    if (code || active || configured != 1 || asked != 2 || opens != 17 || closes != 17 || burst_frames != 4 || burst_looks != 200 || click_frames != 22 || click_looks != 20 || ticks != TICKS || behind != BEHINDS || fingers != PINCHES || moved != MOVES || shapes != SHAPE_CALLS || fake_faults || wakes != WAKES || !slept || slept > WAKES || types != TYPED || editor || editors < 3 || changed != CHANGES || wishes != 3 || bounded != 5 || reported != FILES || answers != 3 || fetched != 6 || given != BATCHES || transfers != 1 || watched != 1 || menus != 10 || chosen != 6 || submitted != 2 || trees != 3 || fake_reads < 20) {
        fprintf(stderr, "AppKit driver failed: exit=%d active=%d opens=%d closes=%d frames=%d reads=%d faults=%d wakes=%d slept=%d\n",
                code, active, opens, closes, frames, fake_reads, fake_faults, wakes, slept);
        return 1;
    }
    printf("AppKit driver: 200 scrolls that waited: %d frames, %d looks; 20 clicks: %d frames, %d looks\n",
           burst_frames, burst_looks, click_frames, click_looks);
    puts("AppKit driver: checked accessibility publish and clear, cancelled paste, menu, appearance registration, frames, reused and refused surfaces, resize, image path, reply, About, panels from a menu choice, a refused path, file drops with answers for the pointer, refused drops, files opened with the app, full screen, text of an input method, shapes of the mouse pointer, late answers from another thread, pinches over two views, no menu for a frame with the same rows, menu choices read one frame late, no frame for a message that changes no pixel, 200 scrolls that wait merged around a press, clicks of a wheel one by one, failed readback and cleanup OK");
    return 0;
}

int lgtk_mac_service(uint64_t revision, const lgtk_mac_group *groups, size_t count) {
    if (!active) return ENOTCONN;
    if (revision) {
        char rows[sizeof(installed)] = "menu";
        size_t n = 4;
        for (size_t i = 0; i < count; ++i) {
            n += (size_t)snprintf(rows + n, sizeof(rows) - n, "\n%s", groups[i].title);
            for (size_t j = 0; j < groups[i].count && n < sizeof(rows); ++j)
                n += (size_t)snprintf(rows + n, sizeof(rows) - n, "\n%u %d %s", groups[i].items[j].tag,
                                      groups[i].items[j].enabled, groups[i].items[j].title);
            if (n >= sizeof(rows)) return EINVAL;
        }
        if (!strcmp(rows, installed)) {
            fprintf(stderr, "AppKit driver: window %d asks for the installed menu again, revision %d\n",
                    opens, (int)revision);
            return EPROTO;
        }
        memcpy(installed, rows, sizeof(rows));
    }
    if (opens == BEHIND) {
        if (revision == 1) menus = 0;
        return revision == ++menus && count == 1 && groups[0].count == 2 &&
            !strcmp(groups[0].items[1].title, "Zoom out") && groups[0].items[1].enabled ? 0 : EINVAL;
    }
    if (opens == PANELS) {
        if (revision == 1) menus = 0;
        return revision == ++menus && count == 1 && groups[0].count == 1 &&
            !strcmp(groups[0].items[0].title, "Open") && groups[0].items[0].tag == 1 ? 0 : EINVAL;
    }
    if (!revision) return !count && !groups && !watched++ ? 0 : EINVAL;
    if (!watched || revision != ++menus || count != 1 || strcmp(groups[0].title, "File") ||
        groups[0].count != 2) return EINVAL;
    const lgtk_mac_item *items = groups[0].items;
    if (strcmp(items[0].title, "Run λ") || items[0].tag != 1 || !items[0].enabled ||
        strcmp(items[1].title, "Stop") || items[1].tag != 2 || items[1].enabled) return EINVAL;
    return 0;
}

uint64_t lgtk_mac_now(void) { return UINT64_C(5000000000) + elapsed; }

int lgtk_mac_transfer(uint32_t op, uint64_t serial, uint64_t expiry,
                      const uint8_t *data, size_t length, uint32_t cap,
                      uint8_t **out, size_t *size) {
    if (opens == DROPS || opens == OPENS) {
        const char *names = serial == 11 ? "file:///a%0Ab\n" : "file:///a%20b.pdf\nfile:///%C3%B8.pdf\n";
        uint32_t want = opens == DROPS ? files[reported - 1].code : (uint32_t)told + 20;
        if (op != LGTK_FILES || serial != want || expiry || length || cap != LGTK_TRANSFER_CAP) return EPROTO;
        if (opens == DROPS) ++fetched;
        else names = batches[given++];
        int gone = serial == 10 || !names;
        lgtk_mac_reply reply = {0x3146504c, 1, gone ? 4 : 2, gone ? 0 : (uint32_t)strlen(names),
                                serial == 12 ? 9 : serial, 0};
        *size = sizeof(reply) + reply.length;
        *out = malloc(*size);
        if (!*out) return ENOMEM;
        memcpy(*out, &reply, sizeof(reply));
        if (!gone) memcpy(*out + sizeof(reply), names, reply.length);
        return 0;
    }
    if (opens == PANELS) {
        /* The first file has a line break in its name. The deadline is that of the choice. */
        const char *path = submitted == 1 ? "/a\nb" : "/chosen.NES";
        if (op == LGTK_OPEN) {
            *out = NULL;
            *size = 0;
            return serial == (uint64_t)++submitted && expiry == UINT64_C(10000000000) && length == 8 &&
                !memcmp(data, "Open\0nes", 8) ? 0 : EPROTO;
        }
        if (op != LGTK_POLL || serial != (uint64_t)submitted || cap < 32 + strlen(path)) return EPROTO;
        lgtk_mac_reply reply = {0x314e504c, 1, 2, (uint32_t)strlen(path), serial, 0};
        *size = sizeof(reply) + strlen(path);
        *out = malloc(*size);
        if (!*out) return ENOMEM;
        memcpy(*out, &reply, sizeof(reply));
        memcpy(*out + sizeof(reply), path, strlen(path));
        return 0;
    }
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
    if (active && geometry && opens == TYPING && types < TYPED && typed[types].text) {
        *action = malloc(typed[types].size);
        if (!*action) return ENOMEM;
        *size = typed[types].size;
        memcpy(*action, typed[types++].text, *size);
        return 0;
    }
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
