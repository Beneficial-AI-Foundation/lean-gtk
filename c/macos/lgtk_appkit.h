/* Plan.md §3.4, §4.10 B-9, R-NES-6. One window, one serialized driver.
   scripts/macos-build.sh describes how to link the process entry point.
   The shim owns main and starts lgtk_appkit_client_main on a worker.
   Never call these operations from main-thread observers or AppKit callbacks.
   Only lgtk_mac_wake is for every thread.
   Pointers must cover the declared length and remain live until return.
   The shim retains no caller storage. All results are zero or a positive
   errno value. Only close and reopen recover from a queue fault. */
#ifndef LGTK_APPKIT_H
#define LGTK_APPKIT_H
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

enum {
    LGTK_MAC_SIDE = 16384, LGTK_MAC_EVENTS = 4096,
    LGTK_MAC_TITLE_BYTES = 4096, LGTK_MAC_KEY_BYTES = 80,
    LGTK_MAC_SURFACES = 3 /* Mac.Surfaces.cap */
};

enum {
    LGTK_MAC_GEOMETRY = 1, LGTK_MAC_FOCUS, LGTK_MAC_BLUR, LGTK_MAC_CLOSE_REQUEST,
    LGTK_MAC_MAPPED, LGTK_MAC_UNMAPPED, LGTK_MAC_EXPOSE,
    LGTK_MAC_ENTER, LGTK_MAC_LEAVE, LGTK_MAC_MOVE, LGTK_MAC_DOWN, LGTK_MAC_UP,
    LGTK_MAC_SCROLL, LGTK_MAC_KEY_DOWN, LGTK_MAC_KEY_UP, LGTK_MAC_FLAGS,
    LGTK_MAC_MENU, LGTK_MAC_APPEARANCE,
    LGTK_MAC_FULLSCREEN, /* A change is over. code is 1 in full screen and 0 not. No other field. */
    LGTK_MAC_FILES = 20, LGTK_MAC_DRAG, /* Mac.Files has their layout. */
    /* A magnifyWithEvent:. code has the low 32 bits of NSEvent.phase, x/y the place as for pointer events, and
       dx magnification times 65536. What does not fit is the nearest number that does, and no number is 0.
       When a change of full screen begins, the last one of the window is sent again with NSEventPhaseCancelled
       and dx 0. No other field. Mac.Magnify has the meaning. */
    LGTK_MAC_MAGNIFY = 22,
    LGTK_MAC_ABOUT = 23 /* No other field. */
};

/* ABI v1, 128 bytes, little endian on arm64 and x86_64 macOS. Every field
   is untrusted. Validate in Lean before use, including tags and UTF-8.
   x/y are signed 1/64 points from top left or content width/height for
   GEOMETRY. dx/dy are native scrollingDeltaX/Y times 64. scale64 is
   backingScaleFactor times 64 on GEOMETRY. code is the native button
   number (zero based) or keyCode. modifiers are native NSEvent flags.
   key bytes are NSEvent.characters, not a text commit or IME decision.
   editor is the number of lgtk_mac_ime that the shim had for a KEY_DOWN, and
   0 in every other event. With a number the text comes as an LTX1 record.
   Pointer events, the tags ENTER to SCROLL, have no text and no editor. There the same bytes are stamped and
   stamp, as lgtk_mac_stamp makes them from NSEvent.timestamp. stamped is never 0 in them.
   The host supplies its own monotone clock for input and activation. */
typedef struct {
    uint32_t tag, code, modifiers, repeat;
    int32_t x, y, dx, dy;
    uint32_t scale64, precise;
    union { uint32_t text_size, stamped; };
    union { uint32_t editor, stamp; };
    uint8_t text[LGTK_MAC_KEY_BYTES];
} lgtk_mac_event;

enum { LGTK_MAC_STAMPED = 1, LGTK_MAC_UNSTAMPED = 2 };

/* NSEvent.timestamp, seconds since the system started, as whole milliseconds modulo 2^32. An event that a
   program made can have the time 0. That one, and a number that is none or is too large for whole
   milliseconds, gives LGTK_MAC_UNSTAMPED and the stamp 0. The bound comes before the conversion, which has no
   meaning in C for a number outside of the integer type. */
static inline void lgtk_mac_stamp(double seconds, lgtk_mac_event *event) {
    const double ms = seconds * 1000.0;
    event->stamped = LGTK_MAC_UNSTAMPED;
    event->stamp = 0;
    if (!(seconds > 0.0 && ms < 9007199254740992.0)) return; /* 2^53. Not true for a NaN. */
    event->stamped = LGTK_MAC_STAMPED;
    event->stamp = (uint32_t)(uint64_t)ms;
}

static inline size_t lgtk_mac_frame_size(uint32_t w, uint32_t h) {
    if (!w || !h || w > LGTK_MAC_SIDE || h > LGTK_MAC_SIDE) return 0;
    return (size_t)w * h * 4;
}

/* What the user did last before a menu row was chosen, in x of the menu event: released the left or right
   mouse button or pressed a key, within the last 2 seconds, or neither. Whether that counts as an action of
   the user is decided in Lean. */
enum { LGTK_CAUSE_OTHER = 0, LGTK_CAUSE_MOUSE = 1, LGTK_CAUSE_KEY = 2 };

/* Menu events carry tag in code, revision in modifiers/repeat (low/high) and the cause in x.
   Appearance carries dark, contrast, reduce motion bits in code, text size
   in modifiers (64ths). Borrowed titles are NUL-free UTF-8 from Lean. */
typedef struct { const char *title; uint32_t tag; int enabled; } lgtk_mac_item;
typedef struct { const char *title; const lgtk_mac_item *items; size_t count; } lgtk_mac_group;
/* Zero revision watches appearance. Positive revisions replace the menu, or only its revision if all
   titles, tags and enabled flags are the same, so that an open menu stays open. A frame that changes no
   row makes no call, so a revision stands for the rows and not for a frame. The first menu, with
   About, Hide and Quit, is the shim's own. It is there while a window is open, also with no groups. */
int lgtk_mac_service(uint64_t revision, const lgtk_mac_group *groups, size_t count);

/* Transfer opcodes match Mac.Service.transfer. The worker owns the returned
   allocation (free it on all paths). A pending panel has a null, empty reply.
   Both the activation epoch and the main thread use lgtk_mac_now.
   A panel takes its title and then up to LGTK_PANEL_TYPES file name extensions, each after a zero
   byte and of 1 to LGTK_PANEL_TYPES characters. EINVAL, and no panel, for any other list. */
enum { LGTK_PANEL_TYPES = 16 };
enum { LGTK_READ = 1, LGTK_WRITE, LGTK_OPEN, LGTK_SAVE, LGTK_DIRECTORY, LGTK_POLL, LGTK_REVOKE, LGTK_FILES };
enum { LGTK_TRANSFER_CAP = 1 << 24 };
typedef struct {
    uint32_t magic, operation, status, length;
    uint64_t serial, reserved;
} lgtk_mac_reply;
uint64_t lgtk_mac_now(void);
int lgtk_mac_transfer(uint32_t op, uint64_t serial, uint64_t expiry,
                      const uint8_t *data, size_t length, uint32_t cap,
                      uint8_t **out, size_t *size);

/* While files are over the window, LGTK_MAC_DRAG tells the place, and that they left. Only the newest one
   waits, beside the queue and after its events. The answer says whether the place that was read last takes
   files. It counts until the next one, but not for a later drag. A drop is told by LGTK_MAC_FILES with its
   serial. LGTK_FILES gives its names, once, unless a later drop took its place. Its reply is described in
   Mac.Files.
   Files opened with the app are told by the same tag with kind 2, after the first GEOMETRY and one batch at
   a time: the next one when the names of this one were fetched. At most 64 URLs wait, also before a window
   opens. The rest is dropped, and a batch without names tells that. */
int lgtk_mac_drag_answer(int takes);

/* The fixed part of one LAX1 row followed by two borrowed NUL-free strings.
   Publish on the serialized worker. Zero rows clears the tree. */
typedef struct {
    uint64_t handle;
    uint32_t role, flags, mask, children;
    int32_t bounds[4], visible[4];
} lgtk_ax_fields;
typedef struct { lgtk_ax_fields fields; const char *label, *value; } lgtk_ax_row;
int lgtk_mac_ax(uint64_t revision, const lgtk_ax_row *rows, size_t count);
/* Variable-length LAA1 actions and LTX1 texts share FIFO order with ordinary events.
   The caller frees *action if non-null. In that case ignore *event. */
int lgtk_mac_record(lgtk_mac_event *event, uint32_t ms, uint8_t **action, size_t *size);

/* Initial content size in whole points. Title is length-delimited UTF-8.
   First event after opening is actual geometry, including backing scale.
   With about, the row About of the application menu sends LGTK_MAC_ABOUT,
   else it opens the standard panel. */
int lgtk_mac_open(uint32_t w, uint32_t h, const uint8_t *title, size_t size, int about);
int lgtk_mac_close(void);
/* The largest content of an ordinary window between the menu bar and the Dock of the main screen,
   in whole points. Works without a window. ENODEV without a screen. */
int lgtk_mac_room(uint32_t *w, uint32_t *h);
/* Title as for opening, and bounds of the content in whole points. Zero sets
   no bound. With equal bounds in both directions the user cannot resize the
   window, and with an upper bound it has no full screen. A content outside
   the bounds is resized, which a GEOMETRY event reports, but not in full screen. */
int lgtk_mac_configure(const uint8_t *title, size_t size, uint32_t min_w, uint32_t min_h,
                       uint32_t max_w, uint32_t max_h);
/* Ask for full screen or to leave it. LGTK_MAC_FULLSCREEN reports when it is done or failed, as it does for
   the user's own changes. EALREADY if a change is under way, or if the last report said this state. Then
   nothing is asked. AppKit may refuse without a word. */
int lgtk_mac_fullscreen(int on);
/* The editor that input methods may write to, 0 for none, and its caret in 1/64 points from the top left of the
   content. A number stands for one editor and is not used again soon. A new one, the loss of the focus and
   closing drop the unfinished text and send a cancel with the old number. Mac.Ime has the layout of LTX1.
   With 0 no input method sees a key, and a key brings its own text. With a number a key that an input method
   used is not told, and neither is its release. While there is a number a held key may bring the accent menu. */
enum { LGTK_TEXT_COMMIT = 1, LGTK_TEXT_PREEDIT, LGTK_TEXT_CANCEL, LGTK_TEXT_REPLACE, LGTK_TEXT_CAP = 1 << 20 };
int lgtk_mac_ime(uint32_t editor, int32_t x0, int32_t y0, int32_t x1, int32_t y1);
/* The shape of the mouse pointer while it is over the content, from now on. Mac.Pointer has the numbers. A new
   window has 0, the arrow. EINVAL for a number from LGTK_MAC_SHAPES on, and then nothing changes. */
enum { LGTK_MAC_SHAPES = 13 };
int lgtk_mac_pointer(uint32_t shape);
/* Relative timeout in milliseconds. Zero polls. EAGAIN means no event,
   including a spurious wake. A close request leaves the window open. */
int lgtk_mac_next(lgtk_mac_event *event, uint32_t timeout_ms);
/* From any thread at any time, also without a window. The present or the next call of lgtk_mac_record or
   lgtk_mac_next ends with EAGAIN, after the records that are already there. Many calls before that are one,
   and closing the window does not forget it. It takes only the lock of the ring, which nobody holds while
   waiting for the main thread. */
void lgtk_mac_wake(void);
/* Exact byte count, device pixels, row-major premultiplied RGBA8 in sRGB.
   Readback copies the pixels of the object that the model layer holds as its
   contents, before compositing: RGBA from the image of lgtk_mac_present, BGRA
   from a surface. EMSGSIZE means that this object has another size. It does
   not capture the screen or establish scanout timing. */
int lgtk_mac_present(uint32_t w, uint32_t h, const uint8_t *pixels, size_t size);
int lgtk_mac_readback(uint32_t w, uint32_t h, uint8_t *out, size_t size);

/* Primitives for LeanGtk.Mac.Surfaces, which decides everything. A slot holds
   no surface or one IOSurface: premultiplied BGRA8 tagged sRGB, top row first.
   Busy sets bit i unless slot i holds a surface that no process uses. Create
   fills an empty slot, with unspecified contents. Write copies whole, tightly
   packed rows once, starting at the given row. No channel is converted. EIO
   may leave them partly written. Show makes the surface the layer contents.
   Clear releases every slot, and the layer keeps what it shows. */
int lgtk_mac_surface_busy(uint32_t *mask);
int lgtk_mac_surface_create(uint32_t slot, uint32_t w, uint32_t h);
int lgtk_mac_surface_write(uint32_t slot, uint32_t row, const uint8_t *rows, size_t size);
int lgtk_mac_surface_show(uint32_t slot);
int lgtk_mac_surface_clear(void);

#ifdef __cplusplus
}
#endif
#endif
