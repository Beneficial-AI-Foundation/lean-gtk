/* Plan.md §3.4, §4.10 B-9; docs/windows.md. One Win32 window on a thread of its own. The client
   is one other thread and makes one call at a time; only lgtk_win_wake is for every thread. All
   functions that can fail return 0 or a Win32 error code. Nothing here is parsed or decided; that is
   Lean's part. */
#ifndef LGTK_WIN_H
#define LGTK_WIN_H
#include <stddef.h>
#include <stdint.h>
#include "lgtk_uia.h"

#define LGTK_WIN_TEXT_BYTES (64u << 20) /* Four times the clipboard limit of LeanGtk.Limits. */
#define LGTK_WIN_TITLE_BYTES 4096
#define LGTK_WIN_SIDE 16384
#define LGTK_WIN_UNITS 40
#define LGTK_WIN_FOREVER UINT64_MAX

/* Event record, version 2. Only the records of the pointer, the tags 8 to 13, can have a time: `stamped` is 1
   and `stamp` is GetMessageTime of the message that the record is about, in milliseconds. It wraps, and 0 is
   a time like any other. Both are 0 if there was no such message: one that a program sent instead of
   posting it has no time of its own. Nothing here compares or repairs a time. */
typedef struct {
    uint32_t tag, code, modifiers, repeat;
    int32_t x, y, dx, dy;
    uint32_t dpi, lines, virtual_key, size;
    uint16_t text[LGTK_WIN_UNITS];
    uint32_t stamp, stamped;
} lgtk_win_event;

/* Bytes of a picture, or 0 for sides that are not allowed. */
static inline size_t lgtk_win_frame_size(uint32_t w, uint32_t h) {
    return w && h && w <= LGTK_WIN_SIDE && h <= LGTK_WIN_SIDE ? (size_t)w * h * 4 : 0;
}

/* Open a window with a content of w by h logical pixels. The title is UTF-8. After a failure
   there is nothing to close. */
int lgtk_win_open(uint32_t w, uint32_t h, const char *title, size_t length);
/* Title, smallest and largest content in logical pixels (0 for no bound), and full screen. Full
   screen covers the monitor and is free of the bounds; leaving it brings the old place back. */
int lgtk_win_configure(const char *title, size_t length, uint32_t min_w, uint32_t min_h,
                       uint32_t max_w, uint32_t max_h, int full);
/* The largest content of an ordinary window beside the taskbar of the main monitor, in whole logical
   pixels. Works without a window. */
int lgtk_win_room(uint32_t *w, uint32_t *h);
/* Destroy the window, end its thread and release everything. */
int lgtk_win_close(void);
/* Wait at most ns nanoseconds for a record; *found tells whether one came. */
int lgtk_win_next(lgtk_win_event *event, uint64_t ns, int *found);
/* From any thread at any time: the present or the next call of lgtk_win_next returns without a record,
   after the records that are already there. Many calls before that are one. Without an open window it
   does nothing. It waits only for the lock of the ring, which nobody holds for long. */
void lgtk_win_wake(void);
/* Replace whole rows of the picture, from `row` on, and draw them. A new size gives a new
   picture and needs all rows. The pixels are blue, green, red and an unused byte. */
int lgtk_win_present(uint32_t w, uint32_t h, uint32_t row, const uint8_t *rows, size_t length);
/* Copy the picture, which must have this size. */
int lgtk_win_readback(uint32_t w, uint32_t h, uint8_t *out, size_t length);
/* Put UTF-16 (without a final zero) on the clipboard, unless `deadline` on the clock of
   lgtk_win_now has passed once the clipboard is held. *done tells whether it is there. */
int lgtk_win_copy(const uint8_t *units, size_t length, uint64_t deadline, int *done);
/* The clipboard's UTF-16 up to the first zero, at most `most` + 2 bytes, which the caller frees.
   *out is NULL when there is no text or another program does not let go of the clipboard. */
int lgtk_win_paste(size_t most, uint8_t **out, size_t *length);
/* The names of the file drop whose record had this number in `code`: UTF-16, a zero after each, and
   the caller frees them. *out is NULL when a later drop took their place or they were too long. */
int lgtk_win_files(uint32_t serial, uint8_t **out, size_t *length);
/* Show a dialog for one file, on a thread of its own, unless `deadline` has passed when that starts.
   Mode 0 opens a file, 1 saves one, 2 chooses a folder; an empty title gives the usual one. `types` is
   the only filter, such as "*.png;*.jpg", and `extension` is added to a name without one; empty gives none.
   They only guide the user, who can type any name: the caller checks the path. A record
   with this serial in `code` ends it: x is 1 for a choice, 2 for none and 3 for a failure. Only
   one at a time. Closing the window dismisses it. */
int lgtk_win_dialog(uint32_t serial, uint32_t mode, const char *title, size_t length,
                    const char *types, const char *extension, uint64_t deadline);
/* The path of the last choice, UTF-16 without a final zero, once. The caller frees it. */
int lgtk_win_chosen(uint8_t **out, size_t *length);
/* The settings for the look of programs, and from now on a record of the same kind for every change.
   The bits of `code` are: 1 dark programs, 2 a contrast theme, 4 no animations, 8 a window colour
   darker than its text. `lines` is the text size in percent, 0 without one. The title bar follows
   the first bit from now on. */
int lgtk_win_appearance(lgtk_win_event *event);
/* Turn the input method on for the editor with this number, or off for 0. The rest is the place of
   its caret in pixels of the content. A new number ends an unfinished text. Text comes in records with
   tag 19: `code` is the number, `lines` is 0 for finished text and 1 for unfinished text that replaces
   the one before, `repeat` is 1 if more of the same text follows, `y` is how many units came before,
   and `x` is the cursor of unfinished text in units. Text of more than LGTK_WIN_TYPED units is left out. */
enum { LGTK_WIN_TYPED = 65536 };
int lgtk_win_ime(uint32_t serial, int32_t x0, int32_t y0, int32_t x1, int32_t y1);
/* The shape of the mouse pointer over the content, at once and from now on; elsewhere it is the business of
   the system. A new window has 0. The numbers are those of LeanGtk/Backend/Win/Pointer.lean: 0 arrow,
   1 hand, 2 text, 3 cross, 4 move, 5 wait, 6 help, and arrows with two heads: 7 left and right, 8 up and
   down, 9 from the upper left to the lower right, 10 the other diagonal. Another one is refused. */
int lgtk_win_pointer(uint32_t shape);
/* Accessibility. A record with tag 20 says with `code` 1 that a program asked for the tree, once, and
   with 2 that there are requests. The rows of a tree are its views in preorder, and its number must
   be larger than the last one. A wrong tree is refused and changes nothing. */
int lgtk_win_publish(uint64_t revision, const lgtk_uia_row *rows, size_t count);
/* The oldest request in the form of `Mac.Ax.Request.encode`, once, or NULL. The caller frees it. */
int lgtk_win_request(uint8_t **out, size_t *length);
/* Monotone time in nanoseconds. */
uint64_t lgtk_win_now(void);
#endif
