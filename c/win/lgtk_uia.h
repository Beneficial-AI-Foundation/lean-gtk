/* UI Automation for the window of lgtk_win.c (Plan.md §3.4, §4.9; docs/windows.md, 22.12b).

   Everything here belongs to the window thread, which is a single-threaded apartment, so Windows
   delivers the calls of screen readers there too. Nothing calls Lean and nothing waits. */
#ifndef LGTK_UIA_H
#define LGTK_UIA_H
#include <stddef.h>
#include <stdint.h>

/* One view, as `Mac.Ax.Snapshot.prepare` writes it. Rectangles are x0, y0, x1, y1 in 1/64 logical
   pixels of the content. Flags: 1 hidden, 2 disabled, 4 focused, 8 checkable, 16 checked,
   32 expandable, 64 expanded, 128 has a value. */
typedef struct {
    uint64_t handle;
    uint32_t role, flags, mask, children;
    int32_t bounds[4], visible[4];
} lgtk_uia_fields;
_Static_assert(sizeof(lgtk_uia_fields) == 56, "LAX1 fixed row");
/* The strings are UTF-8 with a zero at the end. */
typedef struct { lgtk_uia_fields fields; const char *label, *value; } lgtk_uia_row;

#ifdef _WINDOWS_
/* `asked` is called at the first question of a program, `request` with the bytes of an action in the
   form of `Mac.Ax.Request.encode`; it returns 0 if there is no room for them. */
void lgtk_uia_start(HWND window, void (*asked)(void), int (*request)(const uint8_t *, size_t));
/* For WM_GETOBJECT. *done tells whether the question was for UI Automation. */
LRESULT lgtk_uia_answer(WPARAM a, LPARAM b, int *done);
/* Copy a new tree, in preorder. A wrong one changes nothing. Returns a Win32 error code. The caller
   posts a message to itself then and calls lgtk_uia_news from there. */
int lgtk_uia_replace(uint64_t revision, const lgtk_uia_row *rows, size_t count);
/* Tell the listening programs what is new in the tree. Never call it from a message that another
   thread waits for: Windows forbids calls to other programs there. */
void lgtk_uia_news(void);
/* Before the window is destroyed. */
void lgtk_uia_end(void);
#endif
#endif
