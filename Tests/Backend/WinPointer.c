/* The shape of the mouse pointer (docs/windows.md, "Mouse pointer"). c/win/lgtk_win.c, compiled into this
   file. Run by scripts/test-win.sh.

   The first part has stand-ins for the functions that say where the pointer is and who has the mouse, and
   notes what the shim gives to SetCursor. Its window is beside the screen, so the real pointer has no part
   in it. The second part moves the real pointer for about two seconds and asks Windows what it shows. A
   session that refuses this, or shows no pointer, skips that part with a line. */
#define INITGUID
#define UNICODE
#include <windows.h>
#include <stdio.h>
static BOOL WINAPI thread_info(DWORD, PGUITHREADINFO);
static BOOL WINAPI position(LPPOINT);
static HWND WINAPI window_at(POINT);
static HCURSOR WINAPI give(HCURSOR);
#define GetGUIThreadInfo thread_info
#define GetCursorPos position
#define WindowFromPoint window_at
#define SetCursor give
#include "../../c/win/lgtk_win.c"
#undef GetGUIThreadInfo
#undef GetCursorPos
#undef WindowFromPoint
#undef SetCursor

static int checks;
#define CHECK(c) do { ++checks; if (!(c)) { \
    fprintf(stderr, "win-pointer: line %d: %s\n", __LINE__, #c); exit(1); } } while (0)

/* What the stand-ins say. The window thread reads this only while the test waits for it. */
static struct {
    int on;
    POINT at;
    HWND under, mine, front; /* The window at that place, and who has the mouse here and in front. */
    DWORD flags;
} fake;
static HCURSOR given;
static int gifts;

static BOOL WINAPI thread_info(DWORD thread, PGUITHREADINFO info) {
    if (!fake.on) return GetGUIThreadInfo(thread, info);
    info->flags = thread ? fake.flags : 0;
    info->hwndCapture = thread ? fake.mine : fake.front;
    return TRUE;
}
static BOOL WINAPI position(LPPOINT p) {
    if (!fake.on) return GetCursorPos(p);
    *p = fake.at;
    return TRUE;
}
static HWND WINAPI window_at(POINT p) { return fake.on ? fake.under : WindowFromPoint(p); }
static HCURSOR WINAPI give(HCURSOR c) {
    given = c;
    ++gifts;
    return SetCursor(c);
}

enum { SHAPES = 11, HAND = 1, TEXT = 2 };
static HCURSOR wanted[SHAPES];

/* The question that Windows asks when the mouse moves. How often the shim answered it itself. */
static int asked(HWND window, WORD where, LRESULT *answer) {
    int before = gifts;
    *answer = SendMessageW(window, WM_SETCURSOR, (WPARAM)window, MAKELPARAM(where, WM_MOUSEMOVE));
    return gifts - before;
}

/* What the content shows when the mouse moves over it. */
static HCURSOR content(HWND window) {
    LRESULT answer;
    CHECK(asked(window, HTCLIENT, &answer) >= 1 && answer == TRUE);
    return given;
}

/* A new shape, and whether the pointer got it at once. */
static int at_once(uint32_t shape) {
    int before = gifts;
    CHECK(!lgtk_win_pointer(shape));
    CHECK(gifts - before <= 1);
    CHECK(gifts == before || given == wanted[shape]);
    return gifts - before;
}

static void stand_ins(void) {
    LRESULT answer;
    CHECK(lgtk_win_pointer(0) == ERROR_INVALID_WINDOW_HANDLE);
    CHECK(!lgtk_win_open(300, 200, "pointer", 7));
    HWND window = g.window;
    CHECK(SetWindowPos(window, NULL, -8000, -8000, 0, 0, SWP_NOSIZE | SWP_NOZORDER | SWP_NOACTIVATE));
    Sleep(100); /* The real pointer may have been over it. */
    POINT inside = {20, 20}, title = {20, -10};
    ClientToScreen(window, &inside);
    ClientToScreen(window, &title);
    CHECK(content(window) == wanted[0]);

    /* The pointer is elsewhere: nothing at once, and the new shape when it comes. */
    fake.under = GetDesktopWindow();
    fake.on = 1;
    for (uint32_t i = 0; i < SHAPES; ++i) {
        CHECK(!at_once(i));
        CHECK(content(window) == wanted[i]);
    }
    /* It rests over the content. */
    fake.at = inside;
    fake.under = window;
    for (uint32_t i = 0; i < SHAPES; ++i) CHECK(at_once(i));
    /* Borders, the title and a window behind a dialog are not ours. */
    static const int others[] = {HTCAPTION, HTLEFT, HTBOTTOMRIGHT, HTCLOSE, HTNOWHERE, HTERROR};
    for (int i = 0; i < 6; ++i) CHECK(!asked(window, (WORD)(short)others[i], &answer));
    fake.at = title;
    CHECK(!at_once(HAND));
    fake.at = inside;
    CHECK(at_once(HAND));
    CHECK(content(window) == wanted[HAND]);
    /* Behind another window, and disabled by a dialog. */
    fake.under = GetDesktopWindow();
    CHECK(!at_once(TEXT));
    fake.under = window;
    EnableWindow(window, FALSE);
    CHECK(!at_once(HAND));
    EnableWindow(window, TRUE);
    CHECK(at_once(TEXT));
    /* Another window has the mouse, in this thread or in another one. */
    fake.mine = GetDesktopWindow();
    CHECK(!at_once(HAND));
    fake.mine = NULL;
    fake.front = GetDesktopWindow();
    CHECK(!at_once(TEXT));
    /* A button is held that went down in the content: the shape follows the program, also outside. */
    fake.front = fake.mine = window;
    fake.under = GetDesktopWindow();
    CHECK(at_once(HAND));
    /* A border is dragged, or a menu is open. The window has the mouse then too. */
    static const DWORD busy[] = {GUI_INMOVESIZE, GUI_INMENUMODE, GUI_SYSTEMMENUMODE, GUI_POPUPMENUMODE};
    fake.under = window;
    for (int i = 0; i < 4; ++i) {
        fake.flags = busy[i];
        CHECK(!at_once(i % 2 ? HAND : TEXT));
    }
    fake.flags = 0;
    fake.front = fake.mine = NULL;
    CHECK(at_once(TEXT));
    /* Other numbers change nothing. */
    int before = gifts;
    CHECK(lgtk_win_pointer(SHAPES) == ERROR_INVALID_PARAMETER);
    CHECK(lgtk_win_pointer(UINT32_MAX) == ERROR_INVALID_PARAMETER);
    CHECK(gifts == before);
    CHECK(content(window) == wanted[TEXT]);
    CHECK(!lgtk_win_close());
    /* A new window has the arrow again. */
    CHECK(!lgtk_win_open(80, 60, "pointer", 7));
    CHECK(content(g.window) == wanted[0]);
    CHECK(!lgtk_win_close());
    fake.on = 0;
}

/* ---- The real pointer ---- */

enum { SEEN, ANOTHER, UNSEEN, MOVED };

/* Whether Windows shows this cursor within a second, with the pointer at this place. */
static int shows(HCURSOR cursor, POINT at) {
    CURSORINFO info = {.cbSize = sizeof(info)};
    for (int i = 0; i < 100; ++i) {
        info.cbSize = sizeof(info);
        if (!GetCursorInfo(&info)) return UNSEEN;
        if (info.ptScreenPos.x != at.x || info.ptScreenPos.y != at.y) return MOVED;
        if (info.flags == CURSOR_SHOWING && info.hCursor == cursor) return SEEN;
        Sleep(10);
    }
    return info.flags == CURSOR_SHOWING ? ANOTHER : UNSEEN;
}

/* 1 if this cursor is shown, 0 if the session cannot tell. Another cursor is a failure. */
static int see(HCURSOR cursor, POINT at, const char *what) {
    int seen = shows(cursor, at);
    if (seen == MOVED) printf("win-pointer: SKIPPED from \"%s\" on, something else moves the pointer\n", what);
    if (seen == UNSEEN) printf("win-pointer: SKIPPED from \"%s\" on, this session shows no pointer\n", what);
    if (seen == ANOTHER) fprintf(stderr, "win-pointer: %s: another cursor is shown\n", what);
    CHECK(seen != ANOTHER);
    return seen == SEEN;
}

static int go(HWND window, POINT to, int where) {
    if (!SetCursorPos(to.x, to.y) || WindowFromPoint(to) != window) return 0;
    return SendMessageW(window, WM_NCHITTEST, 0, MAKELPARAM(to.x, to.y)) == where;
}

/* How many of the four steps ran. */
static int real_steps(HWND window) {
    RECT frame;
    POINT inside = {150, 100}, title = {150, -10}, border;
    ClientToScreen(window, &inside);
    ClientToScreen(window, &title);
    CHECK(GetWindowRect(window, &frame));
    border = (POINT){frame.left + 2, inside.y};
    if (!go(window, inside, HTCLIENT)) {
        printf("win-pointer: the real pointer is SKIPPED, it cannot be moved over the window\n");
        return 0;
    }
    if (!see(wanted[0], inside, "a new window")) return 0;
    /* From here on the mouse does not move, so only the call itself can change what is shown. */
    for (uint32_t i = SHAPES; i-- > 0;) {
        CHECK(!lgtk_win_pointer(i));
        if (!see(wanted[i], inside, "a new shape under a resting pointer")) return 1;
    }
    CHECK(!lgtk_win_pointer(HAND));
    if (!go(window, title, HTCAPTION)) return 2;
    if (!see(wanted[0], title, "the title")) return 2;
    CHECK(!lgtk_win_pointer(TEXT));
    Sleep(100);
    if (!see(wanted[0], title, "a new shape while the pointer is over the title")) return 2;
    if (!go(window, inside, HTCLIENT) || !see(wanted[TEXT], inside, "back over the content")) return 2;
    if (!go(window, border, HTLEFT) || !see(wanted[7], border, "the border")) return 3;
    CHECK(!lgtk_win_pointer(HAND));
    Sleep(100);
    return see(wanted[7], border, "a new shape while the pointer is over the border") ? 4 : 3;
}

static int real(void) {
    POINT old;
    int back = GetCursorPos(&old);
    CHECK(!lgtk_win_open(300, 200, "pointer", 7));
    SetWindowPos(g.window, HWND_TOPMOST, 0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE);
    Sleep(200);
    int steps = real_steps(g.window);
    if (back) SetCursorPos(old.x, old.y);
    CHECK(!lgtk_win_close());
    return steps;
}

int main(void) {
    SetThreadDpiAwarenessContext(DPI_AWARENESS_CONTEXT_PER_MONITOR_AWARE_V2);
    const LPCWSTR names[SHAPES] = {(LPCWSTR)IDC_ARROW, (LPCWSTR)IDC_HAND, (LPCWSTR)IDC_IBEAM,
        (LPCWSTR)IDC_CROSS, (LPCWSTR)IDC_SIZEALL, (LPCWSTR)IDC_WAIT, (LPCWSTR)IDC_HELP, (LPCWSTR)IDC_SIZEWE,
        (LPCWSTR)IDC_SIZENS, (LPCWSTR)IDC_SIZENWSE, (LPCWSTR)IDC_SIZENESW};
    for (int i = 0; i < SHAPES; ++i) {
        wanted[i] = LoadCursorW(NULL, names[i]);
        CHECK(wanted[i] != NULL);
        for (int j = 0; j < i; ++j) CHECK(wanted[i] != wanted[j]);
    }
    stand_ins();
    int steps = real();
    printf("win-pointer: ok, %d checks, %d of 4 steps with the real pointer\n", checks, steps);
    return 0;
}
