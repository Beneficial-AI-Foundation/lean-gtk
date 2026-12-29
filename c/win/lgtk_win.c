/* Plan.md §3.4, §4.10 B-9; docs/windows.md. See lgtk_win.h.

   The window thread owns the window, the picture and every GDI handle. The client reaches them
   only through SendMessage, which runs in the window thread, so they need no lock. The window
   thread never waits for the client. Events go the other way through a ring under one lock. */
#ifndef LGTK_WIN_NONE /* The lakefile sets it when there are no Windows headers. */
#define UNICODE
#define WIN32_LEAN_AND_MEAN
#ifndef _WIN32_WINNT
#define _WIN32_WINNT 0x0A00
#endif
#include <windows.h>
#include <windowsx.h>
#include <shellapi.h>
#define INITGUID /* The interface identifiers become part of this file. */
#define COBJMACROS
#include <shobjidl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "lgtk_win.h"

#ifndef CREATE_WAITABLE_TIMER_HIGH_RESOLUTION
#define CREATE_WAITABLE_TIMER_HIGH_RESOLUTION 2
#endif

_Static_assert(sizeof(lgtk_win_event) == 136, "Win32 event ABI v2");
_Static_assert(offsetof(lgtk_win_event, text) == 48, "Win32 inline text offset");
_Static_assert(offsetof(lgtk_win_event, stamp) == 128, "Win32 time offset");

enum { GEOMETRY = 1, FOCUS, BLUR, CLOSE, SHOWN, HIDDEN, EXPOSE, ENTER, LEAVE, MOVE, DOWN, UP,
       SCROLL, KEY_DOWN, KEY_UP, DROP, DIALOG, APPEARANCE, TYPED, ACCESS };
enum { RING = 4096, DEAD = 4, ACTIONS = 256 };
/* What ToUnicodeEx needs to see a key again. */
typedef struct {
    UINT key, scan;
    BYTE state[256];
} dead_key;
enum { WM_PRESENT = WM_APP, WM_READBACK, WM_CONFIGURE, WM_TAKE_TEXT, WM_CHOSEN, WM_FOLLOW, WM_IME,
       WM_TREE, WM_NEWS, WM_FINISH, WM_SHAPE };
#define DONE 0x4C47 /* The answer of a request, so that a dead window is not taken for success. */

typedef struct {
    uint32_t min_w, min_h, max_w, max_h;
    int full;
} settings;

typedef struct {
    const settings *settings;
    uint32_t w, h, row, shape;
    const uint8_t *in;
    uint8_t *out;
    size_t length;
    HGLOBAL text;
    const lgtk_uia_row *tree;
    uint64_t deadline;
    int code;
} request;

/* A request of a screen reader. */
typedef struct action {
    struct action *next;
    size_t length;
    uint8_t bytes[];
} action;

typedef struct {
    HWND owner;
    uint32_t serial, mode;
    uint64_t deadline;
    wchar_t title[LGTK_WIN_TITLE_BYTES + 1], types[LGTK_WIN_TITLE_BYTES + 1], extension[LGTK_WIN_TITLE_BYTES + 1];
    wchar_t *path;
    int outcome;
} dialog;

/* Written by the client before the thread starts and after it has ended, except for the ring. Other
   threads see only `wake` and `rung`, through lgtk_win_wake, and those change under the lock. */
static struct {
    int active;
    uint32_t w, h;
    wchar_t title[LGTK_WIN_TITLE_BYTES + 1];
    HANDLE thread, wake, ready, timer;
    HWND window;
    int code; /* Why opening failed. */
    SRWLOCK lock;
    lgtk_win_event ring[RING];
    uint32_t head, count;
    int rung; /* lgtk_win_wake was called, and no wait has ended for it yet. */
    int fault;
    wchar_t *names; /* Of the last file drop, with the number `drop`; under the lock. */
    size_t names_length;
    uint32_t drop;
    HANDLE dialog; /* Its thread, of the client. */
    DWORD dialog_id;
    wchar_t *choice; /* Under the lock. */
    action *first, *last; /* With `actions` many; under the lock. */
    int actions;
} g = {.lock = SRWLOCK_INIT};

/* Of the window thread only. */
static struct {
    HDC memory;
    HBITMAP bitmap;
    HGDIOBJ previous;
    uint8_t *bits;
    uint32_t w, h;
    settings settings;
    WINDOWPLACEMENT place; /* To come back to from full screen. */
    int live, inside, hidden, follow;
    HCURSOR cursor; /* Over the content. The system owns it. */
    int32_t x, y;
    lgtk_win_event look; /* The settings that the client knows. */
    HKL layout;
    dead_key dead[DEAD]; /* Pressed, and waiting for the key that they change. */
    int deads;
    uint32_t editor; /* The number of the editor that gets text, or 0. */
    RECT caret;
    HIMC context; /* Of the window, kept while the input method is off. */
    int composing;
    WCHAR half; /* The first half of a character. */
    MSG taken; /* What the loop of the thread took last. `fresh` until the window procedure has seen it. */
    int fresh;
    uint32_t stamp, stamped; /* The time of the message that the window procedure is in, or 0 and 0. */
} own;

static int last_error(void) {
    DWORD e = GetLastError();
    return e ? (int)e : ERROR_GEN_FAILURE;
}

/* ---- Events ---------------------------------------------------------------------------- */

/* Moves, sizes and looks that follow each other are one: only the last counts. */
static void push(const lgtk_win_event *e) {
    if (!own.live) return;
    AcquireSRWLockExclusive(&g.lock);
    lgtk_win_event *last = g.count ? &g.ring[(g.head + g.count - 1) % RING] : NULL;
    if (last && last->tag == e->tag && (e->tag == MOVE || e->tag == GEOMETRY || e->tag == APPEARANCE))
        *last = *e;
    else if (g.count == RING) g.fault = ERROR_BUFFER_OVERFLOW;
    else g.ring[(g.head + g.count++) % RING] = *e;
    ReleaseSRWLockExclusive(&g.lock);
    SetEvent(g.wake);
}

static void push_tag(uint32_t tag) {
    lgtk_win_event e = {.tag = tag};
    push(&e);
}

static uint32_t modifiers(void) {
    static const int keys[8] = {VK_LSHIFT, VK_RSHIFT, VK_LCONTROL, VK_RCONTROL,
                                VK_LMENU, VK_RMENU, VK_LWIN, VK_RWIN};
    uint32_t bits = 0;
    for (int i = 0; i < 8; ++i)
        if (GetKeyState(keys[i]) & 0x8000) bits |= 1u << i;
    if (GetKeyState(VK_CAPITAL) & 1) bits |= 1u << 8;
    if (GetKeyState(VK_NUMLOCK) & 1) bits |= 1u << 9;
    return bits;
}

static void push_geometry(HWND window, UINT dpi) {
    RECT r;
    if (!GetClientRect(window, &r) || r.right <= 0 || r.bottom <= 0) return;
    lgtk_win_event e = {.tag = GEOMETRY, .x = r.right, .y = r.bottom, .dpi = dpi};
    push(&e);
}

static void push_pointer(uint32_t tag, uint32_t code, int32_t x, int32_t y) {
    own.x = x;
    own.y = y;
    lgtk_win_event e = {.tag = tag, .code = code, .modifiers = modifiers(), .x = x, .y = y,
                        .stamp = own.stamp, .stamped = own.stamped};
    push(&e);
}

static void push_wheel(HWND window, LPARAM at, int32_t dx, int32_t dy, UINT setting) {
    POINT p = {GET_X_LPARAM(at), GET_Y_LPARAM(at)};
    UINT lines = 3;
    ScreenToClient(window, &p);
    SystemParametersInfoW(setting, 0, &lines, 0);
    lgtk_win_event e = {.tag = SCROLL, .modifiers = modifiers(), .x = p.x, .y = p.y,
                        .dx = dx, .dy = dy, .lines = lines, .stamp = own.stamp, .stamped = own.stamped};
    push(&e);
}

static int is_modifier(UINT key) {
    return (key >= VK_SHIFT && key <= VK_MENU) || (key >= VK_LSHIFT && key <= VK_RMENU) ||
        key == VK_CAPITAL || key == VK_NUMLOCK || key == VK_LWIN || key == VK_RWIN;
}

/* Windows keeps dead keys in the keyboard state of the thread. That state is touched only here: the
   waiting keys go in, then this one, and what is left is played out with spaces. */
static int compose(const dead_key *k, WCHAR *text) {
    WCHAR rest[LGTK_WIN_UNITS];
    BYTE none[256] = {0};
    for (int i = 0; i < own.deads; ++i)
        ToUnicodeEx(own.dead[i].key, own.dead[i].scan, own.dead[i].state, rest, LGTK_WIN_UNITS, 0, own.layout);
    int n = ToUnicodeEx(k->key, k->scan, k->state, text, LGTK_WIN_UNITS, 0, own.layout);
    for (int i = 0, m = n; m < 0 && i <= DEAD; ++i)
        m = ToUnicodeEx(VK_SPACE, 0x39, none, rest, LGTK_WIN_UNITS, 0, own.layout);
    return n;
}

/* The text of a press, or -1 if the press only takes back a dead key. */
static int types(UINT key, UINT scan, int again, WCHAR *text) {
    dead_key k = {.key = key, .scan = scan};
    HKL layout = GetKeyboardLayout(0);
    if (layout != own.layout) own.deads = 0;
    own.layout = layout;
    if (!GetKeyboardState(k.state)) return 0;
    /* Flag 4 leaves the keyboard state alone. A dead key gives a negative number. */
    int n = ToUnicodeEx(key, scan, k.state, text, LGTK_WIN_UNITS, 4, layout);
    if (n < 0 && again) return 0;
    if (n >= 0 && own.deads) {
        if (!n && is_modifier(key)) return 0;
        if (key == VK_BACK || key == VK_ESCAPE) { own.deads = 0; return -1; }
        /* A shortcut, an arrow, or the text of another program. */
        if (!n || text[0] < ' ' || key == VK_PACKET) own.deads = 0;
    }
    if (own.deads) n = compose(&k, text);
    if (n >= 0) own.deads = 0;
    else if (own.deads < DEAD) own.dead[own.deads++] = k;
    return n < 0 ? 0 : n;
}

static void push_key(uint32_t tag, WPARAM key, LPARAM info) {
    lgtk_win_event e = {.tag = tag, .modifiers = modifiers(), .virtual_key = (uint32_t)key & 0xFF};
    UINT scan = (UINT)(info >> 16) & 0xFF;
    /* A character of another program has no key. */
    if (key != VK_PACKET) e.code = scan | ((info >> 24) & 1) << 8;
    if (tag == KEY_DOWN) {
        WCHAR text[LGTK_WIN_UNITS];
        e.repeat = (info >> 30) & 1;
        int n = types((UINT)key, key == VK_PACKET ? (UINT)(info >> 16) & 0xFFFF : scan, (int)e.repeat, text);
        if (n < 0) return;
        if (n > LGTK_WIN_UNITS) n = LGTK_WIN_UNITS;
        memcpy(e.text, text, (size_t)n * 2);
        e.size = (uint32_t)n * 2;
    }
    push(&e);
}

/* ---- Input methods ---------------------------------------------------------------------- */

/* Lean's linker has no import library for IMM32. Without it there are just no input methods. */
static struct {
    HIMC (WINAPI *associate)(HWND, HIMC);
    HIMC (WINAPI *get)(HWND);
    BOOL (WINAPI *release)(HWND, HIMC);
    LONG (WINAPI *string)(HIMC, DWORD, LPVOID, DWORD);
    BOOL (WINAPI *candidate)(HIMC, LPCANDIDATEFORM);
    BOOL (WINAPI *composition)(HIMC, LPCOMPOSITIONFORM);
    BOOL (WINAPI *notify)(HIMC, DWORD, DWORD, DWORD);
    int found;
} imm;

static void find_imm(void) {
    HMODULE dll = LoadLibraryExW(L"imm32.dll", NULL, LOAD_LIBRARY_SEARCH_SYSTEM32);
    if (!dll) return;
    imm.associate = (void *)GetProcAddress(dll, "ImmAssociateContext");
    imm.get = (void *)GetProcAddress(dll, "ImmGetContext");
    imm.release = (void *)GetProcAddress(dll, "ImmReleaseContext");
    imm.string = (void *)GetProcAddress(dll, "ImmGetCompositionStringW");
    imm.candidate = (void *)GetProcAddress(dll, "ImmSetCandidateWindow");
    imm.composition = (void *)GetProcAddress(dll, "ImmSetCompositionWindow");
    imm.notify = (void *)GetProcAddress(dll, "ImmNotifyIME");
    imm.found = imm.associate && imm.get && imm.release && imm.string && imm.candidate &&
        imm.composition && imm.notify;
}

/* A text for the editor, in as many records as it needs. */
static void push_typed(int unfinished, const WCHAR *text, uint32_t n, uint32_t cursor) {
    uint32_t at = 0;
    if (!own.editor || n > LGTK_WIN_TYPED) return;
    do {
        lgtk_win_event e = {.tag = TYPED, .code = own.editor, .lines = unfinished != 0,
                            .x = (int32_t)(cursor < n ? cursor : n), .y = (int32_t)at};
        uint32_t piece = n - at < LGTK_WIN_UNITS ? n - at : LGTK_WIN_UNITS;
        if (piece) memcpy(e.text, text + at, piece * 2);
        e.size = piece * 2;
        at += piece;
        e.repeat = at < n;
        push(&e);
    } while (at < n);
}

static void push_composed(HIMC context, int unfinished) {
    DWORD which = unfinished ? GCS_COMPSTR : GCS_RESULTSTR;
    LONG bytes = imm.string(context, which, NULL, 0), cursor = 0;
    WCHAR *text = bytes > 0 && bytes <= LGTK_WIN_TYPED * 2 ? malloc((size_t)bytes) : NULL;
    if (text) bytes = imm.string(context, which, text, (DWORD)bytes);
    uint32_t n = text && bytes > 0 ? (uint32_t)bytes / 2 : 0;
    if (unfinished) {
        cursor = imm.string(context, GCS_CURSORPOS, NULL, 0) & 0xFFFF;
        own.composing = n != 0;
    }
    if (n || unfinished) push_typed(unfinished, text, n, (uint32_t)cursor);
    free(text);
}

/* The list of choices goes next to the caret, and not over it. */
static void place_list(HWND window) {
    HIMC context = own.editor && imm.found ? imm.get(window) : NULL;
    if (!context) return;
    COMPOSITIONFORM line = {.dwStyle = CFS_POINT, .ptCurrentPos = {own.caret.left, own.caret.top}};
    CANDIDATEFORM list = {.dwStyle = CFS_EXCLUDE, .ptCurrentPos = {own.caret.left, own.caret.bottom},
                          .rcArea = own.caret};
    imm.composition(context, &line);
    imm.candidate(context, &list);
    imm.release(window, context);
}

/* Finish the text that is being composed, or throw it away. The messages come before this returns. */
static void end_composition(HWND window, DWORD how) {
    HIMC context = own.composing && imm.found ? imm.get(window) : NULL;
    if (!context) return;
    imm.notify(context, NI_COMPOSITIONSTR, how, 0);
    imm.release(window, context);
}

static void set_editor(HWND window, uint32_t editor, const RECT *caret) {
    own.caret = *caret;
    if (editor != own.editor) {
        own.editor = 0; /* What the cancelled text still sends is for nobody. */
        end_composition(window, CPS_CANCEL);
        own.composing = 0;
        own.half = 0;
        own.deads = 0;
        if (imm.found) {
            if (editor) imm.associate(window, own.context);
            else imm.associate(window, NULL);
        }
        own.editor = editor;
    }
    place_list(window);
}

static void compose_message(HWND window, LPARAM what) {
    HIMC context = own.editor && imm.found ? imm.get(window) : NULL;
    if (!context) return;
    if (what & GCS_RESULTSTR) push_composed(context, 0);
    /* Without any bit the text was cancelled. */
    if ((what & GCS_COMPSTR) || !what) push_composed(context, 1);
    imm.release(window, context);
}

static void end_message(void) {
    if (own.composing) push_typed(1, NULL, 0, 0);
    own.composing = 0;
}

/* Panels and other programs also send single units. Keys never come this way. */
static void push_unit(WCHAR unit) {
    WCHAR pair[2] = {own.half, unit};
    own.half = 0;
    if (unit >= 0xD800 && unit < 0xDC00) own.half = own.editor ? unit : 0;
    else if (unit >= 0xDC00 && unit < 0xE000) {
        if (pair[0]) push_typed(0, pair, 2, 0);
    } else if (unit >= ' ' && unit != 127) push_typed(0, &unit, 1, 0);
}

/* ---- The picture ------------------------------------------------------------------------ */

static void drop_picture(void) {
    if (own.memory) {
        if (own.previous) SelectObject(own.memory, own.previous);
        DeleteDC(own.memory);
    }
    if (own.bitmap) DeleteObject(own.bitmap);
    own.memory = NULL;
    own.bitmap = NULL;
    own.previous = NULL;
    own.bits = NULL;
    own.w = own.h = 0;
}

static int new_picture(uint32_t w, uint32_t h) {
    BITMAPINFO info = {.bmiHeader = {.biSize = sizeof(BITMAPINFOHEADER), .biWidth = (LONG)w,
        .biHeight = -(LONG)h, .biPlanes = 1, .biBitCount = 32, .biCompression = BI_RGB}};
    void *bits = NULL;
    drop_picture();
    own.memory = CreateCompatibleDC(NULL);
    if (!own.memory) return ERROR_NOT_ENOUGH_MEMORY;
    own.bitmap = CreateDIBSection(own.memory, &info, DIB_RGB_COLORS, &bits, NULL, 0);
    if (!own.bitmap || !bits) {
        drop_picture();
        return ERROR_NOT_ENOUGH_MEMORY;
    }
    own.previous = SelectObject(own.memory, own.bitmap);
    own.bits = bits;
    own.w = w;
    own.h = h;
    return 0;
}

static int present(HWND window, const request *r) {
    size_t stride = (size_t)r->w * 4, whole = lgtk_win_frame_size(r->w, r->h);
    if (!whole || r->length % stride || r->row > r->h || r->length > whole - r->row * stride)
        return ERROR_INVALID_PARAMETER;
    if (own.w != r->w || own.h != r->h) {
        if (r->length != whole) return ERROR_INVALID_PARAMETER;
        int code = new_picture(r->w, r->h);
        if (code) return code;
    }
    if (!r->length) return 0;
    GdiFlush();
    memcpy(own.bits + r->row * stride, r->in, r->length);
    HDC screen = GetDC(window);
    int count = (int)(r->length / stride);
    /* A desktop that is not displayed refuses to draw. The picture is right all the same, and
       WM_PAINT draws it when the desktop is back. */
    if (!screen || !BitBlt(screen, 0, (int)r->row, (int)r->w, count, own.memory, 0, (int)r->row, SRCCOPY)) {
        RECT rows = {0, (LONG)r->row, (LONG)r->w, (LONG)r->row + count};
        InvalidateRect(window, &rows, FALSE);
    }
    if (screen) ReleaseDC(window, screen);
    GdiFlush();
    return 0;
}

static int readback(const request *r) {
    if (!own.bits || own.w != r->w || own.h != r->h ||
        r->length != lgtk_win_frame_size(own.w, own.h)) return ERROR_INVALID_PARAMETER;
    GdiFlush();
    memcpy(r->out, own.bits, r->length);
    return 0;
}

static void paint(HWND window) {
    PAINTSTRUCT p;
    HDC screen = BeginPaint(window, &p);
    if (!screen) return;
    if (own.bits) {
        BitBlt(screen, 0, 0, (int)own.w, (int)own.h, own.memory, 0, 0, SRCCOPY);
        ExcludeClipRect(screen, 0, 0, (int)own.w, (int)own.h);
    }
    /* A window that grew shows the system's colour there until the next frame. */
    FillRect(screen, &p.rcPaint, GetSysColorBrush(COLOR_WINDOW));
    EndPaint(window, &p);
}

/* ---- The window ------------------------------------------------------------------------- */

static void button(HWND window, uint32_t tag, uint32_t code, WPARAM keys, LPARAM at) {
    if (tag == DOWN) end_composition(window, CPS_COMPLETE); /* It belongs before the click. */
    const WPARAM all = MK_LBUTTON | MK_RBUTTON | MK_MBUTTON | MK_XBUTTON1 | MK_XBUTTON2;
    push_pointer(tag, code, GET_X_LPARAM(at), GET_Y_LPARAM(at));
    /* So that a release outside the window arrives too. */
    if (tag == DOWN) SetCapture(window);
    else if (!(keys & all)) ReleaseCapture();
}

/* Size of the window around a content in logical pixels. */
static int outer(HWND window, uint32_t w, uint32_t h, SIZE *size) {
    UINT dpi = GetDpiForWindow(window);
    RECT r = {0, 0, MulDiv((int)w, (int)dpi, 96), MulDiv((int)h, (int)dpi, 96)};
    if (!AdjustWindowRectExForDpi(&r, WS_OVERLAPPEDWINDOW, FALSE, 0, dpi)) return 0;
    size->cx = r.right - r.left;
    size->cy = r.bottom - r.top;
    return 1;
}

static void bounds(HWND window, MINMAXINFO *m) {
    const settings *s = &own.settings;
    SIZE least, most;
    if (s->full || !outer(window, s->min_w, s->min_h, &least) || !outer(window, s->max_w, s->max_h, &most))
        return;
    if (s->min_w) m->ptMinTrackSize.x = least.cx;
    if (s->min_h) m->ptMinTrackSize.y = least.cy;
    if (s->max_w) m->ptMaxTrackSize.x = most.cx;
    if (s->max_h) m->ptMaxTrackSize.y = most.cy;
}

static int cover(HWND window) {
    MONITORINFO m = {.cbSize = sizeof(m)};
    if (!GetMonitorInfoW(MonitorFromWindow(window, MONITOR_DEFAULTTONEAREST), &m)) return ERROR_GEN_FAILURE;
    RECT r = m.rcMonitor;
    return SetWindowPos(window, HWND_TOP, r.left, r.top, r.right - r.left, r.bottom - r.top,
                        SWP_FRAMECHANGED) ? 0 : last_error();
}

/* Windows chooses the corner before the size is known, so the window may reach under the taskbar. Move it
   by as much as that; one that is larger than the free part of the screen keeps its title bar on it. */
static void inside(HWND window) {
    MONITORINFO m = {.cbSize = sizeof(m)};
    RECT r;
    if (!GetWindowRect(window, &r) || !GetMonitorInfoW(MonitorFromWindow(window, MONITOR_DEFAULTTONEAREST), &m))
        return;
    LONG x = min(r.left, m.rcWork.right - (r.right - r.left)), y = min(r.top, m.rcWork.bottom - (r.bottom - r.top));
    SetWindowPos(window, NULL, max(x, m.rcWork.left), max(y, m.rcWork.top), 0, 0,
                 SWP_NOSIZE | SWP_NOZORDER | SWP_NOACTIVATE);
}

static int configure(HWND window, const settings *new) {
    int full = own.settings.full;
    if (!SetWindowTextW(window, g.title)) return last_error();
    own.settings = *new;
    LONG style = GetWindowLongW(window, GWL_STYLE);
    if (!new->full) {
        /* A window of one size cannot be maximised. */
        int fixed = new->min_w && new->min_h && new->min_w == new->max_w && new->min_h == new->max_h;
        LONG wanted = fixed ? style & ~WS_MAXIMIZEBOX : style | WS_MAXIMIZEBOX;
        if (wanted != style) SetWindowLongW(window, GWL_STYLE, wanted);
        if (wanted != style && !full &&
            !SetWindowPos(window, NULL, 0, 0, 0, 0,
                          SWP_NOMOVE | SWP_NOSIZE | SWP_NOZORDER | SWP_NOACTIVATE | SWP_FRAMECHANGED))
            return last_error();
        style = wanted;
    }
    if (new->full == full) return 0;
    if (new->full) {
        own.place.length = sizeof(own.place);
        if (!GetWindowPlacement(window, &own.place)) return last_error();
        SetWindowLongW(window, GWL_STYLE, style & ~WS_OVERLAPPEDWINDOW);
        return cover(window);
    }
    SetWindowLongW(window, GWL_STYLE, style | (WS_OVERLAPPEDWINDOW & ~WS_MAXIMIZEBOX));
    if (!SetWindowPlacement(window, &own.place)) return last_error();
    return SetWindowPos(window, NULL, 0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE | SWP_NOZORDER | SWP_FRAMECHANGED)
        ? 0 : last_error();
}

/* Other programs hold the clipboard for moments only, so try for some 50 ms. Without an owner this
   would also succeed while another program without one has it. */
static int open_clipboard(HWND owner) {
    for (int i = 0; i < 10; ++i) {
        if (OpenClipboard(owner)) return 1;
        Sleep(5);
    }
    return 0;
}

/* The clipboard owns the text afterwards, and the request loses it. */
static void take_text(HWND window, request *r) {
    if (!open_clipboard(window)) return;
    if (lgtk_win_now() <= r->deadline && EmptyClipboard() && SetClipboardData(CF_UNICODETEXT, r->text))
        r->text = NULL;
    CloseClipboard();
}

/* Keep the names for the client, under the lock of the ring, in place of an older drop. */
static void drop_files(HDROP drop) {
    POINT p;
    size_t units = 0, at = 0;
    wchar_t *names = NULL;
    UINT count = DragQueryFileW(drop, 0xFFFFFFFF, NULL, 0);
    if (!DragQueryPoint(drop, &p)) return; /* On the frame. */
    for (UINT i = 0; i < count && units <= LGTK_WIN_TEXT_BYTES / 2; ++i)
        units += (size_t)DragQueryFileW(drop, i, NULL, 0) + 1;
    if (units && units <= LGTK_WIN_TEXT_BYTES / 2) names = malloc(units * 2);
    for (UINT i = 0; names && i < count; ++i)
        at += (size_t)DragQueryFileW(drop, i, names + at, (UINT)(units - at)) + 1;
    AcquireSRWLockExclusive(&g.lock);
    free(g.names);
    g.names = names;
    g.names_length = at * 2;
    if (!++g.drop) g.drop = 1;
    uint32_t serial = g.drop;
    ReleaseSRWLockExclusive(&g.lock);
    lgtk_win_event e = {.tag = DROP, .code = serial, .x = p.x, .y = p.y};
    push(&e);
}

/* ---- Appearance ------------------------------------------------------------------------- */

static DWORD user_number(const wchar_t *key, const wchar_t *name, DWORD missing) {
    DWORD value, size = sizeof(value);
    return RegGetValueW(HKEY_CURRENT_USER, key, name, RRF_RT_REG_DWORD, NULL, &value, &size) ? missing : value;
}

static int light(COLORREF c) { return 299 * GetRValue(c) + 587 * GetGValue(c) + 114 * GetBValue(c); }

static lgtk_win_event look(void) {
    lgtk_win_event e = {.tag = APPEARANCE};
    HIGHCONTRASTW contrast = {.cbSize = sizeof(contrast)};
    BOOL moves = TRUE;
    if (!user_number(L"Software\\Microsoft\\Windows\\CurrentVersion\\Themes\\Personalize",
                     L"AppsUseLightTheme", 1)) e.code |= 1;
    if (SystemParametersInfoW(SPI_GETHIGHCONTRAST, sizeof(contrast), &contrast, 0) &&
        contrast.dwFlags & HCF_HIGHCONTRASTON) e.code |= 2;
    if (SystemParametersInfoW(SPI_GETCLIENTAREAANIMATION, 0, &moves, 0) && !moves) e.code |= 4;
    if (light(GetSysColor(COLOR_WINDOW)) < light(GetSysColor(COLOR_WINDOWTEXT))) e.code |= 8;
    e.lines = user_number(L"Software\\Microsoft\\Accessibility", L"TextScaleFactor", 0);
    return e;
}

/* Lean's linker has no library for dwmapi.dll. Without the function the title bar stays light. */
static void dark_title(HWND window, BOOL dark) {
    typedef HRESULT(WINAPI * set)(HWND, DWORD, LPCVOID, DWORD);
    HMODULE dwm = LoadLibraryExW(L"dwmapi.dll", NULL, LOAD_LIBRARY_SEARCH_SYSTEM32);
    if (!dwm) return;
    set f = (set)(void *)GetProcAddress(dwm, "DwmSetWindowAttribute");
    if (f) f(window, 20 /* DWMWA_USE_IMMERSIVE_DARK_MODE */, &dark, sizeof(dark));
    FreeLibrary(dwm);
}

/* Windows tells of a change by one of several messages, and not always what has changed. */
static void look_again(HWND window) {
    if (!own.follow) return;
    lgtk_win_event now = look();
    if (now.code == own.look.code && now.lines == own.look.lines) return;
    if ((now.code ^ own.look.code) & 1) dark_title(window, now.code & 1);
    own.look = now;
    push(&now);
}

static void follow(HWND window, lgtk_win_event *out) {
    own.look = look();
    own.follow = 1;
    dark_title(window, own.look.code & 1);
    *out = own.look;
}

static void uia_asked(void) {
    lgtk_win_event e = {.tag = ACCESS, .code = 1};
    push(&e);
}

/* The record comes only if the client has fetched all requests before, so there are never many. */
static int uia_request(const uint8_t *bytes, size_t length) {
    lgtk_win_event e = {.tag = ACCESS, .code = 2};
    action *new = malloc(sizeof(*new) + length);
    if (!new) return 0;
    new->next = NULL;
    new->length = length;
    memcpy(new->bytes, bytes, length);
    AcquireSRWLockExclusive(&g.lock);
    int first = !g.first, room = g.actions < ACTIONS;
    if (room) {
        if (first) g.first = new;
        else g.last->next = new;
        g.last = new;
        ++g.actions;
    }
    ReleaseSRWLockExclusive(&g.lock);
    if (!room) free(new);
    else if (first) push(&e);
    return room;
}

/* ---- The mouse pointer ------------------------------------------------------------------ */

/* The content decides how the pointer looks while it is over it, or while a button that went down there is
   held. It does not while another window has the mouse, and while Windows itself has it, for a border
   that is dragged or for a menu. */
static int has_pointer(HWND window) {
    GUITHREADINFO mine = {.cbSize = sizeof(mine)}, front = {.cbSize = sizeof(front)};
    POINT p;
    RECT r;
    if (GetGUIThreadInfo(GetCurrentThreadId(), &mine)) {
        if (mine.flags & (GUI_INMOVESIZE | GUI_INMENUMODE | GUI_POPUPMENUMODE | GUI_SYSTEMMENUMODE)) return 0;
        if (mine.hwndCapture) return mine.hwndCapture == window;
    }
    if (GetGUIThreadInfo(0, &front) && front.hwndCapture) return 0;
    return IsWindowEnabled(window) && GetCursorPos(&p) && WindowFromPoint(p) == window &&
        ScreenToClient(window, &p) && GetClientRect(window, &r) && PtInRect(&r, p);
}

/* Windows asks for the cursor only when the mouse moves, so a pointer that rests gets it here. */
static int set_shape(HWND window, uint32_t shape) {
#define CURSOR(name) (LPCWSTR)IDC_##name
    static const LPCWSTR names[] = {CURSOR(ARROW), CURSOR(HAND), CURSOR(IBEAM), CURSOR(CROSS), CURSOR(SIZEALL),
        CURSOR(WAIT), CURSOR(HELP), CURSOR(SIZEWE), CURSOR(SIZENS), CURSOR(SIZENWSE), CURSOR(SIZENESW)};
#undef CURSOR
    if (shape >= sizeof(names) / sizeof(*names)) return ERROR_INVALID_PARAMETER;
    HCURSOR cursor = LoadCursorW(NULL, names[shape]);
    if (!cursor) return last_error();
    own.cursor = cursor;
    if (has_pointer(window)) SetCursor(cursor);
    return 0;
}

static LRESULT handle(HWND window, UINT message, WPARAM a, LPARAM b) {
    switch (message) {
    case WM_PRESENT:
        ((request *)b)->code = present(window, (const request *)b);
        return DONE;
    case WM_READBACK:
        ((request *)b)->code = readback((const request *)b);
        return DONE;
    case WM_CONFIGURE:
        ((request *)b)->code = configure(window, ((const request *)b)->settings);
        return DONE;
    case WM_SHAPE:
        ((request *)b)->code = set_shape(window, ((const request *)b)->shape);
        return DONE;
    case WM_SETCURSOR: /* Borders, the title and a window behind a dialog have other codes. */
        if (LOWORD(b) != HTCLIENT || !own.cursor) break;
        SetCursor(own.cursor);
        return TRUE;
    case WM_DROPFILES:
        drop_files((HDROP)a);
        DragFinish((HDROP)a);
        return 0;
    case WM_TAKE_TEXT:
        take_text(window, (request *)b);
        return DONE;
    case WM_FOLLOW:
        follow(window, (lgtk_win_event *)b);
        return DONE;
    case WM_IME:
        set_editor(window, (uint32_t)a, (const RECT *)b);
        return DONE;
    case WM_TREE: {
        request *r = (request *)b;
        r->code = lgtk_uia_replace(r->deadline, r->tree, r->length);
        /* Windows allows no calls to other programs while the client waits for the answer. */
        if (!r->code) PostMessageW(window, WM_NEWS, 0, 0);
        return DONE;
    }
    case WM_NEWS:
        lgtk_uia_news();
        return 0;
    case WM_GETOBJECT: {
        int done;
        LRESULT answer = lgtk_uia_answer(a, b, &done);
        if (done) return answer;
        break;
    }
    case WM_IME_SETCONTEXT: /* The program draws the unfinished text itself. */
        return DefWindowProcW(window, message, a, b & ~(LPARAM)ISC_SHOWUICOMPOSITIONWINDOW);
    case WM_IME_STARTCOMPOSITION:
        place_list(window);
        return 0;
    case WM_IME_COMPOSITION:
        compose_message(window, b);
        return 0;
    case WM_IME_ENDCOMPOSITION:
        end_message();
        return 0;
    case WM_CHAR:
    case WM_IME_CHAR:
        push_unit((WCHAR)a);
        return 0;
    case WM_SETTINGCHANGE:
    case WM_SYSCOLORCHANGE:
    case WM_THEMECHANGED:
        look_again(window);
        break;
    case WM_CHOSEN: {
        const dialog *d = (const dialog *)b;
        lgtk_win_event e = {.tag = DIALOG, .code = d->serial, .x = d->outcome};
        AcquireSRWLockExclusive(&g.lock);
        CoTaskMemFree(g.choice);
        g.choice = d->path;
        ReleaseSRWLockExclusive(&g.lock);
        push(&e);
        return DONE;
    }
    case WM_GETMINMAXINFO:
        bounds(window, (MINMAXINFO *)b);
        return 0;
    case WM_FINISH:
        own.live = 0;
        DestroyWindow(window);
        return DONE;
    case WM_DESTROY:
        lgtk_uia_end();
        PostQuitMessage(0);
        return 0;
    case WM_CLOSE:
        push_tag(CLOSE);
        return 0;
    case WM_ERASEBKGND:
        return 1;
    case WM_PAINT:
        paint(window);
        return 0;
    case WM_SIZE:
        if (a == SIZE_MINIMIZED || !LOWORD(b) || !HIWORD(b)) {
            if (!own.hidden) push_tag(HIDDEN);
            own.hidden = 1;
        } else {
            if (own.hidden) push_tag(SHOWN);
            own.hidden = 0;
            push_geometry(window, GetDpiForWindow(window));
        }
        return 0;
    case WM_DPICHANGED: {
        const RECT *r = (const RECT *)b;
        if (own.settings.full) cover(window);
        else SetWindowPos(window, NULL, r->left, r->top, r->right - r->left, r->bottom - r->top,
                          SWP_NOZORDER | SWP_NOACTIVATE);
        /* The size in pixels may have stayed the same. */
        if (!own.hidden) push_geometry(window, LOWORD(a));
        return 0;
    }
    case WM_SETFOCUS:
        push_tag(FOCUS);
        look_again(window); /* The user may come back from the settings. */
        return 0;
    case WM_KILLFOCUS:
        end_composition(window, CPS_COMPLETE);
        own.deads = 0;
        push_tag(BLUR);
        return 0;
    case WM_MOUSEMOVE:
        if (!own.inside) {
            TRACKMOUSEEVENT t = {.cbSize = sizeof(t), .dwFlags = TME_LEAVE, .hwndTrack = window};
            own.inside = 1;
            TrackMouseEvent(&t);
            push_pointer(ENTER, 0, GET_X_LPARAM(b), GET_Y_LPARAM(b));
        }
        push_pointer(MOVE, 0, GET_X_LPARAM(b), GET_Y_LPARAM(b));
        return 0;
    case WM_MOUSELEAVE:
        own.inside = 0;
        push_pointer(LEAVE, 0, own.x, own.y);
        return 0;
    case WM_LBUTTONDOWN: button(window, DOWN, 0, a, b); return 0;
    case WM_LBUTTONUP: button(window, UP, 0, a, b); return 0;
    case WM_RBUTTONDOWN: button(window, DOWN, 1, a, b); return 0;
    case WM_RBUTTONUP: button(window, UP, 1, a, b); return 0;
    case WM_MBUTTONDOWN: button(window, DOWN, 2, a, b); return 0;
    case WM_MBUTTONUP: button(window, UP, 2, a, b); return 0;
    case WM_XBUTTONDOWN: button(window, DOWN, 2 + GET_XBUTTON_WPARAM(a), a, b); return TRUE;
    case WM_XBUTTONUP: button(window, UP, 2 + GET_XBUTTON_WPARAM(a), a, b); return TRUE;
    case WM_MOUSEWHEEL:
        push_wheel(window, b, 0, GET_WHEEL_DELTA_WPARAM(a), SPI_GETWHEELSCROLLLINES);
        return 0;
    case WM_MOUSEHWHEEL:
        push_wheel(window, b, GET_WHEEL_DELTA_WPARAM(a), 0, SPI_GETWHEELSCROLLCHARS);
        return 0;
    case WM_KEYDOWN:
    case WM_KEYUP:
        /* The input method keeps this key (22.11). */
        if (a != VK_PROCESSKEY) push_key(message == WM_KEYDOWN ? KEY_DOWN : KEY_UP, a, b);
        return 0;
    case WM_SYSKEYDOWN:
    case WM_SYSKEYUP:
        if (a != VK_PROCESSKEY) push_key(message == WM_SYSKEYDOWN ? KEY_DOWN : KEY_UP, a, b);
        /* No WM_SYSCHAR comes without TranslateMessage, and that opens the system menu. */
        if (message == WM_SYSKEYDOWN && a == VK_SPACE)
            return DefWindowProcW(window, WM_SYSCOMMAND, SC_KEYMENU, ' ');
        break; /* Alt+F4 */
    case WM_SYSCOMMAND:
        /* Alt or F10 alone would stop the keyboard in a menu that does not exist. */
        if ((a & 0xFFF0) == SC_KEYMENU && !b) return 0;
        break;
    }
    return DefWindowProcW(window, message, a, b);
}

/* GetMessageTime belongs to the message that the thread took from its queue last. So only that message has a
   time. One that was sent has none, and neither has one that a loop of Windows itself took. A message can
   come while another one is handled, for example from the input method before a click. */
static LRESULT CALLBACK procedure(HWND window, UINT message, WPARAM a, LPARAM b) {
    const uint32_t stamp = own.stamp, stamped = own.stamped;
    const MSG *m = &own.taken;
    own.stamp = own.stamped = 0;
    if (own.fresh && m->hwnd == window && m->message == message && m->wParam == a && m->lParam == b) {
        own.fresh = 0;
        own.stamp = (uint32_t)GetMessageTime(); /* A LONG that wraps. The conversion is modulo 2^32. */
        own.stamped = 1;
    }
    const LRESULT answer = handle(window, message, a, b);
    own.stamp = stamp;
    own.stamped = stamped;
    return answer;
}

static int create(void) {
    HINSTANCE instance = GetModuleHandleW(NULL);
    WNDCLASSEXW class = {.cbSize = sizeof(class), .lpfnWndProc = procedure, .hInstance = instance,
        /* The icon of the program, if it has one: scripts/win-program.py. */
        .hIcon = LoadIconW(instance, MAKEINTRESOURCEW(1)),
        .hCursor = LoadCursorW(NULL, (LPCWSTR)IDC_ARROW), .lpszClassName = L"LeanGtkWindow"};
    const DWORD style = WS_OVERLAPPEDWINDOW;
    SetThreadDpiAwarenessContext(DPI_AWARENESS_CONTEXT_PER_MONITOR_AWARE_V2);
    if (!RegisterClassExW(&class) && GetLastError() != ERROR_CLASS_ALREADY_EXISTS) return last_error();
    HWND window = CreateWindowExW(0, class.lpszClassName, g.title, style, CW_USEDEFAULT, CW_USEDEFAULT,
                                  CW_USEDEFAULT, CW_USEDEFAULT, NULL, NULL, instance, NULL);
    if (!window) return last_error();
    /* Only now is the monitor known, and with it the density. */
    UINT dpi = GetDpiForWindow(window);
    SIZE size;
    if (!outer(window, g.w, g.h, &size) ||
        !SetWindowPos(window, NULL, 0, 0, size.cx, size.cy,
                      SWP_NOMOVE | SWP_NOZORDER | SWP_NOACTIVATE)) {
        int code = last_error();
        DestroyWindow(window);
        return code;
    }
    inside(window);
    g.window = window;
    own.cursor = class.hCursor;
    own.live = 1;
    lgtk_uia_start(window, uia_asked, uia_request);
    find_imm();
    if (imm.found) own.context = imm.associate(window, NULL);
    DragAcceptFiles(window, TRUE);
    push_geometry(window, dpi); /* The first record. */
    ShowWindow(window, SW_SHOWNORMAL);
    return 0;
}

static DWORD WINAPI window_thread(void *unused) {
    MSG m;
    (void)unused;
    memset(&own, 0, sizeof(own));
    HRESULT com = CoInitializeEx(NULL, COINIT_APARTMENTTHREADED | COINIT_DISABLE_OLE1DDE);
    g.code = create();
    if (!g.code) {
        SetEvent(g.ready);
        while (GetMessageW(&m, NULL, 0, 0) > 0) {
            /* A key that the input method took. All others have their text already. */
            if (m.wParam == VK_PROCESSKEY && m.message >= WM_KEYFIRST && m.message <= WM_KEYLAST)
                TranslateMessage(&m);
            own.taken = m;
            own.fresh = 1;
            DispatchMessageW(&m);
            own.fresh = 0;
        }
    }
    drop_picture();
    if (SUCCEEDED(com)) CoUninitialize();
    return 0;
}

/* Before `main`. A program without a console that was started from the desktop has no output, and
   there every print of Lean is an error that ends it. Its output goes nowhere instead. An output that
   works stays as it is. */
__attribute__((constructor)) static void need_streams(void) {
    if (_fileno(stdin) < 0) (void)!freopen("NUL", "r", stdin);
    if (_fileno(stdout) < 0) (void)!freopen("NUL", "w", stdout);
    if (_fileno(stderr) < 0) (void)!freopen("NUL", "w", stderr);
}

/* ---- The client ------------------------------------------------------------------------- */

static void release(void) {
    HANDLE *handles[] = {&g.thread, &g.wake, &g.ready, &g.timer};
    AcquireSRWLockExclusive(&g.lock);
    for (int i = 0; i < 4; ++i) {
        if (*handles[i]) CloseHandle(*handles[i]);
        *handles[i] = NULL;
    }
    g.rung = 0;
    ReleaseSRWLockExclusive(&g.lock);
    free(g.names);
    g.names = NULL;
    CoTaskMemFree(g.choice);
    g.choice = NULL;
    while (g.first) {
        action *next = g.first->next;
        free(g.first);
        g.first = next;
    }
    g.last = NULL;
    g.actions = 0;
    g.window = NULL;
    g.active = 0;
}

/* UTF-8 without a zero to UTF-16 with one, for LGTK_WIN_TITLE_BYTES + 1 units. */
static int wide(const char *title, size_t length, wchar_t *out) {
    int n = 0;
    if (length > LGTK_WIN_TITLE_BYTES) return ERROR_INVALID_PARAMETER;
    if (length) {
        n = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, title, (int)length, out,
                                LGTK_WIN_TITLE_BYTES);
        if (!n) return last_error();
    }
    out[n] = 0;
    return 0;
}

/* The window thread reads the title only while it opens the window or answers a request. */
static int set_title(const char *title, size_t length) { return wide(title, length, g.title); }

int lgtk_win_open(uint32_t w, uint32_t h, const char *title, size_t length) {
    if (g.active) return ERROR_ALREADY_EXISTS;
    if (!lgtk_win_frame_size(w, h)) return ERROR_INVALID_PARAMETER;
    int bad = set_title(title, length);
    if (bad) return bad;
    g.w = w;
    g.h = h;
    g.head = g.count = 0;
    g.fault = g.code = 0;
    g.active = 1;
    AcquireSRWLockExclusive(&g.lock);
    g.wake = CreateEventW(NULL, FALSE, FALSE, NULL);
    ReleaseSRWLockExclusive(&g.lock);
    g.ready = CreateEventW(NULL, TRUE, FALSE, NULL);
    /* The plain timer has steps of up to 16 ms; it is for systems before 1803. */
    g.timer = CreateWaitableTimerExW(NULL, NULL, CREATE_WAITABLE_TIMER_HIGH_RESOLUTION, TIMER_ALL_ACCESS);
    if (!g.timer) g.timer = CreateWaitableTimerExW(NULL, NULL, 0, TIMER_ALL_ACCESS);
    if (g.wake && g.ready && g.timer) g.thread = CreateThread(NULL, 0, window_thread, NULL, 0, NULL);
    if (!g.thread) {
        int code = last_error();
        release();
        return code;
    }
    HANDLE either[2] = {g.ready, g.thread};
    if (WaitForMultipleObjects(2, either, FALSE, INFINITE) == WAIT_OBJECT_0) return 0;
    /* The thread has ended without a window. */
    int code = g.code ? g.code : ERROR_GEN_FAILURE;
    release();
    return code;
}

/* Run a request in the window thread. */
static int ask(UINT message, request *r) {
    if (!g.active) return ERROR_INVALID_WINDOW_HANDLE;
    if (SendMessageW(g.window, message, 0, (LPARAM)r) != DONE) return ERROR_INVALID_WINDOW_HANDLE;
    return r->code;
}

int lgtk_win_copy(const uint8_t *units, size_t length, uint64_t deadline, int *done) {
    request r = {.deadline = deadline};
    *done = 0;
    if (!g.active) return ERROR_INVALID_WINDOW_HANDLE;
    if (length % 2 || length > LGTK_WIN_TEXT_BYTES) return ERROR_INVALID_PARAMETER;
    r.text = GlobalAlloc(GMEM_MOVEABLE, length + 2);
    uint8_t *to = r.text ? GlobalLock(r.text) : NULL;
    if (!to) {
        if (r.text) GlobalFree(r.text);
        return ERROR_NOT_ENOUGH_MEMORY;
    }
    if (length) memcpy(to, units, length);
    to[length] = to[length + 1] = 0;
    GlobalUnlock(r.text);
    int code = ask(WM_TAKE_TEXT, &r);
    if (r.text) GlobalFree(r.text);
    else *done = 1;
    return code;
}

int lgtk_win_files(uint32_t serial, uint8_t **out, size_t *length) {
    *out = NULL;
    *length = 0;
    if (!g.active) return ERROR_INVALID_WINDOW_HANDLE;
    AcquireSRWLockExclusive(&g.lock);
    if (serial == g.drop && g.names) {
        *out = (uint8_t *)g.names;
        *length = g.names_length;
        g.names = NULL;
    }
    ReleaseSRWLockExclusive(&g.lock);
    return 0;
}

/* In the client's thread: a program that is slow to deliver its text must not stop the window. */
int lgtk_win_paste(size_t most, uint8_t **out, size_t *length) {
    int code = 0;
    *out = NULL;
    *length = 0;
    if (!g.active) return ERROR_INVALID_WINDOW_HANDLE;
    if (most % 2 || most > LGTK_WIN_TEXT_BYTES) return ERROR_INVALID_PARAMETER;
    if (!IsClipboardFormatAvailable(CF_UNICODETEXT) || !open_clipboard(g.window)) return 0;
    HANDLE text = GetClipboardData(CF_UNICODETEXT);
    const wchar_t *from = text ? GlobalLock(text) : NULL;
    if (from) {
        size_t units = GlobalSize(text) / 2, n = 0;
        if (units > most / 2 + 1) units = most / 2 + 1;
        while (n < units && from[n]) ++n;
        *out = malloc(n * 2 + 1);
        if (*out) {
            memcpy(*out, from, n * 2);
            *length = n * 2;
        } else code = ERROR_NOT_ENOUGH_MEMORY;
        GlobalUnlock(text);
    }
    CloseClipboard();
    return code;
}

int lgtk_win_configure(const char *title, size_t length, uint32_t min_w, uint32_t min_h,
                       uint32_t max_w, uint32_t max_h, int full) {
    settings s = {min_w, min_h, max_w, max_h, full != 0};
    request r = {.settings = &s};
    if (!g.active) return ERROR_INVALID_WINDOW_HANDLE;
    if (min_w > LGTK_WIN_SIDE || min_h > LGTK_WIN_SIDE || max_w > LGTK_WIN_SIDE || max_h > LGTK_WIN_SIDE)
        return ERROR_INVALID_PARAMETER;
    int bad = set_title(title, length);
    return bad ? bad : ask(WM_CONFIGURE, &r);
}

/* The density of a monitor for windows that follow it. GetDpiForMonitor is in a library of its own. */
static UINT density(HMONITOR monitor) {
    UINT x = 0, y = 0;
    HMODULE dll = LoadLibraryExW(L"shcore.dll", NULL, LOAD_LIBRARY_SEARCH_SYSTEM32);
    HRESULT(WINAPI *get)(HMONITOR, int, UINT *, UINT *) =
        dll ? (void *)GetProcAddress(dll, "GetDpiForMonitor") : NULL;
    if (!get || FAILED(get(monitor, 0 /* MDT_EFFECTIVE_DPI */, &x, &y))) x = 0;
    if (dll) FreeLibrary(dll);
    return x ? x : GetDpiForSystem();
}

int lgtk_win_room(uint32_t *w, uint32_t *h) {
    if (!w || !h) return ERROR_INVALID_PARAMETER;
    DPI_AWARENESS_CONTEXT old = SetThreadDpiAwarenessContext(DPI_AWARENESS_CONTEXT_PER_MONITOR_AWARE_V2);
    MONITORINFO m = {.cbSize = sizeof(m)};
    HMONITOR monitor = MonitorFromPoint((POINT){0, 0}, MONITOR_DEFAULTTOPRIMARY);
    RECT frame = {0};
    UINT dpi = density(monitor);
    BOOL ok = GetMonitorInfoW(monitor, &m) &&
        AdjustWindowRectExForDpi(&frame, WS_OVERLAPPEDWINDOW, FALSE, 0, dpi);
    SetThreadDpiAwarenessContext(old);
    if (!ok) return ERROR_GEN_FAILURE;
    /* Multiply first and round down: a content of this size has to fit. */
    LONG x = (m.rcWork.right - m.rcWork.left - (frame.right - frame.left)) * 96 / (LONG)dpi;
    LONG y = (m.rcWork.bottom - m.rcWork.top - (frame.bottom - frame.top)) * 96 / (LONG)dpi;
    if (x < 1 || y < 1) return ERROR_GEN_FAILURE;
    *w = x < LGTK_WIN_SIDE ? (uint32_t)x : LGTK_WIN_SIDE;
    *h = y < LGTK_WIN_SIDE ? (uint32_t)y : LGTK_WIN_SIDE;
    return 0;
}

/* The dialog's thread. It disables the window while it is shown, whose thread goes on drawing. */
static void choose(dialog *d) {
    IFileDialog *f = NULL;
    IShellItem *item = NULL;
    const CLSID *class = d->mode == 1 ? &CLSID_FileSaveDialog : &CLSID_FileOpenDialog;
    /* A choice must name a file. Nothing is opened here, so nothing belongs in the recent files. */
    FILEOPENDIALOGOPTIONS options = FOS_FORCEFILESYSTEM | FOS_NOCHANGEDIR | FOS_DONTADDTORECENT |
        FOS_PATHMUSTEXIST | (d->mode == 1 ? FOS_OVERWRITEPROMPT : FOS_FILEMUSTEXIST) |
        (d->mode == 2 ? FOS_PICKFOLDERS : 0);
    COMDLG_FILTERSPEC filter = {d->types, d->types};
    d->outcome = 3;
    if (lgtk_win_now() > d->deadline ||
        FAILED(CoCreateInstance(class, NULL, CLSCTX_INPROC_SERVER, &IID_IFileDialog, (void **)&f)))
        return;
    if (SUCCEEDED(IFileDialog_SetOptions(f, options)) &&
        (!*d->title || SUCCEEDED(IFileDialog_SetTitle(f, d->title))) &&
        (!*d->types || SUCCEEDED(IFileDialog_SetFileTypes(f, 1, &filter))) &&
        (!*d->extension || SUCCEEDED(IFileDialog_SetDefaultExtension(f, d->extension)))) {
        HRESULT r = IFileDialog_Show(f, d->owner);
        if (r == HRESULT_FROM_WIN32(ERROR_CANCELLED)) d->outcome = 2;
        else if (SUCCEEDED(r) && SUCCEEDED(IFileDialog_GetResult(f, &item))) {
            if (SUCCEEDED(IShellItem_GetDisplayName(item, SIGDN_FILESYSPATH, &d->path))) d->outcome = 1;
            IShellItem_Release(item);
        }
    }
    IFileDialog_Release(f);
}

static DWORD WINAPI dialog_thread(void *argument) {
    dialog *d = argument;
    d->outcome = 3;
    SetThreadDpiAwarenessContext(DPI_AWARENESS_CONTEXT_PER_MONITOR_AWARE_V2);
    if (SUCCEEDED(CoInitializeEx(NULL, COINIT_APARTMENTTHREADED | COINIT_DISABLE_OLE1DDE))) {
        choose(d);
        CoUninitialize();
    }
    if (SendMessageW(d->owner, WM_CHOSEN, 0, (LPARAM)d) != DONE) CoTaskMemFree(d->path);
    free(d);
    return 0;
}

/* A question over the dialog, such as whether to replace a file, does not close: it gets a No, as a
   task dialog or as a message box. */
static BOOL CALLBACK dismiss(HWND window, LPARAM unused) {
    (void)unused;
    if (!IsWindowVisible(window) || !IsWindowEnabled(window)) return TRUE;
    PostMessageW(window, WM_CLOSE, 0, 0);
    if (GetWindow(window, GW_OWNER) != g.window) {
        PostMessageW(window, WM_USER + 102 /* TDM_CLICK_BUTTON */, IDNO, 0);
        PostMessageW(window, WM_COMMAND, IDNO, 0);
    }
    return TRUE;
}

/* A dialog that does not go within five seconds is left to the end of the program. */
static void end_dialog(void) {
    if (!g.dialog) return;
    for (int i = 0; i < 100 && WaitForSingleObject(g.dialog, 50) == WAIT_TIMEOUT; ++i)
        EnumThreadWindows(g.dialog_id, dismiss, 0);
    CloseHandle(g.dialog);
    g.dialog = NULL;
}

int lgtk_win_dialog(uint32_t serial, uint32_t mode, const char *title, size_t length,
                    const char *types, const char *extension, uint64_t deadline) {
    if (!g.active) return ERROR_INVALID_WINDOW_HANDLE;
    if (!serial || mode > 2 || length > LGTK_WIN_TITLE_BYTES) return ERROR_INVALID_PARAMETER;
    /* The thread before may still be on its way out after its record. */
    if (g.dialog && WaitForSingleObject(g.dialog, 1000) == WAIT_TIMEOUT) return ERROR_BUSY;
    if (g.dialog) CloseHandle(g.dialog);
    g.dialog = NULL;
    dialog *d = calloc(1, sizeof(*d));
    if (!d) return ERROR_NOT_ENOUGH_MEMORY;
    *d = (dialog){.owner = g.window, .serial = serial, .mode = mode, .deadline = deadline};
    int code = wide(title, length, d->title);
    if (!code) code = wide(types, strlen(types), d->types);
    if (!code) code = wide(extension, strlen(extension), d->extension);
    if (!code && !(g.dialog = CreateThread(NULL, 0, dialog_thread, d, 0, &g.dialog_id))) code = last_error();
    if (code) free(d);
    return code;
}

int lgtk_win_chosen(uint8_t **out, size_t *length) {
    *out = NULL;
    *length = 0;
    if (!g.active) return ERROR_INVALID_WINDOW_HANDLE;
    AcquireSRWLockExclusive(&g.lock);
    wchar_t *path = g.choice;
    g.choice = NULL;
    ReleaseSRWLockExclusive(&g.lock);
    if (!path) return 0;
    *length = wcslen(path) * 2;
    if ((*out = malloc(*length + 1))) memcpy(*out, path, *length);
    CoTaskMemFree(path);
    return *out ? 0 : ERROR_NOT_ENOUGH_MEMORY;
}

int lgtk_win_appearance(lgtk_win_event *event) {
    if (!g.active) return ERROR_INVALID_WINDOW_HANDLE;
    return SendMessageW(g.window, WM_FOLLOW, 0, (LPARAM)event) == DONE ? 0 : ERROR_INVALID_WINDOW_HANDLE;
}

int lgtk_win_close(void) {
    if (!g.active) return ERROR_INVALID_WINDOW_HANDLE;
    end_dialog();
    SendMessageW(g.window, WM_FINISH, 0, 0);
    WaitForSingleObject(g.thread, INFINITE);
    release();
    return 0;
}

int lgtk_win_present(uint32_t w, uint32_t h, uint32_t row, const uint8_t *rows, size_t length) {
    request r = {.w = w, .h = h, .row = row, .in = rows, .length = length};
    return ask(WM_PRESENT, &r);
}

int lgtk_win_readback(uint32_t w, uint32_t h, uint8_t *out, size_t length) {
    request r = {.w = w, .h = h, .out = out, .length = length};
    return ask(WM_READBACK, &r);
}

int lgtk_win_next(lgtk_win_event *event, uint64_t ns, int *found) {
    int expired = ns == 0;
    *found = 0;
    if (!g.active) return ERROR_INVALID_WINDOW_HANDLE;
    HANDLE handles[3] = {g.wake, g.thread, g.timer};
    DWORD count = ns == LGTK_WIN_FOREVER ? 2 : 3;
    if (!expired && count == 3) {
        /* Steps of 100 ns, rounded up; a negative time is relative. */
        LARGE_INTEGER due = {.QuadPart = -(LONGLONG)(ns / 100 + (ns % 100 != 0))};
        if (!SetWaitableTimer(g.timer, &due, 0, NULL, NULL, FALSE)) return last_error();
    }
    for (;;) {
        AcquireSRWLockExclusive(&g.lock);
        int fault = g.fault;
        if (!fault && g.count) {
            *event = g.ring[g.head];
            g.head = (g.head + 1) % RING;
            g.count--;
            *found = 1;
        }
        int rung = !*found && g.rung;
        if (rung) g.rung = 0;
        ReleaseSRWLockExclusive(&g.lock);
        if (fault || *found || rung || expired) return fault;
        switch (WaitForMultipleObjects(count, handles, FALSE, INFINITE)) {
        case WAIT_OBJECT_0: break;
        case WAIT_OBJECT_0 + 1: return ERROR_INVALID_WINDOW_HANDLE;
        case WAIT_OBJECT_0 + 2: expired = 1; break; /* Look once more. */
        default: return last_error();
        }
    }
}

void lgtk_win_wake(void) {
    AcquireSRWLockExclusive(&g.lock);
    if (g.wake) {
        g.rung = 1;
        SetEvent(g.wake);
    }
    ReleaseSRWLockExclusive(&g.lock);
}

int lgtk_win_ime(uint32_t serial, int32_t x0, int32_t y0, int32_t x1, int32_t y1) {
    RECT caret = {x0, y0, x1, y1};
    if (!g.active) return ERROR_INVALID_WINDOW_HANDLE;
    return SendMessageW(g.window, WM_IME, serial, (LPARAM)&caret) == DONE ? 0 : ERROR_INVALID_WINDOW_HANDLE;
}

int lgtk_win_pointer(uint32_t shape) {
    request r = {.shape = shape};
    return ask(WM_SHAPE, &r);
}

int lgtk_win_publish(uint64_t revision, const lgtk_uia_row *rows, size_t count) {
    /* The number travels in the place of the deadline. */
    request r = {.tree = rows, .length = count, .deadline = revision};
    return ask(WM_TREE, &r);
}

int lgtk_win_request(uint8_t **out, size_t *length) {
    *out = NULL;
    *length = 0;
    if (!g.active) return ERROR_INVALID_WINDOW_HANDLE;
    AcquireSRWLockExclusive(&g.lock);
    action *old = g.first;
    if (old) {
        g.first = old->next;
        if (!g.first) g.last = NULL;
        --g.actions;
    }
    ReleaseSRWLockExclusive(&g.lock);
    if (!old) return 0;
    if ((*out = malloc(old->length + 1))) {
        memcpy(*out, old->bytes, old->length);
        *length = old->length;
    }
    free(old);
    return *out ? 0 : ERROR_NOT_ENOUGH_MEMORY;
}

uint64_t lgtk_win_now(void) {
    LARGE_INTEGER ticks, second;
    QueryPerformanceCounter(&ticks);
    QueryPerformanceFrequency(&second);
    uint64_t t = (uint64_t)ticks.QuadPart, f = (uint64_t)second.QuadPart;
    return t / f * 1000000000u + t % f * 1000000000u / f;
}

#endif
