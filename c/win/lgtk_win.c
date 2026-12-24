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
#include <string.h>
#include "lgtk_win.h"

#ifndef CREATE_WAITABLE_TIMER_HIGH_RESOLUTION
#define CREATE_WAITABLE_TIMER_HIGH_RESOLUTION 2
#endif

_Static_assert(sizeof(lgtk_win_event) == 128, "Win32 event ABI v1");
_Static_assert(offsetof(lgtk_win_event, text) == 48, "Win32 inline text offset");

enum { GEOMETRY = 1, FOCUS, BLUR, CLOSE, SHOWN, HIDDEN, EXPOSE, ENTER, LEAVE, MOVE, DOWN, UP,
       SCROLL, KEY_DOWN, KEY_UP };
enum { RING = 4096 };
enum { WM_PRESENT = WM_APP, WM_READBACK, WM_FINISH };
#define DONE 0x4C47 /* The answer of a request, so that a dead window is not taken for success. */

typedef struct {
    uint32_t w, h, row;
    const uint8_t *in;
    uint8_t *out;
    size_t length;
    int code;
} request;

/* Written by the client before the thread starts and after it has ended, except for the ring. */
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
    int fault;
} g = {.lock = SRWLOCK_INIT};

/* Of the window thread only. */
static struct {
    HDC memory;
    HBITMAP bitmap;
    HGDIOBJ previous;
    uint8_t *bits;
    uint32_t w, h;
    int live, inside, hidden;
    int32_t x, y;
} own;

static int last_error(void) {
    DWORD e = GetLastError();
    return e ? (int)e : ERROR_GEN_FAILURE;
}

/* ---- Events ---------------------------------------------------------------------------- */

/* Moves and sizes that follow each other are one: only the last counts. */
static void push(const lgtk_win_event *e) {
    if (!own.live) return;
    AcquireSRWLockExclusive(&g.lock);
    lgtk_win_event *last = g.count ? &g.ring[(g.head + g.count - 1) % RING] : NULL;
    if (last && last->tag == e->tag && (e->tag == MOVE || e->tag == GEOMETRY)) *last = *e;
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
    lgtk_win_event e = {.tag = tag, .code = code, .modifiers = modifiers(), .x = x, .y = y};
    push(&e);
}

static void push_wheel(HWND window, LPARAM at, int32_t dx, int32_t dy, UINT setting) {
    POINT p = {GET_X_LPARAM(at), GET_Y_LPARAM(at)};
    UINT lines = 3;
    ScreenToClient(window, &p);
    SystemParametersInfoW(setting, 0, &lines, 0);
    lgtk_win_event e = {.tag = SCROLL, .modifiers = modifiers(), .x = p.x, .y = p.y,
                        .dx = dx, .dy = dy, .lines = lines};
    push(&e);
}

static void push_key(uint32_t tag, WPARAM key, LPARAM info) {
    lgtk_win_event e = {.tag = tag, .modifiers = modifiers(), .virtual_key = (uint32_t)key & 0xFF};
    UINT scan = (UINT)(info >> 16) & 0xFF;
    /* A character of another program has no key. */
    if (key != VK_PACKET) e.code = scan | ((info >> 24) & 1) << 8;
    if (tag == KEY_DOWN) {
        BYTE state[256];
        WCHAR text[LGTK_WIN_UNITS];
        e.repeat = (info >> 30) & 1;
        /* Flag 4 leaves the keyboard state alone. A dead key gives a negative number. */
        int n = GetKeyboardState(state)
            ? ToUnicodeEx((UINT)key, key == VK_PACKET ? (UINT)(info >> 16) & 0xFFFF : scan, state,
                          text, LGTK_WIN_UNITS, 4, GetKeyboardLayout(0))
            : 0;
        if (n > 0) {
            if (n > LGTK_WIN_UNITS) n = LGTK_WIN_UNITS;
            memcpy(e.text, text, (size_t)n * 2);
            e.size = (uint32_t)n * 2;
        }
    }
    push(&e);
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
    if (!screen) return ERROR_DC_NOT_FOUND;
    int count = (int)(r->length / stride);
    BOOL ok = BitBlt(screen, 0, (int)r->row, (int)r->w, count, own.memory, 0, (int)r->row, SRCCOPY);
    int code = ok ? 0 : last_error();
    ReleaseDC(window, screen);
    GdiFlush();
    return code;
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
    const WPARAM all = MK_LBUTTON | MK_RBUTTON | MK_MBUTTON | MK_XBUTTON1 | MK_XBUTTON2;
    push_pointer(tag, code, GET_X_LPARAM(at), GET_Y_LPARAM(at));
    /* So that a release outside the window arrives too. */
    if (tag == DOWN) SetCapture(window);
    else if (!(keys & all)) ReleaseCapture();
}

static LRESULT CALLBACK procedure(HWND window, UINT message, WPARAM a, LPARAM b) {
    switch (message) {
    case WM_PRESENT:
        ((request *)b)->code = present(window, (const request *)b);
        return DONE;
    case WM_READBACK:
        ((request *)b)->code = readback((const request *)b);
        return DONE;
    case WM_FINISH:
        own.live = 0;
        DestroyWindow(window);
        return DONE;
    case WM_DESTROY:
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
        SetWindowPos(window, NULL, r->left, r->top, r->right - r->left, r->bottom - r->top,
                     SWP_NOZORDER | SWP_NOACTIVATE);
        /* The size in pixels may have stayed the same. */
        if (!own.hidden) push_geometry(window, LOWORD(a));
        return 0;
    }
    case WM_SETFOCUS:
        push_tag(FOCUS);
        return 0;
    case WM_KILLFOCUS:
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

static int create(void) {
    HINSTANCE instance = GetModuleHandleW(NULL);
    WNDCLASSEXW class = {.cbSize = sizeof(class), .lpfnWndProc = procedure, .hInstance = instance,
        .hCursor = LoadCursorW(NULL, (LPCWSTR)IDC_ARROW), .lpszClassName = L"LeanGtkWindow"};
    const DWORD style = WS_OVERLAPPEDWINDOW;
    SetThreadDpiAwarenessContext(DPI_AWARENESS_CONTEXT_PER_MONITOR_AWARE_V2);
    if (!RegisterClassExW(&class) && GetLastError() != ERROR_CLASS_ALREADY_EXISTS) return last_error();
    HWND window = CreateWindowExW(0, class.lpszClassName, g.title, style, CW_USEDEFAULT, CW_USEDEFAULT,
                                  CW_USEDEFAULT, CW_USEDEFAULT, NULL, NULL, instance, NULL);
    if (!window) return last_error();
    /* Only now is the monitor known, and with it the density. */
    UINT dpi = GetDpiForWindow(window);
    RECT r = {0, 0, MulDiv((int)g.w, (int)dpi, 96), MulDiv((int)g.h, (int)dpi, 96)};
    if (!AdjustWindowRectExForDpi(&r, style, FALSE, 0, dpi) ||
        !SetWindowPos(window, NULL, 0, 0, r.right - r.left, r.bottom - r.top,
                      SWP_NOMOVE | SWP_NOZORDER | SWP_NOACTIVATE)) {
        int code = last_error();
        DestroyWindow(window);
        return code;
    }
    g.window = window;
    own.live = 1;
    push_geometry(window, dpi); /* The first record. */
    ShowWindow(window, SW_SHOWNORMAL);
    return 0;
}

static DWORD WINAPI window_thread(void *unused) {
    MSG m;
    (void)unused;
    memset(&own, 0, sizeof(own));
    g.code = create();
    if (!g.code) {
        SetEvent(g.ready);
        while (GetMessageW(&m, NULL, 0, 0) > 0) DispatchMessageW(&m);
    }
    drop_picture();
    return 0;
}

/* ---- The client ------------------------------------------------------------------------- */

static void release(void) {
    HANDLE *handles[] = {&g.thread, &g.wake, &g.ready, &g.timer};
    for (int i = 0; i < 4; ++i) {
        if (*handles[i]) CloseHandle(*handles[i]);
        *handles[i] = NULL;
    }
    g.window = NULL;
    g.active = 0;
}

int lgtk_win_open(uint32_t w, uint32_t h, const char *title, size_t length) {
    if (g.active) return ERROR_ALREADY_EXISTS;
    if (!lgtk_win_frame_size(w, h) || length > LGTK_WIN_TITLE_BYTES) return ERROR_INVALID_PARAMETER;
    int n = 0;
    if (length) {
        n = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, title, (int)length, g.title,
                                LGTK_WIN_TITLE_BYTES);
        if (!n) return last_error();
    }
    g.title[n] = 0;
    g.w = w;
    g.h = h;
    g.head = g.count = 0;
    g.fault = g.code = 0;
    g.active = 1;
    g.wake = CreateEventW(NULL, FALSE, FALSE, NULL);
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

int lgtk_win_close(void) {
    if (!g.active) return ERROR_INVALID_WINDOW_HANDLE;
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
        ReleaseSRWLockExclusive(&g.lock);
        if (fault || *found || expired) return fault;
        switch (WaitForMultipleObjects(count, handles, FALSE, INFINITE)) {
        case WAIT_OBJECT_0: break;
        case WAIT_OBJECT_0 + 1: return ERROR_INVALID_WINDOW_HANDLE;
        case WAIT_OBJECT_0 + 2: expired = 1; break; /* Look once more. */
        default: return last_error();
        }
    }
}

uint64_t lgtk_win_now(void) {
    LARGE_INTEGER ticks, second;
    QueryPerformanceCounter(&ticks);
    QueryPerformanceFrequency(&second);
    uint64_t t = (uint64_t)ticks.QuadPart, f = (uint64_t)second.QuadPart;
    return t / f * 1000000000u + t % f * 1000000000u / f;
}

#endif
