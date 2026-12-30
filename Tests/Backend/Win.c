/* The Win32 window shim on the real system (Plan.md §3.4, §4.10 B-9; docs/windows.md, 22.6).
   scripts/test-win.sh builds and runs it. It opens a window for a few seconds. The input is posted
   to the window, so the test does not move the pointer or type into other programs. */
#define UNICODE
#include <windows.h>
#include <shlobj.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "lgtk_win.h"

static int checks;
#define CHECK(c) do { ++checks; if (!(c)) { \
    fprintf(stderr, "test-win: line %d: %s\n", __LINE__, #c); exit(1); } } while (0)

static lgtk_win_event event;

/* The next record of a kind within two seconds. Others are passed over. */
static int await(uint32_t tag) {
    uint64_t end = lgtk_win_now() + 2000000000u;
    for (;;) {
        uint64_t t = lgtk_win_now();
        int found = 0;
        if (t >= end || lgtk_win_next(&event, end - t, &found)) return 0;
        if (found && event.tag == tag) return 1;
    }
}

/* The record has the time of a message that was made between `start` and now, on the clock of the messages. */
static int made_since(DWORD start) {
    return event.stamped == 1 && (uint32_t)(event.stamp - start) + 100 <= (uint32_t)(GetTickCount() - start) + 200;
}

static int drain(void) {
    int found = 1;
    while (found) if (lgtk_win_next(&event, 0, &found)) return 0;
    return 1;
}

/* What the Explorer sends. The names end with an empty one. */
static void drop(HWND window, int x, int y, BOOL frame, const wchar_t *names, size_t units) {
    HGLOBAL h = GlobalAlloc(GMEM_MOVEABLE | GMEM_ZEROINIT, sizeof(DROPFILES) + (units + 1) * 2);
    DROPFILES *d = GlobalLock(h);
    d->pFiles = sizeof(*d);
    d->pt.x = x;
    d->pt.y = y;
    d->fNC = frame;
    d->fWide = TRUE;
    memcpy(d + 1, names, units * 2);
    GlobalUnlock(h);
    PostMessageW(window, WM_DROPFILES, (WPARAM)h, 0);
}

static int by_value(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

/* Read records until a wait of at most `ns` ends without one. How long that wait took. */
static uint64_t until_empty(uint64_t ns, int *records) {
    for (*records = 0;; ++*records) {
        int found = 0;
        uint64_t start = lgtk_win_now();
        CHECK(!lgtk_win_next(&event, ns, &found));
        if (!found) return lgtk_win_now() - start;
    }
}

static volatile LONG called, waking;

static DWORD WINAPI wake_later(void *ms) {
    Sleep((DWORD)(uintptr_t)ms);
    InterlockedExchange(&called, 1);
    lgtk_win_wake();
    return 0;
}

static DWORD WINAPI wake_always(void *unused) {
    (void)unused;
    while (InterlockedCompareExchange(&waking, 1, 1)) {
        for (int i = 0; i < 64; ++i) lgtk_win_wake();
        Sleep(0);
    }
    return 0;
}

/* Another thread ends a wait of at most `ns`, and nothing else does. */
static int woken(uint64_t ns) {
    int records;
    InterlockedExchange(&called, 0);
    HANDLE thread = CreateThread(NULL, 0, wake_later, (void *)(uintptr_t)60, 0, NULL);
    CHECK(thread != NULL);
    uint64_t took = until_empty(ns, &records);
    int good = InterlockedCompareExchange(&called, 1, 1) && took < 5000000000u;
    WaitForSingleObject(thread, INFINITE);
    CloseHandle(thread);
    return good;
}

/* lgtk_win_wake: before, during and after a wait, without a window, and while windows come and go. */
static void wakes(void) {
    const uint64_t pause = 30000000;
    int found = 0, records = 0;
    lgtk_win_wake(); /* No window: nothing happens, also later. */
    CHECK(lgtk_win_next(&event, 0, &found) == ERROR_INVALID_WINDOW_HANDLE && !found);
    CHECK(!lgtk_win_open(200, 100, "wake", 4));
    CHECK(!lgtk_win_next(&event, 2000000000u, &found) && found && event.tag == 1);
    CHECK(until_empty(pause, &records) >= pause);
    HWND window = FindWindowW(L"LeanGtkWindow", L"wake");
    CHECK(window != NULL);
    /* Before the wait. Two are one. */
    lgtk_win_wake();
    lgtk_win_wake();
    until_empty(LGTK_WIN_FOREVER, &records);
    CHECK(until_empty(pause, &records) >= pause);
    /* Records come first, and the wake-up stays for the wait after them. */
    SendMessageW(window, WM_MBUTTONDOWN, MK_MBUTTON, MAKELPARAM(1, 2));
    lgtk_win_wake();
    SendMessageW(window, WM_MBUTTONUP, 0, MAKELPARAM(1, 2));
    until_empty(LGTK_WIN_FOREVER, &records);
    CHECK(records >= 2);
    CHECK(until_empty(pause, &records) >= pause);
    /* During the wait, with and without a timer. */
    CHECK(woken(LGTK_WIN_FOREVER));
    CHECK(woken(10000000000u));
    CHECK(until_empty(pause, &records) >= pause);
    /* The system menu keeps the window thread in a message loop of Windows. */
    GUITHREADINFO info = {.cbSize = sizeof(info)};
    DWORD owner = GetWindowThreadProcessId(window, NULL);
    PostMessageW(window, WM_SYSCOMMAND, SC_KEYMENU, ' ');
    for (int i = 0; i < 100 && !(info.flags & GUI_INMENUMODE); ++i) {
        Sleep(10);
        CHECK(GetGUIThreadInfo(owner, &info));
    }
    if (info.flags & GUI_INMENUMODE) {
        CHECK(until_empty(pause, &records) >= pause);
        CHECK(woken(LGTK_WIN_FOREVER));
        CHECK(until_empty(pause, &records) >= pause);
        SendMessageW(window, WM_CANCELMODE, 0, 0);
    } else printf("test-win: the system menu did not open, so no wake-up was tried below it\n");
    lgtk_win_wake(); /* Still pending when the window closes. */
    CHECK(!lgtk_win_close());
    lgtk_win_wake();
    CHECK(lgtk_win_next(&event, 0, &found) == ERROR_INVALID_WINDOW_HANDLE && !found);
    /* All the time while windows open and close. */
    InterlockedExchange(&waking, 1);
    HANDLE thread = CreateThread(NULL, 0, wake_always, NULL, 0, NULL);
    CHECK(thread != NULL);
    for (int i = 0; i < 10; ++i) {
        CHECK(!lgtk_win_open(80, 60, "", 0));
        CHECK(await(1));
        CHECK(!lgtk_win_close());
    }
    InterlockedExchange(&waking, 0);
    WaitForSingleObject(thread, INFINITE);
    CloseHandle(thread);
}

int main(void) {
    static const char title[] = "LeanGtk shim \xC3\xA9 \xF0\x9F\x8C\x8D";
    int found = 0;
    uint8_t byte = 0;

    /* Nothing is open. */
    CHECK(lgtk_win_close() == ERROR_INVALID_WINDOW_HANDLE);
    CHECK(lgtk_win_next(&event, 0, &found) == ERROR_INVALID_WINDOW_HANDLE && !found);
    CHECK(lgtk_win_present(1, 1, 0, &byte, 0) == ERROR_INVALID_WINDOW_HANDLE);
    CHECK(lgtk_win_configure("", 0, 0, 0, 0, 0, 0) == ERROR_INVALID_WINDOW_HANDLE);
    CHECK(lgtk_win_readback(1, 1, &byte, 4) == ERROR_INVALID_WINDOW_HANDLE);
    CHECK(lgtk_win_open(0, 10, "", 0) == ERROR_INVALID_PARAMETER);
    CHECK(lgtk_win_open(10, LGTK_WIN_SIDE + 1, "", 0) == ERROR_INVALID_PARAMETER);
    CHECK(lgtk_win_open(10, 10, title, LGTK_WIN_TITLE_BYTES + 1) == ERROR_INVALID_PARAMETER);
    CHECK(lgtk_win_open(10, 10, "\xFF", 1) == ERROR_NO_UNICODE_TRANSLATION);

    /* A window with the largest content fits beside the taskbar, and hardly more would. */
    uint32_t room_w = 0, room_h = 0;
    CHECK(lgtk_win_room(NULL, &room_h) == ERROR_INVALID_PARAMETER);
    CHECK(!lgtk_win_room(&room_w, &room_h) && room_w >= 640 && room_h >= 400);
    CHECK(!lgtk_win_open(room_w, room_h, "room", 4));
    CHECK(!lgtk_win_next(&event, 2000000000u, &found) && found && event.tag == 1);
    CHECK(event.x == MulDiv((int)room_w, (int)event.dpi, 96) && event.y == MulDiv((int)room_h, (int)event.dpi, 96));
    HWND large = FindWindowW(L"LeanGtkWindow", L"room");
    MONITORINFO screen = {.cbSize = sizeof(screen)};
    RECT place;
    DPI_AWARENESS_CONTEXT context = SetThreadDpiAwarenessContext(DPI_AWARENESS_CONTEXT_PER_MONITOR_AWARE_V2);
    CHECK(large && GetWindowRect(large, &place) &&
          GetMonitorInfoW(MonitorFromPoint((POINT){0, 0}, MONITOR_DEFAULTTOPRIMARY), &screen));
    SetThreadDpiAwarenessContext(context);
    LONG spare_x = screen.rcWork.right - screen.rcWork.left - (place.right - place.left);
    LONG spare_y = screen.rcWork.bottom - screen.rcWork.top - (place.bottom - place.top);
    CHECK(spare_x >= 0 && spare_y >= 0 && spare_x < 8 && spare_y < 8);
    CHECK(!lgtk_win_close());

    CHECK(!lgtk_win_open(300, 200, title, sizeof(title) - 1));
    CHECK(lgtk_win_open(300, 200, title, sizeof(title) - 1) == ERROR_ALREADY_EXISTS);

    /* The first record is the geometry, in pixels of the monitor's density. */
    CHECK(!lgtk_win_next(&event, 2000000000u, &found) && found && event.tag == 1);
    CHECK(event.dpi >= 96 && event.x == MulDiv(300, (int)event.dpi, 96) &&
          event.y == MulDiv(200, (int)event.dpi, 96));
    uint32_t w = (uint32_t)event.x, h = (uint32_t)event.y;
    HWND window = FindWindowW(L"LeanGtkWindow", L"LeanGtk shim \u00E9 \U0001F30D");
    CHECK(window && IsWindowVisible(window));
    CHECK(AreDpiAwarenessContextsEqual(GetWindowDpiAwarenessContext(window),
                                       DPI_AWARENESS_CONTEXT_PER_MONITOR_AWARE_V2));

    /* The picture: a whole one, then some rows, then refusals that change nothing. */
    size_t n = lgtk_win_frame_size(w, h), stride = (size_t)w * 4;
    uint8_t *in = malloc(n), *out = malloc(n);
    CHECK(in && out);
    for (size_t i = 0; i < n; ++i) in[i] = (uint8_t)(i * 7 + i / stride);
    CHECK(lgtk_win_readback(w, h, out, n) == ERROR_INVALID_PARAMETER);
    CHECK(lgtk_win_present(w, h, 1, in + stride, n - stride) == ERROR_INVALID_PARAMETER);
    CHECK(!lgtk_win_present(w, h, 0, in, n));
    CHECK(!lgtk_win_readback(w, h, out, n) && !memcmp(in, out, n));
    memset(in + 10 * stride, 0x5A, 3 * stride);
    CHECK(!lgtk_win_present(w, h, 10, in + 10 * stride, 3 * stride));
    CHECK(!lgtk_win_present(w, h, 0, in, 0));
    CHECK(lgtk_win_present(w, h, h, in, stride) == ERROR_INVALID_PARAMETER);
    CHECK(lgtk_win_present(w, h, h + 1, in, 0) == ERROR_INVALID_PARAMETER);
    CHECK(lgtk_win_present(w, h, 0, in, stride - 1) == ERROR_INVALID_PARAMETER);
    CHECK(lgtk_win_present(w, h, 0xFFFFFFFFu, in, stride) == ERROR_INVALID_PARAMETER);
    CHECK(lgtk_win_readback(w, h + 1, out, n + stride) == ERROR_INVALID_PARAMETER);
    CHECK(!lgtk_win_readback(w, h, out, n) && !memcmp(in, out, n));

    /* Input, each with its fields. */
    CHECK(drain());
    DWORD start = GetTickCount();
    PostMessageW(window, WM_LBUTTONDOWN, MK_LBUTTON, MAKELPARAM(12, 34));
    CHECK(await(11) && event.code == 0 && event.x == 12 && event.y == 34 && made_since(start));
    /* The same press, but sent: it has no time of its own, and the one before it does not count. */
    SendMessageW(window, WM_LBUTTONDOWN, MK_LBUTTON, MAKELPARAM(12, 34));
    CHECK(await(11) && event.x == 12 && event.stamped == 0 && event.stamp == 0);
    Sleep(50);
    start = GetTickCount();
    PostMessageW(window, WM_LBUTTONUP, 0, MAKELPARAM((WORD)-5, 34));
    CHECK(await(12) && event.code == 0 && event.x == -5 && made_since(start));
    PostMessageW(window, WM_MOUSEMOVE, 0, MAKELPARAM(3, 4));
    CHECK(await(10) && event.x == 3 && made_since(start));
    PostMessageW(window, WM_XBUTTONDOWN, MAKEWPARAM(MK_XBUTTON2, XBUTTON2), MAKELPARAM(1, 2));
    CHECK(await(11) && event.code == 4);
    PostMessageW(window, WM_XBUTTONUP, MAKEWPARAM(0, XBUTTON2), MAKELPARAM(1, 2));
    CHECK(await(12) && event.code == 4);
    PostMessageW(window, WM_MOUSEWHEEL, MAKEWPARAM(0, (WORD)-120), MAKELPARAM(100, 100));
    CHECK(await(13) && event.dy == -120 && event.dx == 0 && made_since(start));
    PostMessageW(window, WM_MOUSEHWHEEL, MAKEWPARAM(0, 30), MAKELPARAM(100, 100));
    CHECK(await(13) && event.dx == 30 && event.dy == 0);
    /* The right arrow: extended, no text, a repeat. */
    PostMessageW(window, WM_KEYDOWN, VK_RIGHT, 1 | 0x4D << 16 | 1 << 24 | 1 << 30);
    CHECK(await(14) && event.code == 0x14D && event.virtual_key == VK_RIGHT && event.repeat == 1 &&
          event.size == 0 && event.stamped == 0 && event.stamp == 0);
    /* The key of the letter A, with whatever the layout types. */
    PostMessageW(window, WM_KEYDOWN, 'A', 1 | 0x1E << 16);
    CHECK(await(14) && event.code == 0x1E && event.virtual_key == 'A' && event.repeat == 0 &&
          event.size == 2);
    PostMessageW(window, WM_KEYUP, 'A', 1 | 0x1E << 16 | (LPARAM)3 << 30);
    CHECK(await(15) && event.code == 0x1E && event.size == 0 && event.repeat == 0);
    /* Moves are merged, and only neighbours. */
    CHECK(drain());
    for (int i = 0; i < 200; ++i) SendMessageW(window, WM_MOUSEMOVE, 0, MAKELPARAM(i % 100, 7));
    /* The real pointer is elsewhere, so Windows sends "leave" in between. */
    uint32_t before = 0;
    int32_t x = -1;
    for (found = 1; found;) {
        CHECK(!lgtk_win_next(&event, 0, &found));
        if (!found) break;
        CHECK(event.tag != 10 || before != 10);
        before = event.tag;
        if (event.tag == 10) x = event.x;
    }
    CHECK(x == 99);

    /* A new size, minimising, coming back, and a request to close. */
    CHECK(drain());
    SetWindowPos(window, NULL, 0, 0, 500, 400, SWP_NOMOVE | SWP_NOZORDER | SWP_NOACTIVATE);
    CHECK(await(1) && event.x > 300 && event.y > 200);
    CHECK(!lgtk_win_present(w, h, 0, in, n)); /* A frame that comes late is no error. */
    /* Title and bounds. The size of the window follows the bounds only when it changes. */
    int scale = (int)GetDpiForWindow(window);
    wchar_t text[32];
    RECT client, before_full, r;
    CHECK(!lgtk_win_configure("new \xC3\xA9", 6, 250, 150, 600, 450, 0));
    CHECK(GetWindowTextW(window, text, 32) == 5 && !wcscmp(text, L"new \u00E9"));
    CHECK(lgtk_win_configure("\xFF", 1, 0, 0, 0, 0, 0) == ERROR_NO_UNICODE_TRANSLATION);
    CHECK(lgtk_win_configure("", 0, LGTK_WIN_SIDE + 1, 0, 0, 0, 0) == ERROR_INVALID_PARAMETER);
    SetWindowPos(window, NULL, 0, 0, 20, 20, SWP_NOMOVE | SWP_NOZORDER | SWP_NOACTIVATE);
    GetClientRect(window, &client);
    CHECK(client.right == MulDiv(250, scale, 96) && client.bottom == MulDiv(150, scale, 96));
    SetWindowPos(window, NULL, 0, 0, 3000, 3000, SWP_NOMOVE | SWP_NOZORDER | SWP_NOACTIVATE);
    GetClientRect(window, &client);
    CHECK(client.right == MulDiv(600, scale, 96) && client.bottom == MulDiv(450, scale, 96));
    /* Full screen covers the monitor in spite of the bounds, and the way back is exact. */
    MONITORINFO monitor = {.cbSize = sizeof(monitor)};
    GetMonitorInfoW(MonitorFromWindow(window, MONITOR_DEFAULTTONEAREST), &monitor);
    GetWindowRect(window, &before_full);
    CHECK(drain());
    for (int i = 0; i < 2; ++i) { /* The second time changes nothing. */
        CHECK(!lgtk_win_configure("", 0, 250, 150, 600, 450, 1));
        GetClientRect(window, &client);
        CHECK(client.right == monitor.rcMonitor.right - monitor.rcMonitor.left &&
              client.bottom == monitor.rcMonitor.bottom - monitor.rcMonitor.top);
    }
    CHECK(await(1) && event.x == client.right && event.y == client.bottom);
    CHECK(!lgtk_win_configure("", 0, 0, 0, 0, 0, 0));
    GetWindowRect(window, &r);
    CHECK(EqualRect(&r, &before_full) && (GetWindowLongW(window, GWL_STYLE) & WS_CAPTION) == WS_CAPTION);

    /* A window of one size has no button to maximise, also after full screen. Other bounds bring it back. */
    CHECK(GetWindowLongW(window, GWL_STYLE) & WS_MAXIMIZEBOX);
    CHECK(!lgtk_win_configure("", 0, 250, 150, 250, 150, 0));
    CHECK(!(GetWindowLongW(window, GWL_STYLE) & WS_MAXIMIZEBOX));
    CHECK(!lgtk_win_configure("", 0, 250, 150, 250, 150, 1) && !lgtk_win_configure("", 0, 250, 150, 250, 150, 0));
    CHECK((GetWindowLongW(window, GWL_STYLE) & WS_OVERLAPPEDWINDOW) == (WS_OVERLAPPEDWINDOW & ~WS_MAXIMIZEBOX));
    CHECK(!lgtk_win_configure("", 0, 250, 150, 250, 0, 0));
    CHECK(GetWindowLongW(window, GWL_STYLE) & WS_MAXIMIZEBOX);
    CHECK(!lgtk_win_configure("", 0, 0, 0, 0, 0, 0));

    /* Another monitor: the size that Windows proposes, with the density of the message. */
    RECT proposed = {40, 40, 740, 540};
    CHECK(drain());
    SendMessageW(window, WM_DPICHANGED, MAKEWPARAM(144, 144), (LPARAM)&proposed);
    CHECK(await(1) && event.dpi == 144 && event.x > 500 && event.y > 400);
    ShowWindow(window, SW_MINIMIZE);
    CHECK(await(6));
    ShowWindow(window, SW_RESTORE);
    CHECK(await(5));
    CHECK(await(1));
    PostMessageW(window, WM_SYSCOMMAND, SC_CLOSE, 0);
    CHECK(await(4) && IsWindow(window));

    /* Waits: never early, and finer than the 15.6 ms of the usual timer. */
    CHECK(drain());
    uint64_t late[40];
    for (int i = 0; i < 40; ++i) {
        uint64_t t = lgtk_win_now();
        CHECK(!lgtk_win_next(&event, 3000000, &found));
        late[i] = found ? 0 : lgtk_win_now() - t;
        CHECK(found || late[i] >= 3000000);
    }
    qsort(late, 40, sizeof(*late), by_value);
    printf("test-win: a wait of 3 ms took %.2f ms (median), %.2f ms (p95)\n",
           (double)late[20] / 1e6, (double)late[37] / 1e6);
    CHECK(late[20] < 9000000);
    PostMessageW(window, WM_CLOSE, 0, 0);
    CHECK(!lgtk_win_next(&event, LGTK_WIN_FOREVER, &found) && found);

    /* File drops: the names, once, and only those of the last drop. */
    static const wchar_t two[] = L"C:\\a b.txt\0C:\\\u6771\U0001F30D\xD800.txt";
    static wchar_t deep[3001] = L"C:\\";
    uint8_t *names = NULL;
    size_t names_length = 0;
    CHECK(GetWindowLongW(window, GWL_EXSTYLE) & WS_EX_ACCEPTFILES);
    CHECK(drain());
    drop(window, 5, 6, TRUE, two, sizeof(two) / 2); /* On the frame: nothing. */
    drop(window, 7, 8, FALSE, two, sizeof(two) / 2);
    CHECK(await(16) && event.x == 7 && event.y == 8 && event.code);
    CHECK(!event.modifiers && !event.repeat && !event.dx && !event.dy && !event.dpi && !event.size);
    CHECK(!lgtk_win_files(event.code + 1, &names, &names_length) && !names);
    CHECK(!lgtk_win_files(event.code, &names, &names_length) && names);
    CHECK(names_length == sizeof(two) && !memcmp(names, two, sizeof(two)));
    free(names);
    CHECK(!lgtk_win_files(event.code, &names, &names_length) && !names && !names_length);
    for (int i = 3; i < 3000; ++i) deep[i] = i % 100 ? L'd' : L'\\';
    drop(window, 1, 1, FALSE, two, sizeof(two) / 2);
    drop(window, 2, 2, FALSE, deep, 3001);
    CHECK(await(16) && event.x == 1);
    CHECK(await(16) && event.x == 2);
    CHECK(!lgtk_win_files(event.code - 1, &names, &names_length) && !names);
    CHECK(!lgtk_win_files(event.code, &names, &names_length) && names_length == sizeof(deep));
    CHECK(!memcmp(names, deep, sizeof(deep)));
    free(names);
    drop(window, 3, 3, FALSE, two, sizeof(two) / 2); /* Never fetched; closing frees it. */

    /* A full ring ends the run. */
    CHECK(drain());
    for (int i = 0; i < 4097; ++i) SendMessageW(window, WM_CLOSE, 0, 0);
    CHECK(lgtk_win_next(&event, 0, &found) == ERROR_BUFFER_OVERFLOW && !found);

    /* Closed once, and a second window works. */
    CHECK(!lgtk_win_close() && !IsWindow(window));
    CHECK(lgtk_win_close() == ERROR_INVALID_WINDOW_HANDLE);
    /* Windows that are almost as high as the free part of the screen lie in it, wherever Windows starts them. */
    for (int i = 0; i < 4; ++i) {
        DPI_AWARENESS_CONTEXT context = SetThreadDpiAwarenessContext(DPI_AWARENESS_CONTEXT_PER_MONITOR_AWARE_V2);
        RECT place = {0};
        GetMonitorInfoW(MonitorFromPoint((POINT){0, 0}, MONITOR_DEFAULTTOPRIMARY), &monitor);
        int high = MulDiv((int)(monitor.rcWork.bottom - monitor.rcWork.top), 96, scale) - 50;
        CHECK(high > 0 && !lgtk_win_open(300, (uint32_t)high, "high", 4));
        window = FindWindowW(L"LeanGtkWindow", L"high");
        CHECK(window && GetWindowRect(window, &place));
        CHECK(place.top >= monitor.rcWork.top && place.bottom <= monitor.rcWork.bottom);
        CHECK(place.left >= monitor.rcWork.left && place.right <= monitor.rcWork.right);
        SetThreadDpiAwarenessContext(context);
        CHECK(!lgtk_win_close());
    }
    wakes();
    DWORD handles = 0, gdi = GetGuiResources(GetCurrentProcess(), GR_GDIOBJECTS);
    GetProcessHandleCount(GetCurrentProcess(), &handles);
    for (int i = 0; i < 20; ++i) {
        CHECK(!lgtk_win_open(80, 60, "", 0));
        CHECK(!lgtk_win_next(&event, 2000000000u, &found) && found && event.tag == 1);
        n = lgtk_win_frame_size((uint32_t)event.x, (uint32_t)event.y);
        in = realloc(in, n);
        CHECK(in != NULL);
        memset(in, i, n);
        CHECK(!lgtk_win_present((uint32_t)event.x, (uint32_t)event.y, 0, in, n));
        CHECK(!lgtk_win_close());
    }
    DWORD handles_after = 0, gdi_after = GetGuiResources(GetCurrentProcess(), GR_GDIOBJECTS);
    GetProcessHandleCount(GetCurrentProcess(), &handles_after);
    printf("test-win: handles %lu to %lu, GDI objects %lu to %lu over 20 windows\n",
           handles, handles_after, gdi, gdi_after);
    CHECK(gdi_after <= gdi + 5 && handles_after <= handles + 10);
    free(in);
    free(out);
    printf("test-win: ok, %d checks\n", checks);
    return 0;
}
