/* The clipboard part of c/win/lgtk_win.c, in a window station of its own (Tests/Backend/WinStation.c). */
#define UNICODE
#include <windows.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "lgtk_win.h"

static int checks;
#define CHECK(x) do { ++checks; if (!(x)) { \
    fprintf(stderr, "win-clipboard: line %d: %s (error %lu)\n", __LINE__, #x, GetLastError()); exit(1); } } while (0)

static uint8_t *text;
static size_t length;

static int paste(size_t most) {
    free(text);
    return lgtk_win_paste(most, &text, &length);
}

/* Bytes from another program, perhaps without a final zero. */
static void foreign(UINT format, const void *data, size_t n) {
    HGLOBAL h = GlobalAlloc(GMEM_MOVEABLE, n);
    CHECK(h && OpenClipboard(NULL));
    memcpy(GlobalLock(h), data, n);
    GlobalUnlock(h);
    EmptyClipboard();
    CHECK(SetClipboardData(format, h));
    CloseClipboard();
}

static HANDLE held, release;
static DWORD WINAPI hold(void *unused) {
    (void)unused;
    OpenClipboard(NULL);
    SetEvent(held);
    WaitForSingleObject(release, 5000);
    CloseClipboard();
    return 0;
}

int main(void) {
    static const wchar_t hello[] = L"a\r\n\U0001F30D\xD800";
    const size_t n = sizeof(hello) - 2;
    const uint8_t *units = (const uint8_t *)hello;
    const uint64_t later = UINT64_MAX;
    wchar_t name[256];
    int done = 1;

    /* This test must not run on the user's clipboard. */
    CHECK(GetUserObjectInformationW(GetProcessWindowStation(), UOI_NAME, name, sizeof(name), NULL));
    CHECK(_wcsicmp(name, L"WinSta0"));

    CHECK(lgtk_win_copy(units, n, later, &done) == ERROR_INVALID_WINDOW_HANDLE && !done);
    CHECK(paste(100) == ERROR_INVALID_WINDOW_HANDLE && !text);
    CHECK(!lgtk_win_open(100, 100, "", 0));
    CHECK(!paste(100) && !text); /* Nothing is there. */

    /* This desktop is not displayed and refuses to draw. That is no error, and the picture is right. */
    static uint8_t picture[100 * 100 * 4], back[sizeof(picture)];
    memset(picture, 0x5A, sizeof(picture));
    CHECK(!lgtk_win_present(100, 100, 0, picture, sizeof(picture)));
    CHECK(!lgtk_win_readback(100, 100, back, sizeof(back)) && !memcmp(picture, back, sizeof(back)));

    CHECK(!lgtk_win_copy(units, n, later, &done) && done);
    CHECK(!paste(100) && text && length == n && !memcmp(text, units, n));
    CHECK(OpenClipboard(NULL)); /* As another program sees it. */
    HANDLE h = GetClipboardData(CF_UNICODETEXT);
    CHECK(h && !memcmp(GlobalLock(h), hello, sizeof(hello)));
    CloseClipboard();

    /* Too late: the old text stays. */
    CHECK(!lgtk_win_copy(units, 2, lgtk_win_now() - 1, &done) && !done);
    CHECK(!paste(100) && length == n);
    /* Bounds: exactly enough, and one unit more than allowed. */
    CHECK(!paste(n) && length == n);
    CHECK(!paste(n - 2) && length == n);
    CHECK(!paste(4) && length == 6 && !memcmp(text, units, 6));
    CHECK(paste(3) == ERROR_INVALID_PARAMETER && paste(LGTK_WIN_TEXT_BYTES + 2) == ERROR_INVALID_PARAMETER);
    CHECK(lgtk_win_copy(units, 3, later, &done) == ERROR_INVALID_PARAMETER && !done);
    CHECK(lgtk_win_copy(units, LGTK_WIN_TEXT_BYTES + 2, later, &done) == ERROR_INVALID_PARAMETER);

    CHECK(!lgtk_win_copy(units, 0, later, &done) && done);
    CHECK(!paste(100) && text && !length); /* An empty text is a text. */

    /* Foreign data: no zero at the end, a zero in the middle, an odd size, no text at all. */
    foreign(CF_UNICODETEXT, L"xy", 4);
    CHECK(!paste(100) && length == 2 && text[0] == 'x'); /* Windows writes the zero over the last unit. */
    foreign(CF_UNICODETEXT, L"x\0y", 8);
    CHECK(!paste(100) && length == 2);
    foreign(CF_UNICODETEXT, "a\0b", 3);
    CHECK(!paste(100) && length >= 2 && text[0] == 'a');
    foreign(CF_DIB, "1234", 4);
    CHECK(!paste(100) && !text);

    /* Another program holds the clipboard: neither call waits long, and both work afterwards. */
    CHECK(!lgtk_win_copy(units, n, later, &done) && done);
    held = CreateEventW(NULL, FALSE, FALSE, NULL);
    release = CreateEventW(NULL, FALSE, FALSE, NULL);
    HANDLE thread = CreateThread(NULL, 0, hold, NULL, 0, NULL);
    WaitForSingleObject(held, 5000);
    uint64_t from = lgtk_win_now();
    CHECK(!lgtk_win_copy(units, 2, later, &done) && !done);
    CHECK(!paste(100) && !text);
    CHECK(lgtk_win_now() - from < 2000000000u);
    SetEvent(release);
    WaitForSingleObject(thread, 5000);
    CHECK(!paste(100) && length == n);

    /* The largest text. */
    uint8_t *big = malloc(LGTK_WIN_TEXT_BYTES);
    CHECK(big);
    memset(big, 'z', LGTK_WIN_TEXT_BYTES);
    CHECK(!lgtk_win_copy(big, LGTK_WIN_TEXT_BYTES, later, &done) && done);
    CHECK(!paste(LGTK_WIN_TEXT_BYTES) && length == LGTK_WIN_TEXT_BYTES && !memcmp(text, big, length));
    CHECK(!lgtk_win_close());
    printf("win-clipboard: ok, %d checks\n", checks);
    return 0;
}
