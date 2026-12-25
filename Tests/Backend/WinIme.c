/* Input methods (docs/windows.md, 22.11b). c/win/lgtk_win.c, compiled into this file. Run by
   scripts/test-win.sh.

   A stand-in for IMM32 plays an input method: the test sets its text and sends the messages that
   Windows would send. With `real` the window uses the IMM32 of Windows, and the test looks whether the
   input method is on and off when it should be. It types nothing and changes no setting. */
#define INITGUID
#define UNICODE
#include <windows.h>
#include <stdio.h>
static FARPROC WINAPI find(HMODULE, LPCSTR);
#define GetProcAddress find
#include "../../c/win/lgtk_win.c"
#undef GetProcAddress

static int checks;
#define CHECK(c) do { ++checks; if (!(c)) { \
    fprintf(stderr, "win-ime: line %d: %s\n", __LINE__, #c); exit(1); } } while (0)

static HWND window;
static lgtk_win_event event;

/* ---- The stand-in. Only the window thread calls it. ---- */

static HIMC const his = (HIMC)0x1234;
static HIMC now;
static const WCHAR *unfinished = L"", *finished = L"";
static LONG units_unfinished = -1, units_finished = -1, cursor;
static int held, cancelled, completed;
static CANDIDATEFORM list;
static COMPOSITIONFORM line;

static HIMC WINAPI associate(HWND w, HIMC c) { HIMC old = now; (void)w; now = c; return old; }
static HIMC WINAPI get(HWND w) { (void)w; held += now != NULL; return now; }
static BOOL WINAPI release_(HWND w, HIMC c) { (void)w; --held; return c == his; }
static BOOL WINAPI candidate(HIMC c, LPCANDIDATEFORM f) { list = *f; return c == his; }
static BOOL WINAPI composition(HIMC c, LPCOMPOSITIONFORM f) { line = *f; return c == his; }
static LONG WINAPI string(HIMC c, DWORD which, LPVOID out, DWORD size) {
    if (c != his) return IMM_ERROR_GENERAL;
    if (which == GCS_CURSORPOS) return cursor;
    const WCHAR *text = which == GCS_COMPSTR ? unfinished : finished;
    LONG units = which == GCS_COMPSTR ? units_unfinished : units_finished;
    LONG bytes = 2 * (units < 0 ? (LONG)wcslen(text) : units);
    if (out && size >= (DWORD)bytes) memcpy(out, text, (size_t)bytes);
    return bytes;
}
/* As Windows does it, the messages come before the return. */
static BOOL WINAPI notify(HIMC c, DWORD action, DWORD how, DWORD value) {
    (void)value;
    if (c != his || action != NI_COMPOSITIONSTR) return FALSE;
    if (how == CPS_COMPLETE) { ++completed; finished = unfinished; }
    else ++cancelled;
    unfinished = L"";
    SendMessageW(window, WM_IME_COMPOSITION, 0, how == CPS_COMPLETE ? GCS_RESULTSTR : 0);
    SendMessageW(window, WM_IME_ENDCOMPOSITION, 0, 0);
    return TRUE;
}
static int real;
static FARPROC WINAPI find(HMODULE dll, LPCSTR name) {
    static const struct { const char *name; void *f; } mine[] = {
        {"ImmAssociateContext", associate}, {"ImmGetContext", get}, {"ImmReleaseContext", release_},
        {"ImmGetCompositionStringW", string}, {"ImmSetCandidateWindow", candidate},
        {"ImmSetCompositionWindow", composition}, {"ImmNotifyIME", notify}};
    if (!real) for (int i = 0; i < 7; ++i) if (!strcmp(name, mine[i].name)) return (FARPROC)mine[i].f;
    return GetProcAddress(dll, name);
}

/* ---- The checks ---- */

static int await(uint32_t tag) {
    uint64_t end = lgtk_win_now() + 2000000000u;
    for (;;) {
        uint64_t t = lgtk_win_now();
        int found = 0;
        if (t >= end || lgtk_win_next(&event, end - t, &found)) return 0;
        if (found && event.tag == tag) return 1;
    }
}

/* No text is waiting. All before was sent, not posted. */
static int silent(void) {
    int found;
    do if (lgtk_win_next(&event, 0, &found) || (found && event.tag == 19)) return 0; while (found);
    return 1;
}

static int typed(uint32_t code, int kind, const WCHAR *text, int at) {
    size_t n = wcslen(text);
    return await(19) && event.code == code && event.lines == (uint32_t)kind && event.repeat == 0 &&
        event.y == 0 && event.x == at && event.size == 2 * n && !memcmp(event.text, text, 2 * n);
}

static void message(UINT m, WPARAM a, LPARAM b) { SendMessageW(window, m, a, b); }
static void write_part(const WCHAR *text, int at) {
    unfinished = text;
    cursor = at;
    message(WM_IME_COMPOSITION, 0, GCS_COMPSTR | GCS_CURSORPOS);
}
static void finish(const WCHAR *text) {
    finished = text;
    unfinished = L"";
    message(WM_IME_COMPOSITION, 0, GCS_RESULTSTR);
}

static void played(void) {
    static WCHAR big[LGTK_WIN_TYPED + 1], back[LGTK_WIN_TYPED];
    /* Off from the start: nothing comes through. */
    CHECK(!now);
    finish(L"no");
    message(WM_CHAR, 'n', 1);
    CHECK(silent());
    /* On, with the list beside the caret. */
    CHECK(!lgtk_win_ime(7, 10, 20, 11, 40) && now == his);
    CHECK(list.dwStyle == CFS_EXCLUDE && list.ptCurrentPos.x == 10 && list.ptCurrentPos.y == 40 &&
          list.rcArea.top == 20 && line.ptCurrentPos.y == 20);
    CHECK(!lgtk_win_ime(7, -5, 30, -4, 50) && list.ptCurrentPos.x == -5);
    message(WM_IME_STARTCOMPOSITION, 0, 0);
    write_part(L"\u306B", 1);
    CHECK(typed(7, 1, L"\u306B", 1));
    write_part(L"\u306B\u307B\u3093", 2);
    CHECK(typed(7, 1, L"\u306B\u307B\u3093", 2));
    finish(L"\u65E5\u672C");
    CHECK(typed(7, 0, L"\u65E5\u672C", 0));
    message(WM_IME_ENDCOMPOSITION, 0, 0);
    CHECK(typed(7, 1, L"", 0));
    message(WM_IME_ENDCOMPOSITION, 0, 0);
    CHECK(silent());
    /* A finished part and the next one in one message, in this order. */
    finished = L"\u65E5";
    unfinished = L"h";
    cursor = 1;
    message(WM_IME_COMPOSITION, 0, GCS_RESULTSTR | GCS_COMPSTR);
    CHECK(typed(7, 0, L"\u65E5", 0) && typed(7, 1, L"h", 1));
    message(WM_IME_COMPOSITION, 0x1B, 0); /* cancelled, but the string is still there */
    CHECK(typed(7, 1, L"h", 1));
    unfinished = L"";
    message(WM_IME_COMPOSITION, 0x1B, 0);
    CHECK(typed(7, 1, L"", 0));
    /* The cursor is never behind the text. */
    write_part(L"ab", 9);
    CHECK(typed(7, 1, L"ab", 2));
    /* A click and the loss of the focus finish the text first. */
    message(WM_LBUTTONDOWN, 0, MAKELPARAM(3, 3));
    CHECK(completed == 1 && typed(7, 0, L"ab", 0) && await(11));
    message(WM_LBUTTONUP, 0, MAKELPARAM(3, 3));
    CHECK(await(12));
    write_part(L"cd", 1);
    CHECK(typed(7, 1, L"cd", 1));
    message(WM_KILLFOCUS, 0, 0);
    CHECK(completed == 2 && typed(7, 0, L"cd", 0) && await(3));
    message(WM_KILLFOCUS, 0, 0);
    CHECK(completed == 2);
    /* Another editor: the text for the last one is cancelled and gone. */
    write_part(L"old", 3);
    CHECK(typed(7, 1, L"old", 3));
    CHECK(!lgtk_win_ime(8, 0, 0, 1, 1) && cancelled == 1 && now == his && silent());
    finish(L"new");
    CHECK(typed(8, 0, L"new", 0));
    /* A secret field. */
    write_part(L"s", 1);
    CHECK(typed(8, 1, L"s", 1));
    CHECK(!lgtk_win_ime(0, 0, 0, 0, 0) && cancelled == 2 && !now);
    write_part(L"secret", 6);
    finish(L"secret");
    message(WM_CHAR, 's', 1);
    message(WM_IME_CHAR, 's', 1);
    CHECK(silent());
    /* Single units, as some panels send them. An emoji has two. */
    CHECK(!lgtk_win_ime(9, 0, 0, 1, 1));
    message(WM_CHAR, 0xE9, 1);
    CHECK(typed(9, 0, L"\u00E9", 0));
    message(WM_CHAR, 0xD83C, 1);
    CHECK(silent());
    message(WM_CHAR, 0xDF0D, 1);
    CHECK(typed(9, 0, L"\U0001F30D", 0));
    message(WM_CHAR, 0xDF0D, 1);
    message(WM_CHAR, '\r', 1);
    message(WM_CHAR, 0xD83C, 1);
    CHECK(!lgtk_win_ime(10, 0, 0, 1, 1)); /* half a character does not follow to another editor */
    message(WM_CHAR, 0xDF0D, 1);
    CHECK(silent());
    /* Long texts come in pieces, and too long ones not at all. */
    for (int i = 0; i < LGTK_WIN_TYPED; ++i) big[i] = (WCHAR)(0x4E00 + i % 20000);
    static const int sizes[] = {39, 40, 41, 80, 81, LGTK_WIN_TYPED};
    for (int i = 0; i < 6; ++i) {
        int n = sizes[i], got = 0;
        finished = big;
        units_finished = n;
        message(WM_IME_COMPOSITION, 0, GCS_RESULTSTR);
        do {
            CHECK(await(19) && event.y == got && event.size && event.code == 10 && !event.lines);
            memcpy(back + got, event.text, event.size);
            got += (int)event.size / 2;
            CHECK(event.repeat == (got < n));
        } while (event.repeat);
        CHECK(got == n && !memcmp(big, back, (size_t)n * 2) && silent());
    }
    units_finished = LGTK_WIN_TYPED + 1;
    message(WM_IME_COMPOSITION, 0, GCS_RESULTSTR);
    units_finished = -1;
    CHECK(silent() && !held);
}

static int on(void) {
    HIMC c = ImmGetContext(window);
    if (c) ImmReleaseContext(window, c);
    return c != NULL;
}

static void with_windows(void) {
    CHECK(!on());
    CHECK(!lgtk_win_ime(1, 10, 20, 11, 40) && on());
    CHECK(!lgtk_win_ime(2, 10, 20, 11, 40) && on());
    CHECK(!lgtk_win_ime(0, 0, 0, 0, 0) && !on());
    /* Ordinary keys work the same with and without it, and give no text of their own. */
    for (uint32_t editor = 0; editor < 2; ++editor) {
        CHECK(!lgtk_win_ime(editor * 3, 0, 0, 1, 1));
        PostMessageW(window, WM_KEYDOWN, 'A', 1 | 0x1E << 16);
        CHECK(await(14) && event.size == 2);
        PostMessageW(window, WM_KEYUP, 'A', 1 | 0x1E << 16 | (LPARAM)3 << 30);
        CHECK(await(15) && silent());
    }
}

int main(int argc, char **argv) {
    real = argc > 1 && !strcmp(argv[1], "real");
    now = his;
    CHECK(lgtk_win_ime(1, 0, 0, 0, 0) == ERROR_INVALID_WINDOW_HANDLE);
    CHECK(!lgtk_win_open(200, 100, "Input", 5));
    window = g.window;
    if (real) with_windows();
    else played();
    CHECK(!lgtk_win_close());
    printf("win-ime: ok, %d checks %s\n", checks, real ? "with IMM32 of Windows" : "on a stand-in");
    return 0;
}
