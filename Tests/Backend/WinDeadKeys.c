/* Dead keys (docs/windows.md, "Keys", 22.11a). c/win/lgtk_win.c, compiled into this file. Run by
   scripts/test-win.sh.

   Windows loads a layout only into the list of the user who is there, so without an argument a
   stand-in plays the layouts, by the documented rules of ToUnicodeEx: a dead key gives -1 and stays in
   the state of the thread, unless flag 4 is set. With `real` the same checks run on the layouts of
   Windows. They join the user's list for that second and leave it at the end; nothing is written to
   the registry. CI does this. */
#define INITGUID /* before the first of these headers */
#define UNICODE
#include <windows.h>
#include <stdio.h>
static int WINAPI to_unicode(UINT, UINT, const BYTE *, LPWSTR, int, UINT, HKL);
static HKL WINAPI layout_of(DWORD);
#define ToUnicodeEx to_unicode
#define GetKeyboardLayout layout_of
#include "../../c/win/lgtk_win.c"
#undef ToUnicodeEx
#undef GetKeyboardLayout

static int checks;
#define CHECK(c) do { ++checks; if (!(c)) { \
    fprintf(stderr, "win-dead-keys: line %d: %s\n", __LINE__, #c); exit(1); } } while (0)

static HWND window;
static lgtk_win_event event;

/* ---- The stand-in ---- */

static int real;
static struct { UINT dead; WCHAR spacing, e; } plays[] = {
    {0x28, '\'', 0xE9}, {0x29, '^', 0xEA}, {0x1A, 0xB4, 0xE9}, {0x1A, '^', 0xEA}, {0, 0, 0}};
static volatile LONG_PTR chosen = 1;
static WCHAR held; /* the dead key in the state of the thread */

static HKL WINAPI layout_of(DWORD thread) { return real ? GetKeyboardLayout(thread) : (HKL)chosen; }

static int WINAPI to_unicode(UINT key, UINT scan, const BYTE *state, LPWSTR out, int size, UINT flags,
                             HKL layout) {
    if (real) return ToUnicodeEx(key, scan, state, out, size, flags, layout);
    static const struct { UINT scan; WCHAR c; } plain[] = {
        {0x1E, 'a'}, {0x2E, 'c'}, {0x12, 'e'}, {0x2D, 'x'}, {0x39, ' '}, {1, 0x1B}, {0x0E, '\b'}, {0x28, '\''}};
    UINT dead = plays[(LONG_PTR)layout - 1].dead;
    WCHAR c = 0, before = held;
    int keeps = flags & 4;
    if (key == VK_PACKET) c = (WCHAR)scan;
    else if (dead && scan == dead) {
        if (!before) {
            if (!keeps) held = plays[(LONG_PTR)layout - 1].spacing;
            return -1;
        }
        c = before;
    } else for (size_t i = 0; i < sizeof plain / sizeof *plain; ++i) if (plain[i].scan == scan) c = plain[i].c;
    if (!c) return 0;
    if (!keeps) held = 0;
    if (!before) { out[0] = c; return 1; }
    if (c == 'e') { out[0] = plays[(LONG_PTR)layout - 1].e; return 1; }
    out[0] = before;
    if (c == ' ') return 1;
    out[1] = c;
    return 2;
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

/* Press a key by the place it has, let it go, and give what it typed. */
static const wchar_t *press(HKL layout, UINT scan, int again) {
    static wchar_t text[41];
    UINT key = MapVirtualKeyExW(scan, MAPVK_VSC_TO_VK, real ? layout : GetKeyboardLayout(0));
    LPARAM info = 1 | (LPARAM)scan << 16;
    CHECK(key);
    PostMessageW(window, WM_KEYDOWN, key, info | (LPARAM)again << 30);
    CHECK(await(14) && event.code == scan && event.virtual_key == key && event.size <= 80);
    memset(text, 0, sizeof text);
    memcpy(text, event.text, event.size);
    PostMessageW(window, WM_KEYUP, key, info | (LPARAM)3 << 30);
    CHECK(await(15));
    return text;
}
#define TYPES(scan, expected) CHECK(!wcscmp(press(layout, scan, 0), expected))
enum { A = 0x1E, C = 0x2E, E = 0x12, X = 0x2D, SPACE = 0x39, SHIFT = 0x2A, ESCAPE = 1, BACK = 0x0E };

static HKL before[64], loaded[8];
static int befores, loadeds;

static HKL use(const wchar_t *name) {
    static const wchar_t *names[] = {L"00020409", L"00000407", L"00000416", L"0000040C", L"00000409"};
    if (!real) {
        for (int i = 0; i < 5; ++i) if (!wcscmp(name, names[i])) InterlockedExchangePointer((PVOID *)&chosen, (PVOID)(LONG_PTR)(i + 1));
        return layout_of(0);
    }
    HKL layout = LoadKeyboardLayoutW(name, KLF_NOTELLSHELL);
    CHECK(layout);
    int known = 0;
    for (int i = 0; i < befores; ++i) known |= before[i] == layout;
    for (int i = 0; i < loadeds; ++i) known |= loaded[i] == layout;
    if (!known) loaded[loadeds++] = layout;
    SendMessageW(window, WM_INPUTLANGCHANGEREQUEST, 0, (LPARAM)layout);
    CHECK(GetKeyboardLayout(GetWindowThreadProcessId(window, NULL)) == layout);
    return layout;
}

/* A key that only takes the accent back sends no press. */
static void taken_back(HKL layout, UINT scan) {
    int found;
    PostMessageW(window, WM_KEYDOWN, MapVirtualKeyExW(scan, MAPVK_VSC_TO_VK, real ? layout : GetKeyboardLayout(0)), 1 | (LPARAM)scan << 16);
    SendMessageW(window, WM_NULL, 0, 0);
    do CHECK(!lgtk_win_next(&event, 0, &found) && !(found && event.tag == 14)); while (found);
}

/* `dead` is an accent alone, `spacing` what it types before a space, `e` the letter with it. */
static void accents(HKL layout, UINT dead, const wchar_t *spacing, const wchar_t *e) {
    wchar_t apart[8];
    TYPES(E, L"e");
    TYPES(dead, L"");
    TYPES(E, e);
    TYPES(E, L"e"); /* once only */
    TYPES(dead, L"");
    TYPES(SPACE, spacing);
    swprintf(apart, 8, L"%lsx", spacing);
    TYPES(dead, L"");
    TYPES(X, apart); /* no such letter: both */
    /* Held down, it stays one accent. Shift alone does not end it. */
    TYPES(dead, L"");
    CHECK(!wcscmp(press(layout, dead, 1), L""));
    TYPES(SHIFT, L"");
    TYPES(E, e);
    TYPES(dead, L"");
    taken_back(layout, BACK);
    TYPES(E, L"e");
    TYPES(dead, L"");
    taken_back(layout, ESCAPE);
    TYPES(E, L"e");
    CHECK(!wcscmp(press(layout, BACK, 0), L"\b")); /* and then these are keys again */
    /* An arrow ends it. */
    TYPES(dead, L"");
    PostMessageW(window, WM_KEYDOWN, VK_RIGHT, 1 | 0x4D << 16 | 1 << 24);
    CHECK(await(14) && !event.size);
    TYPES(E, L"e");
    /* So does the focus. */
    TYPES(dead, L"");
    SendMessageW(window, WM_KILLFOCUS, 0, 0);
    TYPES(E, L"e");
    /* Twice is two accents, and nothing is left. */
    TYPES(dead, L"");
    const wchar_t *twice = press(layout, dead, 0);
    CHECK(!wcsncmp(twice, spacing, wcslen(spacing)));
    TYPES(E, L"e");
}

/* Also after a check that failed. */
static void restore(void) {
    if (befores) ActivateKeyboardLayout(before[0], 0);
    while (loadeds) UnloadKeyboardLayout(loaded[--loadeds]);
}

int main(int argc, char **argv) {
    real = argc > 1 && !strcmp(argv[1], "real");
    if (real) {
        befores = GetKeyboardLayoutList(64, before);
        atexit(restore);
    }
    CHECK(!lgtk_win_open(200, 100, "Dead keys", 9));
    CHECK((window = FindWindowW(L"LeanGtkWindow", L"Dead keys")));
    accents(use(L"00020409"), 0x28, L"'", L"\u00E9");  /* United States-International */
    accents(use(L"00000407"), 0x29, L"^", L"\u00EA");  /* German */
    accents(use(L"00000416"), 0x1A, L"\u00B4", L"\u00E9"); /* Brazilian ABNT */
    accents(use(L"0000040C"), 0x1A, L"^", L"\u00EA");  /* French */
    HKL layout = use(L"00000407");
    /* The accent does not survive another layout. */
    TYPES(0x29, L"");
    layout = use(L"00020409");
    TYPES(E, L"e");
    /* Plain US has none. */
    layout = use(L"00000409");
    TYPES(0x28, L"'");
    TYPES(E, L"e");
    /* A character of another program is not changed. Windows keeps such a character beside the
       message, so a posted message has none; scripts/win-smoke.py sends real ones. */
    if (!real) {
        layout = use(L"00020409");
        TYPES(0x28, L"");
        PostMessageW(window, WM_KEYDOWN, VK_PACKET, 1 | (LPARAM)L'e' << 16);
        CHECK(await(14) && event.size == 2 && event.text[0] == 'e' && !event.text[1]);
        TYPES(E, L"e");
    }
    CHECK(!held && !lgtk_win_close());
    restore();
    if (real) CHECK(GetKeyboardLayoutList(0, NULL) == befores);
    printf("win-dead-keys: ok, %d checks on five %s layouts\n", checks, real ? "real" : "played");
    return 0;
}
