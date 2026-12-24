/* The file dialogs of c/win/lgtk_win.c, the real ones of Windows (Plan.md §4.11 C-1, C-3; docs/windows.md).
   They appear for a moment on the desktop, because Windows does not show them on a private one. Messages
   fill in the name and press the button; the pointer and the keyboard are not used. The files are in a
   new folder in the temporary directory, which the test removes. */
#define UNICODE
#define _CRT_SECURE_NO_WARNINGS
#include <windows.h>
#include <stdio.h>
#include <stdlib.h>
#include <wchar.h>
#include "lgtk_win.h"

static int checks;
#define CHECK(x) do { ++checks; if (!(x)) { \
    fprintf(stderr, "win-dialog: line %d: %s (error %lu)\n", __LINE__, #x, GetLastError()); exit(1); } } while (0)

enum { OPEN, SAVE, FOLDER };
static const char title[] = "lgtk test \xC3\xA9";
static const wchar_t wide_title[] = L"lgtk test \u00E9";
static uint32_t serial;
static lgtk_win_event event;
static wchar_t folder[MAX_PATH], file[MAX_PATH + 20], fresh[MAX_PATH + 20];

static BOOL CALLBACK editor(HWND window, LPARAM out) {
    wchar_t class[16];
    int id = GetDlgCtrlID(window);
    if ((id != 1148 && id != 1001 && id != 1152) || !GetClassNameW(window, class, 16) || _wcsicmp(class, L"Edit"))
        return TRUE;
    *(HWND *)out = window;
    return FALSE;
}

/* The dialog, once it is shown and has its field. */
static HWND shown(void) {
    HWND window, field = NULL;
    uint64_t end = lgtk_win_now() + 15000000000u;
    do {
        Sleep(10);
        window = FindWindowW(L"#32770", wide_title);
        if (window && IsWindowVisible(window)) EnumChildWindows(window, editor, (LPARAM)&field);
    } while (!field && lgtk_win_now() < end);
    CHECK(field);
    Sleep(200); /* It fills its list and may set the field once more. */
    return window;
}

static HWND start(uint32_t mode) {
    CHECK(!lgtk_win_dialog(++serial, mode, title, sizeof(title) - 1, UINT64_MAX));
    return shown();
}

static void press(HWND window, const wchar_t *name) {
    HWND field = NULL;
    EnumChildWindows(window, editor, (LPARAM)&field);
    SendMessageW(field, WM_SETTEXT, 0, (LPARAM)name);
    PostMessageW(window, WM_COMMAND, IDOK, (LPARAM)GetDlgItem(window, IDOK));
}

static int outcome(void) {
    uint64_t end = lgtk_win_now() + 15000000000u;
    int found = 1;
    do CHECK(!lgtk_win_next(&event, 1000000000u, &found)); while ((!found || event.tag != 17) && lgtk_win_now() < end);
    CHECK(found && event.tag == 17 && event.code == serial && !event.y && !event.size);
    return event.x;
}

static int chosen(const wchar_t *path) {
    uint8_t *out;
    size_t length;
    CHECK(!lgtk_win_chosen(&out, &length));
    int same = path ? out && length == wcslen(path) * 2 && !memcmp(out, path, length) : !out && !length;
    if (out && !same) fprintf(stderr, "win-dialog: got %.*ls\n", (int)(length / 2), (wchar_t *)out);
    free(out);
    return same;
}

int main(void) {
    wchar_t temporary[MAX_PATH];
    CHECK(GetTempPathW(MAX_PATH, temporary) && GetLongPathNameW(temporary, temporary, MAX_PATH));
    swprintf(folder, MAX_PATH, L"%lslgtk-dialog-%lu", temporary, GetCurrentProcessId());
    swprintf(file, MAX_PATH + 20, L"%ls\\a \u6771%%#.txt", folder);
    swprintf(fresh, MAX_PATH + 20, L"%ls\\new.txt", folder);
    CHECK(CreateDirectoryW(folder, NULL));
    HANDLE h = CreateFileW(file, GENERIC_WRITE, 0, NULL, CREATE_NEW, 0, NULL);
    CHECK(h != INVALID_HANDLE_VALUE);
    CloseHandle(h);

    CHECK(lgtk_win_dialog(1, OPEN, "", 0, UINT64_MAX) == ERROR_INVALID_WINDOW_HANDLE);
    CHECK(!lgtk_win_open(320, 200, "own", 3));
    HWND own = FindWindowW(L"LeanGtkWindow", L"own");
    CHECK(lgtk_win_dialog(0, OPEN, "", 0, UINT64_MAX) == ERROR_INVALID_PARAMETER);
    CHECK(lgtk_win_dialog(1, 3, "", 0, UINT64_MAX) == ERROR_INVALID_PARAMETER);
    CHECK(lgtk_win_dialog(1, OPEN, "\xFF", 1, UINT64_MAX) && chosen(NULL));

    /* Too late: nothing appears. */
    CHECK(!lgtk_win_dialog(++serial, OPEN, title, sizeof(title) - 1, lgtk_win_now() - 1));
    CHECK(outcome() == 3 && chosen(NULL) && IsWindowEnabled(own));

    /* Open. Meanwhile the window draws but takes no input, and there is no second dialog. */
    HWND dialog = start(OPEN);
    static uint8_t picture[64 * 64 * 4], back[sizeof(picture)];
    memset(picture, 0x5A, sizeof(picture));
    CHECK(!IsWindowEnabled(own) && GetWindow(dialog, GW_OWNER) == own);
    CHECK(!lgtk_win_present(64, 64, 0, picture, sizeof(picture)));
    CHECK(!lgtk_win_readback(64, 64, back, sizeof(back)) && !memcmp(picture, back, sizeof(back)));
    CHECK(lgtk_win_dialog(99, OPEN, "", 0, UINT64_MAX) == ERROR_BUSY);
    press(dialog, file);
    CHECK(outcome() == 1 && chosen(file) && chosen(NULL) && IsWindowEnabled(own));

    /* Cancelled. */
    PostMessageW(start(OPEN), WM_COMMAND, IDCANCEL, 0);
    CHECK(outcome() == 2 && chosen(NULL) && IsWindowEnabled(own));

    /* The first press may only go into the folder. */
    dialog = start(FOLDER);
    press(dialog, folder);
    for (int i = 0; i < 100 && IsWindowVisible(dialog); ++i) Sleep(10);
    if (IsWindowVisible(dialog)) PostMessageW(dialog, WM_COMMAND, IDOK, (LPARAM)GetDlgItem(dialog, IDOK));
    CHECK(outcome() == 1 && chosen(folder));

    /* A new name. The dialog makes no file. */
    press(start(SAVE), fresh);
    CHECK(outcome() == 1 && chosen(fresh) && GetFileAttributesW(fresh) == INVALID_FILE_ATTRIBUTES);

    /* The window goes while a dialog is open, and while that asks whether to replace a file. */
    start(OPEN);
    uint64_t from = lgtk_win_now();
    CHECK(!lgtk_win_close() && lgtk_win_now() - from < 3000000000u);
    CHECK(!FindWindowW(L"#32770", wide_title));
    CHECK(!lgtk_win_open(320, 200, "own", 3));
    dialog = start(SAVE);
    press(dialog, file);
    for (int i = 0; i < 500 && IsWindowEnabled(dialog); ++i) Sleep(10);
    CHECK(!IsWindowEnabled(dialog));
    Sleep(300);
    from = lgtk_win_now();
    CHECK(!lgtk_win_close());
    uint64_t took = lgtk_win_now() - from;
    printf("win-dialog: closing over the question took %llu ms\n", (unsigned long long)took / 1000000);
    CHECK(took < 3000000000u && !FindWindowW(L"#32770", wide_title));

    CHECK(DeleteFileW(file) && RemoveDirectoryW(folder));
    printf("win-dialog: ok, %d checks\n", checks);
    return 0;
}
