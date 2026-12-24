/* The settings for the look of programs (docs/windows.md, 22.9c). The shim is compiled into this
   file with stand-ins for the functions that read the settings, so that the test can change them
   without a change to the user's. The window is on a private window station. */
#define INITGUID /* As in the shim, which comes too late for it. */
#include <windows.h>

static LSTATUS fake_number(HKEY, LPCWSTR, LPCWSTR, DWORD, LPDWORD, PVOID, LPDWORD);
static BOOL fake_parameters(UINT, UINT, PVOID, UINT);
static DWORD fake_color(int);
#define RegGetValueW fake_number
#define SystemParametersInfoW fake_parameters
#define GetSysColor fake_color
#include "../../c/win/lgtk_win.c"
#undef RegGetValueW
#undef SystemParametersInfoW
#undef GetSysColor
#include <stdio.h>

/* What the stand-ins say. The window thread reads them only while this thread waits for it. */
static DWORD light_apps = 1, text_size = 0, high = 0, window_color = 0xFFFFFF, text_color = 0;
static BOOL animations = TRUE, present_keys = TRUE;
static int checks, failures;

static LSTATUS fake_number(HKEY root, LPCWSTR key, LPCWSTR name, DWORD flags, LPDWORD type, PVOID out,
                           LPDWORD size) {
    DWORD real;
    /* The names must be ones that Windows can look up; a missing value is fine. */
    LSTATUS s = RegGetValueW(root, key, name, flags, type, &real, size);
    if (s && s != ERROR_FILE_NOT_FOUND) return s;
    if (!present_keys) return ERROR_FILE_NOT_FOUND;
    *(DWORD *)out = wcscmp(name, L"AppsUseLightTheme") ? text_size : light_apps;
    return 0;
}

static BOOL fake_parameters(UINT what, UINT n, PVOID out, UINT flags) {
    if (!SystemParametersInfoW(what, n, out, flags)) return FALSE;
    if (what == SPI_GETHIGHCONTRAST) ((HIGHCONTRASTW *)out)->dwFlags = high;
    if (what == SPI_GETCLIENTAREAANIMATION) *(BOOL *)out = animations;
    return TRUE;
}

static DWORD fake_color(int which) { return which == COLOR_WINDOW ? window_color : text_color; }

static void expect(const char *name, int ok) {
    checks++;
    if (!ok) {
        printf("win-appearance: %s\n", name);
        failures++;
    }
}

/* The number of looks among the waiting records; the last one goes to *e. */
static int looks(lgtk_win_event *e) {
    lgtk_win_event next;
    int found = 1, n = 0;
    while (!lgtk_win_next(&next, 0, &found) && found)
        if (next.tag == 18) *e = next, n++;
    return n;
}

static void changed(const char *name, UINT message, uint32_t code, uint32_t lines) {
    lgtk_win_event e = {0}, wanted = {.tag = 18, .code = code, .lines = lines};
    SendMessageW(g.window, message, 0, 0);
    expect(name, looks(&e) == 1 && !memcmp(&e, &wanted, sizeof(e)));
    SendMessageW(g.window, message, 0, 0);
    expect("nothing new, no record", looks(&e) == 0);
}

int main(void) {
    HWINSTA station = CreateWindowStationW(NULL, 0, GENERIC_ALL, NULL);
    if (!station || !SetProcessWindowStation(station)) return 1;
    HDESK desktop = CreateDesktopW(L"look", NULL, NULL, 0, GENERIC_ALL, NULL);
    if (!desktop || !SetThreadDesktop(desktop)) return 1;
    lgtk_win_event e, plain = {.tag = 18};
    expect("without a window", lgtk_win_appearance(&e) != 0);
    expect("open", !lgtk_win_open(100, 80, "look", 4));
    /* Nobody has asked yet. */
    light_apps = 0;
    SendMessageW(g.window, WM_SETTINGCHANGE, 0, 0);
    expect("no record before the question", looks(&e) == 0);
    light_apps = 1;
    expect("ask", !lgtk_win_appearance(&e) && !memcmp(&e, &plain, sizeof(e)));
    expect("the answer is no record", looks(&e) == 0);
    light_apps = 0;
    changed("dark", WM_SETTINGCHANGE, 1, 0);
    text_size = 150;
    changed("text size", WM_SETTINGCHANGE, 1, 150);
    animations = FALSE;
    changed("no animations", WM_SETTINGCHANGE, 5, 150);
    high = HCF_HIGHCONTRASTON;
    changed("a light contrast theme", WM_THEMECHANGED, 7, 150);
    window_color = 0, text_color = 0xFFFFFF;
    changed("a dark contrast theme", WM_SYSCOLORCHANGE, 15, 150);
    high = 0, window_color = 0xFFFFFF, text_color = 0, light_apps = 1, animations = TRUE;
    changed("back, seen with the focus", WM_SETFOCUS, 0, 150);
    present_keys = FALSE;
    changed("missing values", WM_SETTINGCHANGE, 0, 0);
    present_keys = TRUE;
    /* Changes that follow each other are one record. */
    for (text_size = 100; text_size < 200; ++text_size) SendMessageW(g.window, WM_SETTINGCHANGE, 0, 0);
    expect("many changes, the last one counts", looks(&e) == 1 && e.lines == 199);
    text_size = 0xFFFFFFFF;
    changed("any number is passed on", WM_SETTINGCHANGE, 0, 0xFFFFFFFF);
    expect("close", !lgtk_win_close());
    /* A new window starts anew. */
    expect("open again", !lgtk_win_open(100, 80, "look", 4));
    text_size = 100;
    SendMessageW(g.window, WM_SETTINGCHANGE, 0, 0);
    expect("no record in the new window", looks(&e) == 0);
    expect("close again", !lgtk_win_close());
    if (failures) return 1;
    printf("win-appearance: ok, %d checks\n", checks);
    return 0;
}
