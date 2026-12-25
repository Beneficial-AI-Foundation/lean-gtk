/* Run a program in a window station and desktop of its own (Plan.md §4.11 C-1; docs/windows.md).

   Every window station has its own clipboard, and its windows are not on the user's screen. So a
   clipboard test here neither reads nor changes what the user has copied. The program and what it
   starts live in the station. Do not run two at a time. A real key or mouse event cannot get there; posted messages can. */
#include <windows.h>
#include <stdio.h>
#include <wchar.h>

static int fail(const char *what) {
    fprintf(stderr, "win-station: %s (error %lu)\n", what, GetLastError());
    return 125;
}

int wmain(int argc, wchar_t **argv) {
    static wchar_t line[32768], desktop[600];
    wchar_t name[512];
    size_t used = 0;
    if (argc < 2) return fail("a program is needed");
    for (int i = 1; i < argc; ++i) { /* Arguments of the tests contain neither quotes nor a final \. */
        int n = swprintf(line + used, 32768 - used, L"%ls\"%ls\"", i > 1 ? L" " : L"", argv[i]);
        if (n < 0 || wcschr(argv[i], L'"')) return fail("arguments");
        used += (size_t)n;
    }
    HWINSTA own = GetProcessWindowStation(), station = CreateWindowStationW(NULL, 0, GENERIC_ALL, NULL);
    if (!station || !SetProcessWindowStation(station)) return fail("window station");
    HDESK desk = CreateDesktopW(L"lgtk", NULL, NULL, 0, GENERIC_ALL, NULL);
    if (!desk || !GetUserObjectInformationW(station, UOI_NAME, name, sizeof(name), NULL)) return fail("desktop");
    /* Windows names the station after the logon session, so it may be the one of the last run, with
       that run's text. Never empty the clipboard of the user's station. */
    if (!_wcsicmp(name, L"WinSta0")) return fail("this is the user's window station");
    if (!SetThreadDesktop(desk) || !OpenClipboard(NULL) || !EmptyClipboard() || !CloseClipboard())
        return fail("emptying the private clipboard");
    SetProcessWindowStation(own);
    swprintf(desktop, 600, L"%ls\\lgtk", name);
    SetHandleInformation(station, HANDLE_FLAG_INHERIT, 0);
    /* The job ends whatever the program left behind. */
    HANDLE job = CreateJobObjectW(NULL, NULL);
    JOBOBJECT_EXTENDED_LIMIT_INFORMATION limit = {0};
    limit.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE;
    if (!job || !SetInformationJobObject(job, JobObjectExtendedLimitInformation, &limit, sizeof(limit)))
        return fail("job");
    STARTUPINFOW start = {.cb = sizeof(start), .lpDesktop = desktop, .dwFlags = STARTF_USESTDHANDLES,
                          .hStdInput = GetStdHandle(STD_INPUT_HANDLE),
                          .hStdOutput = GetStdHandle(STD_OUTPUT_HANDLE),
                          .hStdError = GetStdHandle(STD_ERROR_HANDLE)};
    PROCESS_INFORMATION child;
    DWORD code = 125;
    if (!CreateProcessW(NULL, line, NULL, NULL, TRUE, CREATE_SUSPENDED, NULL, NULL, &start, &child))
        return fail("start");
    if (!AssignProcessToJobObject(job, child.hProcess)) {
        TerminateProcess(child.hProcess, 125);
        return fail("job of the program");
    }
    ResumeThread(child.hThread);
    WaitForSingleObject(child.hProcess, INFINITE);
    GetExitCodeProcess(child.hProcess, &code);
    return (int)code;
}
