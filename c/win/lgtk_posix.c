/* Plan.md §3.4. The functions of lgtk_posix.c and lgtk_shm.c on Windows. There is no
   local display server, bus or descriptor passing, so each one refuses, and the X11 driver
   ends with that error. Only the clock and the reader of a font folder work.

   Lean's own clang compiles this file. Its sysroot has no C library or Windows headers,
   so the system calls are declared here. */
#include <lean/lean.h>
#include <stddef.h>

#define UNSUPPORTED 129 /* ENOTSUP of the Universal C Runtime */

__declspec(dllimport) int __stdcall QueryPerformanceCounter(int64_t *ticks);
__declspec(dllimport) int __stdcall QueryPerformanceFrequency(int64_t *per_second);

static lean_obj_res refuse(const char *what) {
    return lean_io_result_mk_error(
        lean_mk_io_error_unsupported_operation(UNSUPPORTED, lean_mk_string(what)));
}

LEAN_EXPORT lean_obj_res lgtk_connect(b_lean_obj_arg path) {
    (void)path;
    return refuse("local socket");
}
LEAN_EXPORT lean_obj_res lgtk_connect_display(uint32_t number) {
    (void)number;
    return refuse("local display");
}
LEAN_EXPORT lean_obj_res lgtk_pair(void) { return refuse("local pair"); }
LEAN_EXPORT lean_obj_res lgtk_close(uint32_t fd) {
    (void)fd;
    return refuse("local close");
}
LEAN_EXPORT lean_obj_res lgtk_recv(uint32_t fd, uint32_t count) {
    (void)fd; (void)count;
    return refuse("local recv");
}
LEAN_EXPORT lean_obj_res lgtk_send(uint32_t fd, b_lean_obj_arg data, size_t off) {
    (void)fd; (void)data; (void)off;
    return refuse("local send");
}
LEAN_EXPORT lean_obj_res lgtk_poll(uint32_t a, uint32_t b, uint8_t wa, uint8_t wb, uint32_t ms) {
    (void)a; (void)b; (void)wa; (void)wb; (void)ms;
    return refuse("local poll");
}
LEAN_EXPORT lean_obj_res lgtk_wait(uint32_t a, uint32_t b, uint8_t wa, uint8_t wb, uint64_t ns) {
    (void)a; (void)b; (void)wa; (void)wb; (void)ns;
    return refuse("local wait");
}
LEAN_EXPORT lean_obj_res lgtk_wait3(uint32_t a, uint32_t b, uint32_t c, uint8_t wa, uint8_t wb,
                                    uint64_t ns) {
    (void)a; (void)b; (void)c; (void)wa; (void)wb; (void)ns;
    return refuse("local wait");
}
LEAN_EXPORT lean_obj_res lgtk_euid(void) { return refuse("local user"); }

/* ---- One folder of fonts (docs/windows.md, "Fonts from a folder") ---- */

typedef void *HANDLE;
#define WINAPI __stdcall
#define IMPORT __declspec(dllimport)
IMPORT HANDLE WINAPI CreateFileW(const uint16_t *, uint32_t, uint32_t, void *, uint32_t, uint32_t, HANDLE);
IMPORT int WINAPI CloseHandle(HANDLE);
IMPORT int WINAPI ReadFile(HANDLE, void *, uint32_t, uint32_t *, void *);
IMPORT uint32_t WINAPI GetLastError(void);
IMPORT uint32_t WINAPI GetFinalPathNameByHandleW(HANDLE, uint16_t *, uint32_t, uint32_t);
IMPORT int WINAPI CompareStringOrdinal(const uint16_t *, int, const uint16_t *, int, int);
IMPORT int WINAPI MultiByteToWideChar(uint32_t, uint32_t, const char *, int, uint16_t *, int);
IMPORT int WINAPI WideCharToMultiByte(uint32_t, uint32_t, const uint16_t *, int, char *, int, const char *, int *);

/* BY_HANDLE_FILE_INFORMATION and FILE_FULL_DIR_INFO. */
typedef struct {
    uint32_t attributes, times[6], volume, size_high, size_low, links, index_high, index_low;
} file_info;
typedef struct {
    uint32_t next, index;
    int64_t times[4], end, allocated;
    uint32_t attributes, name_length, ea_size;
    uint16_t name[];
} entry_info;
_Static_assert(sizeof(file_info) == 52, "BY_HANDLE_FILE_INFORMATION");
_Static_assert(offsetof(entry_info, attributes) == 56 && offsetof(entry_info, name) == 68, "FILE_FULL_DIR_INFO");
IMPORT int WINAPI GetFileInformationByHandle(HANDLE, file_info *);
IMPORT int WINAPI GetFileInformationByHandleEx(HANDLE, int, void *, uint32_t);

enum { UTF8 = 65001, STRICT = 0x80, PATH = 4400, NAME = 255, ENTRIES = 14, LIST = 1, READ = (int)0x80000000,
       SHARE_READ = 1, SHARE_WRITE = 2, EXISTING = 3, FOLDER = 0x10, DEVICE = 0x40, LINK = 0x400,
       OPEN_FOLDER = 0x02000000, OPEN_LINK = 0x00200000 };
enum { BAD_NAME = 1113, NO_MORE = 18, NOT_A_FOLDER = 267, IS_LINK = 1920, TOO_LARGE = 223, TOO_MANY = 111,
       BAD_ARGUMENT = 87, CHANGED = 1006 }; /* Codes of Windows. */
#define NO_FILE ((HANDLE)(intptr_t)-1)

static lean_obj_res failure(const char *what, uint32_t code) {
    return lean_io_result_mk_error(lean_mk_io_error_other_error(code, lean_mk_string(what)));
}

/* While the file is open nobody can write, rename or delete it. What it is comes from the open
   file, not from the list. */
static uint32_t read_entry(const uint16_t *path, const char *id, size_t length, uint32_t *left, lean_object **out) {
    file_info f;
    uint32_t code = 0, n = 0;
    HANDLE file = CreateFileW(path, (uint32_t)READ, SHARE_READ, NULL, EXISTING, OPEN_LINK, NULL);
    if (file == NO_FILE) return GetLastError();
    if (!GetFileInformationByHandle(file, &f)) code = GetLastError();
    else if (f.attributes & (FOLDER | DEVICE | LINK) || f.links != 1) { /* Not a plain file. */ }
    else if (f.size_high || f.size_low > *left) code = TOO_LARGE;
    else {
        lean_object *bytes = lean_alloc_sarray(1, f.size_low, f.size_low);
        if (f.size_low && !ReadFile(file, lean_sarray_cptr(bytes), f.size_low, &n, NULL)) code = GetLastError();
        else if (n != f.size_low) code = CHANGED;
        if (code) lean_dec(bytes);
        else {
            *left -= n;
            lean_object *name = lean_alloc_sarray(1, length, length);
            for (size_t i = 0; i < length; ++i) lean_sarray_cptr(name)[i] = (uint8_t)id[i];
            lean_object *pair = lean_alloc_ctor(0, 2, 0);
            lean_ctor_set(pair, 0, name);
            lean_ctor_set(pair, 1, bytes);
            *out = lean_array_push(*out, pair);
        }
    }
    CloseHandle(file);
    return code;
}

/* `FontDirectory.windowsPath` made the path: \\?\ and a drive, which Windows takes literally. While the
   folder is open, neither it nor one above it can be renamed, so its path stays the same place. */
LEAN_EXPORT lean_obj_res lgtk_read_fonts(b_lean_obj_arg path, b_lean_obj_arg suffix,
                                         uint32_t count, uint32_t bytes) {
    static const char prefix[] = "\\\\?\\";
    uint16_t base[PATH + NAME + 2], real[PATH];
    uint64_t block[1024];
    const char *text = lean_string_cstr(path), *end = lean_string_cstr(suffix);
    size_t size = lean_string_size(path) - 1, m = lean_string_size(suffix) - 1;
    int good = m && size > 7 && size < 4200;
    for (size_t i = 0; good && i < size; ++i) good = text[i] && (i >= 4 || text[i] == prefix[i]);
    int n = good ? MultiByteToWideChar(UTF8, 8 /* only valid text */, text, (int)size, base, PATH) : 0;
    if (n <= 0) return failure("font directory path", BAD_ARGUMENT);
    base[n] = 0;
    HANDLE dir = CreateFileW(base, LIST, SHARE_READ | SHARE_WRITE, NULL, EXISTING, OPEN_FOLDER | OPEN_LINK, NULL);
    if (dir == NO_FILE) return failure("font directory open", GetLastError());
    file_info f;
    uint32_t code = 0, k = GetFinalPathNameByHandleW(dir, real, PATH, 0);
    if (!GetFileInformationByHandle(dir, &f)) code = GetLastError();
    else if (!(f.attributes & FOLDER)) code = NOT_A_FOLDER;
    /* A link here or above, a short name, or a drive that stands for another place. */
    else if (f.attributes & LINK || !k || k >= PATH || CompareStringOrdinal(base, n, real, (int)k, 1) != 2) code = IS_LINK;
    lean_object *out = lean_mk_empty_array();
    base[n++] = '\\';
    while (!code) {
        if (!GetFileInformationByHandleEx(dir, ENTRIES, block, sizeof(block))) {
            code = GetLastError();
            break;
        }
        for (const char *at = (const char *)block; !code;) {
            const entry_info *e = (const entry_info *)(const void *)at;
            int units = (int)(e->name_length / 2);
            const uint16_t *w = e->name;
            char id[3 * NAME];
            if (!((units == 1 && w[0] == '.') || (units == 2 && w[0] == '.' && w[1] == '.'))) {
                if (!count || units > NAME) { code = TOO_MANY; break; }
                --count;
                /* A name that is no text cannot be a font; it still ends in the suffix or not. */
                int length = WideCharToMultiByte(UTF8, 0, w, units, id, sizeof(id), NULL, NULL);
                int match = length > 0 && (size_t)length > m && !(e->attributes & (FOLDER | DEVICE | LINK));
                for (size_t i = 0; match && i < m; ++i) match = id[(size_t)length - m + i] == end[i];
                if (match && WideCharToMultiByte(UTF8, STRICT, w, units, id, sizeof(id), NULL, NULL) != length) code = BAD_NAME;
                else if (match) {
                    for (int i = 0; i < units; ++i) base[n + i] = w[i];
                    base[n + units] = 0;
                    code = read_entry(base, id, (size_t)length, &bytes, &out);
                }
            }
            if (!e->next) break;
            at += e->next;
        }
    }
    CloseHandle(dir);
    if (code == NO_MORE) return lean_io_result_mk_ok(out);
    lean_dec(out);
    return failure("bounded font directory read", code);
}

LEAN_EXPORT lean_obj_res lgtk_shm_create(uint32_t size) {
    (void)size;
    return refuse("shared segment");
}
LEAN_EXPORT lean_obj_res lgtk_shm_write(b_lean_obj_arg s, uint32_t offset, b_lean_obj_arg data) {
    (void)s; (void)offset; (void)data;
    return refuse("shared segment");
}
LEAN_EXPORT lean_obj_res lgtk_shm_send(b_lean_obj_arg s, uint32_t socket, b_lean_obj_arg packet) {
    (void)s; (void)socket; (void)packet;
    return refuse("shared segment");
}

/* Both calls always succeed since Windows XP. Whole seconds are split off first, so the
   product stays far below 2^64 for any frequency under 18 GHz. */
LEAN_EXPORT lean_obj_res lgtk_clock(void) {
    int64_t ticks, frequency;
    if (!QueryPerformanceFrequency(&frequency) || frequency <= 0 ||
        !QueryPerformanceCounter(&ticks) || ticks < 0)
        return refuse("monotonic clock");
    uint64_t f = (uint64_t)frequency, t = (uint64_t)ticks;
    return lean_io_result_mk_ok(lean_uint64_to_nat(
        t / f * UINT64_C(1000000000) + t % f * UINT64_C(1000000000) / f));
}
