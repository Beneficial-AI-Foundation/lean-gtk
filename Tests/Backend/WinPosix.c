/* Plan.md §3.4. c/win/lgtk_posix.c: every call refuses with an IO error, the reader of a font folder
   reads a real one (`Tests/Font/Directory.lean` has the links and the busy file), and the clock runs forwards at the right speed. Run by scripts/test-win-posix.sh. Lean's own clang compiles
   this file and has no C library headers, so what it needs is declared here. */
#include <lean/lean.h>

int printf(const char *format, ...);
__declspec(dllimport) void __stdcall Sleep(unsigned long ms);
extern void lean_initialize_runtime_module(void);

extern lean_obj_res lgtk_connect(b_lean_obj_arg);
extern lean_obj_res lgtk_connect_display(uint32_t);
extern lean_obj_res lgtk_pair(void);
extern lean_obj_res lgtk_close(uint32_t);
extern lean_obj_res lgtk_recv(uint32_t, uint32_t);
extern lean_obj_res lgtk_send(uint32_t, b_lean_obj_arg, size_t);
extern lean_obj_res lgtk_poll(uint32_t, uint32_t, uint8_t, uint8_t, uint32_t);
extern lean_obj_res lgtk_wait(uint32_t, uint32_t, uint8_t, uint8_t, uint64_t);
extern lean_obj_res lgtk_wait3(uint32_t, uint32_t, uint32_t, uint8_t, uint8_t, uint64_t);
extern lean_obj_res lgtk_euid(void);
extern lean_obj_res lgtk_read_fonts(b_lean_obj_arg, b_lean_obj_arg, uint32_t, uint32_t);
extern lean_obj_res lgtk_shm_create(uint32_t);
extern lean_obj_res lgtk_shm_write(b_lean_obj_arg, uint32_t, b_lean_obj_arg);
extern lean_obj_res lgtk_shm_send(b_lean_obj_arg, uint32_t, b_lean_obj_arg);
extern lean_obj_res lgtk_clock(void);

typedef void *HANDLE;
#define IMPORT __declspec(dllimport)
IMPORT uint32_t __stdcall GetTempPathW(uint32_t, uint16_t *);
IMPORT uint32_t __stdcall GetLongPathNameW(const uint16_t *, uint16_t *, uint32_t);
IMPORT uint32_t __stdcall GetCurrentProcessId(void);
IMPORT int __stdcall CreateDirectoryW(const uint16_t *, void *);
IMPORT int __stdcall RemoveDirectoryW(const uint16_t *);
IMPORT int __stdcall DeleteFileW(const uint16_t *);
IMPORT int __stdcall CreateHardLinkW(const uint16_t *, const uint16_t *, void *);
IMPORT HANDLE __stdcall CreateFileW(const uint16_t *, uint32_t, uint32_t, void *, uint32_t, uint32_t, HANDLE);
IMPORT int __stdcall WriteFile(HANDLE, const void *, uint32_t, uint32_t *, void *);
IMPORT int __stdcall CloseHandle(HANDLE);
IMPORT int __stdcall WideCharToMultiByte(uint32_t, uint32_t, const uint16_t *, int, char *, int, const char *, int *);

static int failures;
#define CHECK(c) do { if (!(c)) { printf("line %d: %s\n", __LINE__, #c); failures++; } } while (0)

static void refuses(const char *name, lean_obj_res r) {
    if (!lean_io_result_is_error(r)) {
        printf("%s did not refuse\n", name);
        failures++;
    }
    lean_dec(r);
}

static uint64_t now(void) {
    lean_obj_res r = lgtk_clock();
    if (!lean_io_result_is_ok(r)) {
        printf("the clock refused\n");
        failures++;
        lean_dec(r);
        return 0;
    }
    uint64_t ns = lean_uint64_of_nat(lean_io_result_get_value(r));
    lean_dec(r);
    return ns;
}

/* ---- A font folder ---- */

static uint16_t folder[700], place[1100];
static int folder_length;

static const uint16_t *in_folder(const char *name) {
    int n = folder_length;
    for (int i = 0; i < n; i++) place[i] = folder[i];
    place[n++] = '\\';
    do place[n++] = (uint8_t)*name; while (*name++);
    return place;
}

static int put(const char *name, const char *bytes, uint32_t size) {
    uint32_t written = 0;
    HANDLE file = CreateFileW(in_folder(name), 0x40000000, 0, NULL, 1, 0, NULL);
    int good = file != (HANDLE)(intptr_t)-1 && (!size || WriteFile(file, bytes, size, &written, NULL)) && written == size;
    return CloseHandle(file) && good;
}

/* How many fonts, or -1 for an error. A file that is not empty holds its own name. */
static int fonts(const char *path, size_t length, const char *suffix, uint32_t count, uint32_t bytes) {
    lean_object *p = lean_alloc_string(length + 1, length + 1, length), *s = lean_mk_string(suffix);
    for (size_t i = 0; i < length; i++) ((char *)lean_string_cstr(p))[i] = path[i];
    ((char *)lean_string_cstr(p))[length] = 0;
    lean_object *r = lgtk_read_fonts(p, s, count, bytes);
    int found = -1;
    if (lean_io_result_is_ok(r)) {
        lean_object *all = lean_io_result_get_value(r);
        found = (int)lean_array_size(all);
        for (size_t i = 0; i < lean_array_size(all); i++) {
            lean_object *id = lean_ctor_get(lean_array_get_core(all, i), 0), *data = lean_ctor_get(lean_array_get_core(all, i), 1);
            size_t n = lean_sarray_size(data);
            CHECK(!n || n == lean_sarray_size(id));
            for (size_t j = 0; n == lean_sarray_size(id) && j < n; j++) CHECK(lean_sarray_cptr(data)[j] == lean_sarray_cptr(id)[j]);
        }
    }
    lean_dec(r);
    lean_dec(p);
    lean_dec(s);
    return found;
}

static void font_folder(void) {
    static const char tail[] = "lgtk-fonts-", *const files[] = {"one.ttf", "b.ttf", "empty.ttf", "note.txt", ".ttf"};
    static const uint32_t sizes[] = {7, 5, 0, 8, 4};
    uint16_t temporary[300];
    char path[2100], many[120];
    CHECK(GetTempPathW(300, temporary) && GetLongPathNameW(temporary, temporary, 300));
    folder[0] = folder[1] = folder[3] = '\\';
    folder[2] = '?';
    int n = 4;
    for (int i = 0; temporary[i]; i++) folder[n++] = temporary[i];
    for (int i = 0; tail[i]; i++) folder[n++] = (uint8_t)tail[i];
    for (uint32_t id = GetCurrentProcessId(); id; id /= 10) folder[n++] = (uint16_t)('0' + id % 10);
    folder[folder_length = n] = 0;
    int size = WideCharToMultiByte(65001, 0, folder, n, path, sizeof(path) - 40, NULL, NULL);
    CHECK(size > 0 && CreateDirectoryW(folder, NULL));
    if (failures) return;
    size_t m = (size_t)size;
    CHECK(fonts(path, m, ".ttf", 0, 0) == 0);
    for (int i = 0; i < 5; i++) CHECK(put(files[i], files[i], sizes[i]));
    CHECK(fonts(path, m, ".ttf", 5, 12) == 3); /* both limits are exact */
    CHECK(fonts(path, m, ".ttf", 4, 12) == -1 && fonts(path, m, ".ttf", 5, 11) == -1);
    CHECK(fonts(path, m, ".otf", 5, 0) == 0);
    uint16_t hard[1100];
    in_folder("hard.ttf");
    for (int i = 0; i < 1100; i++) hard[i] = place[i];
    CHECK(CreateHardLinkW(hard, in_folder("note.txt"), NULL) && CreateDirectoryW(in_folder("dir.ttf"), NULL));
    CHECK(fonts(path, m, ".ttf", 7, 12) == 3);
    /* More names than one answer of Windows holds. */
    for (int i = 0; i < 100; i++) many[i] = 'x';
    for (int i = 4; i < 9; i++) many[96 + i] = ".ttf"[i - 4];
    for (int i = 0; i < 90; i++) {
        many[0] = (char)('0' + i / 10);
        many[1] = (char)('0' + i % 10);
        CHECK(put(many, many, 104));
    }
    CHECK(fonts(path, m, ".ttf", 97, 12 + 90 * 104) == 93 && fonts(path, m, ".ttf", 96, 1 << 20) == -1);
    CHECK(fonts(path, m, ".ttf", 97, 11 + 90 * 104) == -1);
    /* The path: literal, a folder, there, without NUL, valid text, and not too long. */
    CHECK(fonts(path + 4, m - 4, ".ttf", 200, 1 << 20) == -1 && fonts(path, 0, ".ttf", 1, 1) == -1);
    CHECK(fonts(path, m, "", 200, 1 << 20) == -1 && fonts(path, m - 1, ".ttf", 200, 1 << 20) == -1);
    for (int i = 0; i < 9; i++) path[size + i] = "\\one.ttf"[i];
    CHECK(fonts(path, m + 8, ".ttf", 200, 1 << 20) == -1);
    path[size] = 0;
    CHECK(fonts(path, m + 1, ".ttf", 200, 1 << 20) == -1);
    path[size - 1] = (char)0xFF;
    CHECK(fonts(path, m, ".ttf", 200, 1 << 20) == -1);
    static char endless[4300] = "\\\\?\\C:\\";
    for (int i = 7; i < 4300; i++) endless[i] = 'a';
    CHECK(fonts(endless, 4199, ".ttf", 1, 1) == -1 && fonts(endless, 4299, ".ttf", 1, 1) == -1);

    for (int i = 0; i < 90; i++) {
        many[0] = (char)('0' + i / 10);
        many[1] = (char)('0' + i % 10);
        CHECK(DeleteFileW(in_folder(many)));
    }
    for (int i = 0; i < 5; i++) CHECK(DeleteFileW(in_folder(files[i])));
    CHECK(DeleteFileW(in_folder("hard.ttf")) && RemoveDirectoryW(in_folder("dir.ttf")) && RemoveDirectoryW(folder));
}

int main(void) {
    lean_initialize_runtime_module();
    lean_object *bytes = lean_alloc_sarray(1, 0, 0), *text = lean_mk_string("C:/");
    refuses("lgtk_connect", lgtk_connect(bytes));
    refuses("lgtk_connect_display", lgtk_connect_display(0));
    refuses("lgtk_pair", lgtk_pair());
    refuses("lgtk_close", lgtk_close(0));
    refuses("lgtk_recv", lgtk_recv(0, 1));
    refuses("lgtk_send", lgtk_send(0, bytes, 0));
    refuses("lgtk_poll", lgtk_poll(0, 0, 0, 0, 0));
    refuses("lgtk_wait", lgtk_wait(0, 0, 0, 0, 0));
    refuses("lgtk_wait3", lgtk_wait3(0, 0, 0, 0, 0, 0));
    refuses("lgtk_euid", lgtk_euid());
    refuses("lgtk_read_fonts", lgtk_read_fonts(text, text, 1, 1));
    refuses("lgtk_shm_create", lgtk_shm_create(1));
    refuses("lgtk_shm_write", lgtk_shm_write(bytes, 0, bytes));
    refuses("lgtk_shm_send", lgtk_shm_send(bytes, 0, bytes));
    lean_dec(bytes);
    lean_dec(text);
    font_folder();

    uint64_t start = now(), last = start;
    for (int i = 0; i < 100000; i++) {
        uint64_t next = now();
        if (next < last) {
            printf("the clock ran backwards\n");
            failures++;
            break;
        }
        last = next;
    }
    /* Sleep may end one timer tick (15.6 ms) early and any time late. */
    start = now();
    Sleep(200);
    uint64_t slept = now() - start;
    if (slept < UINT64_C(180000000) || slept > UINT64_C(5000000000)) {
        printf("200 ms measured as %llu ns\n", (unsigned long long)slept);
        failures++;
    }
    if (!failures) printf("windows transport: 12 refusals, a font folder, the clock is monotonic\n");
    return failures != 0;
}
