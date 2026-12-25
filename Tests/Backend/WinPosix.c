/* Plan.md §3.4. c/win/lgtk_posix.c: every call refuses with an IO error, the font reader because of
   the path (`Tests/Font/Directory.lean` has the rest), and the clock runs forwards at the right speed. Run by scripts/test-win-posix.sh. Lean's own clang compiles
   this file and has no C library headers, so what it needs is declared here. */
#include <lean/lean.h>

int printf(const char *format, ...);
__declspec(dllimport) void __stdcall Sleep(unsigned long ms);
extern void lean_initialize_runtime_module(void);

extern lean_obj_res lgtk_connect(b_lean_obj_arg);
extern lean_obj_res lgtk_pair(void);
extern lean_obj_res lgtk_close(uint32_t);
extern lean_obj_res lgtk_recv(uint32_t, uint32_t);
extern lean_obj_res lgtk_send(uint32_t, b_lean_obj_arg, size_t);
extern lean_obj_res lgtk_poll(uint32_t, uint32_t, uint8_t, uint8_t, uint32_t);
extern lean_obj_res lgtk_wait(uint32_t, uint32_t, uint8_t, uint8_t, uint64_t);
extern lean_obj_res lgtk_euid(void);
extern lean_obj_res lgtk_read_fonts(b_lean_obj_arg, b_lean_obj_arg, uint32_t, uint32_t);
extern lean_obj_res lgtk_shm_create(uint32_t);
extern lean_obj_res lgtk_shm_write(b_lean_obj_arg, uint32_t, b_lean_obj_arg);
extern lean_obj_res lgtk_shm_send(b_lean_obj_arg, uint32_t, b_lean_obj_arg);
extern lean_obj_res lgtk_clock(void);

static int failures;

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

int main(void) {
    lean_initialize_runtime_module();
    lean_object *bytes = lean_alloc_sarray(1, 0, 0), *text = lean_mk_string("C:/");
    refuses("lgtk_connect", lgtk_connect(bytes));
    refuses("lgtk_pair", lgtk_pair());
    refuses("lgtk_close", lgtk_close(0));
    refuses("lgtk_recv", lgtk_recv(0, 1));
    refuses("lgtk_send", lgtk_send(0, bytes, 0));
    refuses("lgtk_poll", lgtk_poll(0, 0, 0, 0, 0));
    refuses("lgtk_wait", lgtk_wait(0, 0, 0, 0, 0));
    refuses("lgtk_euid", lgtk_euid());
    refuses("lgtk_read_fonts", lgtk_read_fonts(text, text, 1, 1));
    refuses("lgtk_shm_create", lgtk_shm_create(1));
    refuses("lgtk_shm_write", lgtk_shm_write(bytes, 0, bytes));
    refuses("lgtk_shm_send", lgtk_shm_send(bytes, 0, bytes));
    lean_dec(bytes);
    lean_dec(text);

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
    if (!failures) printf("windows transport: 12 refusals, the clock is monotonic\n");
    return failures != 0;
}
