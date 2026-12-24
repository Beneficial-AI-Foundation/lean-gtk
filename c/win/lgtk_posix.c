/* Plan.md §3.4. The functions of lgtk_posix.c and lgtk_shm.c on Windows. There is no
   local display server, bus or descriptor passing, so each one refuses, and the X11 driver
   ends with that error. Only the clock works.

   Lean's own clang compiles this file. Its sysroot has no C library or Windows headers,
   so the two system calls are declared here. */
#include <lean/lean.h>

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
LEAN_EXPORT lean_obj_res lgtk_euid(void) { return refuse("local user"); }
LEAN_EXPORT lean_obj_res lgtk_read_fonts(b_lean_obj_arg path, b_lean_obj_arg suffix,
                                         uint32_t count, uint32_t bytes) {
    (void)path; (void)suffix; (void)count; (void)bytes;
    return refuse("font directory");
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
