/* The second stage of the sandbox (docs/restricted-linux.md). One function takes the place of
   lgtk_connect_display: it gives the connection that c/lgtk_launch.c made, and only in a process
   that is sealed when it returns. There is no way to ask for the connection without the seal.
   Other systems than aarch64 Linux get a refusal. */
#define _GNU_SOURCE
#include <lean/lean.h>

#if defined(__linux__) && defined(__aarch64__)
#include "lgtk_seal.h"
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/un.h>

/* The step that failed, with its errno in *code, or NULL if every thread is sealed. */
static const char *seal(uint32_t number, int *code) {
    struct sockaddr_un want = { .sun_family = AF_UNIX }, have = { 0 };
    int n = snprintf(want.sun_path, sizeof(want.sun_path), "/tmp/.X11-unix/X%" PRIu32, number);
    socklen_t length = (socklen_t)(offsetof(struct sockaddr_un, sun_path) + (size_t)n + 1), size = sizeof(have);
    if (getpeername(LGTK_DISPLAY_FD, (struct sockaddr *)&have, &size) < 0) {
        *code = errno;
        return "sealed display: no connection from the launcher";
    }
    *code = EPERM;
    if (size != length || memcmp(&want, &have, length)) return "sealed display: another display";
    /* The first stage is there. This finds a wrong start and is no defence against a hostile one. */
    if (prctl(PR_GET_NO_NEW_PRIVS, 0, 0, 0, 0) != 1) return "sealed display: no_new_privs is not set";
    if (prctl(PR_GET_SECCOMP) != SECCOMP_MODE_FILTER) return "sealed display: no filter of the launcher";
    int fd = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0);
    if (fd >= 0 || errno != EPERM) {
        if (fd >= 0) close(fd);
        return "sealed display: the first filter permits sockets";
    }
    fd = open("/", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    if (fd >= 0 || errno != EACCES) {
        if (fd >= 0) close(fd);
        return "sealed display: Landlock permits the root folder";
    }
    long left = LGTK_FILTER(lgtk_stage2, SECCOMP_FILTER_FLAG_TSYNC);
    if (!left) return NULL;
    *code = left < 0 ? errno : EBUSY;
    return left < 0 ? "sealed display: the second filter" : "sealed display: a thread without the second filter";
}

LEAN_EXPORT lean_obj_res lgtk_seal_display(uint32_t number) {
    int code = 0;
    const char *step = seal(number, &code);
    if (step)
        return lean_io_result_mk_error(lean_mk_io_error_other_error((uint32_t)code, lean_mk_string(step)));
    return lean_io_result_mk_ok(lean_box_uint32(LGTK_DISPLAY_FD));
}
#else
LEAN_EXPORT lean_obj_res lgtk_seal_display(uint32_t number) {
    (void)number;
    return lean_io_result_mk_error(
        lean_mk_io_error_unsupported_operation(95, lean_mk_string("sealed display")));
}
#endif
