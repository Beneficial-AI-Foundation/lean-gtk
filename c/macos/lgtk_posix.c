/* Plan.md §3.4. Local filesystem sockets and the same Lean ABI as Linux.
   No abstract namespace. No process-wide signal disposition changes. */
#define _DARWIN_C_SOURCE
#define LGTK_SEND_FLAGS 0
#include "../lgtk_posix_common.h"
#include <fcntl.h>
#include <sys/select.h>

LEAN_EXPORT lean_obj_res lgtk_connect(b_lean_obj_arg path) {
    struct sockaddr_un addr = { .sun_family = AF_UNIX };
    const uint8_t *name = lean_sarray_cptr(path);
    size_t len = lean_sarray_size(path);
    if (!len || len > sizeof(addr.sun_path))
        return failure("local socket path", ENAMETOOLONG);
    if (name[0] == 0) return failure("abstract socket unavailable", EAFNOSUPPORT);
    if (name[0] != '/' || name[len - 1] || memchr(name, 0, len - 1))
        return failure("local socket path", EINVAL);
    memcpy(addr.sun_path, name, len);
    addr.sun_len = (unsigned char)(offsetof(struct sockaddr_un, sun_path) + len);

    /* Darwin has no SOCK_CLOEXEC. Set it before connect or publication. */
    int fd = socket(AF_UNIX, SOCK_STREAM, 0);
    if (fd < 0) return failure("local socket", errno);
    int one = 1;
    if (fcntl(fd, F_SETFD, FD_CLOEXEC) < 0 ||
        fcntl(fd, F_SETFL, O_NONBLOCK) < 0 ||
        setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof(one)) < 0 ||
        connect(fd, (struct sockaddr *)&addr, addr.sun_len) < 0) {
        int code = errno;
        close(fd);
        return failure("local socket setup or connect", code);
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

/* lgtk_poll with nanoseconds, as on Linux. Darwin has no ppoll. select counts microseconds,
   so round up to one, wait there and let poll name what is ready. Whole milliseconds, no
   limit and descriptors that do not fit an fd_set go to poll alone. */
LEAN_EXPORT lean_obj_res lgtk_wait(uint32_t a, uint32_t b, uint8_t wa, uint8_t wb, uint64_t ns) {
    if (ns == UINT64_MAX) return lgtk_poll(a, b, wa, wb, UINT32_MAX);
    if (ns > INT32_MAX * UINT64_C(1000000)) return failure("local wait", EINVAL);
    uint64_t us = ns / 1000 + (ns % 1000 != 0);
    int two = b != UINT32_MAX;
    if (us % 1000 == 0 || a >= FD_SETSIZE || (two && b >= FD_SETSIZE))
        return lgtk_poll(a, b, wa, wb, (uint32_t)(us / 1000 + (us % 1000 != 0)));
    fd_set in, out;
    FD_ZERO(&in);
    FD_ZERO(&out);
    FD_SET((int)a, &in);
    if (wa) FD_SET((int)a, &out);
    if (two) FD_SET((int)b, &in);
    if (two && wb) FD_SET((int)b, &out);
    struct timeval t = { .tv_sec = (time_t)(us / 1000000), .tv_usec = (suseconds_t)(us % 1000000) };
    if (select((int)(two && b > a ? b : a) + 1, &in, &out, NULL, &t) < 0) {
        if (errno == EINTR) return lean_io_result_mk_ok(lean_box(0x1010));
        return failure("local wait", errno);
    }
    return lgtk_poll(a, b, wa, wb, 0);
}

/* Linux pins every file with openat2 and O_PATH. Fail closed before any
   filesystem operation on platforms without the same guarantee. */
LEAN_EXPORT lean_obj_res lgtk_read_fonts(b_lean_obj_arg path, b_lean_obj_arg suffix,
                                         uint32_t count, uint32_t bytes) {
    (void)path; (void)suffix; (void)count; (void)bytes;
    return lean_io_result_mk_error(lean_mk_io_error_unsupported_operation(
        ENOTSUP, lean_mk_string("font directory grants require Linux openat2")));
}
