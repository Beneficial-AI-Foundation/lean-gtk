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

/* Darwin has no ppoll. select counts microseconds, so round up to one, wait there and let poll
   name what is ready. Whole milliseconds, no limit and descriptors that do not fit an fd_set go
   to poll alone. */
static int wait_for(struct pollfd *p, int n, uint64_t ns, uint32_t *flags) {
    if (ns != UINT64_MAX && ns > INT32_MAX * UINT64_C(1000000)) return EINVAL;
    uint64_t us = ns == UINT64_MAX ? 0 : ns / 1000 + (ns % 1000 != 0);
    int ms = ns == UINT64_MAX ? -1 : (int)(us / 1000 + (us % 1000 != 0));
    int fits = us % 1000 != 0, top = -1, got = 0;
    fd_set in, out;
    FD_ZERO(&in);
    FD_ZERO(&out);
    for (int i = 0; i < n && fits; i++) {
        if (p[i].fd < 0) continue;
        if (p[i].fd >= FD_SETSIZE) { fits = 0; break; }
        FD_SET(p[i].fd, &in);
        if (p[i].events & POLLOUT) FD_SET(p[i].fd, &out);
        if (p[i].fd > top) top = p[i].fd;
    }
    if (fits) {
        struct timeval t = { .tv_sec = (time_t)(us / 1000000), .tv_usec = (suseconds_t)(us % 1000000) };
        got = select(top + 1, &in, &out, NULL, &t);
        ms = 0;
    }
    if (got < 0 || poll(p, (nfds_t)n, ms) < 0) {
        *flags = n == 2 ? 0x1010 : 0x101010;
        return errno == EINTR ? 0 : errno;
    }
    return gather(p, n, flags);
}

/* Linux pins every file with openat2 and O_PATH. Fail closed before any
   filesystem operation on platforms without the same guarantee. */
LEAN_EXPORT lean_obj_res lgtk_read_fonts(b_lean_obj_arg path, b_lean_obj_arg suffix,
                                         uint32_t count, uint32_t bytes) {
    (void)path; (void)suffix; (void)count; (void)bytes;
    return lean_io_result_mk_error(lean_mk_io_error_unsupported_operation(
        ENOTSUP, lean_mk_string("font directory grants require Linux openat2")));
}
