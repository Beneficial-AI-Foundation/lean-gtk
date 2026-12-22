/* Plan.md §3.4. Local Linux transport only. The Lean driver owns the fd,
   serializes its use, chooses the path and parses all protocol bytes. */
#define _GNU_SOURCE
#include <lean/lean.h>
#include <errno.h>
#include <limits.h>
#include <poll.h>
#include <stddef.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <time.h>
#include <unistd.h>

static lean_obj_res failure(const char *what, int code) {
    return lean_io_result_mk_error(
        lean_mk_io_error_other_error((uint32_t)code, lean_mk_string(what)));
}

static int retry(int code) {
    return code == EAGAIN || code == EWOULDBLOCK || code == EINTR;
}

LEAN_EXPORT lean_obj_res lgtk_connect(b_lean_obj_arg path) {
    struct sockaddr_un addr = { .sun_family = AF_UNIX };
    size_t len = lean_string_size(path); /* Includes the trailing NUL. */
    if (len > sizeof(addr.sun_path))
        return failure("display socket path", ENAMETOOLONG);
    memcpy(addr.sun_path, lean_string_cstr(path), len);
    int fd = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC | SOCK_NONBLOCK, 0);
    if (fd < 0)
        return failure("display socket", errno);
    socklen_t size = (socklen_t)(offsetof(struct sockaddr_un, sun_path) + len);
    if (connect(fd, (struct sockaddr *)&addr, size) < 0) {
        int code = errno;
        close(fd);
        return failure("display connect", code);
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

LEAN_EXPORT lean_obj_res lgtk_close(uint32_t fd) {
    /* Never retry close on Linux, even after EINTR. */
    if (close((int)fd) < 0)
        return failure("display close", errno);
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lgtk_recv(uint32_t fd, uint32_t count) {
    lean_object *buf = lean_alloc_sarray(1, 0, count);
    ssize_t result = recv((int)fd, lean_sarray_cptr(buf), count, 0);
    if (result < 0) {
        int code = errno;
        lean_dec(buf);
        if (retry(code))
            return lean_io_result_mk_ok(lean_box(0)); /* none */
        return failure("display recv", code);
    }
    lean_sarray_set_size(buf, (size_t)result);
    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, buf);
    return lean_io_result_mk_ok(some);
}

LEAN_EXPORT lean_obj_res lgtk_send(uint32_t fd, b_lean_obj_arg data, size_t off) {
    size_t size = lean_sarray_size(data);
    if (off > size)
        return failure("display send offset", EINVAL);
    if (off == size)
        return lean_io_result_mk_ok(lean_box(0));
    ssize_t result = send((int)fd, lean_sarray_cptr(data) + off, size - off, MSG_NOSIGNAL);
    if (result < 0) {
        int code = errno;
        if (retry(code))
            return lean_io_result_mk_ok(lean_box(0));
        return failure("display send", code);
    }
    return lean_io_result_mk_ok(lean_usize_to_nat((size_t)result));
}

LEAN_EXPORT lean_obj_res lgtk_poll(uint32_t fd, uint8_t write_ready, uint32_t ms) {
    struct pollfd p = { .fd = (int)fd, .events = POLLIN | (write_ready ? POLLOUT : 0) };
    int timeout = ms == UINT32_MAX ? -1 : (int)ms;
    if (poll(&p, 1, timeout) < 0) {
        int code = errno;
        if (code == EINTR)
            return lean_io_result_mk_ok(lean_box(16));
        return failure("display poll", code);
    }
    if (p.revents & POLLNVAL)
        return failure("display poll", EBADF);
    unsigned flags = 0;
    if (p.revents & POLLIN)  flags |= 1;
    if (p.revents & POLLOUT) flags |= 2;
    if (p.revents & POLLHUP) flags |= 4;
    if (p.revents & POLLERR) flags |= 8;
    return lean_io_result_mk_ok(lean_box(flags));
}

LEAN_EXPORT lean_obj_res lgtk_clock(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t) < 0)
        return failure("monotonic clock", errno);
    uint64_t ns = (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
    return lean_io_result_mk_ok(lean_uint64_to_nat(ns));
}
