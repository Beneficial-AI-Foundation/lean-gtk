/* Plan.md §3.4. Included by one native transport. SIGPIPE is suppressed
   by a socket option on Darwin and a per-send flag on Linux. */
#pragma once
#include <lean/lean.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <inttypes.h>
#include <poll.h>
#include <stddef.h>
#include <stdio.h>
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

/* Each platform has its own: a connected stream socket, nonblocking and closed on exec, for the
   len bytes of an address. An error leaves no descriptor. An interrupted connect is an error too:
   a nonblocking one does not wait, so there is nothing to resume. */
static lean_obj_res open_local(const uint8_t *name, size_t len);

/* The caller picks a number and can reach nothing but the socket of that display. */
#define LGTK_DISPLAY "/tmp/.X11-unix/X"
LEAN_EXPORT lean_obj_res lgtk_connect_display(uint32_t number) {
    char name[sizeof(LGTK_DISPLAY) + 10]; /* a uint32_t has at most ten digits */
    _Static_assert(sizeof(name) <= sizeof(((struct sockaddr_un *)0)->sun_path), "display path");
    int len = snprintf(name, sizeof(name), LGTK_DISPLAY "%" PRIu32, number);
    return open_local((const uint8_t *)name, len < 0 ? 0 : (size_t)len + 1);
}

LEAN_EXPORT lean_obj_res lgtk_connect(b_lean_obj_arg path) {
    return open_local(lean_sarray_cptr(path), lean_sarray_size(path));
}

LEAN_EXPORT lean_obj_res lgtk_close(uint32_t fd) {
    /* Do not retry on a possibly recycled descriptor. */
    if (close((int)fd) < 0) return failure("local close", errno);
    return lean_io_result_mk_ok(lean_box(0));
}

/* Two connected ends inside this process, for waking a thread that polls. */
LEAN_EXPORT lean_obj_res lgtk_pair(void) {
    int fd[2];
#ifdef SOCK_CLOEXEC
    if (socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC | SOCK_NONBLOCK, 0, fd) < 0)
        return failure("local pair", errno);
#else /* Darwin, as in lgtk_connect. */
    if (socketpair(AF_UNIX, SOCK_STREAM, 0, fd) < 0) return failure("local pair", errno);
    for (int i = 0, one = 1; i < 2; i++)
        if (fcntl(fd[i], F_SETFD, FD_CLOEXEC) < 0 || fcntl(fd[i], F_SETFL, O_NONBLOCK) < 0 ||
            setsockopt(fd[i], SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof(one)) < 0) {
            int code = errno;
            close(fd[0]); close(fd[1]);
            return failure("local pair setup", code);
        }
#endif
    lean_object *ends = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(ends, 0, lean_box_uint32((uint32_t)fd[0]));
    lean_ctor_set(ends, 1, lean_box_uint32((uint32_t)fd[1]));
    return lean_io_result_mk_ok(ends);
}

LEAN_EXPORT lean_obj_res lgtk_recv(uint32_t fd, uint32_t count) {
    lean_object *buf = lean_alloc_sarray(1, 0, count);
    ssize_t result = recv((int)fd, lean_sarray_cptr(buf), count, 0);
    if (result < 0) {
        int code = errno;
        lean_dec(buf);
        if (retry(code)) return lean_io_result_mk_ok(lean_box(0)); /* none */
        return failure("local recv", code);
    }
    lean_sarray_set_size(buf, (size_t)result);
    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, buf);
    return lean_io_result_mk_ok(some);
}

LEAN_EXPORT lean_obj_res lgtk_send(uint32_t fd, b_lean_obj_arg data, size_t off) {
    size_t size = lean_sarray_size(data);
    if (off > size) return failure("local send offset", EINVAL);
    if (off == size) return lean_io_result_mk_ok(lean_box(0));
    ssize_t result = send((int)fd, lean_sarray_cptr(data) + off, size - off, LGTK_SEND_FLAGS);
    if (result < 0) {
        int code = errno;
        if (retry(code)) return lean_io_result_mk_ok(lean_box(0));
        return failure("local send", code);
    }
    return lean_io_result_mk_ok(lean_usize_to_nat((size_t)result));
}

LEAN_EXPORT lean_obj_res lgtk_euid(void) {
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)geteuid()));
}

static unsigned ready(short events) {
    unsigned flags = 0;
    if (events & POLLIN)  flags |= 1;
    if (events & POLLOUT) flags |= 2;
    if (events & POLLHUP) flags |= 4;
    if (events & POLLERR) flags |= 8;
    return flags;
}

static struct pollfd watched(uint32_t fd, uint8_t writing) {
    return (struct pollfd){ .fd = fd == UINT32_MAX ? -1 : (int)fd,
        .events = POLLIN | (writing ? POLLOUT : 0) };
}

/* One byte of flags for each descriptor, the first one lowest. */
static int gather(const struct pollfd *p, int n, uint32_t *flags) {
    *flags = 0;
    for (int i = 0; i < n; i++) {
        if (p[i].revents & POLLNVAL) return EBADF;
        *flags |= (uint32_t)ready(p[i].revents) << (8 * i);
    }
    return 0;
}

/* Each platform has its own: at most ns nanoseconds, never less without a reason. All ones
   wait without limit, 2^31 - 1 ms is the most. EINTR is reported in the flags. 0 or errno. */
static int wait_for(struct pollfd *p, int n, uint64_t ns, uint32_t *flags);

/* lgtk_poll with nanoseconds. */
LEAN_EXPORT lean_obj_res lgtk_wait(uint32_t a, uint32_t b, uint8_t wa, uint8_t wb, uint64_t ns) {
    struct pollfd p[2] = { watched(a, wa), watched(b, wb) };
    uint32_t flags;
    int code = wait_for(p, 2, ns, &flags);
    return code ? failure("local wait", code) : lean_io_result_mk_ok(lean_box(flags));
}

/* lgtk_wait with a third descriptor, only to read: the wake-up of a loop that has two. */
LEAN_EXPORT lean_obj_res lgtk_wait3(uint32_t a, uint32_t b, uint32_t c, uint8_t wa, uint8_t wb,
                                    uint64_t ns) {
    struct pollfd p[3] = { watched(a, wa), watched(b, wb), watched(c, 0) };
    uint32_t flags;
    int code = wait_for(p, 3, ns, &flags);
    return code ? failure("local wait", code) : lean_io_result_mk_ok(lean_box_uint32(flags));
}

LEAN_EXPORT lean_obj_res lgtk_poll(uint32_t a, uint32_t b, uint8_t wa, uint8_t wb, uint32_t ms) {
    struct pollfd p[2] = {
        { .fd = (int)a, .events = POLLIN | (wa ? POLLOUT : 0) },
        { .fd = b == UINT32_MAX ? -1 : (int)b, .events = POLLIN | (wb ? POLLOUT : 0) }
    };
    if (poll(p, 2, ms == UINT32_MAX ? -1 : (int)ms) < 0) {
        if (errno == EINTR) return lean_io_result_mk_ok(lean_box(0x1010));
        return failure("local poll", errno);
    }
    if ((p[0].revents | p[1].revents) & POLLNVAL) return failure("local poll", EBADF);
    return lean_io_result_mk_ok(lean_box(ready(p[0].revents) | (ready(p[1].revents) << 8)));
}

LEAN_EXPORT lean_obj_res lgtk_clock(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t) < 0)
        return failure("monotonic clock", errno);
    uint64_t ns = (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
    return lean_io_result_mk_ok(lean_uint64_to_nat(ns));
}
