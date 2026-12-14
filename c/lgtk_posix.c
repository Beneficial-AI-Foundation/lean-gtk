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
    size_t len = lean_sarray_size(path);
    if (!len || len > sizeof(addr.sun_path))
        return failure("local socket path", ENAMETOOLONG);
    memcpy(addr.sun_path, lean_sarray_cptr(path), len);
    int fd = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC | SOCK_NONBLOCK, 0);
    if (fd < 0) return failure("local socket", errno);
    socklen_t size = (socklen_t)(offsetof(struct sockaddr_un, sun_path) + len);
    if (connect(fd, (struct sockaddr *)&addr, size) < 0) {
        int code = errno;
        close(fd);
        return failure("local connect", code);
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

LEAN_EXPORT lean_obj_res lgtk_close(uint32_t fd) {
    /* Never retry close on Linux, even after EINTR. */
    if (close((int)fd) < 0) return failure("local close", errno);
    return lean_io_result_mk_ok(lean_box(0));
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
    ssize_t result = send((int)fd, lean_sarray_cptr(data) + off, size - off, MSG_NOSIGNAL);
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

#include <dirent.h>
#include <fcntl.h>
#include <linux/openat2.h>
#include <stdio.h>
#include <sys/stat.h>
#include <sys/syscall.h>

/* Pin the exact directory entry before attempting a data open. A FIFO or
   device must never be opened for reading, even after a concurrent rename. */
static int read_entry(int dir, const char *name, size_t len, uint32_t *left, lean_object **out) {
    struct open_how how = { .flags = O_PATH | O_NOFOLLOW | O_CLOEXEC,
        .resolve = RESOLVE_NO_SYMLINKS | RESOLVE_NO_XDEV | RESOLVE_BENEATH };
    int pin = syscall(SYS_openat2, dir, name, &how, sizeof(how));
    if (pin < 0)
        return errno == EXDEV || errno == ELOOP ? 0 : errno;
    int fd = -1, err = 0;
    struct stat st, check;
    char path[64];
    if (fstat(pin, &st) < 0) { err = errno; goto done; }
    if (!S_ISREG(st.st_mode) || st.st_nlink != 1) goto done;
    if (st.st_size < 0 || st.st_size > *left) { err = EFBIG; goto done; }
    snprintf(path, sizeof(path), "/proc/self/fd/%d", pin);
    fd = open(path, O_RDONLY | O_CLOEXEC | O_NONBLOCK | O_NOCTTY);
    if (fd < 0) { err = errno; goto done; }
    if (fstat(fd, &check) < 0 || check.st_dev != st.st_dev || check.st_ino != st.st_ino ||
        check.st_nlink != 1 || !S_ISREG(check.st_mode)) { err = ESTALE; goto done; }
    size_t size = (size_t)st.st_size, pos = 0;
    lean_object *bytes = lean_alloc_sarray(1, size, size);
    while (pos < size) {
        ssize_t n = read(fd, lean_sarray_cptr(bytes) + pos, size - pos);
        if (n <= 0) { err = n ? errno : ESTALE; lean_dec(bytes); goto done; }
        pos += (size_t)n;
    }
    if (fstat(fd, &check) < 0 || check.st_size != st.st_size || check.st_nlink != 1) {
        err = ESTALE; lean_dec(bytes); goto done;
    }
    *left -= size;
    lean_object *id = lean_alloc_sarray(1, len, len);
    memcpy(lean_sarray_cptr(id), name, len);
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, id);
    lean_ctor_set(pair, 1, bytes);
    *out = lean_array_push(*out, pair);
done:
    if (fd >= 0) close(fd);
    close(pin);
    return err;
}

/* Lean specifies an absolute path, exact suffix, entry and byte budgets.
   Directory names remain opaque bytes. No recursion or directory cache. */
LEAN_EXPORT lean_obj_res lgtk_read_fonts(b_lean_obj_arg path, b_lean_obj_arg suffix,
                                         uint32_t count, uint32_t bytes) {
    const char *base = lean_string_cstr(path), *end = lean_string_cstr(suffix);
    size_t m = lean_string_size(suffix) - 1;
    if (base[0] != '/' || strlen(base) + 1 != lean_string_size(path) || !m)
        return failure("font directory path", EINVAL);
    struct open_how how = { .flags = O_RDONLY | O_DIRECTORY | O_CLOEXEC,
        .resolve = RESOLVE_NO_SYMLINKS };
    int fd = syscall(SYS_openat2, AT_FDCWD, base, &how, sizeof(how));
    if (fd < 0) return failure("font directory open", errno);
    DIR *dir = fdopendir(fd);
    if (!dir) {
        int code = errno;
        close(fd);
        return failure("font directory stream", code);
    }
    lean_object *out = lean_mk_empty_array();
    int err = 0;
    for (;;) {
        errno = 0;
        struct dirent *e = readdir(dir);
        if (!e) { err = errno; break; }
        const char *name = e->d_name;
        if (!strcmp(name, ".") || !strcmp(name, "..")) continue;
        size_t n = strlen(name);
        if (!count || n > NAME_MAX) { err = EOVERFLOW; break; }
        --count;
        if (n <= m || memcmp(name + n - m, end, m)) continue;
        err = read_entry(fd, name, n, &bytes, &out);
        if (err) break;
    }
    if (closedir(dir) < 0 && !err) err = errno;
    if (!err) return lean_io_result_mk_ok(out);
    lean_dec(out);
    return failure("bounded font directory read", err);
}
