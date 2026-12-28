/* Plan.md §3.4, §4.10. Move bytes and descriptors only. The Lean client
   owns framing, fd argument order, pool budgets and buffer lifetimes. */
#define _GNU_SOURCE
#include "lgtk_wl.h"
#include <errno.h>
#include <fcntl.h>
#include <linux/magic.h>
#include <pthread.h>
#include <signal.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/vfs.h>
#include <time.h>
#include <unistd.h>

union control {
    struct cmsghdr alignment;
    unsigned char data[CMSG_SPACE(sizeof(int) * LGTK_WL_FDS)];
};

static int consume(int *slot) {
    int fd = *slot;
    *slot = -1;
    /* Never retry close on Linux, even if interrupted. */
    return fd < 0 || close(fd) == 0 ? 0 : errno;
}

void lgtk_wl_discard(int *fds, size_t count) {
    for (size_t i = 0; i < count; ++i) consume(&fds[i]);
}

int lgtk_wl_send(int socket, const uint8_t *bytes, size_t length,
                 const int *fds, size_t count, size_t *sent) {
    if (!sent) return EINVAL;
    *sent = 0;
    if (!bytes || !length || length > LGTK_WL_CHUNK || count > LGTK_WL_FDS ||
        (count && !fds)) return EINVAL;
    struct iovec io = { .iov_base = (void *)bytes, .iov_len = length };
    struct msghdr msg = { .msg_iov = &io, .msg_iovlen = 1 };
    union control controls = {0};
    if (count) {
        size_t n = count * sizeof(int);
        msg.msg_control = controls.data;
        msg.msg_controllen = CMSG_SPACE(n);
        struct cmsghdr *c = CMSG_FIRSTHDR(&msg);
        c->cmsg_level = SOL_SOCKET;
        c->cmsg_type = SCM_RIGHTS;
        c->cmsg_len = CMSG_LEN(n);
        memcpy(CMSG_DATA(c), fds, n);
    }
    ssize_t n = sendmsg(socket, &msg, MSG_DONTWAIT | MSG_NOSIGNAL);
    if (n < 0) return errno;
    if (!n) return EIO;
    *sent = (size_t)n;
    return 0;
}

int lgtk_wl_recv(int socket, uint8_t *bytes, size_t capacity, size_t *received,
                 int *fds, size_t slots, size_t *count) {
    if (!received || !count) return EINVAL;
    *received = *count = 0;
    if (!bytes || !capacity || capacity > LGTK_WL_CHUNK || slots > LGTK_WL_FDS ||
        (slots && !fds)) return EINVAL;
    union control controls = {0};
    struct iovec io = { .iov_base = bytes, .iov_len = capacity };
    struct msghdr msg = { .msg_iov = &io, .msg_iovlen = 1,
        .msg_control = controls.data, .msg_controllen = sizeof(controls.data) };
    ssize_t n = recvmsg(socket, &msg, MSG_DONTWAIT | MSG_CMSG_CLOEXEC);
    if (n < 0) return errno;

    /* Linux closes undisclosed excess rights on MSG_CTRUNC. Walk every
       kernel-built record even after an error to close installed rights. */
    int error = msg.msg_flags & (MSG_CTRUNC | MSG_TRUNC) ? EMSGSIZE : 0;
    size_t used = 0;
    for (struct cmsghdr *c = CMSG_FIRSTHDR(&msg); c; c = CMSG_NXTHDR(&msg, c)) {
        if (c->cmsg_level != SOL_SOCKET || c->cmsg_type != SCM_RIGHTS) {
#ifdef SCM_PIDFD
            if (c->cmsg_level == SOL_SOCKET && c->cmsg_type == SCM_PIDFD &&
                c->cmsg_len == CMSG_LEN(sizeof(int))) {
                int pidfd;
                memcpy(&pidfd, CMSG_DATA(c), sizeof(pidfd));
                close(pidfd);
            }
#endif
            if (!error) error = EPROTO;
            continue;
        }
        if (c->cmsg_len < CMSG_LEN(0)) { error = EPROTO; continue; }
        size_t size = c->cmsg_len - CMSG_LEN(0);
        if (!size || size % sizeof(int) || !n) error = EPROTO;
        for (size_t i = 0; i < size / sizeof(int); ++i) {
            int fd;
            memcpy(&fd, CMSG_DATA(c) + i * sizeof(int), sizeof(fd));
            if (used == slots && !error) error = EMSGSIZE;
            if (error) close(fd);
            else fds[used++] = fd;
        }
    }
    if (error) {
        lgtk_wl_discard(fds, used);
        return error;
    }
    *received = (size_t)n;
    *count = used;
    return 0;
}

static int read_bytes(int fd, uint8_t *out, size_t capacity, size_t length) {
    if (!length) return 0;
    if (!out || length > capacity || length > LGTK_WL_KEYMAP) return EINVAL;
    struct stat st;
    struct statfs fs;
    if (fstat(fd, &st) < 0) return errno;
    if (!S_ISREG(st.st_mode) || st.st_size < (off_t)length) return EINVAL;
    if (fstatfs(fd, &fs) < 0) return errno;
    if (fs.f_type != TMPFS_MAGIC) return ENOTSUP;
    /* No shared offset and no mapping vulnerable to concurrent truncation.
       At most length successful iterations. Short EOF invalidates the copy. */
    size_t pos = 0;
    while (pos < length) {
        ssize_t n = pread(fd, out + pos, length - pos, (off_t)pos);
        if (n < 0) return errno;
        if (!n) return EIO;
        pos += (size_t)n;
    }
    return 0;
}

int lgtk_wl_take_bytes(int *fd, uint8_t *out, size_t capacity, size_t length) {
    if (!fd || *fd < 0) return EBADF;
    int error = read_bytes(*fd, out, capacity, length);
    int closed = consume(fd);
    return error ? error : closed;
}

int lgtk_wl_pool_create(lgtk_wl_pool *pool, size_t size, size_t budget) {
    if (!pool || pool->size || !size || size > budget || size > INT32_MAX) return EINVAL;
    /* The Lean Linux linker may target libc predating the memfd_create wrapper. */
    int fd = (int)syscall(SYS_memfd_create, "lgtk", MFD_CLOEXEC | MFD_ALLOW_SEALING);
    if (fd < 0) return errno;
    if (ftruncate(fd, (off_t)size) < 0 ||
        fcntl(fd, F_ADD_SEALS, F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_SEAL) < 0) {
        int error = errno;
        close(fd);
        return error;
    }
    *pool = (lgtk_wl_pool){fd, size};
    return 0;
}

int lgtk_wl_pool_write(const lgtk_wl_pool *pool, size_t offset,
                       const uint8_t *bytes, size_t length) {
    if (!pool || !bytes || !length || offset > pool->size || length > pool->size - offset)
        return EINVAL;
    /* Only the peer maps the file. pwrite reports storage exhaustion as
       an error instead of raising SIGBUS while touching a shared mapping. */
    size_t pos = 0;
    while (pos < length) {
        ssize_t n = pwrite(pool->fd, bytes + pos, length - pos, (off_t)(offset + pos));
        if (n < 0) return errno;
        if (!n) return EIO;
        pos += (size_t)n;
    }
    return 0;
}

int lgtk_wl_pool_destroy(lgtk_wl_pool *pool) {
    if (!pool || !pool->size) return EINVAL;
    pool->size = 0;
    return consume(&pool->fd);
}

int lgtk_wl_pipe(int *reader, int *writer) {
    if (!reader || !writer) return EINVAL;
    int fds[2];
    *reader = *writer = -1;
    if (pipe2(fds, O_CLOEXEC) < 0) return errno;
    if (fcntl(fds[0], F_SETFL, O_NONBLOCK) < 0) {
        int error = errno;
        lgtk_wl_discard(fds, 2);
        return error;
    }
    *reader = fds[0];
    *writer = fds[1];
    return 0;
}

int lgtk_wl_pipe_read(int fd, uint8_t *out, size_t capacity, size_t *got, int *ended) {
    if (!got || !ended) return EINVAL;
    *got = 0;
    *ended = 0;
    if (!out || !capacity || capacity > LGTK_WL_CHUNK) return EINVAL;
    ssize_t n = read(fd, out, capacity);
    if (n < 0) return errno == EAGAIN || errno == EINTR ? 0 : errno;
    *got = (size_t)n;
    *ended = !n;
    return 0;
}

int lgtk_wl_sink_prepare(int fd, int *is_socket) {
    if (!is_socket) return EINVAL;
    struct stat st;
    if (fstat(fd, &st) < 0) return errno;
    *is_socket = S_ISSOCK(st.st_mode);
    int flags = fcntl(fd, F_GETFL);
    return flags < 0 || fcntl(fd, F_SETFL, flags | O_NONBLOCK) < 0 ? errno : 0;
}

/* write(2) without its SIGPIPE, which the kernel sends to this thread. */
static ssize_t quiet_write(int fd, const uint8_t *bytes, size_t length) {
    static const struct timespec now = {0};
    sigset_t broken, before, pending;
    sigemptyset(&broken);
    sigaddset(&broken, SIGPIPE);
    int code = pthread_sigmask(SIG_BLOCK, &broken, &before);
    if (code) { errno = code; return -1; }
    /* Only a blocked signal is listed as pending, so ask after blocking it. */
    int earlier = sigpending(&pending) < 0 || sigismember(&pending, SIGPIPE);
    ssize_t n = write(fd, bytes, length);
    code = errno;
    if (n < 0 && code == EPIPE && !earlier)
        while (sigtimedwait(&broken, NULL, &now) < 0 && errno == EINTR) {}
    pthread_sigmask(SIG_SETMASK, &before, NULL);
    errno = code;
    return n;
}

int lgtk_wl_sink_write(int fd, int is_socket, const uint8_t *bytes, size_t length, size_t *sent) {
    if (!sent) return EINVAL;
    *sent = 0;
    if (!bytes || !length || length > LGTK_WL_CHUNK) return EINVAL;
    ssize_t n = is_socket ? send(fd, bytes, length, MSG_NOSIGNAL | MSG_DONTWAIT)
                          : quiet_write(fd, bytes, length);
    if (n < 0) return errno;
    if (!n) return EIO;
    *sent = (size_t)n;
    return 0;
}
