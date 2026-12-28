/* Plan.md §3.4, §4.10. No compositor, inherited display or named socket.
   Run with scripts/test-wayland-transport.sh on Linux. */
#define _GNU_SOURCE
#include "lgtk_wl.h"
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

#define CHECK(test) do { if (!(test)) { \
    fprintf(stderr, "Wayland transport failure at %d: %s (errno %d)\n", __LINE__, #test, errno); \
    exit(1); \
} } while (0)

static int descriptors(void) {
    DIR *dir = opendir("/proc/self/fd");
    CHECK(dir);
    int count = 0;
    errno = 0;
    while (readdir(dir)) ++count;
    CHECK(!errno && !closedir(dir));
    return count;
}

static void pair(int sockets[2]) {
    CHECK(!socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, sockets));
}

static void pools(void) {
    int sockets[2];
    pair(sockets);
    lgtk_wl_pool pool = {0};
    CHECK(lgtk_wl_pool_create(&pool, 0, 64) == EINVAL);
    CHECK(lgtk_wl_pool_create(&pool, 64, 63) == EINVAL);
    CHECK(lgtk_wl_pool_create(&pool, SIZE_MAX, SIZE_MAX) == EINVAL);
    CHECK(!lgtk_wl_pool_create(&pool, 64, 64));
    CHECK(lgtk_wl_pool_create(&pool, 64, 64) == EINVAL);
    CHECK(fcntl(pool.fd, F_GETFD) == FD_CLOEXEC);
    uint8_t frame[32];
    memset(frame, 0x57, sizeof(frame));
    CHECK(lgtk_wl_pool_write(&pool, SIZE_MAX, frame, 1) == EINVAL);
    CHECK(lgtk_wl_pool_write(&pool, 1, frame, SIZE_MAX) == EINVAL);
    CHECK(lgtk_wl_pool_write(&pool, 33, frame, 32) == EINVAL);
    CHECK(!lgtk_wl_pool_write(&pool, 32, frame, sizeof(frame)));
    size_t n, count;
    CHECK(!lgtk_wl_send(sockets[0], frame, 1, &pool.fd, 1, &n) && n == 1);
    int peer;
    uint8_t byte;
    CHECK(!lgtk_wl_recv(sockets[1], &byte, 1, &n, &peer, 1, &count));
    CHECK(n == 1 && count == 1 && byte == frame[0] && peer != pool.fd);
    CHECK(fcntl(peer, F_GETFD) == FD_CLOEXEC);
    CHECK(ftruncate(peer, 63) == -1 && errno == EPERM);
    CHECK(ftruncate(peer, 65) == -1 && errno == EPERM);
    CHECK(fcntl(peer, F_ADD_SEALS, F_SEAL_WRITE) == -1 && errno == EPERM);
    const uint8_t *view = mmap(NULL, 64, PROT_READ, MAP_SHARED, peer, 0);
    CHECK(view != MAP_FAILED);
    CHECK(!memcmp(view + 32, frame, 32));
    for (int i = 0; i < 32; ++i) CHECK(view[i] == 0);
    memset(frame, 0x83, sizeof(frame));
    CHECK(!lgtk_wl_pool_write(&pool, 0, frame, sizeof(frame)));
    CHECK(!lgtk_wl_pool_destroy(&pool) && pool.fd == -1 && pool.size == 0);
    CHECK(lgtk_wl_pool_destroy(&pool) == EINVAL);
    CHECK(!memcmp(view, frame, 32) && view[32] == 0x57);
    CHECK(!munmap((void *)view, 64));
    CHECK(!close(peer));
    lgtk_wl_discard(sockets, 2);
}

static void short_io(void) {
    int sockets[2], fds[2];
    pair(sockets);
    int small = 4096;
    CHECK(!setsockopt(sockets[0], SOL_SOCKET, SO_SNDBUF, &small, sizeof(small)));
    for (int i = 0; i < 2; ++i) {
        fds[i] = memfd_create("fixture", MFD_CLOEXEC);
        CHECK(fds[i] >= 0);
        CHECK(write(fds[i], i ? "b" : "a", 1) == 1);
    }
    static uint8_t packet[LGTK_WL_CHUNK], got[LGTK_WL_CHUNK];
    for (size_t i = 0; i < sizeof(packet); ++i) packet[i] = (uint8_t)i;
    size_t sent, n, count;
    int rights[2];
    CHECK(lgtk_wl_recv(sockets[1], got, 1, &n, rights, 2, &count) == EAGAIN);
    CHECK(!n && !count);
    CHECK(lgtk_wl_send(sockets[0], packet, 0, fds, 2, &sent) == EINVAL && !sent);
    CHECK(lgtk_wl_send(sockets[0], packet, 1, fds, LGTK_WL_FDS+1, &sent) == EINVAL);
    CHECK(!lgtk_wl_send(sockets[0], packet, sizeof(packet), fds, 2, &sent));
    CHECK(sent > 1 && sent < sizeof(packet));
    size_t blocked;
    CHECK(lgtk_wl_send(sockets[0], packet, 1, fds, 2, &blocked) == EAGAIN && !blocked);
    CHECK(!lgtk_wl_recv(sockets[1], got, 1, &n, rights, 2, &count));
    CHECK(n == 1 && count == 2);
    for (int i = 0; i < 2; ++i) {
        uint8_t key;
        CHECK(fcntl(rights[i], F_GETFD) == FD_CLOEXEC);
        CHECK(!lgtk_wl_take_bytes(&rights[i], &key, 1, 1));
        CHECK(rights[i] == -1 && key == 'a' + i && lseek(fds[i], 0, SEEK_CUR) == 1);
    }
    size_t received = 1;
    while (received < sizeof(got)) {
        while (received < sent) {
            CHECK(!lgtk_wl_recv(sockets[1], got + received, sent - received, &n, NULL, 0, &count));
            CHECK(!count && n);
            received += n;
        }
        if (sent == sizeof(packet)) break;
        size_t chunk;
        CHECK(!lgtk_wl_send(sockets[0], packet + sent, sizeof(packet) - sent, NULL, 0, &chunk));
        CHECK(chunk);
        sent += chunk;
    }
    CHECK(!memcmp(got, packet, sizeof(packet)));
    /* Retry the separate, previously blocked batch. */
    CHECK(!lgtk_wl_send(sockets[0], packet, 1, fds, 2, &n) && n == 1);
    CHECK(!lgtk_wl_recv(sockets[1], got, 1, &n, rights, 2, &count) && count == 2);
    lgtk_wl_discard(rights, count);
    lgtk_wl_discard(rights, count);
    lgtk_wl_discard(fds, 2);
    CHECK(!close(sockets[0]));
    CHECK(!lgtk_wl_recv(sockets[1], got, 1, &n, NULL, 0, &count) && !n && !count);
    CHECK(lgtk_wl_send(sockets[1], got, 1, NULL, 0, &sent) == EPIPE && !sent);
    CHECK(!close(sockets[1]));
}

static void overflow(int socket, int fd) {
    int fds[LGTK_WL_FDS + 8];
    for (size_t i = 0; i < sizeof(fds)/sizeof(*fds); ++i) fds[i] = fd;
    union { struct cmsghdr align; unsigned char bytes[CMSG_SPACE(sizeof(fds))]; } control = {0};
    char marker = 'x';
    struct iovec io = { &marker, 1 };
    struct msghdr msg = { .msg_iov = &io, .msg_iovlen = 1,
        .msg_control = control.bytes, .msg_controllen = sizeof(control.bytes) };
    struct cmsghdr *c = CMSG_FIRSTHDR(&msg);
    c->cmsg_level = SOL_SOCKET;
    c->cmsg_type = SCM_RIGHTS;
    c->cmsg_len = CMSG_LEN(sizeof(fds));
    memcpy(CMSG_DATA(c), fds, sizeof(fds));
    CHECK(sendmsg(socket, &msg, MSG_NOSIGNAL) == 1);
}

static void rejection(void) {
    int sockets[2], pipefd[2];
    pair(sockets);
    CHECK(!pipe2(pipefd, O_CLOEXEC));
    size_t n, count;
    uint8_t byte = 42;
    int fds[LGTK_WL_FDS];
    int before = descriptors();
    overflow(sockets[0], pipefd[0]);
    CHECK(lgtk_wl_recv(sockets[1], &byte, 1, &n, fds, LGTK_WL_FDS, &count) == EMSGSIZE);
    CHECK(!n && !count && descriptors() == before);
    CHECK(!lgtk_wl_send(sockets[0], &byte, 1, pipefd, 2, &n));
    CHECK(lgtk_wl_recv(sockets[1], &byte, 1, &n, fds, 1, &count) == EMSGSIZE);
    CHECK(!n && !count && descriptors() == before);
    int one = 1;
    CHECK(!setsockopt(sockets[1], SOL_SOCKET, SO_PASSCRED, &one, sizeof(one)));
    CHECK(!lgtk_wl_send(sockets[0], &byte, 1, pipefd, 2, &n));
    CHECK(lgtk_wl_recv(sockets[1], &byte, 1, &n, fds, 2, &count) == EPROTO);
    CHECK(!n && !count && descriptors() == before);
    CHECK(lgtk_wl_take_bytes(&pipefd[0], &byte, 1, 1) == EINVAL && pipefd[0] == -1);
    CHECK(!lgtk_wl_take_bytes(&pipefd[1], NULL, 0, 0) && pipefd[1] == -1);
    for (size_t i = 0; i < 3; ++i) {
        int fd = memfd_create("short", MFD_CLOEXEC);
        CHECK(fd >= 0);
        size_t need = i == 2 ? LGTK_WL_KEYMAP + 1 : 1;
        CHECK(lgtk_wl_take_bytes(&fd, &byte, i == 0 ? 0 : need, need) == EINVAL && fd == -1);
    }
    lgtk_wl_discard(sockets, 2);
}

/* Whether SIGPIPE is pending, which only shows while it is blocked. */
static int pending(void) {
    sigset_t set;
    CHECK(!sigpending(&set));
    return sigismember(&set, SIGPIPE);
}

static void same_mask(const sigset_t *want) {
    sigset_t now;
    CHECK(!pthread_sigmask(SIG_SETMASK, NULL, &now));
    for (int i = 1; i < SIGRTMAX; ++i) CHECK(sigismember(&now, i) == sigismember(want, i));
}

/* A broken write with every state of the signal. The caller's reader is gone. */
static void gone(int fd, int is_socket) {
    uint8_t data[8] = "goodbye";
    sigset_t open_mask, blocked, broken;
    sigemptyset(&broken);
    sigaddset(&broken, SIGPIPE);
    size_t sent = 7;
    struct sigaction action;
    CHECK(!pthread_sigmask(SIG_SETMASK, NULL, &open_mask) && !sigismember(&open_mask, SIGPIPE));
    /* Not blocked, default disposition: a SIGPIPE would end this process. */
    CHECK(lgtk_wl_sink_write(fd, is_socket, data, 8, &sent) == EPIPE && !sent);
    same_mask(&open_mask);
    CHECK(!sigaction(SIGPIPE, NULL, &action) && action.sa_handler == SIG_DFL);
    /* Blocked by the caller, nothing pending: nothing is left behind. */
    CHECK(!pthread_sigmask(SIG_BLOCK, &broken, NULL));
    CHECK(!pthread_sigmask(SIG_SETMASK, NULL, &blocked));
    CHECK(lgtk_wl_sink_write(fd, is_socket, data, 8, &sent) == EPIPE && !pending());
    same_mask(&blocked);
    /* Pending before, for this thread and then for the process: still pending. */
    for (int whole = 0; whole < 2; ++whole) {
        CHECK(!(whole ? kill(getpid(), SIGPIPE) : raise(SIGPIPE)) && pending());
        CHECK(lgtk_wl_sink_write(fd, is_socket, data, 8, &sent) == EPIPE && pending());
        same_mask(&blocked);
        while (pending()) CHECK(sigtimedwait(&broken, NULL, &(struct timespec){0}) == SIGPIPE);
    }
    same_mask(&blocked);
    CHECK(!pthread_sigmask(SIG_SETMASK, &open_mask, NULL));
}

static void pipe_reader_gone(void) {
    int in, out, kind = 9;
    CHECK(!lgtk_wl_pipe(&in, &out) && !lgtk_wl_sink_prepare(out, &kind) && !kind);
    CHECK(!close(in));
    gone(out, kind);
    CHECK(!close(out));
}

static void socket_reader_gone(void) {
    int ends[2], kind = 9;
    pair(ends);
    CHECK(!(fcntl(ends[0], F_GETFL) & O_NONBLOCK));
    CHECK(!lgtk_wl_sink_prepare(ends[0], &kind) && kind == 1);
    CHECK(fcntl(ends[0], F_GETFL) & O_NONBLOCK);
    size_t n;
    char seen[3];
    CHECK(!lgtk_wl_sink_write(ends[0], kind, (const uint8_t *)"abc", 3, &n) && n == 3);
    CHECK(read(ends[1], seen, 3) == 3 && !memcmp(seen, "abc", 3));
    CHECK(!close(ends[1]));
    gone(ends[0], kind);
    gone(ends[0], 0); /* taken for a pipe: still no signal */
    CHECK(!close(ends[0]));
}

static void file_sink(void) {
    int kind = 9, fd = memfd_create("sink", MFD_CLOEXEC);
    char path[64], seen[6];
    size_t n;
    CHECK(fd >= 0 && fcntl(fd, F_SETFL, O_APPEND) == 0);
    CHECK(!lgtk_wl_sink_prepare(fd, &kind) && !kind);
    CHECK((fcntl(fd, F_GETFL) & (O_APPEND | O_NONBLOCK)) == (O_APPEND | O_NONBLOCK));
    CHECK(!lgtk_wl_sink_write(fd, kind, (const uint8_t *)"abc", 3, &n) && n == 3);
    /* A signal that was pending stays, also when the write succeeds. */
    sigset_t broken, old;
    sigemptyset(&broken);
    sigaddset(&broken, SIGPIPE);
    CHECK(!pthread_sigmask(SIG_BLOCK, &broken, &old) && !raise(SIGPIPE));
    CHECK(!lgtk_wl_sink_write(fd, kind, (const uint8_t *)"def", 3, &n) && n == 3 && pending());
    CHECK(sigtimedwait(&broken, NULL, &(struct timespec){0}) == SIGPIPE);
    CHECK(!pthread_sigmask(SIG_SETMASK, &old, NULL));
    CHECK(pread(fd, seen, 6, 0) == 6 && !memcmp(seen, "abcdef", 6));
    /* One that cannot be written, and one that cannot even be prepared. */
    snprintf(path, sizeof(path), "/proc/self/fd/%d", fd);
    int only = open(path, O_RDONLY | O_CLOEXEC), name = open(path, O_PATH | O_CLOEXEC);
    CHECK(only >= 0 && name >= 0 && !lgtk_wl_sink_prepare(only, &kind));
    CHECK(lgtk_wl_sink_write(only, kind, (const uint8_t *)"abc", 3, &n) == EBADF && !n);
    CHECK(lgtk_wl_sink_prepare(name, &kind) == EBADF);
    CHECK(!close(only) && !close(name) && !close(fd));
}

/* More than a pipe holds, in turns, to a reader with little room. */
static void full_pipe(int is_socket) {
    enum { TOTAL = 1 << 20 };
    static uint8_t data[TOTAL], seen[TOTAL];
    for (size_t i = 0; i < TOTAL; ++i) data[i] = (uint8_t)(i * 31 + i / 251);
    int ends[2], kind, ended;
    if (is_socket) {
        pair(ends);
        CHECK(!fcntl(ends[0], F_SETFL, O_NONBLOCK));
    } else {
        /* Blocking, as another program may make it. */
        CHECK(!pipe2(ends, O_CLOEXEC) && !fcntl(ends[0], F_SETFL, O_NONBLOCK));
    }
    CHECK(!lgtk_wl_sink_prepare(ends[1], &kind) && kind == is_socket);
    size_t in = 0, out = 0, n;
    int stalls = 0;
    CHECK(!lgtk_wl_pipe_read(ends[0], seen, 1, &n, &ended) && !n && !ended);
    while (in < TOTAL) {
        size_t part = TOTAL - out < LGTK_WL_CHUNK ? TOTAL - out : LGTK_WL_CHUNK;
        int code = part ? lgtk_wl_sink_write(ends[1], kind, data + out, part, &n) : EAGAIN;
        if (!code) { CHECK(n && n <= part); out += n; continue; }
        CHECK(code == EAGAIN && (!part || !n));
        ++stalls;
        CHECK(!lgtk_wl_pipe_read(ends[0], seen + in, TOTAL - in < 5000 ? TOTAL - in : 5000, &n, &ended));
        CHECK(n && !ended);
        in += n;
    }
    CHECK(stalls > 1 && out == TOTAL && !memcmp(data, seen, TOTAL));
    CHECK(!close(ends[1]));
    CHECK(!lgtk_wl_pipe_read(ends[0], seen, 1, &n, &ended) && !n && ended);
    CHECK(!close(ends[0]));
}

static void read_end(void) {
    int in, out, ended;
    uint8_t got[4] = {0};
    size_t n;
    CHECK(!lgtk_wl_pipe(&in, &out));
    CHECK(fcntl(in, F_GETFD) == FD_CLOEXEC && fcntl(out, F_GETFD) == FD_CLOEXEC);
    CHECK((fcntl(in, F_GETFL) & O_NONBLOCK) && !(fcntl(out, F_GETFL) & O_NONBLOCK));
    /* The owner of the text gets a write end that blocks, as it would from any pipe. */
    int sockets[2], theirs;
    size_t count;
    pair(sockets);
    CHECK(!lgtk_wl_send(sockets[0], got, 1, &out, 1, &n) && n == 1);
    CHECK(!lgtk_wl_recv(sockets[1], got, 1, &n, &theirs, 1, &count) && count == 1);
    CHECK(!(fcntl(theirs, F_GETFL) & O_NONBLOCK) && fcntl(theirs, F_GETFD) == FD_CLOEXEC);
    CHECK(!close(theirs));
    lgtk_wl_discard(sockets, 2);
    CHECK(!lgtk_wl_pipe_read(in, got, 4, &n, &ended) && !n && !ended);
    CHECK(!lgtk_wl_sink_write(out, 0, (const uint8_t *)"abcdef", 6, &n) && n == 6);
    CHECK(!lgtk_wl_pipe_read(in, got, 3, &n, &ended) && n == 3 && !ended);
    CHECK(!memcmp(got, "abc", 4)); /* the fourth byte is untouched */
    CHECK(!close(out)); /* the rest comes before the end, and the end stays */
    CHECK(!lgtk_wl_pipe_read(in, got, 4, &n, &ended) && n == 3 && !ended && !memcmp(got, "def", 3));
    for (int i = 0; i < 2; ++i)
        CHECK(!lgtk_wl_pipe_read(in, got, 4, &n, &ended) && !n && ended);
    CHECK(!close(in));
    CHECK(lgtk_wl_pipe_read(-1, got, 4, &n, &ended) == EBADF && !n && !ended);
}

/* Each test leaves as many descriptors as it found. */
#define RUN(call) do { int had = descriptors(); call; CHECK(descriptors() == had); } while (0)

int main(void) {
    alarm(10); /* a write that blocks is a failure */
    CHECK(signal(SIGPIPE, SIG_DFL) != SIG_ERR);
    sigset_t none;
    sigemptyset(&none);
    CHECK(!pthread_sigmask(SIG_SETMASK, &none, NULL));
    RUN(pipe_reader_gone());
    RUN(socket_reader_gone());
    RUN(file_sink());
    RUN(full_pipe(0));
    RUN(full_pipe(1));
    RUN(read_end());
    int before = descriptors();
    pools();
    CHECK(descriptors() == before);
    short_io();
    CHECK(descriptors() == before);
    rejection();
    CHECK(descriptors() == before);
    puts("Wayland transport: sealed pools, short transfers, keymaps, pipes, sinks and descriptor cleanup passed");
    return 0;
}
