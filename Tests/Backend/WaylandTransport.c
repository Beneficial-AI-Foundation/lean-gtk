/* Plan.md §3.4, §4.10. No compositor, inherited display or named socket.
   Run with scripts/test-wayland-transport.sh on Linux. */
#define _GNU_SOURCE
#include "lgtk_wl.h"
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/stat.h>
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

int main(void) {
    int before = descriptors();
    pools();
    CHECK(descriptors() == before);
    short_io();
    CHECK(descriptors() == before);
    rejection();
    CHECK(descriptors() == before);
    puts("Wayland transport: sealed pools, short transfers, keymaps and descriptor cleanup passed");
    return 0;
}
