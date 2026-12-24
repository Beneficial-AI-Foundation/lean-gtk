/* Plan.md §3.4. Checks the shared-memory shim alone, over a private socket pair.
   See scripts/test-shm.sh. */
#define _GNU_SOURCE
#include <lean/lean.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <unistd.h>

extern void lean_initialize_runtime_module(void);
extern lean_obj_res lgtk_shm_create(uint32_t);
extern lean_obj_res lgtk_shm_write(b_lean_obj_arg, uint32_t, b_lean_obj_arg);
extern lean_obj_res lgtk_shm_send(b_lean_obj_arg, uint32_t, b_lean_obj_arg);

#define CHECK(test) do { if (!(test)) { \
    fprintf(stderr, "shared memory ABI failure at %d: %s\n", __LINE__, #test); return 1; \
} } while (0)

static lean_object *bytes(size_t n, int seed) {
    lean_object *b = lean_alloc_sarray(1, n, n);
    for (size_t i = 0; i < n; i++) lean_sarray_cptr(b)[i] = (uint8_t)(i * 7 + (size_t)seed);
    return b;
}

#ifndef __linux__
/* Elsewhere every call is refused, so that Lean takes PutImage. */
static int refusal(lean_obj_arg r) {
    int n = lean_io_result_is_ok(r) ? 0
        : (int)lean_ctor_get_uint32(lean_io_result_get_error(r), sizeof(void *));
    lean_dec(r);
    return n;
}

int main(void) {
    lean_initialize_runtime_module();
    lean_object *b = bytes(4, 1);
    CHECK(refusal(lgtk_shm_create(1)) == ENOTSUP && refusal(lgtk_shm_write(b, 0, b)) == ENOTSUP);
    CHECK(refusal(lgtk_shm_send(b, 0, b)) == ENOTSUP);
    lean_dec(b);
    puts("shared memory shim: refused as it should be here");
    return 0;
}
#else
static int ok(lean_obj_arg r) {
    int success = lean_io_result_is_ok(r);
    lean_dec(r);
    return success;
}

static long number(lean_obj_arg r) {
    long n = lean_io_result_is_ok(r) ? (long)lean_unbox(lean_io_result_get_value(r)) : -1;
    lean_dec(r);
    return n;
}

static int lowest(void) {
    int fd = fcntl(0, F_DUPFD, 0);
    if (fd >= 0) close(fd);
    return fd;
}

/* Receive data and the one descriptor that must come with it. */
static int take(int socket, unsigned char *out, size_t size) {
    union { struct cmsghdr align; unsigned char data[CMSG_SPACE(sizeof(int) * 4)]; } control;
    struct iovec io = { out, size };
    struct msghdr msg = { .msg_iov = &io, .msg_iovlen = 1,
        .msg_control = control.data, .msg_controllen = sizeof(control.data) };
    if (recvmsg(socket, &msg, 0) != (ssize_t)size) return -1;
    struct cmsghdr *c = CMSG_FIRSTHDR(&msg);
    if (!c || c->cmsg_type != SCM_RIGHTS || c->cmsg_len != CMSG_LEN(sizeof(int))) return -1;
    int fd;
    memcpy(&fd, CMSG_DATA(c), sizeof(fd));
    return fd;
}

int main(void) {
    enum { SIZE = 100003 };
    lean_initialize_runtime_module();
    int before = lowest(), end[2];
    CHECK(!ok(lgtk_shm_create(0)) && !ok(lgtk_shm_create(UINT32_C(0x80000000))));
    CHECK(lowest() == before);

    lean_object *r = lgtk_shm_create(SIZE);
    CHECK(lean_io_result_is_ok(r));
    lean_object *seg = lean_io_result_get_value(r);
    lean_inc(seg);
    lean_dec(r);
    CHECK(fcntl(before, F_GETFD) & FD_CLOEXEC);

    /* Every range that touches a byte outside is refused and writes nothing. */
    lean_object *all = bytes(SIZE, 1), *part = bytes(10, 99), *none = bytes(0, 0);
    CHECK(ok(lgtk_shm_write(seg, 0, all)));
    CHECK(ok(lgtk_shm_write(seg, SIZE - 10, part)) && ok(lgtk_shm_write(seg, SIZE, none)));
    CHECK(!ok(lgtk_shm_write(seg, SIZE - 9, part)) && !ok(lgtk_shm_write(seg, SIZE + 1, none)));
    CHECK(!ok(lgtk_shm_write(seg, UINT32_MAX, part)) && !ok(lgtk_shm_write(seg, 1, all)));

    CHECK(socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, end) == 0);
    lean_object *packet = bytes(12, 5);
    CHECK(!ok(lgtk_shm_send(seg, (uint32_t)end[0], none)));
    CHECK(number(lgtk_shm_send(seg, (uint32_t)end[0], packet)) == 12);
    unsigned char got[12];
    int fd = take(end[1], got, sizeof(got));
    CHECK(fd >= 0 && !memcmp(got, lean_sarray_cptr(packet), sizeof(got)));

    /* The peer sees the bytes, and cannot change the size. */
    struct stat st;
    CHECK(fstat(fd, &st) == 0 && st.st_size == SIZE && st.st_blocks * 512 >= SIZE);
    CHECK(ftruncate(fd, 1) < 0 && ftruncate(fd, SIZE + 1) < 0);
    CHECK(fcntl(fd, F_GET_SEALS) == (F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_SEAL));
    const unsigned char *map = mmap(NULL, SIZE, PROT_READ, MAP_SHARED, fd, 0);
    CHECK(map != MAP_FAILED);
    CHECK(!memcmp(map, lean_sarray_cptr(all), SIZE - 10));
    CHECK(!memcmp(map + SIZE - 10, lean_sarray_cptr(part), 10));
    lean_dec(seg); /* The peer's mapping outlives our handle. */
    CHECK(map[3] == lean_sarray_cptr(all)[3]);
    CHECK(munmap((void *)map, SIZE) == 0 && close(fd) == 0);

    /* A full or closed socket is an answer, not a signal or a wait. */
    r = lgtk_shm_create(1);
    CHECK(lean_io_result_is_ok(r));
    seg = lean_io_result_get_value(r);
    lean_inc(seg);
    lean_dec(r);
    long n, sent = 0;
    while ((n = number(lgtk_shm_send(seg, (uint32_t)end[0], all))) > 0) sent += n;
    CHECK(n == 0 && sent > 0);
    close(end[1]);
    CHECK(!ok(lgtk_shm_send(seg, (uint32_t)end[0], packet)));
    close(end[0]);
    lean_dec(seg);
    lean_dec(all); lean_dec(part); lean_dec(none); lean_dec(packet);
    CHECK(lowest() == before); /* no descriptor is left */
    puts("shared memory shim: ok");
    return 0;
}
#endif
