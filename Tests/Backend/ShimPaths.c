/* Plan.md §3.4. The error paths of the Linux shims that the tests of the normal
   paths cannot reach, provoked with Tests/Backend/Faults.c. Each checks the errno
   that Lean sees and that no descriptor is left; the sanitizers and the stand-in
   runtime check the memory. Run by scripts/sanitize.sh: PROGRAM EMPTY_DIRECTORY */
#define _GNU_SOURCE
#include "lgtk_wl.h"
#include <lean/lean.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <pthread.h>
#include <signal.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/un.h>
#include <unistd.h>

extern void lean_initialize_runtime_module(void);
extern void lgtk_fault(const char *, int, int);
extern int lgtk_faults_left(void);
extern void lgtk_fault_control(const void *, size_t, ssize_t);
enum { SHORT = -1 };

extern struct sockaddr_un lgtk_fault_address;
extern socklen_t lgtk_fault_address_size;
extern lean_obj_res lgtk_connect(b_lean_obj_arg);
extern lean_obj_res lgtk_connect_display(uint32_t);
extern lean_obj_res lgtk_close(uint32_t);
extern lean_obj_res lgtk_poll(uint32_t, uint32_t, uint8_t, uint8_t, uint32_t);
extern lean_obj_res lgtk_wait(uint32_t, uint32_t, uint8_t, uint8_t, uint64_t);
extern lean_obj_res lgtk_wait3(uint32_t, uint32_t, uint32_t, uint8_t, uint8_t, uint64_t);
extern lean_obj_res lgtk_clock(void);
extern lean_obj_res lgtk_read_fonts(b_lean_obj_arg, b_lean_obj_arg, uint32_t, uint32_t);
extern lean_obj_res lgtk_shm_create(uint32_t);
extern lean_obj_res lgtk_shm_write(b_lean_obj_arg, uint32_t, b_lean_obj_arg);
extern lean_obj_res lgtk_shm_send(b_lean_obj_arg, uint32_t, b_lean_obj_arg);
extern lean_obj_res lgtk_wl_lean_open(b_lean_obj_arg, uint32_t);
extern lean_obj_res lgtk_wl_lean_close(b_lean_obj_arg);
extern lean_obj_res lgtk_wl_lean_peer(b_lean_obj_arg);
extern lean_obj_res lgtk_wl_lean_poll(b_lean_obj_arg, uint8_t, uint32_t, uint32_t);
extern lean_obj_res lgtk_wl_lean_recv(b_lean_obj_arg, uint32_t);
extern lean_obj_res lgtk_wl_lean_take(b_lean_obj_arg, uint32_t);
extern lean_obj_res lgtk_wl_lean_alloc(b_lean_obj_arg, uint64_t, uint32_t);
extern lean_obj_res lgtk_wl_lean_write(b_lean_obj_arg, uint64_t, uint32_t, b_lean_obj_arg);
extern lean_obj_res lgtk_wl_lean_dispose(b_lean_obj_arg, uint64_t);
extern lean_obj_res lgtk_wl_lean_send(b_lean_obj_arg, b_lean_obj_arg, uint32_t, uint32_t, uint64_t);
extern lean_obj_res lgtk_wl_lean_pipe(b_lean_obj_arg, uint64_t);
extern lean_obj_res lgtk_wl_lean_pipe_read(b_lean_obj_arg, uint64_t, uint32_t);
extern lean_obj_res lgtk_wl_lean_sink(b_lean_obj_arg, uint64_t);
extern lean_obj_res lgtk_wl_lean_sink_write(b_lean_obj_arg, uint64_t, b_lean_obj_arg, uint32_t, uint32_t);
extern lean_obj_res lgtk_wl_lean_sink_close(b_lean_obj_arg, uint64_t);

#define CHECK(test) do { if (!(test)) { \
    fprintf(stderr, "shim error path at %d: %s\n", __LINE__, #test); exit(1); \
} } while (0)

/* The errno of a refusal, 0 for a success. */
static int code(lean_obj_arg r) {
    int n = lean_io_result_is_ok(r) ? 0
        : (int)lean_ctor_get_uint32(lean_io_result_get_error(r), sizeof(void *));
    lean_dec(r);
    return n;
}

static lean_object *value(lean_obj_arg r) {
    CHECK(lean_io_result_is_ok(r));
    lean_object *v = lean_io_result_get_value(r);
    lean_inc(v);
    lean_dec(r);
    return v;
}

static long number(lean_obj_arg r) {
    lean_object *v = value(r);
    CHECK(lean_is_scalar(v));
    return (long)lean_unbox(v);
}

static lean_object *bytes(const void *s, size_t n) {
    lean_object *b = lean_alloc_sarray(1, n, n);
    if (n) memcpy(lean_sarray_cptr(b), s, n);
    return b;
}

/* Failures of the calls of the pipes and of the peer, which only this program is linked for
   (scripts/sanitize.sh). Each is one errno for the next call, 0 for none. */
static int pipe2_code, sigmask_code, write_code, wait_code, option_code;
static int planned(int *code) { errno = *code; *code = 0; return errno; }
int __real_pipe2(int *, int);
int __wrap_pipe2(int *fds, int flags) { return planned(&pipe2_code) ? -1 : __real_pipe2(fds, flags); }
int __real_getsockopt(int, int, int, void *, socklen_t *);
int __wrap_getsockopt(int fd, int level, int name, void *out, socklen_t *size) {
    return planned(&option_code) ? -1 : __real_getsockopt(fd, level, name, out, size);
}
int __real_pthread_sigmask(int, const sigset_t *, sigset_t *);
int __wrap_pthread_sigmask(int how, const sigset_t *set, sigset_t *old) {
    int code = planned(&sigmask_code);
    return code ? code : __real_pthread_sigmask(how, set, old);
}
ssize_t __real_write(int, const void *, size_t);
ssize_t __wrap_write(int fd, const void *p, size_t n) {
    if (write_code == SHORT) { write_code = 0; return 0; }
    return planned(&write_code) ? -1 : __real_write(fd, p, n);
}
int __real_sigtimedwait(const sigset_t *, siginfo_t *, const struct timespec *);
int __wrap_sigtimedwait(const sigset_t *set, siginfo_t *info, const struct timespec *t) {
    return planned(&wait_code) ? -1 : __real_sigtimedwait(set, info, t);
}

static int lowest(void) {
    int fd = fcntl(0, F_DUPFD, 0L);
    CHECK(fd >= 0 && close(fd) == 0);
    return fd;
}

static void sockets(void) {
    int before = lowest();
    lgtk_fault("clock_gettime", 1, EINVAL);
    CHECK(code(lgtk_clock()) == EINVAL);
    static const int codes[] = { ENOMEM, EINTR };
    for (int i = 0; i < 2; i++) {
        lgtk_fault("poll", 1, codes[i]);
        lean_object *r = lgtk_poll(UINT32_MAX, UINT32_MAX, 0, 0, 0);
        CHECK(i ? number(r) == 0x1010 : code(r) == ENOMEM);
        lgtk_fault("ppoll", 1, codes[i]);
        r = lgtk_wait(UINT32_MAX, UINT32_MAX, 0, 0, 0);
        CHECK(i ? number(r) == 0x1010 : code(r) == ENOMEM);
        lgtk_fault("ppoll", 1, codes[i]);
        r = lgtk_wait3(UINT32_MAX, UINT32_MAX, UINT32_MAX, 0, 0, 0);
        CHECK(i ? number(r) == 0x101010 : code(r) == ENOMEM);
    }
    lean_object *path = bytes("/nowhere", 9);
    lgtk_fault("socket", 1, EMFILE);
    CHECK(code(lgtk_connect(path)) == EMFILE);
    CHECK(code(lgtk_connect(path)) == ENOENT);
    static const int refused[] = { EINTR, EAGAIN, ECONNREFUSED, EACCES };
    for (size_t i = 0; i < sizeof refused / sizeof *refused; i++) {
        lgtk_fault("connect", 1, refused[i]);
        CHECK(code(lgtk_connect(path)) == refused[i] && lowest() == before);
        lgtk_fault("connect", 1, refused[i]);
        CHECK(code(lgtk_connect_display(0)) == refused[i] && lowest() == before);
    }
    /* A failed close does not replace the reason. */
    lgtk_fault("connect", 1, EINTR);
    lgtk_fault("close", 1, EIO);
    CHECK(code(lgtk_connect_display(0)) == EINTR && lowest() == before);
    lean_dec(path);
    lgtk_fault("socket", 1, EMFILE);
    CHECK(code(lgtk_connect_display(0)) == EMFILE);
    /* The exact address, with one NUL and no byte after it. Nothing here connects. The names are those
       of LeanGtk.Driver.Posix.displayName. */
    static const struct { uint32_t number; const char *name; } displays[] = {
        {0, "/tmp/.X11-unix/X0"}, {10, "/tmp/.X11-unix/X10"}, {99, "/tmp/.X11-unix/X99"},
        {0x7fffffff, "/tmp/.X11-unix/X2147483647"}, {0x80000000, "/tmp/.X11-unix/X2147483648"},
        {UINT32_MAX, "/tmp/.X11-unix/X4294967295"} };
    for (size_t i = 0; i < sizeof displays / sizeof *displays; i++) {
        size_t n = strlen(displays[i].name) + 1;
        lgtk_fault("connect", 1, ECONNREFUSED);
        CHECK(code(lgtk_connect_display(displays[i].number)) == ECONNREFUSED);
        CHECK(lgtk_fault_address.sun_family == AF_UNIX);
        CHECK(lgtk_fault_address_size == offsetof(struct sockaddr_un, sun_path) + n);
        CHECK(!memcmp(lgtk_fault_address.sun_path, displays[i].name, n));
        CHECK((unsigned char)lgtk_fault_address.sun_path[n] == 0xAA);
    }
    CHECK(!lgtk_faults_left());
    int fd = dup(0);
    lgtk_fault("close", 1, EIO);
    CHECK(code(lgtk_close((uint32_t)fd)) == EIO);
    CHECK(lowest() == before);
}

/* One font file. Calls in order: openat2 of the directory and of the file (syscall), fstat of
   the pinned file, open, fstat of what was opened, read, and fstat again. */
static void fonts(const char *dir) {
    char file[PATH_MAX];
    snprintf(file, sizeof file, "%s/a.ttf", dir);
    int fd = open(file, O_WRONLY | O_CREAT | O_EXCL, 0600), before;
    CHECK(fd >= 0 && write(fd, "0123456789", 10) == 10 && close(fd) == 0);
    before = lowest();
    lean_object *path = lean_mk_string(dir), *suffix = lean_mk_string(".ttf");
    static const struct { const char *call; int nth, fault, want; } plan[] = {
        {"syscall", 1, EACCES, EACCES}, {"syscall", 2, EACCES, EACCES},
        {"fdopendir", 1, ENOMEM, ENOMEM}, {"readdir", 1, EIO, EIO}, {"closedir", 1, EIO, EIO},
        {"fstat", 1, EIO, EIO}, {"open", 1, EACCES, EACCES}, {"fstat", 2, EIO, ESTALE},
        {"read", 1, EIO, EIO}, {"read", 1, 0, ESTALE}, {"fstat", 3, EIO, ESTALE},
        {"syscall", 2, EXDEV, 0}, {"syscall", 2, ELOOP, 0}, {"read", 1, SHORT, 0} };
    for (size_t i = 0; i < sizeof plan / sizeof *plan; i++) {
        lgtk_fault(plan[i].call, plan[i].nth, plan[i].fault);
        lean_object *r = lgtk_read_fonts(path, suffix, 100, 100);
        if (plan[i].want) CHECK(code(r) == plan[i].want);
        else {
            lean_object *found = value(r); /* another file system or a link is passed over */
            CHECK(lean_array_size(found) == (plan[i].fault == SHORT));
            if (plan[i].fault == SHORT) {
                lean_object *data = lean_ctor_get(lean_array_get_core(found, 0), 1);
                CHECK(lean_sarray_size(data) == 10 && !memcmp(lean_sarray_cptr(data), "0123456789", 10));
            }
            lean_dec(found);
        }
        CHECK(!lgtk_faults_left() && lowest() == before);
    }
    lean_dec(path);
    lean_dec(suffix);
    CHECK(unlink(file) == 0);
}

static void shared(void) {
    int before = lowest(), end[2];
    char seen[8];
    static const struct { const char *call; int code; } plan[] = {
        {"malloc", ENOMEM}, {"syscall", ENFILE}, {"fallocate", ENOSPC}, {"fcntl", EPERM} };
    for (int i = 0; i < 4; i++) {
        lgtk_fault(plan[i].call, 1, plan[i].code);
        CHECK(code(lgtk_shm_create(8)) == plan[i].code && lowest() == before);
    }
    lean_object *s = value(lgtk_shm_create(8)), *data = bytes("abcdefgh", 8);
    lgtk_fault("pwrite", 1, EINTR);
    CHECK(code(lgtk_shm_write(s, 0, data)) == 0);
    CHECK(pread(before, seen, 8, 0) == 8 && !memcmp(seen, "abcdefgh", 8));
    lean_dec(data);
    data = bytes("ABCDEFGH", 8);
    lgtk_fault("pwrite", 1, SHORT); /* the rest goes where the first part ended */
    CHECK(code(lgtk_shm_write(s, 0, data)) == 0);
    CHECK(pread(before, seen, 8, 0) == 8 && !memcmp(seen, "ABCDEFGH", 8));
    lgtk_fault("pwrite", 1, ENOSPC);
    CHECK(code(lgtk_shm_write(s, 0, data)) == ENOSPC);
    lgtk_fault("pwrite", 1, 0);
    CHECK(code(lgtk_shm_write(s, 0, data)) == EIO);
    CHECK(socketpair(AF_UNIX, SOCK_STREAM, 0, end) == 0);
    lgtk_fault("sendmsg", 1, EINTR);
    CHECK(number(lgtk_shm_send(s, (uint32_t)end[0], data)) == 0);
    CHECK(code(lgtk_shm_send(s, UINT32_MAX, data)) == EBADF);
    close(end[0]); close(end[1]);
    lean_dec(data);
    lean_dec(s);
    CHECK(!lgtk_faults_left() && lowest() == before);
}

/* What the kernel never sends, but the shim must survive. */
static void controls(int socket) {
    union { struct cmsghdr head; char data[CMSG_SPACE(2 * sizeof(int))]; } c;
    uint8_t byte;
    int fds[LGTK_WL_FDS];
    size_t n, count;
    static const struct { size_t size; ssize_t bytes; int want; } plan[] = {
        {CMSG_LEN(0) - 1, 1, EPROTO}, {CMSG_LEN(0), 1, EPROTO}, /* no header, no descriptor */
        {CMSG_LEN(5), 1, EPROTO},                               /* one and a quarter */
        {CMSG_LEN(sizeof(int)), 0, EPROTO},                     /* a descriptor without a byte */
        {CMSG_LEN(sizeof(int)), 1, 0} };
    for (size_t i = 0; i < sizeof plan / sizeof *plan; i++) {
        int gift = dup(0);
        memset(&c, 0, sizeof c);
        c.head.cmsg_level = SOL_SOCKET;
        c.head.cmsg_type = SCM_RIGHTS;
        c.head.cmsg_len = plan[i].size;
        memcpy(CMSG_DATA(&c.head), &gift, sizeof gift);
        lgtk_fault_control(&c, sizeof c, plan[i].bytes);
        CHECK(lgtk_wl_recv(socket, &byte, 1, &n, fds, LGTK_WL_FDS, &count) == plan[i].want);
        if (plan[i].want) CHECK(!n && !count);
        else { CHECK(n == 1 && count == 1 && fds[0] == gift); lgtk_wl_discard(fds, 1); }
        if (plan[i].size < CMSG_LEN(sizeof(int))) close(gift); /* never handed over */
        CHECK(fcntl(gift, F_GETFD, 0L) == -1);
    }
#ifdef SCM_PIDFD
    /* A process descriptor nobody asked for is closed too. */
    int gift = dup(0);
    memset(&c, 0, sizeof c);
    c.head = (struct cmsghdr){ CMSG_LEN(sizeof(int)), SOL_SOCKET, SCM_PIDFD };
    memcpy(CMSG_DATA(&c.head), &gift, sizeof gift);
    lgtk_fault_control(&c, sizeof c, 1);
    CHECK(lgtk_wl_recv(socket, &byte, 1, &n, fds, LGTK_WL_FDS, &count) == EPROTO);
    CHECK(!n && !count && fcntl(gift, F_GETFD, 0L) == -1);
#endif
}

static void transport(void) {
    int before = lowest(), end[2], fd;
    uint8_t b[4] = "xyz";
    size_t n;
    lgtk_wl_pool pool = {0};
    CHECK(socketpair(AF_UNIX, SOCK_STREAM, 0, end) == 0);
    CHECK(lgtk_wl_send(end[0], b, 1, NULL, 0, NULL) == EINVAL);
    CHECK(lgtk_wl_send(end[0], NULL, 1, NULL, 0, &n) == EINVAL);
    CHECK(lgtk_wl_send(end[0], b, LGTK_WL_CHUNK + 1, NULL, 0, &n) == EINVAL);
    CHECK(lgtk_wl_send(end[0], b, 1, NULL, 1, &n) == EINVAL);
    CHECK(lgtk_wl_recv(end[0], b, 1, NULL, NULL, 0, &n) == EINVAL);
    CHECK(lgtk_wl_recv(end[0], b, 1, &n, NULL, 0, NULL) == EINVAL);
    size_t count;
    CHECK(lgtk_wl_recv(end[0], b, 0, &n, NULL, 0, &count) == EINVAL);
    CHECK(lgtk_wl_recv(end[0], b, 1, &n, NULL, 1, &count) == EINVAL);
    lgtk_fault("sendmsg", 1, 0);
    CHECK(lgtk_wl_send(end[0], b, 1, NULL, 0, &n) == EIO && !n);
    controls(end[1]);
    static const struct { const char *call; int code; } create[] = {
        {"syscall", ENFILE}, {"ftruncate", EINVAL}, {"fcntl", EPERM} };
    for (int i = 0; i < 3; i++) {
        lgtk_fault(create[i].call, 1, create[i].code);
        CHECK(lgtk_wl_pool_create(&pool, 4, 4) == create[i].code && !pool.size);
    }
    static const struct { const char *call; int fault, want; } take[] = {
        {"fstat", EIO, EIO}, {"fstatfs", EIO, EIO}, {"fstatfs", SHORT, ENOTSUP},
        {"pread", EIO, EIO}, {"pread", 0, EIO}, {"close", EIO, EIO}, {"pread", SHORT, 0} };
    for (size_t i = 0; i < sizeof take / sizeof *take; i++) {
        CHECK(lgtk_wl_pool_create(&pool, 4, 4) == 0 && lgtk_wl_pool_write(&pool, 0, b, 4) == 0);
        uint8_t out[4] = {0};
        fd = dup(pool.fd);
        lgtk_fault(take[i].call, 1, take[i].fault);
        CHECK(lgtk_wl_take_bytes(&fd, out, 4, 4) == take[i].want && fd == -1);
        if (!take[i].want) CHECK(!memcmp(out, b, 4));
        CHECK(lgtk_wl_pool_destroy(&pool) == 0);
    }
    fd = -1;
    CHECK(lgtk_wl_take_bytes(&fd, b, 4, 4) == EBADF && lgtk_wl_take_bytes(NULL, b, 4, 4) == EBADF);
    CHECK(lgtk_wl_pool_create(&pool, 4, 4) == 0);
    CHECK(lgtk_wl_pool_write(&pool, 0, b, 0) == EINVAL && lgtk_wl_pool_write(NULL, 0, b, 1) == EINVAL);
    lgtk_fault("pwrite", 1, ENOSPC);
    CHECK(lgtk_wl_pool_write(&pool, 0, b, 4) == ENOSPC);
    lgtk_fault("pwrite", 1, 0);
    CHECK(lgtk_wl_pool_write(&pool, 0, b, 4) == EIO);
    lgtk_fault("pwrite", 1, SHORT);
    CHECK(lgtk_wl_pool_write(&pool, 0, b, 4) == 0);
    CHECK(pread(pool.fd, end, 0, 0) == 0);
    lgtk_fault("close", 1, EIO);
    CHECK(lgtk_wl_pool_destroy(&pool) == EIO && pool.fd == -1 && !pool.size);
    close(end[0]); close(end[1]);
    CHECK(!lgtk_faults_left() && lowest() == before);
}

/* The error of an Except, or -1 for a number. */
static int refused(lean_obj_arg r) {
    lean_object *v = value(r);
    int n = lean_obj_tag(v) ? -1 : (int)lean_unbox_uint32(lean_ctor_get(v, 0));
    lean_dec(v);
    return n;
}

static void pipes(void) {
    int before = lowest(), in, out, kind, ended;
    uint8_t b[4] = "xyz";
    size_t n;
    CHECK(signal(SIGPIPE, SIG_DFL) != SIG_ERR);
    CHECK(lgtk_wl_pipe(NULL, &out) == EINVAL && lgtk_wl_pipe(&in, NULL) == EINVAL);
    pipe2_code = EMFILE;
    CHECK(lgtk_wl_pipe(&in, &out) == EMFILE && in == -1 && out == -1 && lowest() == before);
    lgtk_fault("fcntl", 1, EPERM); /* the reader stays blocking: neither end is kept */
    CHECK(lgtk_wl_pipe(&in, &out) == EPERM && in == -1 && out == -1);
    CHECK(fcntl(before, F_GETFD, 0L) == -1 && fcntl(before + 1, F_GETFD, 0L) == -1);
    CHECK(lgtk_wl_pipe(&in, &out) == 0);
    CHECK(lgtk_wl_pipe_read(in, b, 1, NULL, &ended) == EINVAL && lgtk_wl_pipe_read(in, b, 1, &n, NULL) == EINVAL);
    CHECK(lgtk_wl_pipe_read(in, NULL, 1, &n, &ended) == EINVAL && lgtk_wl_pipe_read(in, b, 0, &n, &ended) == EINVAL);
    CHECK(lgtk_wl_pipe_read(in, b, LGTK_WL_CHUNK + 1, &n, &ended) == EINVAL);
    lgtk_fault("read", 1, EINTR);
    CHECK(lgtk_wl_pipe_read(in, b, 1, &n, &ended) == 0 && !n && !ended);
    lgtk_fault("read", 1, EIO);
    CHECK(lgtk_wl_pipe_read(in, b, 1, &n, &ended) == EIO && !n && !ended);
    CHECK(lgtk_wl_sink_prepare(out, NULL) == EINVAL);
    lgtk_fault("fstat", 1, EIO);
    CHECK(lgtk_wl_sink_prepare(out, &kind) == EIO);
    for (int nth = 1; nth < 3; nth++) {
        lgtk_fault("fcntl", nth, EPERM);
        CHECK(lgtk_wl_sink_prepare(out, &kind) == EPERM);
    }
    CHECK(lgtk_wl_sink_write(out, 0, b, 1, NULL) == EINVAL && lgtk_wl_sink_write(out, 0, NULL, 1, &n) == EINVAL);
    CHECK(lgtk_wl_sink_write(out, 0, b, 0, &n) == EINVAL);
    CHECK(lgtk_wl_sink_write(out, 0, b, LGTK_WL_CHUNK + 1, &n) == EINVAL);
    CHECK(lgtk_wl_sink_write(out, 1, b, 1, &n) == ENOTSOCK && !n);
    write_code = SHORT;
    CHECK(lgtk_wl_sink_write(out, 0, b, 1, &n) == EIO && !n);
    write_code = EINTR;
    CHECK(lgtk_wl_sink_write(out, 0, b, 1, &n) == EINTR && !n);
    sigmask_code = EINVAL; /* not protected, so not written */
    CHECK(lgtk_wl_sink_write(out, 0, b, 1, &n) == EINVAL && !n);
    CHECK(lgtk_wl_pipe_read(in, b, 1, &n, &ended) == 0 && !n && !ended);
    close(in);
    wait_code = EINTR; /* asked again, or the signal would end this process */
    CHECK(lgtk_wl_sink_write(out, 0, b, 1, &n) == EPIPE && !n && !wait_code);
    close(out);
    CHECK(!lgtk_faults_left() && lowest() == before);
}

/* A queued descriptor for the endpoint, from the other side of its socket. */
static void queued(lean_object *h, int peer, int fd) {
    size_t n;
    CHECK(lgtk_wl_send(peer, (const uint8_t *)"!", 1, &fd, 1, &n) == 0);
    close(fd);
    lean_dec(value(lgtk_wl_lean_recv(h, 8)));
}

static void transfers(lean_object *h, int peer, lean_object *data) {
    const uint64_t key = UINT64_C(1) << 63;
    int before = lowest();
    pipe2_code = EMFILE; /* the key and the place are still free */
    CHECK(code(lgtk_wl_lean_pipe(h, key | 1)) == EMFILE && code(lgtk_wl_lean_pipe(h, key | 1)) == 0);
    lgtk_fault("read", 1, EIO);
    CHECK(code(lgtk_wl_lean_pipe_read(h, key | 1, 8)) == EIO);
    lgtk_fault("sendmsg", 1, EAGAIN); /* the write end waits for the next try */
    CHECK(number(lgtk_wl_lean_send(h, data, 0, 4, key | 1)) == 0);
    /* The first sink cannot be prepared, and what closing says is not our error. */
    queued(h, peer, dup(peer));
    lgtk_fault("fstat", 1, EIO);
    CHECK(refused(lgtk_wl_lean_sink(h, 1)) == EIO);
    queued(h, peer, dup(peer));
    lgtk_fault("close", 1, EIO);
    CHECK(code(lgtk_wl_lean_take(h, 0)) == 0);
    int fd = open("/dev/null", O_WRONLY);
    queued(h, peer, fd);
    CHECK(refused(lgtk_wl_lean_sink(h, 1)) == -1);
    write_code = ENOSPC;
    CHECK(refused(lgtk_wl_lean_sink_write(h, 1, data, 0, 4)) == ENOSPC);
    write_code = EINTR;
    CHECK(refused(lgtk_wl_lean_sink_write(h, 1, data, 0, 4)) == -1);
    lgtk_fault("close", 1, EIO);
    CHECK(code(lgtk_wl_lean_sink_close(h, 1)) == 0 && code(lgtk_wl_lean_sink_close(h, 1)) == ENOENT);
    CHECK(lowest() == before + 2); /* the pipe, which the endpoint closes at its end */
}

static void endpoint(const char *dir) {
    struct sockaddr_un addr = { .sun_family = AF_UNIX };
    int before = lowest(), listener = socket(AF_UNIX, SOCK_STREAM, 0);
    CHECK(snprintf(addr.sun_path, sizeof addr.sun_path, "%s/s", dir) < (int)sizeof addr.sun_path);
    CHECK(bind(listener, (struct sockaddr *)&addr, sizeof addr) == 0 && listen(listener, 1) == 0);
    lean_object *path = bytes(addr.sun_path, strlen(addr.sun_path));
    lean_object *none = bytes(NULL, 0), *lengthy = lean_alloc_sarray(1, 200, 200);
    memset(lean_sarray_cptr(lengthy), '/', 200);
    CHECK(code(lgtk_wl_lean_open(none, 8)) == EINVAL && code(lgtk_wl_lean_open(lengthy, 8)) == EINVAL);
    lean_dec(none);
    lean_dec(lengthy);
    static const struct { const char *call; int code; } open[] = {
        {"calloc", ENOMEM}, {"pthread_mutex_init", EAGAIN}, {"socket", EMFILE} };
    for (int i = 0; i < 3; i++) {
        lgtk_fault(open[i].call, 1, open[i].code);
        CHECK(code(lgtk_wl_lean_open(path, 8)) == open[i].code && lowest() == before + 1);
    }
    lean_object *h = value(lgtk_wl_lean_open(path, 8)), *data = bytes("abcd", 4);
    int peer = accept(listener, NULL, NULL);
    CHECK(peer >= 0);
    /* A handle of another kind is refused before it is used. */
    lean_object *other = value(lgtk_shm_create(1));
    lean_object *wrong[] = { lean_box(0), data, other };
    for (int i = 0; i < 3; i++) {
        CHECK(code(lgtk_wl_lean_close(wrong[i])) == EBADF);
        CHECK(code(lgtk_wl_lean_send(wrong[i], data, 0, 1, 0)) == EBADF);
    }
    lean_dec(other);
    lgtk_fault("poll", 1, ENOMEM);
    CHECK(code(lgtk_wl_lean_poll(h, 0, 0, UINT32_MAX)) == ENOMEM);
    lgtk_fault("poll", 1, EINTR);
    CHECK(number(lgtk_wl_lean_poll(h, 1, 0, UINT32_MAX)) == 0);
    /* A kernel that does not name the peer is no error. The next call has the answer. */
    for (int i = 0; i < 2; i++) {
        option_code = i ? 0 : ENOPROTOOPT;
        lean_object *who = value(lgtk_wl_lean_peer(h));
        CHECK(lean_unbox_uint64(who) == (i ? (uint64_t)getuid() << 32 | (uint32_t)getpid() : 0));
        lean_dec(who);
    }
    lgtk_fault("recvmsg", 1, EINTR);
    CHECK(number(lgtk_wl_lean_recv(h, 8)) == 0);
    lgtk_fault("sendmsg", 1, EAGAIN);
    CHECK(number(lgtk_wl_lean_send(h, data, 0, 4, 0)) == 0);
    /* A pool that could not be made or closed does not use up the budget or the table. */
    lgtk_fault("syscall", 1, ENFILE);
    CHECK(code(lgtk_wl_lean_alloc(h, 1, 8)) == ENFILE);
    CHECK(code(lgtk_wl_lean_alloc(h, 1, 8)) == 0);
    lgtk_fault("pwrite", 1, ENOSPC);
    CHECK(code(lgtk_wl_lean_write(h, 1, 0, data)) == ENOSPC);
    lgtk_fault("close", 1, EIO);
    CHECK(code(lgtk_wl_lean_dispose(h, 1)) == EIO && code(lgtk_wl_lean_dispose(h, 1)) == ENOENT);
    CHECK(code(lgtk_wl_lean_alloc(h, 2, 4)) == 0 && code(lgtk_wl_lean_alloc(h, 3, 4)) == 0);
    CHECK(code(lgtk_wl_lean_send(h, data, 0, 4, 9)) == ENOENT);
    transfers(h, peer, data);
    /* A lost connection releases everything, once. */
    lgtk_fault("recvmsg", 1, ECONNRESET);
    CHECK(code(lgtk_wl_lean_recv(h, 8)) == ECONNRESET && code(lgtk_wl_lean_recv(h, 8)) == EBADF);
    CHECK(code(lgtk_wl_lean_close(h)) == 0);
    lean_dec(h);
    close(peer);
    /* Errors of the socket's and of a pool's close are reported, and the rest is closed. */
    for (int nth = 1; nth < 3; nth++) {
        h = value(lgtk_wl_lean_open(path, 8));
        peer = accept(listener, NULL, NULL);
        CHECK(code(lgtk_wl_lean_alloc(h, 1, 8)) == 0);
        lgtk_fault("close", nth, EIO);
        CHECK(code(lgtk_wl_lean_close(h)) == EIO && code(lgtk_wl_lean_close(h)) == 0);
        lean_dec(h);
        close(peer);
    }
    lean_dec(data);
    lean_dec(path);
    close(listener);
    unlink(addr.sun_path);
    CHECK(!lgtk_faults_left() && lowest() == before);
}

int main(int argc, char **argv) {
    CHECK(argc == 2);
    lean_initialize_runtime_module();
    alarm(20);
    sockets();
    fonts(argv[1]);
    shared();
    transport();
    pipes();
    endpoint(argv[1]);
    puts("Linux shims: provoked failures OK");
    return 0;
}
