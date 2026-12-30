/* Plan.md §3.4, §4.10. Exercise the real Lean runtime ABI and a private
   AF_UNIX listener. No compositor, display variables or inherited FDs. */
#define _GNU_SOURCE
#include "lgtk_wl.h"
#include <lean/lean.h>
#include <assert.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <unistd.h>

extern void lean_initialize_runtime_module(void);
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
extern lean_obj_res lgtk_wl_lean_pipe_drop(b_lean_obj_arg, uint64_t);
extern lean_obj_res lgtk_wl_lean_sink(b_lean_obj_arg, uint64_t);
extern lean_obj_res lgtk_wl_lean_sink_write(b_lean_obj_arg, uint64_t, b_lean_obj_arg, uint32_t, uint32_t);
extern lean_obj_res lgtk_wl_lean_sink_close(b_lean_obj_arg, uint64_t);

static int fd_count(void) {
    DIR *d = opendir("/proc/self/fd");
    assert(d);
    int n = 0;
    while (readdir(d)) ++n;
    assert(closedir(d) == 0);
    return n;
}

static lean_object *bytes(const char *s, size_t n) {
    lean_object *b = lean_alloc_sarray(1, n, n);
    memcpy(lean_sarray_cptr(b), s, n);
    return b;
}

static int ok(lean_obj_arg r) {
    int success = lean_io_result_is_ok(r);
    lean_dec(r);
    return success;
}

static lean_object *unwrap(lean_obj_arg r) {
    assert(lean_io_result_is_ok(r));
    lean_object *v = lean_io_result_get_value(r);
    lean_inc(v);
    lean_dec(r);
    return v;
}

static uint32_t number(lean_obj_arg r) {
    lean_object *v = unwrap(r);
    uint32_t n = lean_unbox_uint32(v);
    lean_dec(v);
    return n;
}

static void check_bytes(lean_object *b, const char *s, size_t n) {
    assert(lean_sarray_size(b) == n && !memcmp(lean_sarray_cptr(b), s, n));
}

static void receive(lean_object *h, const char *s, uint32_t depth) {
    assert(number(lgtk_wl_lean_poll(h, 0, 100, UINT32_MAX)) & 5);
    lean_object *v = unwrap(lgtk_wl_lean_recv(h, 64));
    assert(!lean_is_scalar(v) && lean_obj_tag(v) == 1);
    lean_object *pair = lean_ctor_get(v, 0);
    check_bytes(lean_ctor_get(pair, 0), s, strlen(s));
    assert(lean_unbox_uint32(lean_ctor_get(pair, 1)) == depth);
    lean_dec(v);
}

static void offer(int peer, int fd, size_t count) {
    int fds[LGTK_WL_FDS];
    for (size_t i = 0; i < count; ++i) fds[i] = fd;
    size_t sent;
    assert(lgtk_wl_send(peer, (const uint8_t *)"!", 1, fds, count, &sent) == 0 && sent == 1);
}

static void pools(lean_object *h, int peer) {
    uint64_t key = UINT64_C(0x100000001);
    lean_object *data = bytes("abcd", 4);
    assert(!ok(lgtk_wl_lean_alloc(h, 0, 1)));
    assert(ok(lgtk_wl_lean_alloc(h, key, 8)));
    assert(!ok(lgtk_wl_lean_alloc(h, key, 1)));
    assert(!ok(lgtk_wl_lean_alloc(h, key+1, 9))); /* aggregate budget */
    assert(ok(lgtk_wl_lean_alloc(h, key+1, 4)));
    assert(!ok(lgtk_wl_lean_alloc(h, key+2, 1))); /* table full */
    assert(!ok(lgtk_wl_lean_write(h, 1, 0, data))); /* truncated key */
    assert(!ok(lgtk_wl_lean_write(h, key, UINT32_MAX, data)));
    assert(!ok(lgtk_wl_lean_write(h, key, 5, data)));
    assert(ok(lgtk_wl_lean_write(h, key, 4, data)));
    assert(!ok(lgtk_wl_lean_send(h, data, 2, 3, key)));
    assert(!ok(lgtk_wl_lean_send(h, data, UINT32_MAX, 2, key)));
    assert(number(lgtk_wl_lean_send(h, data, 1, 2, key)) == 2);
    assert(ok(lgtk_wl_lean_dispose(h, key)));
    assert(!ok(lgtk_wl_lean_dispose(h, key)));
    assert(!ok(lgtk_wl_lean_send(h, data, 0, 1, key)));
    assert(!ok(lgtk_wl_lean_alloc(h, key, 1)));
    assert(ok(lgtk_wl_lean_alloc(h, key+2, 12)));
    uint8_t buf[8];
    int fd;
    size_t n, count;
    assert(lgtk_wl_recv(peer, buf, sizeof(buf), &n, &fd, 1, &count) == 0);
    assert(n == 2 && !memcmp(buf, "bc", 2) && count == 1);
    assert(lgtk_wl_take_bytes(&fd, buf, 8, 8) == 0 && !memcmp(buf, "\0\0\0\0abcd", 8));
    assert(number(lgtk_wl_lean_send(h, data, 3, 1, 0)) == 1);
    assert(lgtk_wl_recv(peer, buf, sizeof(buf), &n, NULL, 0, &count) == 0);
    assert(n == 1 && buf[0] == 'd' && count == 0);
    lean_dec(data);
}

static void queue(lean_object *h, int peer, int fd) {
    int before = fd_count();
    assert(!ok(lgtk_wl_lean_take(h, 0)));
    assert(!ok(lgtk_wl_lean_recv(h, 0)));
    assert(!ok(lgtk_wl_lean_recv(h, LGTK_WL_CHUNK + 1)));
    assert(unwrap(lgtk_wl_lean_recv(h, 1)) == lean_box(0));
    assert(number(lgtk_wl_lean_poll(h, 0, 0, UINT32_MAX)) == 0);
    assert(number(lgtk_wl_lean_poll(h, 1, 0, UINT32_MAX)) == 2);
    assert(!ok(lgtk_wl_lean_poll(h, 0, UINT32_MAX, UINT32_MAX)));
    /* The ear of the caller: silent, rung, and beside a writable socket. The shim does not read it. */
    int ear[2];
    assert(socketpair(AF_UNIX, SOCK_STREAM | SOCK_NONBLOCK, 0, ear) == 0);
    assert(number(lgtk_wl_lean_poll(h, 0, 0, (uint32_t)ear[0])) == 0);
    assert(write(ear[1], "x", 1) == 1);
    assert(number(lgtk_wl_lean_poll(h, 0, 60000, (uint32_t)ear[0])) == 4096);
    assert(number(lgtk_wl_lean_poll(h, 1, 0, (uint32_t)ear[0])) == (4096 | 2));
    char rung[2];
    assert(read(ear[0], rung, 2) == 1);
    assert(number(lgtk_wl_lean_poll(h, 0, 0, (uint32_t)ear[0])) == 0);
    close(ear[0]);
    close(ear[1]);
    offer(peer, peer, 1);
    receive(h, "!", 1);
    offer(peer, fd, 3);
    receive(h, "!", 4);
    assert(fd_count() == before + 4);
    assert(!ok(lgtk_wl_lean_take(h, 1))); /* socket, not a keymap */
    lean_object *text = unwrap(lgtk_wl_lean_take(h, 3));
    check_bytes(text, "map", 3);
    lean_dec(text);
    assert(!ok(lgtk_wl_lean_take(h, UINT32_MAX)));
    assert(ok(lgtk_wl_lean_take(h, 0)));
    assert(fd_count() == before);
}

#define PIPE_KEY (UINT64_C(1) << 63)

/* Except.ok n is n, Except.error code is -code. */
static long outcome(lean_obj_arg r) {
    lean_object *v = unwrap(r);
    long n = (long)lean_unbox_uint32(lean_ctor_get(v, 0));
    if (lean_obj_tag(v) == 0) { assert(n); n = -n; }
    lean_dec(v);
    return n;
}

static uint32_t ready(lean_object *h) { return number(lgtk_wl_lean_poll(h, 0, 0, UINT32_MAX)); }

/* Send one descriptor to the endpoint, and close it here. */
static void give(lean_object *h, int peer, int fd) {
    offer(peer, fd, 1);
    assert(close(fd) == 0);
    receive(h, "!", 1);
}

/* What a read gives: the length, or -1 for nothing now. */
static long take_some(lean_object *h, uint64_t key, uint32_t cap, char *out) {
    lean_object *v = unwrap(lgtk_wl_lean_pipe_read(h, key, cap));
    if (lean_is_scalar(v)) return -1;
    lean_object *b = lean_ctor_get(v, 0);
    size_t n = lean_sarray_size(b);
    assert(n <= cap);
    memcpy(out, lean_sarray_cptr(b), n);
    lean_dec(v);
    return (long)n;
}

static void incoming(lean_object *h, int peer) {
    int before = fd_count();
    lean_object *data = bytes("request", 7);
    char buf[8];
    assert(!ok(lgtk_wl_lean_pipe(h, 0)) && !ok(lgtk_wl_lean_pipe(h, 5))); /* a key of a pool */
    assert(!ok(lgtk_wl_lean_alloc(h, PIPE_KEY | 5, 1)));                  /* a key of a pipe */
    assert(ok(lgtk_wl_lean_pipe(h, PIPE_KEY | 1)) && fd_count() == before + 2);
    assert(!ok(lgtk_wl_lean_pipe(h, PIPE_KEY | 2)) && fd_count() == before + 2); /* one at a time */
    assert(!ok(lgtk_wl_lean_send(h, data, 0, 7, 1)) && !ok(lgtk_wl_lean_send(h, data, 0, 7, PIPE_KEY)));
    assert(!ok(lgtk_wl_lean_write(h, PIPE_KEY | 1, 0, data)));
    assert(!ok(lgtk_wl_lean_dispose(h, PIPE_KEY | 1)));
    /* A socket that is full takes nothing, and the write end stays for the next try. */
    lean_object *much = lean_alloc_sarray(1, LGTK_WL_CHUNK, LGTK_WL_CHUNK);
    memset(lean_sarray_cptr(much), '.', LGTK_WL_CHUNK);
    size_t filled = 0, n, count;
    for (uint32_t k; (k = number(lgtk_wl_lean_send(h, much, 0, LGTK_WL_CHUNK, 0))); ) filled += k;
    assert(number(lgtk_wl_lean_send(h, data, 0, 7, PIPE_KEY | 1)) == 0 && fd_count() == before + 2);
    int fd = -1;
    while (filled) {
        assert(lgtk_wl_recv(peer, lean_sarray_cptr(much), LGTK_WL_CHUNK, &n, NULL, 0, &count) == 0 && n);
        filled -= n;
    }
    lean_dec(much);
    assert(number(lgtk_wl_lean_send(h, data, 0, 7, PIPE_KEY | 1)) == 7);
    assert(fd_count() == before + 1); /* the write end is closed here once it is sent */
    assert(!ok(lgtk_wl_lean_send(h, data, 0, 7, PIPE_KEY | 1))); /* and cannot go twice */
    assert(ready(h) == 0 && take_some(h, PIPE_KEY | 1, 8, buf) == -1);
    assert(lgtk_wl_recv(peer, (uint8_t *)buf, 8, &n, &fd, 1, &count) == 0 && n == 7 && count == 1);
    assert(write(fd, "0123456789", 10) == 10 && ready(h) == 8);
    assert(!ok(lgtk_wl_lean_pipe_read(h, PIPE_KEY | 1, 0)));
    assert(!ok(lgtk_wl_lean_pipe_read(h, PIPE_KEY | 1, LGTK_WL_CHUNK + 1)));
    assert(!ok(lgtk_wl_lean_pipe_read(h, PIPE_KEY | 2, 8)) && !ok(lgtk_wl_lean_pipe_read(h, 0, 8)));
    assert(take_some(h, PIPE_KEY | 1, 8, buf) == 8 && !memcmp(buf, "01234567", 8));
    assert(close(fd) == 0 && ready(h) == 8);
    assert(take_some(h, PIPE_KEY | 1, 8, buf) == 2 && !memcmp(buf, "89", 2));
    for (int i = 0; i < 2; i++) assert(ready(h) == 8 && take_some(h, PIPE_KEY | 1, 8, buf) == 0);
    assert(!ok(lgtk_wl_lean_pipe_drop(h, 0)) && !ok(lgtk_wl_lean_pipe_drop(h, PIPE_KEY | 2)));
    assert(ok(lgtk_wl_lean_pipe_drop(h, PIPE_KEY | 1)) && !ok(lgtk_wl_lean_pipe_drop(h, PIPE_KEY | 1)));
    assert(fd_count() == before && ready(h) == 0);
    /* A key is used once. A pipe that was never sent has two ends to close. */
    assert(!ok(lgtk_wl_lean_pipe(h, PIPE_KEY | 1)) && ok(lgtk_wl_lean_pipe(h, PIPE_KEY | 2)));
    assert(ok(lgtk_wl_lean_pipe_drop(h, PIPE_KEY | 2)) && fd_count() == before);
    lean_dec(data);
}

static void outgoing(lean_object *h, int peer) {
    enum { MUCH = 1 << 20 };
    int before = fd_count(), p[2], end[2], more[8];
    char buf[8];
    lean_object *data = lean_alloc_sarray(1, MUCH, MUCH);
    uint8_t *raw = lean_sarray_cptr(data);
    for (size_t i = 0; i < MUCH; i++) raw[i] = (uint8_t)(i * 31 + i / 251);
    assert(!ok(lgtk_wl_lean_sink(h, 1))); /* nothing queued */
    assert(pipe2(p, O_CLOEXEC) == 0);
    give(h, peer, p[1]);
    assert(outcome(lgtk_wl_lean_sink(h, 1)) == 0 && fd_count() == before + 2);
    assert(!ok(lgtk_wl_lean_take(h, 0))); /* it left the queue */
    assert(!ok(lgtk_wl_lean_sink_write(h, 0, data, 0, 1)) && !ok(lgtk_wl_lean_sink_write(h, 2, data, 0, 1)));
    assert(!ok(lgtk_wl_lean_sink_write(h, 1, data, 0, 0)));
    assert(!ok(lgtk_wl_lean_sink_write(h, 1, data, MUCH - 1, 2)));
    assert(!ok(lgtk_wl_lean_sink_write(h, 1, data, UINT32_MAX, 2)));
    assert(!ok(lgtk_wl_lean_sink_write(h, 1, data, 0, LGTK_WL_CHUNK + 1)));
    /* A slow reader: full, nothing now, and the rest once it reads. */
    uint32_t out = 0, in = 0;
    int full = 0;
    static uint8_t seen[LGTK_WL_CHUNK];
    while (in < MUCH) {
        uint32_t part = MUCH - out < LGTK_WL_CHUNK ? MUCH - out : LGTK_WL_CHUNK;
        long n = part ? outcome(lgtk_wl_lean_sink_write(h, 1, data, out, part)) : 0;
        assert(n >= 0);
        out += (uint32_t)n;
        if (n) continue;
        if (part && !full++) assert(ready(h) == 0);
        ssize_t got = read(p[0], seen, sizeof(seen));
        assert(got > 0 && !memcmp(seen, raw + in, (size_t)got));
        in += (uint32_t)got;
    }
    assert(full && out == MUCH && ready(h) == 16);
    /* The reader leaves: an answer, not a signal and not an IO error. */
    assert(close(p[0]) == 0 && (ready(h) & 16));
    for (int i = 0; i < 2; i++) assert(outcome(lgtk_wl_lean_sink_write(h, 1, data, 0, 9)) == -EPIPE);
    assert(ok(lgtk_wl_lean_sink_close(h, 1)) && !ok(lgtk_wl_lean_sink_close(h, 1)));
    assert(!ok(lgtk_wl_lean_sink_close(h, 0)) && !ok(lgtk_wl_lean_sink_write(h, 1, data, 0, 1)));
    assert(fd_count() == before && ready(h) == 0);
    /* A key that was used closes the descriptor too. */
    give(h, peer, dup(peer));
    assert(!ok(lgtk_wl_lean_sink(h, 1)) && fd_count() == before);
    /* A socket, and a descriptor that takes no bytes at all. */
    assert(socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, end) == 0);
    give(h, peer, end[0]);
    assert(outcome(lgtk_wl_lean_sink(h, 2)) == 0);
    assert(outcome(lgtk_wl_lean_sink_write(h, 2, data, 1, 3)) == 3);
    assert(read(end[1], buf, 8) == 3 && !memcmp(buf, raw + 1, 3) && close(end[1]) == 0);
    assert(outcome(lgtk_wl_lean_sink_write(h, 2, data, 0, 9)) == -EPIPE);
    assert(ok(lgtk_wl_lean_sink_close(h, 2)));
    give(h, peer, open("/dev/null", O_RDONLY | O_CLOEXEC));
    assert(outcome(lgtk_wl_lean_sink(h, 3)) == 0);
    assert(outcome(lgtk_wl_lean_sink_write(h, 3, data, 0, 9)) == -EBADF);
    assert(ok(lgtk_wl_lean_sink_close(h, 3)));
    give(h, peer, open("/dev/null", O_PATH | O_CLOEXEC));
    assert(outcome(lgtk_wl_lean_sink(h, 4)) == -EBADF && fd_count() == before);
    /* Eight at once, each with its own bit. The ninth is refused and closed. */
    for (int i = 0; i < 8; i++) {
        assert(pipe2(p, O_CLOEXEC) == 0);
        more[i] = p[0];
        give(h, peer, p[1]);
        assert(outcome(lgtk_wl_lean_sink(h, 10 + (uint64_t)i)) == i);
    }
    give(h, peer, dup(peer));
    assert(!ok(lgtk_wl_lean_sink(h, 18)) && fd_count() == before + 16 && ready(h) == 0xff0);
    while (outcome(lgtk_wl_lean_sink_write(h, 13, data, 0, LGTK_WL_CHUNK))) {}
    assert(ready(h) == (0xff0 & ~(16u << 3)));
    assert(number(lgtk_wl_lean_poll(h, 1, 0, UINT32_MAX)) == ((0xff0 & ~(16u << 3)) | 2));
    assert(close(more[3]) == 0 && ready(h) == 0xff0); /* broken wakes too */
    assert(ok(lgtk_wl_lean_sink_close(h, 13)) && ready(h) == (0xff0 & ~(16u << 3)));
    give(h, peer, dup(peer)); /* the free slot is used again, under a new key */
    assert(outcome(lgtk_wl_lean_sink(h, 19)) == 3 && !ok(lgtk_wl_lean_sink_close(h, 13)));
    assert(ok(lgtk_wl_lean_sink_close(h, 19)));
    for (int i = 0; i < 8; i++) if (i != 3)
        assert(ok(lgtk_wl_lean_sink_close(h, 10 + (uint64_t)i)) && close(more[i]) == 0);
    assert(fd_count() == before && ready(h) == 0);
    lean_dec(data);
}

/* The program reads what it wrote itself, through one endpoint (M3): more than the pipe
   holds, with both ends in this one thread. The alarm of main ends a write that blocks. */
static void itself(lean_object *h, int peer) {
    enum { MUCH = 1 << 20 };
    int before = fd_count(), fd, full = 0;
    static char seen[LGTK_WL_CHUNK];
    size_t n, count;
    lean_object *data = lean_alloc_sarray(1, MUCH, MUCH);
    uint8_t *raw = lean_sarray_cptr(data);
    for (size_t i = 0; i < MUCH; i++) raw[i] = (uint8_t)(i * 31 + i / 251);
    assert(ok(lgtk_wl_lean_pipe(h, PIPE_KEY | 3)));
    assert(number(lgtk_wl_lean_send(h, data, 0, 4, PIPE_KEY | 3)) == 4);
    assert(lgtk_wl_recv(peer, (uint8_t *)seen, 8, &n, &fd, 1, &count) == 0 && count == 1);
    assert(!(fcntl(fd, F_GETFL) & O_NONBLOCK)); /* what another program would get */
    give(h, peer, fd);
    assert(outcome(lgtk_wl_lean_sink(h, 20)) == 0 && ready(h) == 16);
    for (uint32_t out = 0, in = 0; in < MUCH; ) {
        uint32_t part = MUCH - out < LGTK_WL_CHUNK ? MUCH - out : LGTK_WL_CHUNK;
        long k = part ? outcome(lgtk_wl_lean_sink_write(h, 20, data, out, part)) : 0;
        assert(k >= 0);
        out += (uint32_t)k;
        if (k) continue;
        if (part) full++;
        assert(ready(h) & 8);
        k = take_some(h, PIPE_KEY | 3, LGTK_WL_CHUNK, seen);
        assert(k > 0 && !memcmp(seen, raw + in, (size_t)k));
        in += (uint32_t)k;
    }
    assert(full && ok(lgtk_wl_lean_sink_close(h, 20)));
    assert(take_some(h, PIPE_KEY | 3, 8, seen) == 0);
    assert(ok(lgtk_wl_lean_pipe_drop(h, PIPE_KEY | 3)) && fd_count() == before);
    lean_dec(data);
}

/* The answer names the process that listens, and not the one that made the socket. */
static void peers(const char *path) {
    struct sockaddr_un addr = { .sun_family = AF_UNIX };
    snprintf(addr.sun_path, sizeof addr.sun_path, "%s-peer", path);
    int listener = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0), ready[2];
    assert(listener >= 0 && bind(listener, (struct sockaddr *)&addr, sizeof(addr)) == 0);
    lean_object *name = bytes(addr.sun_path, strlen(addr.sun_path));
    pid_t child = 0;
    for (int pass = 0; pass < 2; ++pass) {
        if (pass == 0) assert(listen(listener, 1) == 0);
        else {
            assert(pipe(ready) == 0 && (child = fork()) >= 0);
            if (!child) {
                if (listen(listener, 1) < 0 || write(ready[1], "", 1) != 1) _exit(1);
                for (;;) pause();
            }
            char c;
            assert(read(ready[0], &c, 1) == 1 && close(ready[0]) == 0 && close(ready[1]) == 0);
        }
        lean_object *h = unwrap(lgtk_wl_lean_open(name, 16)), *who = unwrap(lgtk_wl_lean_peer(h));
        assert(lean_unbox_uint64(who) ==
               ((uint64_t)getuid() << 32 | (uint32_t)(pass ? child : getpid())));
        lean_dec(who);
        assert(ok(lgtk_wl_lean_close(h)) && !ok(lgtk_wl_lean_peer(h)));
        lean_dec(h);
    }
    assert(kill(child, SIGKILL) == 0 && waitpid(child, NULL, 0) == child);
    lean_dec(name);
    close(listener);
    unlink(addr.sun_path);
}

/* Everything an endpoint can own, for the three ways it ends. */
static void hold(lean_object *h, int peer, int fd) {
    int before = fd_count();
    assert(ok(lgtk_wl_lean_pipe(h, PIPE_KEY | 4)));
    for (int i = 0; i < 8; i++) {
        give(h, peer, dup(fd));
        assert(outcome(lgtk_wl_lean_sink(h, 30 + (uint64_t)i)) == i);
    }
    assert(fd_count() == before + 10);
}

int main(int argc, char **argv) {
    assert(argc == 2);
    lean_initialize_runtime_module();
    alarm(12); /* a call that blocks is a failure */
    assert(signal(SIGPIPE, SIG_DFL) != SIG_ERR);
    struct sockaddr_un addr = {.sun_family = AF_UNIX};
    assert(strlen(argv[1]) < sizeof(addr.sun_path));
    strcpy(addr.sun_path, argv[1]);
    int listener = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0);
    assert(listener >= 0 && bind(listener, (struct sockaddr *)&addr, sizeof(addr)) == 0);
    assert(listen(listener, 4) == 0);
    lean_object *bad = bytes("/x\0y", 4), *relative = bytes("foo", 3);
    assert(!ok(lgtk_wl_lean_open(bad, 16)) && !ok(lgtk_wl_lean_open(relative, 16)));
    lean_dec(bad);
    lean_dec(relative);
    lean_object *path = bytes(argv[1], strlen(argv[1]));
    lgtk_wl_pool map = {0};
    assert(lgtk_wl_pool_create(&map, 3, 3) == 0);
    assert(lgtk_wl_pool_write(&map, 0, (const uint8_t *)"map", 3) == 0);
    int before = fd_count();
    peers(argv[1]);
    assert(fd_count() == before);
    for (int pass = 0; pass < 3; ++pass) {
        lean_object *h = unwrap(lgtk_wl_lean_open(path, 16));
        int peer = accept4(listener, NULL, NULL, SOCK_CLOEXEC);
        assert(peer >= 0);
        pools(h, peer);
        queue(h, peer, map.fd);
        incoming(h, peer);
        outgoing(h, peer);
        itself(h, peer);
        hold(h, peer, map.fd);
        offer(peer, map.fd, LGTK_WL_FDS);
        receive(h, "!", LGTK_WL_FDS);
        if (pass == 0) {
            offer(peer, map.fd, 1); /* terminal overflow releases everything */
            assert(!ok(lgtk_wl_lean_recv(h, 64)));
            assert(!ok(lgtk_wl_lean_poll(h, 0, 0, UINT32_MAX)));
            assert(fd_count() == before + 1);
        }
        assert(close(peer) == 0);
        if (pass == 1) {
            receive(h, "", LGTK_WL_FDS);
            assert(ok(lgtk_wl_lean_close(h)) && ok(lgtk_wl_lean_close(h)));
            assert(!ok(lgtk_wl_lean_take(h, 0)) && !ok(lgtk_wl_lean_recv(h, 1)));
            assert(fd_count() == before);
        }
        lean_dec(h); /* pass 2 exercises the finalizer with live resources */
        assert(fd_count() == before);
    }
    close(listener);
    unlink(argv[1]);
    assert(!ok(lgtk_wl_lean_open(path, 16)) && fd_count() == before - 1);
    lean_dec(path);
    assert(lgtk_wl_pool_destroy(&map) == 0);
    puts("Wayland Lean ABI: endpoint, peer, pools, FIFO, pipe, sinks and cleanup OK");
    return 0;
}
