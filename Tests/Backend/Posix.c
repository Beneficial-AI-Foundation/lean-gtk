/* Plan.md §3.4. Probe the actual Lake-selected transport against a local
   listener in a fresh private directory. See scripts/test-posix.sh. */
#ifdef __APPLE__
#define _DARWIN_C_SOURCE
#else
#define _GNU_SOURCE
#endif
#include <lean/lean.h>
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/un.h>
#include <unistd.h>

extern void lean_initialize_runtime_module(void);
extern lean_obj_res lgtk_connect(b_lean_obj_arg);
extern lean_obj_res lgtk_connect_display(uint32_t);
extern lean_obj_res lgtk_pair(void);
extern lean_obj_res lgtk_close(uint32_t);
extern lean_obj_res lgtk_recv(uint32_t, uint32_t);
extern lean_obj_res lgtk_send(uint32_t, b_lean_obj_arg, size_t);
extern lean_obj_res lgtk_poll(uint32_t, uint32_t, uint8_t, uint8_t, uint32_t);
extern lean_obj_res lgtk_wait(uint32_t, uint32_t, uint8_t, uint8_t, uint64_t);
extern lean_obj_res lgtk_wait3(uint32_t, uint32_t, uint32_t, uint8_t, uint8_t, uint64_t);
extern lean_obj_res lgtk_euid(void);
extern lean_obj_res lgtk_clock(void);
extern lean_obj_res lgtk_read_fonts(b_lean_obj_arg, b_lean_obj_arg, uint32_t, uint32_t);

#define CHECK(test) do { if (!(test)) { \
    fprintf(stderr, "POSIX ABI failure at %d: %s\n", __LINE__, #test); return 1; \
} } while (0)

static int ok(lean_obj_arg r) {
    int success = lean_io_result_is_ok(r);
    lean_dec(r);
    return success;
}

/* The errno of a refusal, 0 for a success. */
static int code(lean_obj_arg r) {
    int n = lean_io_result_is_ok(r) ? 0
        : (int)lean_ctor_get_uint32(lean_io_result_get_error(r), sizeof(void *));
    lean_dec(r);
    return n;
}

/* The number in a successful result, or -1. */
static long number(lean_obj_arg r) {
    long n = lean_io_result_is_ok(r) ? (long)lean_unbox(lean_io_result_get_value(r)) : -1;
    lean_dec(r);
    return n;
}

/* The size of a successful read, -1 for would-block, -2 for an error. */
static long received(lean_obj_arg r) {
    long n = -2;
    if (lean_io_result_is_ok(r)) {
        lean_object *v = lean_io_result_get_value(r);
        n = lean_is_scalar(v) ? -1 : (long)lean_sarray_size(lean_ctor_get(v, 0));
    }
    lean_dec(r);
    return n;
}

static int pair(uint32_t end[2]) {
    lean_object *r = lgtk_pair();
    int success = lean_io_result_is_ok(r);
    if (success) {
        lean_object *ends = lean_io_result_get_value(r);
        end[0] = lean_unbox_uint32(lean_ctor_get(ends, 0));
        end[1] = lean_unbox_uint32(lean_ctor_get(ends, 1));
    }
    lean_dec(r);
    return success;
}

/* The next descriptor the system gives: the same before and after if none leaked. */
static int lowest(void) {
    int fd = fcntl(0, F_DUPFD, 0);
    if (fd >= 0) close(fd);
    return fd;
}

static int test_pair(void) {
    uint32_t end[2];
    lean_object *byte = lean_alloc_sarray(1, 1, 1);
    lean_sarray_cptr(byte)[0] = 1;
    int before = lowest();
    CHECK(before >= 0 && pair(end) && end[0] != end[1]);
    for (int i = 0; i < 2; i++) {
        CHECK(fcntl(end[i], F_GETFL) & O_NONBLOCK);
        CHECK(fcntl(end[i], F_GETFD) == FD_CLOEXEC);
        CHECK(received(lgtk_recv(end[i], 8)) == -1);
    }
    /* A byte wakes the other end, once. */
    CHECK(number(lgtk_poll(end[1], UINT32_MAX, 0, 0, 0)) == 0);
    CHECK(number(lgtk_send(end[0], byte, 0)) == 1);
    CHECK(number(lgtk_poll(end[1], UINT32_MAX, 0, 0, 500)) == 1);
    CHECK(received(lgtk_recv(end[1], 8)) == 1);
    CHECK(number(lgtk_poll(end[1], UINT32_MAX, 0, 0, 0)) == 0);
    /* A full buffer: no block, no error, still readable; reading makes room again. */
    long sent = 0, n, got = 0;
    while (sent < 10000000 && (n = number(lgtk_send(end[0], byte, 0))) == 1) sent++;
    CHECK(sent > 0 && sent < 10000000 && n == 0);
    CHECK(number(lgtk_poll(end[1], UINT32_MAX, 0, 0, 0)) == 1);
    while ((n = received(lgtk_recv(end[1], 4096))) > 0) got += n;
    CHECK(n == -1 && got == sent);
    CHECK(number(lgtk_send(end[0], byte, 0)) == 1);
    /* A closed end: the byte, then the end of the stream, and an error without SIGPIPE. */
    CHECK(ok(lgtk_close(end[0])));
    CHECK(received(lgtk_recv(end[1], 8)) == 1);
    CHECK((number(lgtk_poll(end[1], UINT32_MAX, 0, 0, 0)) & 1) == 1);
    CHECK(received(lgtk_recv(end[1], 8)) == 0);
    CHECK(!ok(lgtk_send(end[1], byte, 0)));
    CHECK(ok(lgtk_close(end[1])));
    CHECK(lowest() == before);
    /* No descriptor left, or only one: an error, and none is kept. */
    struct rlimit old, low;
    CHECK(getrlimit(RLIMIT_NOFILE, &old) == 0);
    for (int room = 0; room < 2; room++) {
        low = old;
        low.rlim_cur = (rlim_t)before + room;
        CHECK(setrlimit(RLIMIT_NOFILE, &low) == 0);
        int refused = !pair(end);
        CHECK(setrlimit(RLIMIT_NOFILE, &old) == 0);
        CHECK(refused && lowest() == before);
    }
    lean_dec(byte);
    return 0;
}

static void on_alarm(int signum) { (void)signum; }

static uint64_t clock_ns(void) {
    lean_object *r = lgtk_clock();
    uint64_t ns = lean_uint64_of_nat(lean_io_result_get_value(r));
    lean_dec(r);
    return ns;
}

/* Waits in nanoseconds: never early, finer than a millisecond, bounded, interruptible. */
static int test_wait(void) {
    uint32_t end[2];
    lean_object *byte = lean_alloc_sarray(1, 1, 1);
    const uint64_t most = INT32_MAX * UINT64_C(1000000);
    CHECK(pair(end));
    CHECK(number(lgtk_wait(end[1], UINT32_MAX, 0, 0, 0)) == 0);
    uint64_t span[] = { 1, 999, 1001, 250000, 1000000, 1000001, 2345678 };
    for (size_t i = 0; i < sizeof(span) / sizeof(*span); i++) {
        uint64_t best = UINT64_MAX;
        for (int k = 0; k < 40; k++) {
            uint64_t start = clock_ns();
            CHECK(number(lgtk_wait(end[1], UINT32_MAX, 0, 0, span[i])) == 0);
            uint64_t took = clock_ns() - start;
            CHECK(took >= span[i]);
            if (took < best) best = took;
        }
#ifndef __APPLE__ /* macOS may delay timers on purpose. */
        /* Not rounded up to the next millisecond. The best of 40 bears a loaded machine. */
        CHECK(best < span[i] + 700000);
#endif
    }
    CHECK(!ok(lgtk_wait(end[1], UINT32_MAX, 0, 0, most + 1)));
    CHECK(!ok(lgtk_wait(end[1], UINT32_MAX, 0, 0, UINT64_MAX - 1)));
    /* Ready at once in every form of the time, on either side, for reading and writing. */
    CHECK(number(lgtk_send(end[0], byte, 0)) == 1);
    uint64_t form[] = { 0, 1, 1500000, 2000000, most, UINT64_MAX };
    for (size_t i = 0; i < sizeof(form) / sizeof(*form); i++) {
        CHECK(number(lgtk_wait(end[1], UINT32_MAX, 0, 0, form[i])) == 1);
        CHECK(number(lgtk_wait(end[1], UINT32_MAX, 1, 0, form[i])) == 3);
        CHECK(number(lgtk_wait(end[0], end[1], 0, 0, form[i])) == 0x100);
        CHECK(number(lgtk_wait(end[0], end[1], 1, 1, form[i])) == 0x302);
    }
    /* A signal ends the wait and is reported. */
    CHECK(signal(SIGALRM, on_alarm) != SIG_ERR);
    CHECK(received(lgtk_recv(end[1], 8)) == 1);
    alarm(1);
    CHECK(number(lgtk_wait(end[1], UINT32_MAX, 0, 0, UINT64_C(5000000001))) == 0x1010);
    CHECK(signal(SIGALRM, SIG_DFL) != SIG_ERR);
    alarm(10);
    /* A closed peer is readable, and a closed descriptor is an error. */
    CHECK(ok(lgtk_close(end[0])));
    CHECK((number(lgtk_wait(end[1], UINT32_MAX, 0, 0, 1500000)) & 1) == 1);
    CHECK(ok(lgtk_close(end[1])));
    CHECK(!ok(lgtk_wait(end[1], UINT32_MAX, 0, 0, 1500000)));
    lean_dec(byte);
    return 0;
}

/* Three descriptors: each one in its own byte, the third only for reading. */
static int test_wait3(void) {
    uint32_t a[2], b[2], c[2];
    lean_object *byte = lean_alloc_sarray(1, 1, 1);
    const uint64_t most = INT32_MAX * UINT64_C(1000000);
    CHECK(pair(a) && pair(b) && pair(c));
    uint64_t start = clock_ns();
    CHECK(number(lgtk_wait3(a[1], b[1], c[1], 0, 0, 2345678)) == 0);
    CHECK(clock_ns() - start >= 2345678);
    CHECK(number(lgtk_wait3(a[1], b[1], c[1], 0, 0, 0)) == 0);
    CHECK(!ok(lgtk_wait3(a[1], b[1], c[1], 0, 0, most + 1)));
    CHECK(number(lgtk_send(c[0], byte, 0)) == 1);
    uint64_t form[] = { 0, 1, 1500000, 2000000, most, UINT64_MAX };
    for (size_t i = 0; i < sizeof(form) / sizeof(*form); i++) {
        CHECK(number(lgtk_wait3(a[1], b[1], c[1], 0, 0, form[i])) == 0x10000);
        CHECK(number(lgtk_wait3(a[1], b[1], c[1], 1, 1, form[i])) == 0x10202);
        CHECK(number(lgtk_wait3(c[1], b[1], a[1], 0, 1, form[i])) == 0x201);
        CHECK(number(lgtk_wait3(UINT32_MAX, UINT32_MAX, c[1], 1, 1, form[i])) == 0x10000);
    }
    CHECK(received(lgtk_recv(c[1], 8)) == 1);
    CHECK(signal(SIGALRM, on_alarm) != SIG_ERR);
    alarm(1);
    CHECK(number(lgtk_wait3(a[1], b[1], c[1], 0, 0, UINT64_C(5000000001))) == 0x101010);
    CHECK(signal(SIGALRM, SIG_DFL) != SIG_ERR);
    alarm(10);
    for (int i = 0; i < 2; i++) CHECK(ok(lgtk_close(a[i])) && ok(lgtk_close(b[i])));
    CHECK(ok(lgtk_close(c[0])));
    CHECK((number(lgtk_wait3(UINT32_MAX, UINT32_MAX, c[1], 0, 0, 1500000)) >> 16 & 1) == 1);
    CHECK(ok(lgtk_close(c[1])));
    CHECK(code(lgtk_wait3(UINT32_MAX, UINT32_MAX, c[1], 0, 0, 1500000)) == EBADF);
    lean_dec(byte);
    return 0;
}

static lean_object *path_bytes(const char *s, size_t n) {
    lean_object *b = lean_alloc_sarray(1, n, n);
    if (n) memcpy(lean_sarray_cptr(b), s, n);
    return b;
}

/* Bad descriptors, empty and too long arguments. */
static int test_refusals(void) {
    uint32_t end[2];
    lean_object *none = path_bytes("", 0), *byte = path_bytes("x", 1), *lengthy;
    CHECK(pair(end) && ok(lgtk_close(end[0])) && ok(lgtk_close(end[1])));
    uint32_t gone[] = { end[0], UINT32_MAX };
    for (int i = 0; i < 2; i++) {
        CHECK(code(lgtk_close(gone[i])) == EBADF && code(lgtk_recv(gone[i], 8)) == EBADF);
        CHECK(code(lgtk_send(gone[i], byte, 0)) == EBADF);
    }
    CHECK(code(lgtk_poll(gone[0], UINT32_MAX, 0, 0, 0)) == EBADF);
    CHECK(code(lgtk_poll(UINT32_MAX, gone[0], 0, 0, 0)) == EBADF);
    CHECK(code(lgtk_wait(UINT32_MAX, gone[0], 0, 0, 1500000)) == EBADF);
    /* All ones name no descriptor. */
    CHECK(number(lgtk_poll(UINT32_MAX, UINT32_MAX, 1, 1, 0)) == 0);
    CHECK(number(lgtk_wait(UINT32_MAX, UINT32_MAX, 1, 1, 1000)) == 0);
    /* Nothing to send is no call at all. */
    CHECK(number(lgtk_send(gone[0], byte, 1)) == 0 && number(lgtk_send(gone[0], none, 0)) == 0);
    CHECK(code(lgtk_send(gone[0], byte, SIZE_MAX)) == EINVAL);
    CHECK(code(lgtk_connect(none)) == ENAMETOOLONG);
    char big[sizeof(((struct sockaddr_un *)0)->sun_path) + 1];
    memset(big, '/', sizeof big);
    lengthy = path_bytes(big, sizeof big);
    CHECK(code(lgtk_connect(lengthy)) == ENAMETOOLONG);
    /* No server has this number, whether the directory exists or not. */
    CHECK(access("/tmp/.X11-unix/X4294967295", F_OK) != 0 && lowest() == (int)end[0]);
    CHECK(code(lgtk_connect_display(UINT32_MAX)) == ENOENT && lowest() == (int)end[0]);
    lean_dec(lengthy);
    lean_dec(byte);
    lean_dec(none);
    return 0;
}

#ifdef __linux__
static int put(const char *dir, const char *name, const char *text) {
    char file[200];
    snprintf(file, sizeof file, "%s/%s", dir, name);
    int fd = open(file, O_WRONLY | O_CREAT | O_EXCL, 0600);
    size_t n = strlen(text);
    return fd >= 0 && write(fd, text, n) == (ssize_t)n && close(fd) == 0;
}

static int fonts(const char *dir, const char *suffix, uint32_t count, uint32_t bytes, size_t *found) {
    lean_object *d = lean_mk_string(dir), *s = lean_mk_string(suffix);
    lean_object *r = lgtk_read_fonts(d, s, count, bytes);
    if (found && lean_io_result_is_ok(r)) {
        lean_object *all = lean_io_result_get_value(r);
        *found = lean_array_size(all);
        /* A name goes with its own bytes: the fixture writes the name into each file. */
        for (size_t i = 0; i < *found; i++) {
            lean_object *id = lean_ctor_get(lean_array_get_core(all, i), 0);
            lean_object *data = lean_ctor_get(lean_array_get_core(all, i), 1);
            if (lean_sarray_size(data) && (lean_sarray_size(data) != lean_sarray_size(id) ||
                memcmp(lean_sarray_cptr(id), lean_sarray_cptr(data), lean_sarray_size(id)))) *found = 99;
        }
    }
    lean_dec(d);
    lean_dec(s);
    return code(r);
}

/* Five regular files, of which three are fonts, and everything that must be passed over. */
static int test_fonts(const char *base) {
    char dir[120], a[200], b[200];
    static const char *const names[] = { "one.ttf", "b.ttf", "empty.ttf", "note.txt", ".ttf",
        "link.ttf", "hard.ttf", "hard2", "pipe.ttf", "dir.ttf" };
    size_t n = 99;
    int before = lowest();
    CHECK(snprintf(dir, sizeof dir, "%s.fonts", base) < (int)sizeof dir && mkdir(dir, 0700) == 0);
    CHECK(fonts(dir, ".ttf", 0, 0, &n) == 0 && n == 0);
    CHECK(put(dir, "one.ttf", "one.ttf") && put(dir, "b.ttf", "b.ttf") && put(dir, "empty.ttf", ""));
    CHECK(put(dir, "note.txt", "note.txt") && put(dir, ".ttf", ".ttf"));
    CHECK(fonts(dir, ".ttf", 5, 12, &n) == 0 && n == 3); /* both limits are exact */
    CHECK(fonts(dir, ".ttf", 4, 12, NULL) == EOVERFLOW && fonts(dir, ".ttf", 5, 11, NULL) == EFBIG);
    CHECK(fonts(dir, ".otf", 5, 0, &n) == 0 && n == 0);
    snprintf(a, sizeof a, "%s/one.ttf", dir);
    snprintf(b, sizeof b, "%s/link.ttf", dir);
    CHECK(symlink(a, b) == 0);
    CHECK(put(dir, "hard2", "secret"));
    snprintf(a, sizeof a, "%s/hard2", dir);
    snprintf(b, sizeof b, "%s/hard.ttf", dir);
    CHECK(link(a, b) == 0);
    snprintf(b, sizeof b, "%s/pipe.ttf", dir);
    CHECK(mkfifo(b, 0600) == 0);
    snprintf(b, sizeof b, "%s/dir.ttf", dir);
    CHECK(mkdir(b, 0700) == 0);
    CHECK(fonts(dir, ".ttf", 100, 100, &n) == 0 && n == 3);
    /* The directory itself: absolute, without links, a directory, without NUL. */
    CHECK(fonts("fonts", ".ttf", 9, 9, NULL) == EINVAL && fonts("", ".ttf", 9, 9, NULL) == EINVAL);
    CHECK(fonts(dir, "", 9, 9, NULL) == EINVAL);
    CHECK(fonts("/nowhere at all", ".ttf", 9, 9, NULL) == ENOENT);
    snprintf(b, sizeof b, "%s/one.ttf", dir);
    CHECK(fonts(b, ".ttf", 9, 9, NULL) == ENOTDIR);
    snprintf(b, sizeof b, "%s.link", base);
    CHECK(symlink(dir, b) == 0 && fonts(b, ".ttf", 9, 9, NULL) == ELOOP && unlink(b) == 0);
    lean_object *cut = lean_alloc_string(4, 4, 3), *suffix = lean_mk_string(".ttf");
    memcpy((char *)lean_string_cstr(cut), "/\0a", 4);
    CHECK(code(lgtk_read_fonts(cut, suffix, 9, 9)) == EINVAL);
    lean_dec(cut);
    lean_dec(suffix);
    for (size_t i = 0; i < sizeof names / sizeof *names; i++) {
        snprintf(b, sizeof b, "%s/%s", dir, names[i]);
        CHECK(remove(b) == 0);
    }
    CHECK(rmdir(dir) == 0 && lowest() == before);
    return 0;
}
#else
static int test_fonts(const char *base) {
    lean_object *d = lean_mk_string(base), *s = lean_mk_string(".ttf");
    CHECK(code(lgtk_read_fonts(d, s, 9, 9)) == ENOTSUP);
    lean_dec(d);
    lean_dec(s);
    return 0;
}
#endif

int main(int argc, char **argv) {
    lean_initialize_runtime_module();
    alarm(10);
    CHECK(signal(SIGPIPE, SIG_DFL) != SIG_ERR);
    lean_object *start = lgtk_clock();
    CHECK(lean_io_result_is_ok(start));
    lean_object *r = lgtk_euid();
    CHECK(lean_io_result_is_ok(r) && lean_unbox_uint32(lean_io_result_get_value(r)) == geteuid());
    lean_dec(r);

    CHECK(test_pair() == 0);
    CHECK(test_wait() == 0);
    CHECK(test_wait3() == 0);
    CHECK(test_refusals() == 0);
    CHECK(argc == 2 && test_fonts(argv[1]) == 0);

    struct sockaddr_un addr = { .sun_family = AF_UNIX };
    CHECK(argc == 2 && strlen(argv[1]) < sizeof(addr.sun_path));
    size_t length = strlen(argv[1]) + 1;
    memcpy(addr.sun_path, argv[1], length);
#ifdef __APPLE__
    addr.sun_len = sizeof(addr);
#endif
    int listener = socket(AF_UNIX, SOCK_STREAM, 0);
    CHECK(listener >= 0 && bind(listener, (struct sockaddr *)&addr, sizeof(addr)) == 0);
    CHECK(listen(listener, 1) == 0);
    lean_object *name = lean_alloc_sarray(1, length, length);
    memcpy(lean_sarray_cptr(name), addr.sun_path, length);
#ifdef __APPLE__
    lean_sarray_cptr(name)[0] = 0;
    CHECK(!ok(lgtk_connect(name)));
    lean_sarray_cptr(name)[0] = 'r';
    CHECK(code(lgtk_connect(name)) == EINVAL);
    lean_sarray_cptr(name)[0] = '/';
#endif
    r = lgtk_connect(name);
    CHECK(lean_io_result_is_ok(r));
    uint32_t client = lean_unbox_uint32(lean_io_result_get_value(r));
    lean_dec(r);
    int peer = accept(listener, NULL, NULL);
    CHECK(peer >= 0 && close(listener) == 0);
    int flags = fcntl(client, F_GETFL);
    CHECK(flags >= 0 && (flags & O_NONBLOCK));
    CHECK(fcntl(client, F_GETFD) == FD_CLOEXEC);
    r = lgtk_recv(client, 1);
    CHECK(lean_io_result_is_ok(r) && lean_io_result_get_value(r) == lean_box(0));
    lean_dec(r);
    CHECK(!ok(lgtk_send(client, name, length + 1)));
    r = lgtk_send(client, name, 1);
    CHECK(lean_io_result_is_ok(r) && lean_unbox(lean_io_result_get_value(r)) == length - 1);
    lean_dec(r);
    r = lgtk_poll(peer, client, 0, 1, 500);
    CHECK(lean_io_result_is_ok(r) && (lean_unbox(lean_io_result_get_value(r)) & 0x201) == 0x201);
    lean_dec(r);
    char data[sizeof(addr.sun_path)];
    CHECK(recv(peer, data, sizeof(data), 0) == (ssize_t)length - 1);
    CHECK(memcmp(data, addr.sun_path + 1, length - 1) == 0);
    CHECK(send(peer, "x", 1, 0) == 1);
    r = lgtk_recv(client, 1);
    CHECK(lean_io_result_is_ok(r));
    lean_object *some = lean_io_result_get_value(r);
    CHECK(!lean_is_scalar(some) && lean_obj_tag(some) == 1);
    lean_object *payload = lean_ctor_get(some, 0);
    CHECK(lean_sarray_size(payload) == 1 && lean_sarray_cptr(payload)[0] == 'x');
    lean_dec(r);
    CHECK(close(peer) == 0);
    CHECK(!ok(lgtk_send(client, name, 0))); /* No fatal SIGPIPE. */
    CHECK(ok(lgtk_close(client)));
    CHECK(!ok(lgtk_connect(name)));
    lean_dec(name);
    r = lgtk_clock();
    CHECK(lean_io_result_is_ok(r));
    CHECK(lean_uint64_of_nat(lean_io_result_get_value(r)) >=
          lean_uint64_of_nat(lean_io_result_get_value(start)));
    lean_dec(start);
    lean_dec(r);
    puts("POSIX clock, wake-up pair and private socket ABI passed");
    return 0;
}
