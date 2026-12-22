/* Plan.md §3.4. Probe the actual Lake-selected transport against a local
   listener in a fresh private directory. See scripts/test-posix.sh. */
#ifdef __APPLE__
#define _DARWIN_C_SOURCE
#endif
#include <lean/lean.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <unistd.h>

extern void lean_initialize_runtime_module(void);
extern lean_obj_res lgtk_connect(b_lean_obj_arg);
extern lean_obj_res lgtk_pair(void);
extern lean_obj_res lgtk_close(uint32_t);
extern lean_obj_res lgtk_recv(uint32_t, uint32_t);
extern lean_obj_res lgtk_send(uint32_t, b_lean_obj_arg, size_t);
extern lean_obj_res lgtk_poll(uint32_t, uint32_t, uint8_t, uint8_t, uint32_t);
extern lean_obj_res lgtk_euid(void);
extern lean_obj_res lgtk_clock(void);

#define CHECK(test) do { if (!(test)) { \
    fprintf(stderr, "POSIX ABI failure at %d: %s\n", __LINE__, #test); return 1; \
} } while (0)

static int ok(lean_obj_arg r) {
    int success = lean_io_result_is_ok(r);
    lean_dec(r);
    return success;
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
