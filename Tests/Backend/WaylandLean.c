/* Plan.md §3.4, §4.10. Exercise the real Lean runtime ABI and a private
   AF_UNIX listener. No compositor, display variables or inherited FDs. */
#define _GNU_SOURCE
#include "lgtk_wl.h"
#include <lean/lean.h>
#include <assert.h>
#include <dirent.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <unistd.h>

extern void lean_initialize_runtime_module(void);
extern lean_obj_res lgtk_wl_lean_open(b_lean_obj_arg, uint32_t);
extern lean_obj_res lgtk_wl_lean_close(b_lean_obj_arg);
extern lean_obj_res lgtk_wl_lean_poll(b_lean_obj_arg, uint8_t, uint32_t);
extern lean_obj_res lgtk_wl_lean_recv(b_lean_obj_arg, uint32_t);
extern lean_obj_res lgtk_wl_lean_take(b_lean_obj_arg, uint32_t);
extern lean_obj_res lgtk_wl_lean_alloc(b_lean_obj_arg, uint64_t, uint32_t);
extern lean_obj_res lgtk_wl_lean_write(b_lean_obj_arg, uint64_t, uint32_t, b_lean_obj_arg);
extern lean_obj_res lgtk_wl_lean_dispose(b_lean_obj_arg, uint64_t);
extern lean_obj_res lgtk_wl_lean_send(b_lean_obj_arg, b_lean_obj_arg, uint32_t, uint32_t, uint64_t);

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
    assert(number(lgtk_wl_lean_poll(h, 0, 100)) & 5);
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
    assert(number(lgtk_wl_lean_poll(h, 0, 0)) == 0);
    assert(number(lgtk_wl_lean_poll(h, 1, 0)) == 2);
    assert(!ok(lgtk_wl_lean_poll(h, 0, UINT32_MAX)));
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

int main(int argc, char **argv) {
    assert(argc == 2);
    lean_initialize_runtime_module();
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
    for (int pass = 0; pass < 3; ++pass) {
        lean_object *h = unwrap(lgtk_wl_lean_open(path, 16));
        int peer = accept4(listener, NULL, NULL, SOCK_CLOEXEC);
        assert(peer >= 0);
        pools(h, peer);
        queue(h, peer, map.fd);
        offer(peer, map.fd, LGTK_WL_FDS);
        receive(h, "!", LGTK_WL_FDS);
        if (pass == 0) {
            offer(peer, map.fd, 1); /* terminal overflow releases everything */
            assert(!ok(lgtk_wl_lean_recv(h, 64)));
            assert(!ok(lgtk_wl_lean_poll(h, 0, 0)));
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
    puts("Wayland Lean ABI: endpoint, pools, FIFO and cleanup OK");
    return 0;
}
