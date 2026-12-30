/* Plan.md §3.4, §4.10 B-9. Linux, Lean 4.36. Private driver bindings:

private opaque Endpoint : Type
@[extern "lgtk_wl_lean_open"] private opaque connect (path : @& ByteArray) (poolBudget : UInt32) : IO Endpoint
@[extern "lgtk_wl_lean_close"] private opaque close (e : @& Endpoint) : IO Unit
@[extern "lgtk_wl_lean_poll"] private opaque poll (e : @& Endpoint) (write : Bool) (ms ear : UInt32) : IO UInt32
@[extern "lgtk_wl_lean_recv"] private opaque recv (e : @& Endpoint) (capacity : UInt32) : IO (Option (ByteArray × UInt32))
@[extern "lgtk_wl_lean_take"] private opaque take (e : @& Endpoint) (length : UInt32) : IO ByteArray
@[extern "lgtk_wl_lean_alloc"] private opaque alloc (e : @& Endpoint) (key : UInt64) (size : UInt32) : IO Unit
@[extern "lgtk_wl_lean_write"] private opaque write (e : @& Endpoint) (key : UInt64) (offset : UInt32) (data : @& ByteArray) : IO Unit
@[extern "lgtk_wl_lean_dispose"] private opaque dispose (e : @& Endpoint) (key : UInt64) : IO Unit
@[extern "lgtk_wl_lean_send"] private opaque send (e : @& Endpoint) (data : @& ByteArray) (offset length : UInt32) (key : UInt64) : IO UInt32
@[extern "lgtk_wl_lean_pipe"] private opaque pipe (e : @& Endpoint) (key : UInt64) : IO Unit
@[extern "lgtk_wl_lean_pipe_read"] private opaque pipeRead (e : @& Endpoint) (key : UInt64) (capacity : UInt32) : IO (Option ByteArray)
@[extern "lgtk_wl_lean_pipe_drop"] private opaque pipeDrop (e : @& Endpoint) (key : UInt64) : IO Unit
@[extern "lgtk_wl_lean_sink"] private opaque sink (e : @& Endpoint) (key : UInt64) : IO (Except UInt32 UInt32)
@[extern "lgtk_wl_lean_sink_write"] private opaque sinkWrite (e : @& Endpoint) (key : UInt64) (data : @& ByteArray) (offset length : UInt32) : IO (Except UInt32 UInt32)
@[extern "lgtk_wl_lean_sink_close"] private opaque sinkClose (e : @& Endpoint) (key : UInt64) : IO Unit
@[extern "lgtk_wl_lean_peer"] private opaque peer (e : @& Endpoint) : IO UInt64

One driver owns a connected endpoint. Close in finally, including protocol
failure and EOF. Calls serialize for lifetime safety. The finalizer is only
a fallback. No raw descriptor crosses the ABI and no Lean object is retained.
Use a checked nonzero pool generation, never a reused object id or truncated
Nat. Apply operations in order. A pending send must retain its pool.
Pools, pipes and sinks each have their own increasing sequence of keys. Send
looks for a pool or the pipe, so a pipe key has the top bit and a pool key has
not: they never collide. What another program can cause at a sink is a value
(an errno in Except.error), never an IO error. */
#define _GNU_SOURCE
#include "lgtk_wl.h"
#include <lean/lean.h>
#include <errno.h>
#include <poll.h>
#include <pthread.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <unistd.h>

enum { POOLS = 2 /* current plus draining */, SINKS = 8 };
static const uint64_t PIPE_KEY = UINT64_C(1) << 63;
typedef struct {
    pthread_mutex_t lock;
    int fd, queue[LGTK_WL_FDS];
    size_t count, available;
    uint64_t latest, keys[POOLS];
    lgtk_wl_pool pools[POOLS];
    uint64_t pipe, latest_pipe, latest_sink, sink_keys[SINKS]; /* zero: none */
    int reader, writer, sinks[SINKS], is_socket[SINKS]; /* -1: none */
} endpoint;

static lean_obj_res failure(const char *op, int code) {
    return lean_io_result_mk_error(
        lean_mk_io_error_other_error((uint32_t)code, lean_mk_string(op)));
}

static int retry(int code) {
    return code == EAGAIN || code == EWOULDBLOCK || code == EINTR;
}

static int release_all(endpoint *e) {
    if (e->fd < 0) return 0;
    int error = close(e->fd) < 0 ? errno : 0;
    e->fd = -1;
    lgtk_wl_discard(e->queue, e->count);
    e->count = 0;
    for (int i = 0; i < POOLS; ++i) if (e->keys[i]) {
        int code = lgtk_wl_pool_destroy(&e->pools[i]);
        if (!error) error = code;
        e->keys[i] = 0;
    }
    lgtk_wl_discard(&e->reader, 1);
    lgtk_wl_discard(&e->writer, 1);
    lgtk_wl_discard(e->sinks, SINKS);
    e->pipe = 0;
    memset(e->sink_keys, 0, sizeof(e->sink_keys));
    return error;
}

static void finalize(void *data) {
    endpoint *e = data;
    release_all(e); /* borrowed arguments keep this object live during calls */
    pthread_mutex_destroy(&e->lock);
    free(e);
}

static void visit(void *data, b_lean_obj_arg f) { (void)data; (void)f; }
static lean_external_class *cls;
static pthread_once_t once = PTHREAD_ONCE_INIT;
static void register_class(void) { cls = lean_register_external_class(finalize, visit); }

LEAN_EXPORT lean_obj_res lgtk_wl_lean_open(b_lean_obj_arg path, uint32_t budget) {
    struct sockaddr_un addr = { .sun_family = AF_UNIX };
    size_t len = lean_sarray_size(path);
    const uint8_t *s = lean_sarray_cptr(path);
    if (!len || len >= sizeof(addr.sun_path) || s[0] != '/' || memchr(s, 0, len))
        return failure("Wayland socket path", EINVAL);
    memcpy(addr.sun_path, s, len);
    pthread_once(&once, register_class);
    endpoint *e = calloc(1, sizeof(*e));
    if (!e) return failure("Wayland endpoint", ENOMEM);
    e->reader = e->writer = -1;
    for (int i = 0; i < SINKS; ++i) e->sinks[i] = -1;
    int code = pthread_mutex_init(&e->lock, NULL);
    if (code) { free(e); return failure("Wayland lock", code); }
    e->available = budget;
    e->fd = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC | SOCK_NONBLOCK, 0);
    if (e->fd < 0 || connect(e->fd, (struct sockaddr *)&addr,
                            offsetof(struct sockaddr_un, sun_path) + len + 1) < 0) {
        code = errno;
        finalize(e);
        return failure("Wayland connect", code);
    }
    return lean_io_result_mk_ok(lean_alloc_external(cls, e));
}

static endpoint *acquire(b_lean_obj_arg handle, int closing) {
    if (lean_is_scalar(handle) || !lean_is_external(handle) || lean_get_external_class(handle) != cls)
        return NULL;
    endpoint *e = lean_get_external_data(handle);
    pthread_mutex_lock(&e->lock);
    if (!closing && e->fd < 0) { pthread_mutex_unlock(&e->lock); return NULL; }
    return e;
}

static lean_obj_res finish(endpoint *e, const char *op, int code, lean_obj_arg value) {
    pthread_mutex_unlock(&e->lock);
    if (!code) return lean_io_result_mk_ok(value);
    lean_dec(value);
    return failure(op, code);
}

#define LOCK(handle) endpoint *e = acquire(handle, 0); if (!e) return failure("Wayland endpoint", EBADF)

LEAN_EXPORT lean_obj_res lgtk_wl_lean_close(b_lean_obj_arg h) {
    endpoint *e = acquire(h, 1);
    if (!e) return failure("Wayland close", EBADF);
    return finish(e, "Wayland close", release_all(e), lean_box(0));
}

/* The process that listens on this socket: its user in the upper half, its number
   in the lower one. The number is 0 if this process cannot name it, and
   everything is 0 if the kernel does not say. */
LEAN_EXPORT lean_obj_res lgtk_wl_lean_peer(b_lean_obj_arg h) {
    LOCK(h);
    struct ucred who = {0};
    socklen_t size = sizeof(who);
    uint64_t peer = 0;
    if (!getsockopt(e->fd, SOL_SOCKET, SO_PEERCRED, &who, &size) && size == sizeof(who) && who.pid > 0)
        peer = (uint64_t)who.uid << 32 | (uint32_t)who.pid;
    return finish(e, "Wayland peer", 0, lean_box_uint64(peer));
}

/* Mask: readable 1, writable 2, hangup/error 4, all of the socket. The pipe has
   bytes or ended: 8. The sink in slot i takes bytes or is broken: 16 << i.
   Every open sink is waited for, so close one that has nothing left to write.
   `ear` is a socket of the caller that another thread writes to, or all ones for
   none. It is only watched: 4096 when it has bytes. The caller keeps it open
   during the call and reads it.
   Zero on timeout or interrupt.
   Recompute deadlines in Lean. Drain readable bytes even with a hangup. */
LEAN_EXPORT lean_obj_res lgtk_wl_lean_poll(b_lean_obj_arg h, uint8_t write, uint32_t ms, uint32_t ear) {
    if (ms > 60000) return failure("Wayland timeout", EINVAL);
    LOCK(h);
    struct pollfd p[3 + SINKS] = { /* the kernel passes over -1 */
        {.fd = e->fd, .events = POLLIN | (write ? POLLOUT : 0)}, {.fd = e->reader, .events = POLLIN}};
    for (int i = 0; i < SINKS; ++i) p[2 + i] = (struct pollfd){.fd = e->sinks[i], .events = POLLOUT};
    p[2 + SINKS] = (struct pollfd){.fd = (int)ear, .events = POLLIN};
    int n = poll(p, 3 + SINKS, (int)ms);
    int code = n < 0 && errno != EINTR ? errno : 0;
    int mask = 0;
    if (n > 0) {
        mask = (p[0].revents & POLLIN ? 1 : 0) | (p[0].revents & POLLOUT ? 2 : 0) |
               (p[0].revents & (POLLERR | POLLHUP | POLLNVAL) ? 4 : 0);
        for (int i = 1; i < 3 + SINKS; ++i) if (p[i].revents) mask |= 4 << i;
    }
    return finish(e, "Wayland poll", code, lean_box_uint32(mask));
}

/* None retries. Some (empty, count) is EOF. Count is the current FIFO
   depth, independent of how the stream chunks split or combine frames. */
LEAN_EXPORT lean_obj_res lgtk_wl_lean_recv(b_lean_obj_arg h, uint32_t cap) {
    if (!cap || cap > LGTK_WL_CHUNK) return failure("Wayland receive capacity", EINVAL);
    LOCK(h);
    lean_object *bytes = lean_alloc_sarray(1, 0, cap);
    size_t n, added;
    int code = lgtk_wl_recv(e->fd, lean_sarray_cptr(bytes), cap, &n, e->queue + e->count,
                            LGTK_WL_FDS - e->count, &added);
    if (code) {
        lean_dec(bytes);
        if (retry(code)) code = 0;
        else release_all(e); /* a truncated control may have consumed stream data */
        return finish(e, "Wayland receive", code, lean_box(0));
    }
    e->count += added;
    lean_sarray_set_size(bytes, n);
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, bytes);
    lean_ctor_set(pair, 1, lean_box_uint32((uint32_t)e->count));
    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, pair);
    return finish(e, "Wayland receive", 0, some);
}

/* The oldest queued descriptor, now owned by the caller. */
static int oldest(endpoint *e) {
    int fd = e->queue[0];
    memmove(e->queue, e->queue + 1, --e->count * sizeof(int));
    return fd;
}

/* Length zero discards, and ignores what close says about the peer's file.
   Even oversized or unreadable payloads consume one. */
LEAN_EXPORT lean_obj_res lgtk_wl_lean_take(b_lean_obj_arg h, uint32_t length) {
    LOCK(h);
    if (!e->count) return finish(e, "Wayland descriptor", ENODATA, lean_box(0));
    size_t cap = length <= LGTK_WL_KEYMAP ? length : 0;
    lean_object *bytes = lean_alloc_sarray(1, 0, cap);
    int fd = oldest(e);
    int code = lgtk_wl_take_bytes(&fd, lean_sarray_cptr(bytes), cap, length);
    if (!length) code = 0;
    if (!code) lean_sarray_set_size(bytes, length);
    return finish(e, "Wayland descriptor", code, bytes);
}

static int find(endpoint *e, uint64_t key) {
    for (int i = 0; i < POOLS; ++i) if (e->keys[i] == key) return i;
    return -1;
}

LEAN_EXPORT lean_obj_res lgtk_wl_lean_alloc(b_lean_obj_arg h, uint64_t key, uint32_t size) {
    LOCK(h);
    int i = find(e, 0);
    int code = key <= e->latest || key & PIPE_KEY ? EINVAL : i < 0 ? ENOSPC :
        lgtk_wl_pool_create(&e->pools[i], size, e->available);
    if (!code) {
        e->keys[i] = e->latest = key;
        e->available -= size;
    }
    return finish(e, "Wayland pool allocation", code, lean_box(0));
}

LEAN_EXPORT lean_obj_res lgtk_wl_lean_write(b_lean_obj_arg h, uint64_t key, uint32_t offset,
                                           b_lean_obj_arg bytes) {
    LOCK(h);
    int i = find(e, key);
    int code = !key || i < 0 ? ENOENT : lgtk_wl_pool_write(&e->pools[i], offset,
        lean_sarray_cptr(bytes), lean_sarray_size(bytes));
    return finish(e, "Wayland pool write", code, lean_box(0));
}

LEAN_EXPORT lean_obj_res lgtk_wl_lean_dispose(b_lean_obj_arg h, uint64_t key) {
    LOCK(h);
    int i = find(e, key);
    if (!key || i < 0) return finish(e, "Wayland pool", ENOENT, lean_box(0));
    e->keys[i] = 0;
    e->available += e->pools[i].size;
    return finish(e, "Wayland dispose", lgtk_wl_pool_destroy(&e->pools[i]), lean_box(0));
}

/* The key of a pool, or of the pipe until its write end is sent. The first
   progress carries the write end, and the copy here is closed.
   Key zero sends bytes alone. Zero progress means retry unchanged. On
   ANY positive progress send the rest with key zero, even on short writes. */
LEAN_EXPORT lean_obj_res lgtk_wl_lean_send(b_lean_obj_arg h, b_lean_obj_arg bytes,
                                          uint32_t offset, uint32_t length, uint64_t key) {
    size_t n = lean_sarray_size(bytes);
    if (offset > n || !length || length > n - offset || length > LGTK_WL_CHUNK)
        return failure("Wayland send range", EINVAL);
    LOCK(h);
    int i = key ? find(e, key) : -1;
    int *fd = i >= 0 ? &e->pools[i].fd : key && key == e->pipe && e->writer >= 0 ? &e->writer : NULL;
    if (key && !fd) return finish(e, "Wayland send pool", ENOENT, lean_box(0));
    size_t sent;
    int code = lgtk_wl_send(e->fd, lean_sarray_cptr(bytes) + offset, length,
                            fd, key != 0, &sent);
    if (!code && fd == &e->writer) lgtk_wl_discard(fd, 1);
    return finish(e, "Wayland send", retry(code) ? 0 : code, lean_box_uint32((uint32_t)sent));
}

/* One pipe at a time, under a key with the top bit. Its write end leaves with lgtk_wl_lean_send. */
LEAN_EXPORT lean_obj_res lgtk_wl_lean_pipe(b_lean_obj_arg h, uint64_t key) {
    LOCK(h);
    int code = key <= e->latest_pipe || !(key & PIPE_KEY) ? EINVAL : e->pipe ? ENOSPC : lgtk_wl_pipe(&e->reader, &e->writer);
    if (!code) e->pipe = e->latest_pipe = key;
    return finish(e, "Wayland pipe", code, lean_box(0));
}

/* None is nothing now. Some empty is the end. The pipe stays until dropped. */
LEAN_EXPORT lean_obj_res lgtk_wl_lean_pipe_read(b_lean_obj_arg h, uint64_t key, uint32_t cap) {
    if (!cap || cap > LGTK_WL_CHUNK) return failure("Wayland pipe capacity", EINVAL);
    LOCK(h);
    if (!key || key != e->pipe) return finish(e, "Wayland pipe", ENOENT, lean_box(0));
    lean_object *bytes = lean_alloc_sarray(1, 0, cap);
    size_t n;
    int ended, code = lgtk_wl_pipe_read(e->reader, lean_sarray_cptr(bytes), cap, &n, &ended);
    if (code || (!n && !ended)) {
        lean_dec(bytes);
        return finish(e, "Wayland pipe read", code, lean_box(0));
    }
    lean_sarray_set_size(bytes, n);
    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, bytes);
    return finish(e, "Wayland pipe read", 0, some);
}

LEAN_EXPORT lean_obj_res lgtk_wl_lean_pipe_drop(b_lean_obj_arg h, uint64_t key) {
    LOCK(h);
    if (!key || key != e->pipe) return finish(e, "Wayland pipe", ENOENT, lean_box(0));
    lgtk_wl_discard(&e->reader, 1);
    lgtk_wl_discard(&e->writer, 1);
    e->pipe = 0;
    return finish(e, "Wayland pipe", 0, lean_box(0));
}

/* Except.error errno, or Except.ok number. */
static lean_obj_res outcome(int code, uint32_t number) {
    lean_object *o = lean_alloc_ctor(code ? 0 : 1, 1, 0);
    lean_ctor_set(o, 0, lean_box_uint32(code ? (uint32_t)code : number));
    return o;
}

static int find_sink(endpoint *e, uint64_t key) {
    for (int i = 0; i < SINKS; ++i) if (e->sink_keys[i] == key) return i;
    return -1;
}

/* The oldest queued descriptor becomes the sink of a new key. Gives its slot,
   the number of its bit in poll. Anything but a slot has closed the descriptor. */
LEAN_EXPORT lean_obj_res lgtk_wl_lean_sink(b_lean_obj_arg h, uint64_t key) {
    LOCK(h);
    if (!e->count) return finish(e, "Wayland descriptor", ENODATA, lean_box(0));
    int fd = oldest(e), i = find_sink(e, 0);
    if (key <= e->latest_sink || i < 0) {
        lgtk_wl_discard(&fd, 1);
        return finish(e, "Wayland sink", i < 0 ? ENOSPC : EINVAL, lean_box(0));
    }
    int code = lgtk_wl_sink_prepare(fd, &e->is_socket[i]);
    if (code) lgtk_wl_discard(&fd, 1);
    else {
        e->sinks[i] = fd;
        e->sink_keys[i] = e->latest_sink = key;
    }
    return finish(e, "Wayland sink", 0, outcome(code, (uint32_t)i));
}

/* Ok zero is nothing now. An error ends the transfer (EPIPE: the reader is
   gone). The sink stays until it is closed. */
LEAN_EXPORT lean_obj_res lgtk_wl_lean_sink_write(b_lean_obj_arg h, uint64_t key, b_lean_obj_arg bytes,
                                                uint32_t offset, uint32_t length) {
    size_t n = lean_sarray_size(bytes), sent;
    if (offset > n || !length || length > n - offset || length > LGTK_WL_CHUNK)
        return failure("Wayland sink range", EINVAL);
    LOCK(h);
    int i = find_sink(e, key);
    if (!key || i < 0) return finish(e, "Wayland sink", ENOENT, lean_box(0));
    int code = lgtk_wl_sink_write(e->sinks[i], e->is_socket[i],
                                  lean_sarray_cptr(bytes) + offset, length, &sent);
    return finish(e, "Wayland sink", 0, outcome(retry(code) ? 0 : code, (uint32_t)sent));
}

LEAN_EXPORT lean_obj_res lgtk_wl_lean_sink_close(b_lean_obj_arg h, uint64_t key) {
    LOCK(h);
    int i = find_sink(e, key);
    if (!key || i < 0) return finish(e, "Wayland sink", ENOENT, lean_box(0));
    lgtk_wl_discard(&e->sinks[i], 1);
    e->sink_keys[i] = 0;
    return finish(e, "Wayland sink", 0, lean_box(0));
}
