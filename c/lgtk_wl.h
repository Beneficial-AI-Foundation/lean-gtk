/* Plan.md §3.4, §4.10. Linux C ABI. Zero means success, otherwise errno.
   Serialize use and disposal. All buffers and descriptor arrays must
   cover the declared lengths and remain live through the call. No Lean
   object or caller pointer is retained. Supply a connected AF_UNIX stream
   with the default ancillary options. Use recvmsg for EVERY socket read. */
#ifndef LGTK_WL_H
#define LGTK_WL_H
#include <stddef.h>
#include <stdint.h>

enum { LGTK_WL_CHUNK = 65536, LGTK_WL_FDS = 28, LGTK_WL_KEYMAP = 262144 };

/* One nonblocking syscall. Send borrows all descriptors. On success
   advance by *sent and omit the entire descriptor batch on every suffix,
   even on a short write. On EAGAIN or EINTR retry the original arguments. */
int lgtk_wl_send(int socket, const uint8_t *bytes, size_t length,
                 const int *fds, size_t count, size_t *sent);

/* Receive transfers *count CLOEXEC descriptors in order. Queue them
   independently of the bytes. A zero-byte success is EOF. On error no
   descriptor escapes. Truncation or invalid controls are terminal, since
   the stream bytes have already been consumed. Ignore bytes on error. */
int lgtk_wl_recv(int socket, uint8_t *bytes, size_t capacity, size_t *received,
                 int *fds, size_t slots, size_t *count);

/* Close remaining owned descriptors once on rejection or disconnect.
   Pass only the populated slots. Consumed entries contain -1. */
void lgtk_wl_discard(int *fds, size_t count);

/* Consume one owned descriptor even on failure. Copy a checked length
   from offset zero without changing the file position. Zero consumes
   without reading. Nonempty reads require regular tmpfs storage (including
   memfd). Discard the output on error. The caller validates keymap bytes. */
int lgtk_wl_take_bytes(int *fd, uint8_t *out, size_t capacity, size_t length);

/* One fixed-size, shared backing file. Create into a fresh zeroed pool.
   Only the driver may hold this owner. Borrow fd for send. Keep the owner
   alive until all buffers are released, including across resizes. On
   transport teardown destroy every pool. Never use a received fd here. */
typedef struct { int fd; size_t size; } lgtk_wl_pool;

int lgtk_wl_pool_create(lgtk_wl_pool *pool, size_t size, size_t budget);
/* Caller chooses an idle slot and supplies its complete byte range.
   Never publish on error, since the range may be partially written. */
int lgtk_wl_pool_write(const lgtk_wl_pool *pool, size_t offset,
                       const uint8_t *bytes, size_t length);
int lgtk_wl_pool_destroy(lgtk_wl_pool *pool);

/* Clipboard bytes go through pipes (docs/wayland-clipboard-plan.md §5.5).
   Both ends are CLOEXEC and the caller owns both. Only the read end is
   nonblocking: the write end goes to another program, which may not expect
   EAGAIN. Close it once it is sent, or the reader never sees the end. */
int lgtk_wl_pipe(int *reader, int *writer);
/* One read. Success with *got zero is the end if *ended, else nothing now. */
int lgtk_wl_pipe_read(int fd, uint8_t *out, size_t capacity, size_t *got, int *ended);

/* A descriptor from another program: a pipe, a socket or a file. Make it
   nonblocking and say whether it is a socket. O_NONBLOCK belongs to the open
   file, which the peer may share, so the peer sees the change. Known limit: a
   peer that clears the flag again can make a later write to a full pipe block.
   A regular file is always ready and never gives EAGAIN. Borrows fd. */
int lgtk_wl_sink_prepare(int fd, int *is_socket);
/* One write, at most LGTK_WL_CHUNK bytes. A reader that is gone is EPIPE and
   never SIGPIPE: the signal is blocked in this thread for the one write, and
   the one that the write made is taken away. One that was pending before stays
   pending. The mask is restored; the disposition is never touched. */
int lgtk_wl_sink_write(int fd, int is_socket, const uint8_t *bytes, size_t length, size_t *sent);
#endif
