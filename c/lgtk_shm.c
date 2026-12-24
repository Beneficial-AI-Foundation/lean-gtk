/* Plan.md §3.4, §8.4 "present". Memory shared with a local display server.
   Three calls and no policy: Lean chooses every size, offset and packet byte.

   The memory is a sealed memfd and travels as a descriptor (MIT-SHM AttachFd).
   It has no name, no global identifier and no other owner, so nothing can be
   left behind: the kernel frees it with the last descriptor and mapping, also
   after a crash of either side. The seals stop the peer from truncating it. */
#define _GNU_SOURCE
#include <lean/lean.h>
#include <errno.h>

static lean_obj_res failure(const char *what, int code) {
    return lean_io_result_mk_error(
        lean_mk_io_error_other_error((uint32_t)code, lean_mk_string(what)));
}

#ifdef __linux__
#include <fcntl.h>
#include <linux/memfd.h>
#include <pthread.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/syscall.h>
#include <unistd.h>

/* Never changed after creation, so threads may share it. The finalizer is the
   only release: no caller can hold a handle to a closed descriptor. */
typedef struct { int fd; uint32_t size; } segment;

static void finalize(void *data) { close(((segment *)data)->fd); free(data); }
static void visit(void *data, b_lean_obj_arg f) { (void)data; (void)f; }
static lean_external_class *cls;
static pthread_once_t once = PTHREAD_ONCE_INIT;
static void register_class(void) { cls = lean_register_external_class(finalize, visit); }

/* Storage is reserved here, so neither a later write nor the server's reads
   can find the file system full. */
LEAN_EXPORT lean_obj_res lgtk_shm_create(uint32_t size) {
    if (!size || size > INT32_MAX) return failure("shared segment size", EINVAL);
    pthread_once(&once, register_class);
    segment *s = malloc(sizeof(*s));
    if (!s) return failure("shared segment", ENOMEM);
    /* Lean's linker may target a libc without the memfd_create wrapper. */
    int fd = (int)syscall(SYS_memfd_create, "lgtk-shm", MFD_CLOEXEC | MFD_ALLOW_SEALING);
    if (fd < 0 || fallocate(fd, 0, 0, (off_t)size) < 0 ||
        fcntl(fd, F_ADD_SEALS, F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_SEAL) < 0) {
        int code = errno;
        if (fd >= 0) close(fd);
        free(s);
        return failure("shared segment", code);
    }
    *s = (segment){ fd, size };
    return lean_io_result_mk_ok(lean_alloc_external(cls, s));
}

/* One copy of all the bytes to the offset. There is no mapping on this side. */
LEAN_EXPORT lean_obj_res lgtk_shm_write(b_lean_obj_arg handle, uint32_t offset, b_lean_obj_arg data) {
    const segment *s = lean_get_external_data(handle);
    size_t size = lean_sarray_size(data), pos = 0;
    if (offset > s->size || size > s->size - offset)
        return failure("shared segment range", EINVAL);
    while (pos < size) {
        ssize_t n = pwrite(s->fd, lean_sarray_cptr(data) + pos, size - pos, (off_t)(offset + pos));
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) return failure("shared segment write", n ? errno : EIO);
        pos += (size_t)n;
    }
    return lean_io_result_mk_ok(lean_box(0));
}

/* Send the start of a packet with the descriptor attached to its first byte.
   Returns the number of bytes sent, zero for try again. The caller sends the
   rest as ordinary data. */
LEAN_EXPORT lean_obj_res lgtk_shm_send(b_lean_obj_arg handle, uint32_t socket, b_lean_obj_arg packet) {
    const segment *s = lean_get_external_data(handle);
    if (!lean_sarray_size(packet)) return failure("shared segment packet", EINVAL);
    union { struct cmsghdr align; unsigned char data[CMSG_SPACE(sizeof(int))]; } control = {0};
    struct iovec io = { lean_sarray_cptr(packet), lean_sarray_size(packet) };
    struct msghdr msg = { .msg_iov = &io, .msg_iovlen = 1,
        .msg_control = control.data, .msg_controllen = sizeof(control.data) };
    struct cmsghdr *c = CMSG_FIRSTHDR(&msg);
    c->cmsg_level = SOL_SOCKET;
    c->cmsg_type = SCM_RIGHTS;
    c->cmsg_len = CMSG_LEN(sizeof(int));
    memcpy(CMSG_DATA(c), &s->fd, sizeof(int));
    ssize_t n = sendmsg((int)socket, &msg, MSG_DONTWAIT | MSG_NOSIGNAL);
    if (n < 0 && errno != EAGAIN && errno != EWOULDBLOCK && errno != EINTR)
        return failure("shared segment send", errno);
    return lean_io_result_mk_ok(lean_usize_to_nat(n < 0 ? 0 : (size_t)n));
}

#else /* No descriptor passing to an X server here. The caller uses PutImage. */
LEAN_EXPORT lean_obj_res lgtk_shm_create(uint32_t size) {
    (void)size;
    return failure("shared segment", ENOTSUP);
}
LEAN_EXPORT lean_obj_res lgtk_shm_write(b_lean_obj_arg s, uint32_t offset, b_lean_obj_arg data) {
    (void)s; (void)offset; (void)data;
    return failure("shared segment", ENOTSUP);
}
LEAN_EXPORT lean_obj_res lgtk_shm_send(b_lean_obj_arg s, uint32_t socket, b_lean_obj_arg packet) {
    (void)s; (void)socket; (void)packet;
    return failure("shared segment", ENOTSUP);
}
#endif
