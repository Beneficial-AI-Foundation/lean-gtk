/* Plan.md §3.4. Failures that cannot be had on demand from the system: a full
   file system, an interrupted call, a refused allocation. Linux only, linked with
   -Wl,--wrap=NAME for every name of FAULTS (scripts/sanitize.sh reads the list from
   this file), so the shims are compiled as they are.

   lgtk_fault(NAME, NTH, CODE): the NTH call of NAME from now fails with errno CODE.
   CODE 0 makes a transfer move nothing. CODE LGTK_SHORT cuts a transfer to half
   and makes fstatfs name a file system that is not tmpfs. */
#define _GNU_SOURCE
#include <dirent.h>
#include <errno.h>
#include <poll.h>
#include <pthread.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/un.h>
#include <sys/vfs.h>
#include <time.h>
#include <unistd.h>

#define FAULTS(X) X(calloc) X(malloc) X(pthread_mutex_init) X(clock_gettime) X(poll) X(ppoll) \
    X(fcntl) X(syscall) X(fdopendir) X(readdir) X(closedir) X(close) X(fstat) X(fstatfs) X(open) \
    X(read) X(pread) X(pwrite) X(ftruncate) X(fallocate) X(socket) X(connect) X(sendmsg) X(recvmsg)

enum { LGTK_SHORT = -1 };
#define X(name) name##_call,
enum { FAULTS(X) CALLS };
#undef X
#define X(name) #name,
static const char *const names[] = { FAULTS(X) };
#undef X
static struct { int nth, code; } plan[CALLS];

void lgtk_fault(const char *name, int nth, int code) {
    for (int i = 0; i < CALLS; i++)
        if (!strcmp(names[i], name)) { plan[i].nth = nth; plan[i].code = code; return; }
    fprintf(stderr, "no such fault: %s\n", name);
    abort();
}

/* The planned failures that did not happen. */
int lgtk_faults_left(void) {
    int n = 0;
    for (int i = 0; i < CALLS; i++) if (plan[i].nth) {
        fprintf(stderr, "fault not reached: %s\n", names[i]);
        plan[i].nth = 0;
        n++;
    }
    return n;
}

static int hit(int call) { return plan[call].nth && !--plan[call].nth; }
#define FAIL(call, value) do { if (hit(call##_call)) { errno = plan[call##_call].code; return value; } } while (0)

/* The answer of a faulty transfer in *result, or 0 to go on with *size bytes. */
static int transfer(int call, size_t *size, ssize_t *result) {
    if (!hit(call)) return 0;
    int code = plan[call].code;
    if (code == LGTK_SHORT) { *size = (*size + 1) / 2; return 0; }
    errno = code;
    *result = code ? -1 : 0;
    return 1;
}

void *__real_calloc(size_t, size_t);
void *__wrap_calloc(size_t n, size_t size) { FAIL(calloc, NULL); return __real_calloc(n, size); }
void *__real_malloc(size_t);
void *__wrap_malloc(size_t size) { FAIL(malloc, NULL); return __real_malloc(size); }

int __real_pthread_mutex_init(pthread_mutex_t *, const pthread_mutexattr_t *);
int __wrap_pthread_mutex_init(pthread_mutex_t *m, const pthread_mutexattr_t *a) {
    return hit(pthread_mutex_init_call) ? plan[pthread_mutex_init_call].code
                                        : __real_pthread_mutex_init(m, a);
}
int __real_clock_gettime(clockid_t, struct timespec *);
int __wrap_clock_gettime(clockid_t c, struct timespec *t) { FAIL(clock_gettime, -1); return __real_clock_gettime(c, t); }
int __real_poll(struct pollfd *, nfds_t, int);
int __wrap_poll(struct pollfd *p, nfds_t n, int ms) { FAIL(poll, -1); return __real_poll(p, n, ms); }
int __real_ppoll(struct pollfd *, nfds_t, const struct timespec *, const sigset_t *);
int __wrap_ppoll(struct pollfd *p, nfds_t n, const struct timespec *t, const sigset_t *s) {
    FAIL(ppoll, -1);
    return __real_ppoll(p, n, t, s);
}

/* Every use in the shims passes an int, a pointer or nothing. */
int __real_fcntl(int, int, ...);
int __wrap_fcntl(int fd, int command, ...) {
    va_list args;
    va_start(args, command);
    long argument = va_arg(args, long);
    va_end(args);
    FAIL(fcntl, -1);
    return __real_fcntl(fd, command, argument);
}
long __real_syscall(long, ...);
long __wrap_syscall(long number, ...) {
    long a[4];
    va_list args;
    va_start(args, number);
    for (int i = 0; i < 4; i++) a[i] = va_arg(args, long);
    va_end(args);
    FAIL(syscall, -1);
    return __real_syscall(number, a[0], a[1], a[2], a[3]);
}
int __real_open(const char *, int, ...);
int __wrap_open(const char *path, int flags, ...) { FAIL(open, -1); return __real_open(path, flags, 0600); }

DIR *__real_fdopendir(int);
DIR *__wrap_fdopendir(int fd) { FAIL(fdopendir, NULL); return __real_fdopendir(fd); }
struct dirent *__real_readdir(DIR *);
struct dirent *__wrap_readdir(DIR *d) { FAIL(readdir, NULL); return __real_readdir(d); }
/* A failed close still closes, as on Linux. */
int __real_closedir(DIR *);
int __wrap_closedir(DIR *d) { int r = __real_closedir(d); FAIL(closedir, -1); return r; }
int __real_close(int);
int __wrap_close(int fd) { int r = __real_close(fd); FAIL(close, -1); return r; }

int __real_fstat(int, struct stat *);
int __wrap_fstat(int fd, struct stat *st) { FAIL(fstat, -1); return __real_fstat(fd, st); }
int __real_fstatfs(int, struct statfs *);
int __wrap_fstatfs(int fd, struct statfs *fs) {
    int r = __real_fstatfs(fd, fs);
    if (!hit(fstatfs_call)) return r;
    if (plan[fstatfs_call].code == LGTK_SHORT) { fs->f_type = 0; return 0; }
    errno = plan[fstatfs_call].code;
    return -1;
}
int __real_ftruncate(int, off_t);
int __wrap_ftruncate(int fd, off_t size) { FAIL(ftruncate, -1); return __real_ftruncate(fd, size); }
int __real_fallocate(int, int, off_t, off_t);
int __wrap_fallocate(int fd, int mode, off_t at, off_t size) {
    FAIL(fallocate, -1);
    return __real_fallocate(fd, mode, at, size);
}
int __real_socket(int, int, int);
int __wrap_socket(int a, int b, int c) { FAIL(socket, -1); return __real_socket(a, b, c); }

/* The address of the last connect and its length, also of one that failed as planned. */
struct sockaddr_un lgtk_fault_address;
socklen_t lgtk_fault_address_size;
int __real_connect(int, const struct sockaddr *, socklen_t);
int __wrap_connect(int fd, const struct sockaddr *address, socklen_t size) {
    memset(&lgtk_fault_address, 0xAA, sizeof lgtk_fault_address);
    if (size <= sizeof lgtk_fault_address) memcpy(&lgtk_fault_address, address, size);
    lgtk_fault_address_size = size;
    FAIL(connect, -1);
    return __real_connect(fd, address, size);
}

ssize_t __real_read(int, void *, size_t);
ssize_t __wrap_read(int fd, void *p, size_t n) {
    ssize_t r;
    return transfer(read_call, &n, &r) ? r : __real_read(fd, p, n);
}
ssize_t __real_pread(int, void *, size_t, off_t);
ssize_t __wrap_pread(int fd, void *p, size_t n, off_t at) {
    ssize_t r;
    return transfer(pread_call, &n, &r) ? r : __real_pread(fd, p, n, at);
}
ssize_t __real_pwrite(int, const void *, size_t, off_t);
ssize_t __wrap_pwrite(int fd, const void *p, size_t n, off_t at) {
    ssize_t r;
    return transfer(pwrite_call, &n, &r) ? r : __real_pwrite(fd, p, n, at);
}
ssize_t __real_sendmsg(int, const struct msghdr *, int);
ssize_t __wrap_sendmsg(int fd, const struct msghdr *m, int flags) {
    size_t n = 0;
    ssize_t r;
    return transfer(sendmsg_call, &n, &r) ? r : __real_sendmsg(fd, m, flags);
}

/* The next recvmsg gives these control bytes and `bytes` bytes of nothing. */
static const void *control;
static size_t control_size;
static ssize_t bytes;
void lgtk_fault_control(const void *data, size_t size, ssize_t n) {
    control = data;
    control_size = size;
    bytes = n;
}
ssize_t __real_recvmsg(int, struct msghdr *, int);
ssize_t __wrap_recvmsg(int fd, struct msghdr *m, int flags) {
    FAIL(recvmsg, -1);
    if (!control) return __real_recvmsg(fd, m, flags);
    memcpy(m->msg_control, control, control_size);
    m->msg_controllen = control_size;
    m->msg_flags = 0;
    control = NULL;
    return bytes;
}
