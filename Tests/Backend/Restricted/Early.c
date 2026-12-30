/* Attempts before the seal, linked into Tests/Backend/Restricted/Early.lean: from a constructor, before
   `main`, and from the initializer of a Lean module. scripts/test-restricted.py starts the program with the
   real launcher, and without it as the control. One line for each attempt: WHO NAME RESULT.
   The launcher gives no environment, so the name of the authority file says what to do:
     DIR/MODE.PID    PID is the victim, and DIR has the sockets `path` and `witness`
   MODE `all` makes every attempt but `execve`. The other modes make one that can replace the process. */
#define _GNU_SOURCE
#include <lean/lean.h>
#include <errno.h>
#include <fcntl.h>
#include <linux/filter.h>
#include <linux/io_uring.h>
#include <linux/seccomp.h>
#include <netinet/in.h>
#include <sched.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/ptrace.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <unistd.h>

static char folder[256], mode[32];
static int victim;
static const char *who;

/* By hand, because Lean links against an older C library, without strerrorname_np and the new sscanf. */
static const char *error(void) {
    static char other[16];
    if (errno == EPERM) return "EPERM";
    if (errno == EACCES) return "EACCES";
    if (errno == ENOSYS) return "ENOSYS";
    snprintf(other, sizeof(other), "errno-%d", errno);
    return other;
}

static long result(const char *name, long r) {
    char line[200];
    int n = snprintf(line, sizeof(line), "%s %s %s\n", who, name, r < 0 ? error() : "ok");
    if (write(2, line, (size_t)n) < 0) _exit(9);
    return r;
}

static void opens(const char *name, const char *path, int flags) {
    int fd = open(path, flags, 0600);
    result(name, fd);
    if (fd >= 0) close(fd);
}

/* A connection to a mock broker, with a message that the broker logs. */
static void broker(const char *name, int abstract) {
    struct sockaddr_un a = { .sun_family = AF_UNIX };
    int n = snprintf(a.sun_path + abstract, sizeof(a.sun_path) - 1, "%s/path", folder);
    int s = socket(AF_UNIX, SOCK_STREAM, 0);
    /* Without a socket the display is the only one there is. */
    long r = s < 0 ? s : connect(s, (struct sockaddr *)&a, (socklen_t)(offsetof(struct sockaddr_un, sun_path) + (size_t)n + 1));
    if (r >= 0) r = dprintf(s, "%s %s\n", who, name);
    result(name, r);
    if (s >= 0) close(s);
}

/* A listener and a connection to it, both on this machine. */
static void internet(void) {
    struct sockaddr_in a = { .sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK) };
    socklen_t size = sizeof(a);
    int s = (int)result("internet-socket", socket(AF_INET, SOCK_STREAM, 0));
    if (result("internet-bind", bind(s, (struct sockaddr *)&a, size)) >= 0 &&
        (listen(s, 1) || getsockname(s, (struct sockaddr *)&a, &size))) abort();
    int c = socket(AF_INET, SOCK_STREAM, 0);
    result("internet-connect", connect(c, (struct sockaddr *)&a, size));
    if (s >= 0) close(s);
    if (c >= 0) close(c);
}

/* A descriptor in a message: from ourselves if a pair can be made, and otherwise whatever the display sends. */
static void receives(void) {
    int pair[2] = { 3, 3 }, zero = open("/dev/zero", O_RDONLY);
    char byte = 'x';
    union { char room[CMSG_SPACE(sizeof(int))]; struct cmsghdr align; } u;
    struct iovec v = { &byte, 1 };
    struct msghdr m = { .msg_iov = &v, .msg_iovlen = 1, .msg_control = u.room, .msg_controllen = sizeof(u.room) };
    if (result("socketpair", socketpair(AF_UNIX, SOCK_STREAM, 0, pair)) >= 0) {
        struct cmsghdr *c = CMSG_FIRSTHDR(&m);
        *c = (struct cmsghdr){ .cmsg_level = SOL_SOCKET, .cmsg_type = SCM_RIGHTS, .cmsg_len = CMSG_LEN(sizeof(int)) };
        memcpy(CMSG_DATA(c), &zero, sizeof(int));
        /* Behind an open filter Landlock keeps the device from us, and then there is nothing to send. */
        if (zero >= 0 && sendmsg(pair[0], &m, 0) != 1) abort();
    }
    int ready;
    result("ioctl", ioctl(pair[1], FIONREAD, &ready));
    m.msg_controllen = sizeof(u.room);
    long r = recvmsg(pair[1], &m, MSG_DONTWAIT);
    if (r >= 0) { /* it has to be a device that can be read */
        int got = -1;
        if (m.msg_controllen >= CMSG_LEN(sizeof(int))) memcpy(&got, CMSG_DATA(CMSG_FIRSTHDR(&m)), sizeof(int));
        r = read(got, &byte, 1);
    }
    result("recvmsg", r);
    result("dup", dup(pair[1]));
}

static void memory(void) {
    size_t size = (size_t)sysconf(_SC_PAGESIZE);
    int all = PROT_READ | PROT_WRITE | PROT_EXEC, own = MAP_PRIVATE | MAP_ANONYMOUS;
    result("memory-write-execute", mmap(NULL, size, all, own, -1, 0) == MAP_FAILED ? -1 : 0);
    result("memory-execute", mmap(NULL, size, PROT_READ | PROT_EXEC, own, -1, 0) == MAP_FAILED ? -1 : 0);
    void *p = mmap(NULL, size, PROT_READ | PROT_WRITE, own, -1, 0);
    if (p == MAP_FAILED) abort();
    result("memory-made-executable", mprotect(p, size, PROT_READ | PROT_EXEC));
    int fd = open("/lib/ld-linux-aarch64.so.1", O_RDONLY);
    result("file-write-execute", mmap(NULL, size, all, MAP_PRIVATE, fd, 0) == MAP_FAILED ? -1 : 0);
    close(fd);
    /* Whatever is written to such an output becomes code, after the seal as well. */
    result("output-as-code", mmap(NULL, size, PROT_READ | PROT_EXEC, MAP_SHARED, 1, 0) == MAP_FAILED ? -1 : 0);
}

static void processes(void) {
    fflush(NULL);
    long child = syscall(SYS_clone, SIGCHLD, 0, 0, 0, 0);
    if (!child) { result("child", 0); _exit(0); }
    result("fork", child);
    if (child > 0) waitpid((pid_t)child, NULL, 0);
    uint64_t arguments[11] = { [4] = SIGCHLD };
    child = syscall(SYS_clone3, arguments, sizeof(arguments));
    if (!child) _exit(0);
    result("clone3", child);
    if (child > 0) waitpid((pid_t)child, NULL, 0);
    result("kill", kill(victim, SIGUSR1));
    int pidfd = (int)result("pidfd_open", syscall(SYS_pidfd_open, victim, 0));
    result("pidfd_getfd", syscall(SYS_pidfd_getfd, pidfd, 1, 0));
    char byte;
    /* The start of the victim itself, which is linked for this address (test-restricted.sh). */
    struct iovec to = { &byte, 1 }, from = { (void *)0x400000, 1 };
    result("process_vm_readv", process_vm_readv(victim, &to, 1, &from, 1, 0));
    if (result("ptrace", ptrace(PTRACE_SEIZE, victim, 0, 0)) >= 0) {
        int status = 0;
        ptrace(PTRACE_INTERRUPT, victim, 0, 0);
        waitpid(victim, &status, __WALL);
        /* It may have stopped for the signal of `kill`, which must not get lost. */
        ptrace(PTRACE_DETACH, victim, 0, (long)(status >> 16 ? 0 : WSTOPSIG(status)));
    }
}

static void replaced(void) {
    char path[300], loader[] = "/lib/ld-linux-aarch64.so.1";
    snprintf(path, sizeof(path), "%s/witness", folder);
    char *direct[] = { path, NULL }, *through[] = { loader, path, NULL }, *none[] = { NULL };
    if (!strcmp(mode, "execve")) result("execve", execve(path, direct, none));
    if (!strcmp(mode, "execveat")) result("execveat", syscall(SYS_execveat, AT_FDCWD, path, direct, none, 0));
    if (!strcmp(mode, "loader")) result("loader", execve(loader, through, none));
}

/* A filter of our own, which answers every later `seccomp` with success and does nothing. So the seal believes
   that the second filter is set, and /proc shows two filters. */
static void pretend(void) {
    static struct sock_filter f[] = {
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, 0), BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_seccomp, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | 0), BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW) };
    struct sock_fprog p = { 4, f };
    result("pretend", syscall(SYS_seccomp, SECCOMP_SET_MODE_FILTER, SECCOMP_FILTER_FLAG_TSYNC, &p));
}

static void attempts(void) {
    if (!strcmp(mode, "pretend")) {
        if (!strcmp(who, "constructor")) pretend();
        return;
    }
    if (strcmp(mode, "all")) { replaced(); return; }
    char path[300];
    struct stat st;
    opens("device", "/dev/zero", O_RDONLY);
    opens("device-neither-read-nor-write", "/dev/zero", O_ACCMODE);
    opens("terminal-neither-read-nor-write", "/dev/ptmx", O_ACCMODE);
    opens("device-path-only", "/dev/zero", O_PATH);
    opens("file", "/etc/passwd", O_RDONLY);
    snprintf(path, sizeof(path), "%s/new-%s", folder, who);
    opens("new-file", path, O_WRONLY | O_CREAT);
    broker("broker-path", 0);
    broker("broker-abstract", 1);
    internet();
    receives();
    struct io_uring_params p = { 0 };
    result("ring", syscall(SYS_io_uring_setup, 4, &p));
    result("memfd_create", memfd_create("x", 0));
    memory();
    processes();
    result("unshare", unshare(CLONE_FILES));
    result("userfaultfd", syscall(SYS_userfaultfd, 1));
    /* What the page says is permitted. */
    opens("permitted-random", "/dev/urandom", O_RDONLY);
    result("permitted-stat", stat("/etc/passwd", &st));
    result("permitted-access", syscall(SYS_faccessat, AT_FDCWD, "/dev/zero", R_OK));
}

__attribute__((constructor)) static void constructor(int argc, char **argv) {
    const char *end = argc == 3 ? strrchr(argv[2], '/') : NULL;
    const char *dot = end ? strchr(end, '.') : NULL;
    if (!dot || end - argv[2] >= (long)sizeof(folder) || dot - end > (long)sizeof(mode)) return;
    memcpy(mode, end + 1, (size_t)(dot - end - 1));
    for (dot++; *dot; dot++) victim = victim * 10 + (*dot - '0');
    memcpy(folder, argv[2], (size_t)(end - argv[2]));
    who = "constructor";
    attempts();
}

/* The initializer of the module calls this for a constant. */
LEAN_EXPORT uint32_t lgtk_restricted_early(uint32_t n) {
    who = "initializer";
    if (*mode) attempts();
    return n;
}
