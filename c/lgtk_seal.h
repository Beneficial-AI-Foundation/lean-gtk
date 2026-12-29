/* The two system call filters of the sealed Hello (docs/restricted-linux.md, "What is permitted").
   Stage 1 is set by c/lgtk_launch.c before the program exists, stage 2 by c/lgtk_seal.c.
   Tests/Backend/Seal.c runs both tables in an interpreter and changes every jump. */
#pragma once
#if !defined(__linux__) || !defined(__aarch64__)
#error "The filters were tested on aarch64 Linux only."
#endif
#include <errno.h>
#include <fcntl.h>
#include <linux/audit.h>
#include <linux/filter.h>
#include <linux/seccomp.h>
#include <stddef.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#include <unistd.h>

#define LGTK_DISPLAY_FD 3 /* where the launcher leaves the connection */

/* Both halves of argument n. The machine is little-endian. */
#define LOW(n) BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, args[n]))
#define HIGH(n) BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, args[n]) + 4)
#define EQ(v, yes, no) BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, (v), yes, no)
#define ANY(v, yes, no) BPF_JUMP(BPF_JMP | BPF_JSET | BPF_K, (v), yes, no)
#define GIVE(v) BPF_STMT(BPF_RET | BPF_K, (v))
#define ALLOW GIVE(SECCOMP_RET_ALLOW)
#define REFUSE(e) GIVE(SECCOMP_RET_ERRNO | (e))
#define END GIVE(SECCOMP_RET_KILL_PROCESS)

/* Each rule starts with the number of the call in the accumulator. It skips itself for another
   call, and otherwise always returns, so that the number is still there for the next rule. */
#define RULE(call, length) EQ(__NR_##call, 0, length)
#define PASS(call) RULE(call, 1), ALLOW
#define ANSWER(call, answer) RULE(call, 1), answer
#define HEAD BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, arch)), \
    EQ(AUDIT_ARCH_AARCH64, 1, 0), END, \
    BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, nr))
/* Argument n is v, in all 64 bits. */
#define ONE(call, n, v, no) RULE(call, 6), LOW(n), EQ(v, 0, 3), HIGH(n), EQ(0, 0, 1), ALLOW, no
/* Argument n is v, and argument m is w. */
#define TWO(call, n, v, m, w, no) RULE(call, 10), LOW(n), EQ(v, 0, 7), HIGH(n), EQ(0, 0, 5), \
    LOW(m), EQ(w, 0, 3), HIGH(m), EQ(0, 0, 1), ALLOW, no

/* What the C library gives for a thread: it shares everything and has no namespace of its own. */
#define LGTK_THREAD 0x3d0f00

static const struct sock_filter lgtk_stage1[] = {
    HEAD,
    ANSWER(io_uring_setup, REFUSE(ENOSYS)), /* libuv then uses epoll */
    ANSWER(clone3, REFUSE(ENOSYS)),         /* its flags are behind a pointer; glibc then uses clone */
    ONE(clone, 0, LGTK_THREAD, REFUSE(EPERM)),
    /* Only for the process itself, and only to read a limit. */
    TWO(prlimit64, 0, 0, 2, 0, REFUSE(EPERM)),
    TWO(seccomp, 0, SECCOMP_SET_MODE_FILTER, 1, SECCOMP_FILTER_FLAG_TSYNC, REFUSE(EPERM)),
    RULE(prctl, 5), LOW(0), EQ(PR_GET_NO_NEW_PRIVS, 1, 0), EQ(PR_GET_SECCOMP, 0, 1), ALLOW, REFUSE(EPERM),
    /* No owner of a descriptor, which would let it send a signal, and no copy. */
    ONE(fcntl, 1, F_GETFL, REFUSE(EPERM)),
    /* Landlock decides about the path, by what the descriptor may read or write. The access mode 3 asks for
       neither, so Landlock lets it open every device, and O_PATH is not asked about at all. */
    RULE(openat, 4), LOW(2), ANY(~(unsigned)(O_CLOEXEC | O_DIRECTORY), 1, 0), ALLOW, REFUSE(EPERM),
    /* Code comes from the pinned files, and memory that was ever writable does not become code. */
    RULE(mmap, 7), LOW(2), ANY(PROT_EXEC, 0, 3), ANY(PROT_WRITE, 3, 0), LOW(3), ANY(MAP_ANONYMOUS, 1, 0),
        ALLOW, REFUSE(EPERM),
    RULE(mprotect, 4), LOW(2), ANY(PROT_EXEC, 1, 0), ALLOW, REFUSE(EPERM),
    PASS(execve), PASS(faccessat), PASS(fstat), PASS(newfstatat), PASS(read), PASS(close),
    PASS(brk), PASS(munmap), PASS(madvise),
    PASS(set_tid_address), PASS(set_robust_list), PASS(rseq), PASS(futex), PASS(sched_yield),
    PASS(sched_getaffinity), PASS(getcpu), PASS(gettid), PASS(getpid),
    PASS(rt_sigaction), PASS(rt_sigprocmask), PASS(rt_sigreturn), PASS(sigaltstack),
    PASS(epoll_create1), PASS(epoll_ctl), PASS(epoll_pwait), PASS(pipe2), PASS(eventfd2), PASS(write),
    PASS(ppoll), PASS(sendto), PASS(recvfrom), PASS(getpeername),
    PASS(getrandom), PASS(clock_gettime), PASS(uname), PASS(sysinfo),
    PASS(exit), PASS(exit_group),
    REFUSE(EPERM)
};

static const struct sock_filter lgtk_stage2[] = {
    HEAD,
    /* The event thread may begin after the seal. Its first allocation asks for memory nodes in /sys, and takes
       a refusal for "none". */
    ANSWER(faccessat, REFUSE(EPERM)),
    PASS(ppoll), PASS(recvfrom),
    ONE(sendto, 4, 0, END), /* no address */
    RULE(mmap, 6), LOW(2), ANY(PROT_EXEC, 3, 0), LOW(3), ANY(MAP_ANONYMOUS, 0, 1), ALLOW, END,
    RULE(mprotect, 4), LOW(2), ANY(PROT_EXEC, 1, 0), ALLOW, END,
    PASS(munmap), PASS(madvise), PASS(brk),
    PASS(futex), PASS(sched_yield), PASS(getcpu), PASS(set_robust_list), PASS(rseq), PASS(gettid), PASS(getpid),
    PASS(epoll_ctl), PASS(epoll_pwait), PASS(read), PASS(write), PASS(close),
    PASS(clock_gettime), PASS(getrandom),
    PASS(rt_sigprocmask), PASS(rt_sigreturn), PASS(sigaltstack),
    PASS(exit), PASS(exit_group),
    END
};

/* 0, or -1 with errno, or the positive number of a thread that could not follow. */
static inline long lgtk_filter(const struct sock_filter *f, size_t count, unsigned flags) {
    struct sock_fprog p = { (unsigned short)count, (struct sock_filter *)f };
    return syscall(SYS_seccomp, SECCOMP_SET_MODE_FILTER, flags, &p);
}
#define LGTK_FILTER(table, flags) lgtk_filter(table, sizeof(table) / sizeof(*(table)), flags)
