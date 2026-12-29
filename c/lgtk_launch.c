/* The first stage of the sandbox (docs/restricted-linux.md, "The order of the start").
     launch NUMBER AUTHORITY
   connects to the display NUMBER, gives up every right that the sealed Hello does not need, and
   becomes that program. lgtk_pins.h, written by scripts/sandbox-pins.py, names the program, the
   loader and the libraries with their SHA-256. Every failed step ends the start with a code of its
   own, before execve. There is no option to go on. */
#define _GNU_SOURCE
#include <errno.h>
#include <stdio.h>
#include <string.h>

/* The exit codes. scripts/test-sealed-hello.py has a start for each of them that can be caused. */
enum {
    BAD_ARGUMENTS = 64, NO_LANDLOCK, NO_SECCOMP, BAD_STREAM, BAD_DESCRIPTORS, NO_DISPLAY, FOREIGN_DISPLAY,
    NO_CORE_LIMIT, NO_FILE, CHANGED_FILE, NO_AUTHORITY, NO_RANDOM, NO_PRIVILEGE_LOCK, NO_RULESET, NO_RULE,
    NOT_RESTRICTED, NO_FILTER, NO_EXEC, UNSUPPORTED
};

static int refuse(int code, const char *step, int error) {
    fprintf(stderr, "launch: refused (%d): %s%s%s\n", code, step, error ? ": " : "", error ? strerror(error) : "");
    return code;
}

#if defined(__linux__) && defined(__aarch64__)
#include "lgtk_seal.h"
#include "lgtk_pins.h"
#include <limits.h>
#include <linux/landlock.h>
#include <stdint.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/sysmacros.h>
#include <sys/un.h>

#define ABI 6 /* Linux 6.12: the first with scopes for abstract sockets and signals */

/* ---- SHA-256 (FIPS 180-4) ---- */

static uint32_t turned(uint32_t x, int n) { return x >> n | x << (32 - n); }

static void block(uint32_t h[8], const uint8_t p[64]) {
    static const uint32_t k[64] = {
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2 };
    uint32_t w[64], v[8];
    for (int i = 0; i < 16; i++)
        w[i] = (uint32_t)p[4 * i] << 24 | (uint32_t)p[4 * i + 1] << 16 | (uint32_t)p[4 * i + 2] << 8 | p[4 * i + 3];
    for (int i = 16; i < 64; i++)
        w[i] = w[i - 16] + w[i - 7] + (turned(w[i - 15], 7) ^ turned(w[i - 15], 18) ^ w[i - 15] >> 3)
            + (turned(w[i - 2], 17) ^ turned(w[i - 2], 19) ^ w[i - 2] >> 10);
    memcpy(v, h, sizeof(v));
    for (int i = 0; i < 64; i++) {
        uint32_t a = v[7] + (turned(v[4], 6) ^ turned(v[4], 11) ^ turned(v[4], 25))
            + ((v[4] & v[5]) ^ (~v[4] & v[6])) + k[i] + w[i];
        uint32_t b = (turned(v[0], 2) ^ turned(v[0], 13) ^ turned(v[0], 22))
            + ((v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]));
        memmove(v + 1, v, 7 * sizeof(*v));
        v[4] += a;
        v[0] = a + b;
    }
    for (int i = 0; i < 8; i++) h[i] += v[i];
}

/* The hash of everything that can still be read. 0, or -1 with errno. */
static int sha256(int fd, uint8_t out[32]) {
    uint32_t h[8] = { 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19 };
    static uint8_t buffer[1 << 16];
    size_t have = 0;
    uint64_t total = 0;
    for (;;) {
        ssize_t n = read(fd, buffer + have, sizeof(buffer) - have);
        if (n < 0 && errno == EINTR) continue;
        if (n < 0) return -1;
        if (n == 0) break;
        total += (uint64_t)n;
        have += (size_t)n;
        size_t used = have / 64 * 64;
        for (size_t i = 0; i < used; i += 64) block(h, buffer + i);
        memmove(buffer, buffer + used, have -= used);
    }
    buffer[have++] = 0x80;
    size_t end = have <= 56 ? 64 : 128;
    memset(buffer + have, 0, end - have);
    for (int i = 0; i < 8; i++) buffer[end - 1 - (size_t)i] = (uint8_t)(total * 8 >> 8 * i);
    for (size_t i = 0; i < end; i += 64) block(h, buffer + i);
    for (int i = 0; i < 32; i++) out[i] = (uint8_t)(h[i / 4] >> (24 - 8 * (i % 4)));
    return 0;
}

/* ---- The checks ---- */

/* One to ten decimal digits in the usual form. The program checks the range. */
static int is_number(const char *s) {
    size_t n = strspn(s, "0123456789");
    return n && n <= 10 && !s[n] && (*s != '0' || n == 1);
}

static int is_device(const struct stat *st, unsigned a, unsigned b) {
    return S_ISCHR(st->st_mode) && st->st_rdev == makedev(a, b);
}

/* A program can type into its terminal, and write to a socket is a message to a broker. A file that can
   be read too could be mapped as code and then written, also after the seal. */
static int is_stream(int fd) {
    struct stat st;
    if (fstat(fd, &st)) return 0;
    if (S_ISREG(st.st_mode)) return (fcntl(fd, F_GETFL) & O_ACCMODE) == O_WRONLY;
    return S_ISFIFO(st.st_mode) || is_device(&st, 1, 3);
}

/* Landlock gives its ABI for the flag 1. Both answers of the filters have to be known. */
static int check_kernel(void) {
    long abi = syscall(SYS_landlock_create_ruleset, NULL, 0, LANDLOCK_CREATE_RULESET_VERSION);
    if (abi < 0) return refuse(NO_LANDLOCK, "Landlock", errno);
    if (abi < ABI) return refuse(NO_LANDLOCK, "Landlock is older than ABI 6", 0);
    static const uint32_t actions[] = { SECCOMP_RET_KILL_PROCESS, SECCOMP_RET_ERRNO };
    for (int i = 0; i < 2; i++)
        if (syscall(SYS_seccomp, SECCOMP_GET_ACTION_AVAIL, 0, &actions[i]))
            return refuse(NO_SECCOMP, "seccomp", errno);
    return 0;
}

/* Streams 0 to 2 are harmless, and nothing else is inherited. */
static int clean_descriptors(void) {
    struct stat st;
    if (!is_stream(1) || !is_stream(2))
        return refuse(BAD_STREAM, "standard output and error must be a pipe, /dev/null or a file that is open only to write", 0);
    int fd = open("/dev/null", O_RDONLY);
    if (fd < 0 || fstat(fd, &st) || !is_device(&st, 1, 3) || (fd && dup2(fd, 0)))
        return refuse(BAD_STREAM, "/dev/null", errno);
    if (syscall(SYS_close_range, 3, ~0u, 0)) return refuse(BAD_DESCRIPTORS, "inherited descriptors", errno);
    return 0;
}

/* The connection becomes descriptor 3 and is the only one that the program inherits on purpose. */
static int open_display(const char *number) {
    struct sockaddr_un a = { .sun_family = AF_UNIX };
    int n = snprintf(a.sun_path, sizeof(a.sun_path), "/tmp/.X11-unix/X%s", number);
    int fd = socket(AF_UNIX, SOCK_STREAM | SOCK_NONBLOCK, 0);
    if (fd < 0) return refuse(NO_DISPLAY, "display", errno);
    if (fd != LGTK_DISPLAY_FD) return refuse(BAD_DESCRIPTORS, "the number of the display connection", 0);
    if (connect(fd, (struct sockaddr *)&a, (socklen_t)(offsetof(struct sockaddr_un, sun_path) + (size_t)n + 1)))
        return refuse(NO_DISPLAY, "display", errno);
    struct ucred peer;
    socklen_t size = sizeof(peer);
    if (getsockopt(fd, SOL_SOCKET, SO_PEERCRED, &peer, &size)) return refuse(FOREIGN_DISPLAY, "owner of the display", errno);
    if (peer.uid != 0 && peer.uid != geteuid()) return refuse(FOREIGN_DISPLAY, "the display belongs to another user", 0);
    return 0;
}

/* A rule belongs to the file that was opened and not to its name. So a file that takes the name
   after the hash has no rule, and the program cannot read or start it. */
static int add_rule(int rules, int fd, uint64_t rights) {
    struct landlock_path_beneath_attr r = { .allowed_access = rights, .parent_fd = fd };
    return (int)syscall(SYS_landlock_add_rule, rules, LANDLOCK_RULE_PATH_BENEATH, &r, 0);
}

int main(int argc, char **argv) {
    static char display[32], authority[PATH_MAX + 16];
    int code, n = 0;
    if (argc == 3) n = snprintf(authority, sizeof(authority), "XAUTHORITY=%s", argv[2]);
    if (argc != 3 || !is_number(argv[1]) || argv[2][0] != '/' || n < 0 || (size_t)n >= sizeof(authority))
        return refuse(BAD_ARGUMENTS, "usage: launch NUMBER /ABSOLUTE/AUTHORITY", 0);
    snprintf(display, sizeof(display), "DISPLAY=:%s", argv[1]);
    if ((code = check_kernel()) || (code = clean_descriptors()) || (code = open_display(argv[1]))) return code;
    /* A core file would hold the password of the display. */
    struct rlimit none = { 0, 0 };
    if (setrlimit(RLIMIT_CORE, &none)) return refuse(NO_CORE_LIMIT, "core files", errno);

    enum { FILES = sizeof(lgtk_pins) / sizeof(*lgtk_pins) };
    int files[FILES];
    struct stat st;
    for (int i = 0; i < FILES; i++) {
        uint8_t hash[32];
        files[i] = open(lgtk_pins[i].path, O_RDONLY | O_CLOEXEC | O_NONBLOCK | O_NOCTTY);
        if (files[i] < 0 || fstat(files[i], &st)) return refuse(NO_FILE, lgtk_pins[i].path, errno);
        if (!S_ISREG(st.st_mode)) return refuse(NO_FILE, lgtk_pins[i].path, EINVAL);
        if (sha256(files[i], hash)) return refuse(NO_FILE, lgtk_pins[i].path, errno);
        if (memcmp(hash, lgtk_pins[i].sha256, 32)) return refuse(CHANGED_FILE, lgtk_pins[i].path, 0);
    }
    int secret = open(argv[2], O_PATH | O_CLOEXEC);
    if (secret < 0 || fstat(secret, &st)) return refuse(NO_AUTHORITY, "authority file", errno);
    if (!S_ISREG(st.st_mode)) return refuse(NO_AUTHORITY, "the authority file is not an ordinary file", 0);
    int chance = open("/dev/urandom", O_PATH | O_CLOEXEC);
    if (chance < 0 || fstat(chance, &st)) return refuse(NO_RANDOM, "/dev/urandom", errno);
    if (!is_device(&st, 1, 9)) return refuse(NO_RANDOM, "/dev/urandom is another file", 0);

    if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0)) return refuse(NO_PRIVILEGE_LOCK, "no_new_privs", errno);
    /* Every right of ABI 6: files, TCP, abstract sockets and signals. Without a rule all are refused. */
    struct { uint64_t files, network, scopes; } all = { 0xffff, 3, 3 };
    int rules = (int)syscall(SYS_landlock_create_ruleset, &all, sizeof(all), 0);
    if (rules < 0) return refuse(NO_RULESET, "Landlock rules", errno);
    uint64_t look = LANDLOCK_ACCESS_FS_READ_FILE;
    for (int i = 0; i < FILES; i++) /* the program and its loader, then the libraries */
        if (add_rule(rules, files[i], i < 2 ? look | LANDLOCK_ACCESS_FS_EXECUTE : look))
            return refuse(NO_RULE, lgtk_pins[i].path, errno);
    if (add_rule(rules, secret, look) || add_rule(rules, chance, look))
        return refuse(NO_RULE, "authority file or /dev/urandom", errno);
    if (syscall(SYS_landlock_restrict_self, rules, 0)) return refuse(NOT_RESTRICTED, "Landlock", errno);
    if (syscall(SYS_close_range, LGTK_DISPLAY_FD + 1, ~0u, 0)) return refuse(BAD_DESCRIPTORS, "own descriptors", errno);
    if (LGTK_FILTER(lgtk_stage1, 0)) return refuse(NO_FILTER, "the first filter", errno);
    /* Only the runtime's older way to wait is permitted, so ask for it as well. */
    char *environment[] = { display, authority, "UV_USE_IO_URING=0", NULL };
    char *arguments[] = { (char *)lgtk_pins[0].path, argv[1], argv[2], NULL };
    execve(lgtk_pins[0].path, arguments, environment);
    return refuse(NO_EXEC, lgtk_pins[0].path, errno);
}
#else
int main(void) { return refuse(UNSUPPORTED, "this system has no tested sandbox", 0); }
#endif
