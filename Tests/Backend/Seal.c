/* The sandbox of docs/restricted-linux.md without a display: the two filter tables in an
   interpreter, every change of a jump or a constant in them, SHA-256, the checks of the
   launcher, and the checks of the seal in processes of their own.
   What needs the whole start is in scripts/test-sealed-hello.py.
   scripts/sanitize.sh gives the pins and wraps getpeername. On another system than aarch64 Linux only
   the two refusals are tested. */
#define main lgtk_launch_main
#include "../../c/lgtk_launch.c"
#undef main
#include <lean/lean.h>

lean_obj_res lgtk_seal_display(uint32_t number);

#if defined(__linux__) && defined(__aarch64__)
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <sys/wait.h>

#define CHECK(test) do { if (!(test)) { \
    fprintf(stderr, "sandbox at %d: %s\n", __LINE__, #test); _exit(1); \
} } while (0)

/* ---- The rules again, as numbers and not as names, from the tables of the page ---- */

enum { KILL = 0x80000000u, YES = 0x7fff0000u, EPERM_ = 0x50001u, ENOSYS_ = 0x50026u };
typedef struct seccomp_data Call;

static int among(int nr, const short *list) {
    while (*list >= 0) if (*list++ == nr) return 1;
    return 0;
}

static uint32_t want1(const Call *c) {
    static const short plain[] = { 221, 48, 80, 79, 63, 57, 214, 215, 233, 96, 99, 293, 98, 124, 123,
        168, 178, 172, 134, 135, 139, 132, 20, 21, 22, 59, 19, 64, 73, 206, 207, 205, 278, 113, 160, 179, 93, 94, -1 };
    if (c->arch != 0xc00000b7u) return KILL;
    if (c->nr == 425 || c->nr == 435) return ENOSYS_;
    int ok = among(c->nr, plain);
    if (c->nr == 220) ok = c->args[0] == 0x3d0f00;
    if (c->nr == 261) ok = c->args[0] == 0 && c->args[2] == 0;
    if (c->nr == 277) ok = c->args[0] == 1 && c->args[1] == 1;
    if (c->nr == 167) ok = (uint32_t)c->args[0] == 39 || (uint32_t)c->args[0] == 21; /* the kernel takes an int */
    if (c->nr == 25) ok = c->args[1] == 3;
    if (c->nr == 56) ok = !((uint32_t)c->args[2] & ~0x84000u); /* to read, close-on-exec, a folder */
    if (c->nr == 222) ok = !(c->args[2] & 4) || (!(c->args[2] & 2) && !(c->args[3] & 0x20));
    if (c->nr == 226) ok = !(c->args[2] & 4);
    return ok ? YES : EPERM_;
}

static uint32_t want2(const Call *c) {
    static const short plain[] = { 73, 207, 215, 233, 214, 98, 124, 168, 99, 293, 178, 172, 21, 22, 63, 64, 57, 113,
        278, 135, 139, 132, 93, 94, -1 };
    if (c->arch != 0xc00000b7u) return KILL;
    if (c->nr == 48) return EPERM_;
    int ok = among(c->nr, plain);
    if (c->nr == 206) ok = c->args[4] == 0;
    if (c->nr == 222) ok = !(c->args[2] & 4) && (c->args[3] & 0x20);
    if (c->nr == 226) ok = !(c->args[2] & 4);
    return ok ? YES : KILL;
}

/* ---- An interpreter for the few instructions that the tables use ---- */

static uint32_t run(const struct sock_filter *f, size_t n, const Call *c) {
    uint32_t a = 0;
    for (size_t i = 0; i < n; i++) {
        uint32_t k = f[i].k;
        switch (f[i].code) {
        case BPF_LD | BPF_W | BPF_ABS:
            if (k % 4 || k > sizeof(*c) - 4) return 1; /* the kernel does not load such a filter */
            memcpy(&a, (const char *)c + k, 4);
            break;
        case BPF_JMP | BPF_JEQ | BPF_K: i += a == k ? f[i].jt : f[i].jf; break;
        case BPF_JMP | BPF_JSET | BPF_K: i += a & k ? f[i].jt : f[i].jf; break;
        case BPF_RET | BPF_K: return k;
        default: return 2;
        }
    }
    return 3; /* past the end */
}

/* Calls near every border: all numbers, with the bit of the x32 ABI too, another architecture, and
   for each call with a checked argument every change of one bit of a permitted one, and every
   argument that looks like the number of a call, in case a jump leaves its rule. */
enum { ROOM = 64000 };
static Call probes[ROOM];
static size_t count;

static void probe(int nr, uint32_t arch, const uint64_t args[6]) {
    CHECK(count < ROOM);
    probes[count] = (Call){ .nr = nr, .arch = arch, .instruction_pointer = 0x1234567800000000u + count };
    memcpy(probes[count++].args, args, sizeof(probes->args));
}

static void prepare(void) {
    static const struct { int nr; uint64_t args[6]; } good[] = {
        { 220, { 0x3d0f00, 1, 2, 3, 4, 5 } }, { 261, { 0, 3, 0, 7, 8, 9 } }, { 277, { 1, 1, 99, 7, 7, 7 } },
        { 167, { 39, 7, 7, 7, 7, 7 } }, { 167, { 21, 7, 7, 7, 7, 7 } }, { 25, { 9, 3, 5, 5, 5, 5 } },
        { 206, { 3, 77, 12, 0x4000, 0, 0 } }, { 222, { 0, 4096, 3, 0x22, ~0ull, 0 } }, { 226, { 4096, 4096, 3, 1, 1, 1 } },
        { 56, { ~99ull, 4096, 0x84000, 0, 7, 7 } }, { 222, { 0, 4096, 5, 0x812, 4, 0 } }, { 56, { ~99ull, 4096, 0, 0, 7, 7 } } };
    static const uint64_t zero[6], ones[6] = { ~0ull, ~0ull, ~0ull, ~0ull, ~0ull, ~0ull };
    static const uint32_t others[] = { 0xc000003eu /* x86_64 */, 0x40000003u /* i386 */, 0x40000028u /* arm */, 0 };
    for (int nr = -1; nr < 600; nr++) {
        probe(nr, 0xc00000b7u, zero);
        probe(nr, 0xc00000b7u, ones);
        probe(nr | 0x40000000, 0xc00000b7u, zero);
        probe(nr, others[(unsigned)nr % 4], zero);
    }
    for (int bit = 0; bit < 64; bit++) /* memory with one flag, which is mostly not "anonymous" */
        probe(222, 0xc00000b7u, (uint64_t[6]){ 0, 4096, 3, 1ull << bit, ~0ull, 0 });
    for (size_t g = 0; g < sizeof(good) / sizeof(*good); g++) {
        probe(good[g].nr, 0xc00000b7u, good[g].args);
        for (int i = 0; i < 4; i++) probe(good[g].nr, others[i], good[g].args);
        for (int bit = 0; bit < 384; bit++) {
            uint64_t args[6];
            memcpy(args, good[g].args, sizeof(args));
            args[bit / 64] ^= 1ull << bit % 64;
            probe(good[g].nr, 0xc00000b7u, args);
        }
        for (int i = 0; i < 6 * 600; i++) {
            uint64_t args[6];
            memcpy(args, good[g].args, sizeof(args));
            args[i / 600] = (uint64_t)(i % 600);
            probe(good[g].nr, 0xc00000b7u, args);
            args[i / 600] = (uint64_t)(i % 600) << 32 | (uint32_t)good[g].args[i / 600];
            if (g < 1) probe(good[g].nr, 0xc00000b7u, args);
        }
    }
}

/* Whether some probe tells the table from the rules. */
static int differs(const struct sock_filter *f, size_t n, uint32_t (*want)(const Call *)) {
    for (size_t i = 0; i < count; i++) if (run(f, n, &probes[i]) != want(&probes[i])) return 1;
    return 0;
}

/* The return instruction that is reached from i before anything is loaded, or n. The accumulator is k,
   or with `no` only known to be another number than k. */
static size_t reached(const struct sock_filter *f, size_t n, size_t i, uint32_t k, int no) {
    for (; i < n; i++) {
        if (f[i].code == (BPF_RET | BPF_K)) return i;
        if (f[i].code != (BPF_JMP | BPF_JEQ | BPF_K) || (no && f[i].k != k)) break;
        i += !no && f[i].k == k ? f[i].jt : f[i].jf;
    }
    return n;
}

/* Whether a jump of the test i to a gives the same answer as to b for every call. */
static int same_answer(const struct sock_filter *f, size_t n, size_t i, int no, size_t a, size_t b) {
    if (f[i].code == (BPF_JMP | BPF_JEQ | BPF_K)) {
        a = reached(f, n, a, f[i].k, no);
        b = reached(f, n, b, f[i].k, no);
    }
    return a < n && b < n && f[a].code == (BPF_RET | BPF_K) && f[b].code == f[a].code && f[b].k == f[a].k;
}

static void table(const char *name, const struct sock_filter *original, size_t n, uint32_t (*want)(const Call *)) {
    struct sock_filter f[256];
    CHECK(n <= 256);
    memcpy(f, original, n * sizeof(*f));
    int allowed = 0, changes = 0, alike = 0;
    for (size_t i = 0; i < count; i++) {
        uint32_t is = run(f, n, &probes[i]), should = want(&probes[i]);
        if (is != should) {
            fprintf(stderr, "%s: call %d on %x gives %x and not %x\n", name, probes[i].nr, probes[i].arch, is, should);
            _exit(1);
        }
        allowed += is == YES;
    }
    CHECK(allowed > 40);
    /* Each jump to every other place in its own rule. The first jump of a rule is the only one that
       may leave it, so it is tried further. A jump from the inside into another rule often gives the
       same answer in a longer way, and is left out. */
    size_t end = 4;
    for (size_t i = 0; i < n; i++) {
        struct sock_filter kept = f[i];
        int first = i >= 4 && i == end;
        if (first) end = i + 1 + (BPF_CLASS(kept.code) == BPF_JMP ? kept.jf : 0);
        size_t last = first ? n : end;
        if (BPF_CLASS(kept.code) == BPF_JMP)
            for (int side = 0; side < 2; side++)
                for (int to = 0; to < 14; to++) {
                    int from = side ? kept.jf : kept.jt;
                    if (to == from || i + 1 + (size_t)to >= last) continue;
                    /* A jump to another copy of the same answer changes nothing. */
                    if (same_answer(f, n, i, side, i + 1 + (size_t)to, i + 1 + (size_t)from)) { alike++; continue; }
                    if (side) f[i].jf = (uint8_t)to; else f[i].jt = (uint8_t)to;
                    changes++;
                    if (!differs(f, n, want)) {
                        fprintf(stderr, "%s: jump %zu to +%d on %s is not noticed\n", name, i, to, side ? "no" : "yes");
                        _exit(1);
                    }
                    f[i] = kept;
                }
        for (int bit = 0; bit < 32; bit++) {
            f[i].k ^= 1u << bit;
            changes++;
            if (!differs(f, n, want)) {
                fprintf(stderr, "%s: bit %d of the constant %zu is not noticed\n", name, bit, i);
                _exit(1);
            }
            f[i] = kept;
        }
    }
    printf("%s: %zu instructions, %zu calls as on the page, %d changes noticed, %d jumps to the same answer\n",
        name, n, count, changes, alike);
}

/* ---- The launcher ---- */

static void hashes(void) {
    static const struct { size_t size, piece; const char *hex; } known[] = {
        /* That many letters a, written in pieces. From Python's hashlib. */
        { 0, 1, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" },
        { 3, 1, "9834876dcfb05cb167a5c24953eba58c4ac89b1adf57f28f2f9d09af107ee8f0" },
        { 55, 7, "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318" },
        { 56, 7, "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a" },
        { 63, 64, "7d3e74a05d7db15bce4ad9ec0658ea98e3f06eeecf16b4c6fff2da457ddc2f34" },
        { 64, 64, "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb" },
        { 65, 64, "635361c48bb9eab14198e76ea8ab7f1a41685d6ad62aa9146d301d4f17eb0ae0" },
        { 119, 50, "31eba51c313a5c08226adf18d4a359cfdfd8d2e816b13f4af952f7ea6584dcfb" },
        { 120, 64, "2f3d335432c70b580af0e8e1b3674a7c020d683aa5f73aaaedfdc55af904c21c" },
        { 65535, 65535, "6e1bebca6a8229364a162a72ef064826c4cd7457bf54f190ef782bd9deff3e42" },
        { 65536, 4096, "bf718b6f653bebc184e1479f1935b8da974d701b893afcf49e701f3e2f9f9c5a" },
        { 65537, 70000, "008ffc88d3c96a9f307524eb361e47c5222a887fc45fa0c1fb8d429c5c23b430" },
        { 1000000, 999, "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0" },
    };
    for (size_t t = 0; t < sizeof(known) / sizeof(*known); t++) {
        int fd[2];
        CHECK(!pipe(fd));
        pid_t child = fork();
        CHECK(child >= 0);
        if (!child) {
            static char a[70000];
            memset(a, 'a', sizeof(a));
            for (size_t left = known[t].size; left;) {
                size_t n = left < known[t].piece ? left : known[t].piece;
                CHECK(write(fd[1], a, n) == (ssize_t)n);
                left -= n;
            }
            _exit(0);
        }
        close(fd[1]);
        uint8_t out[32];
        char hex[65];
        CHECK(!sha256(fd[0], out));
        for (int i = 0; i < 32; i++) snprintf(hex + 2 * i, 3, "%02x", out[i]);
        CHECK(!strcmp(hex, known[t].hex));
        close(fd[0]);
        CHECK(waitpid(child, NULL, 0) == child);
    }
    uint8_t out[32];
    CHECK(sha256(-1, out) == -1 && errno == EBADF);
}

static void checks(void) {
    static const char *const good[] = { "0", "7", "99", "4294967295", "9999999999" };
    static const char *const bad[] = { "", "00", "07", "+7", "-1", " 7", "7 ", "7.0", "7/../8", "12345678901", "x" };
    for (size_t i = 0; i < sizeof(good) / sizeof(*good); i++) CHECK(is_number(good[i]));
    for (size_t i = 0; i < sizeof(bad) / sizeof(*bad); i++) CHECK(!is_number(bad[i]));
    int fd[2], null = open("/dev/null", O_WRONLY), zero = open("/dev/zero", O_WRONLY);
    CHECK(!pipe(fd) && null >= 0 && zero >= 0);
    CHECK(is_stream(null) && is_stream(fd[1]) && !is_stream(zero) && !is_stream(-1));
    for (int how = O_RDONLY; how <= O_RDWR; how++) { /* a file of our own, without a name */
        char name[] = "/tmp/lgtk-seal.XXXXXX", again[40];
        int file = mkstemp(name);
        CHECK(file >= 0 && !unlink(name));
        snprintf(again, sizeof(again), "/proc/self/fd/%d", file);
        int fd2 = open(again, how);
        CHECK(fd2 >= 0 && is_stream(fd2) == (how == O_WRONLY));
        close(fd2); close(file);
    }
    close(fd[0]); close(fd[1]);
    CHECK(!socketpair(AF_UNIX, SOCK_STREAM, 0, fd) && !is_stream(fd[0]));
    close(fd[0]); close(fd[1]); close(null); close(zero);
    int master = posix_openpt(O_RDWR | O_NOCTTY); /* a terminal of our own */
    CHECK(master < 0 || !is_stream(master));
    if (master >= 0) close(master);
    /* Arguments are refused before anything is opened. */
    static char longest[PATH_MAX + 32];
    memset(longest, '/', sizeof(longest) - 1);
    char *none[] = { "launch", NULL }, *relative[] = { "launch", "7", "auth", NULL }, *odd[] = { "launch", "7x", "/auth", NULL },
        *more[] = { "launch", "7", "/auth", "x", NULL }, *large[] = { "launch", "7", longest, NULL };
    CHECK(lgtk_launch_main(1, none) == 64 && lgtk_launch_main(3, relative) == 64 && lgtk_launch_main(3, odd) == 64);
    CHECK(lgtk_launch_main(4, more) == 64 && lgtk_launch_main(3, large) == 64);
}

/* ---- The seal ---- */

static const char *peer; /* what the descriptor 3 is connected to */
int __wrap_getpeername(int fd, struct sockaddr *a, socklen_t *size) {
    if (!peer || fd != 3) { errno = ENOTSOCK; return -1; }
    struct sockaddr_un *to = (struct sockaddr_un *)a;
    to->sun_family = AF_UNIX;
    strcpy(to->sun_path, peer);
    *size = (socklen_t)(offsetof(struct sockaddr_un, sun_path) + strlen(peer) + 1);
    return 0;
}

static atomic_int go;
static void *other(void *unused) {
    while (!go) sched_yield();
    syscall(SYS_openat, AT_FDCWD, "/dev/zero", O_RDONLY);
    write(1, "alive\n", 6);
    return unused;
}

/* The answer for display 7: NULL, or the step. */
static const char *answer(void) {
    lean_object *r = lgtk_seal_display(7);
    if (lean_io_result_is_ok(r)) {
        CHECK(lean_unbox_uint32(lean_io_result_get_value(r)) == 3);
        lean_dec(r);
        return NULL;
    }
    static char text[100];
    snprintf(text, sizeof(text), "%s", lean_string_cstr(lean_ctor_get(lean_io_result_get_error(r), 0)));
    lean_dec(r);
    return text;
}

enum { NOTHING, PRIVILEGES, OPEN_FILTER, NO_LAND, COMPLETE };
enum { STOP, OPEN_HERE, OPEN_THERE, CODE };

/* A process with the first `parts` of stage 1 that asks for the seal, and then does `act`. */
static int sealed(int parts, int act, const char *step) {
    pid_t child = fork();
    CHECK(child >= 0);
    if (!child) {
        struct rlimit none = { 0, 0 };
        setrlimit(RLIMIT_CORE, &none);
        struct { uint64_t files, network, scopes; } all = { 0xffff, 3, 3 };
        static const struct sock_filter any[] = { ALLOW };
        pthread_t t;
        if (parts >= PRIVILEGES) CHECK(!prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0));
        if (parts >= COMPLETE) {
            int rules = (int)syscall(SYS_landlock_create_ruleset, &all, sizeof(all), 0);
            CHECK(rules >= 0 && !syscall(SYS_landlock_restrict_self, rules, 0));
        }
        if (parts == OPEN_FILTER) CHECK(!LGTK_FILTER(any, 0));
        if (parts >= NO_LAND) CHECK(!LGTK_FILTER(lgtk_stage1, 0));
        if (act == OPEN_THERE) CHECK(!pthread_create(&t, NULL, other, NULL));
        const char *got = answer();
        if (step ? !got || strcmp(got, step) : got != NULL) {
            fprintf(stderr, "seal: %s and not %s\n", got ? got : "sealed", step ? step : "sealed");
            _exit(1);
        }
        go = 1;
        if (act == OPEN_THERE) for (;;) sched_yield();
        if (act == OPEN_HERE) syscall(SYS_openat, AT_FDCWD, "/dev/zero", O_RDONLY);
        if (act == CODE) mmap(NULL, 4096, PROT_READ | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        _exit(0);
    }
    int status;
    CHECK(waitpid(child, &status, 0) == child);
    return WIFSIGNALED(status) ? 1000 + WTERMSIG(status) : WEXITSTATUS(status);
}

static void seals(void) {
    CHECK(!strcmp(answer(), "sealed display: no connection from the launcher"));
    peer = "/tmp/.X11-unix/X70";
    CHECK(!strcmp(answer(), "sealed display: another display"));
    peer = "/tmp/.X11-unix/X";
    CHECK(!strcmp(answer(), "sealed display: another display"));
    peer = "/tmp/.X11-unix/X7";
    CHECK(sealed(NOTHING, STOP, "sealed display: no_new_privs is not set") == 0);
    CHECK(sealed(PRIVILEGES, STOP, "sealed display: no filter of the launcher") == 0);
    CHECK(sealed(OPEN_FILTER, STOP, "sealed display: the first filter permits sockets") == 0);
    long abi = syscall(SYS_landlock_create_ruleset, NULL, 0, LANDLOCK_CREATE_RULESET_VERSION);
    CHECK(sealed(NO_LAND, STOP, "sealed display: Landlock permits the root folder") == 0);
    if (abi < ABI) {
        printf("  SKIPPED: the complete seal, because this kernel has no Landlock ABI %d\n", ABI);
        return;
    }
    CHECK(sealed(COMPLETE, STOP, NULL) == 0);
    /* The kernel agrees with the interpreter: the process ends, whichever thread it was. */
    CHECK(sealed(COMPLETE, OPEN_HERE, NULL) == 1000 + SIGSYS);
    CHECK(sealed(COMPLETE, OPEN_THERE, NULL) == 1000 + SIGSYS);
    CHECK(sealed(COMPLETE, CODE, NULL) == 1000 + SIGSYS);
}

int main(void) {
    alarm(50);
    prepare();
    table("stage 1", lgtk_stage1, sizeof(lgtk_stage1) / sizeof(*lgtk_stage1), want1);
    table("stage 2", lgtk_stage2, sizeof(lgtk_stage2) / sizeof(*lgtk_stage2), want2);
    fflush(stdout);
    hashes();
    checks();
    seals();
    puts("Linux sandbox: filter tables, hashes, launcher checks and the seal OK");
    return 0;
}
#else
int main(void) {
    lean_object *r = lgtk_seal_display(7);
    int refused = lean_io_result_is_error(r) && lgtk_launch_main() == UNSUPPORTED;
    lean_dec(r);
    if (refused) puts("Linux sandbox: refused on this system, the rest is SKIPPED");
    return !refused;
}
#endif
