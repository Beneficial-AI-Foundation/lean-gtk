# The sandbox of the restricted Hello on Linux

This page specifies the sandbox for [9c](../review/PLAN.md#9-native-boundary). Row 9c.launch builds it, 9c.test
tests it and 9c.pin records it. **Until these rows are done nothing here is enforced, and the answer to "Can this
program open my camera?" stays "unknown".** The measurements below come from a prototype outside the repository,
which ran the unchanged `restricted-hello`. They show that the design works. They are not evidence for a release.

## The claim

> The process of the pinned `restricted-hello`, started by the pinned launcher, cannot open a camera device, reach
> a camera service over a socket of its own, or receive an open device from the display connection.

The claim is about this process. What another program does for it through the X server is a separate question, see
[the display connection](#what-the-display-connection-still-allows). The claim holds only if every mechanism of
this page is present in the exact configuration that 9c.pin records. For everything else the answer is "unknown":
another architecture, kernel, C library, display server or program, a start without the launcher, and `demo-hello`.

## Threat model

| Party | Assumption |
|---|---|
| The code of the application | Hostile. Two cases. **Lean**: any `Program σ μ Empty ρ`, compiled from code that passes `scripts/envscan.lean`. **Native**: after the start it can run any machine code in the process, for example through an error in a C shim or in the runtime. The kernel rules are made for the native case. |
| What the display sends | Hostile bytes, and descriptors attached to them. |
| Kernel, launcher, dynamic loader, C library, Lean runtime | Trusted. |
| The C shims and the Lean compiler | Trusted until the process is sealed. After that an error in them is the native case. |
| The X server and other clients | Trusted not to act for the program. See the section about the display connection. |
| Other processes of the user | Trusted. A process of the same user can attach to Hello or replace its files. |
| The pinned files | Not writable by the application. Hashing a file that somebody can still change proves nothing. |

Out of scope: errors in the kernel, side channels, denial of service, what the user shows to a camera or pastes
into the window, and secrecy of what is on the screen.

## The mechanism

Two mechanisms, because neither is enough alone, and three rules about descriptors, threads and rings.

| Part | What it does | What it does not do |
|---|---|---|
| Landlock | Refuses files, and so devices, by path. Also abstract sockets, TCP and signals to processes outside | Does not stop a connection to a socket with a path, an inherited descriptor or `socket` itself |
| seccomp filter | Refuses system calls by number and by argument | Cannot see a path or an address, because they are behind a pointer |
| `no_new_privs` | A program with set-user-ID gives no rights. Both parts above need it without root | |
| Closed descriptors | The program inherits nothing but its display and three standard streams | |
| No `io_uring` | See below | |

Not used: user and mount namespaces (`bwrap`). They work here, but some distributions refuse them to ordinary
users, and the two parts above do not need them. No package and no Lake dependency is needed. `libseccomp` is not
needed either: the filters are short tables of classic BPF.

### What was measured

On 2026-12-29 in the container of this project: Linux 7.0.14 (`aarch64`, 16 KiB pages), glibc 2.41, user 1000,
no capability, no filter before the start. Landlock ABI **8**, errata 7. The seccomp actions `KILL_PROCESS`, `ERRNO`
and `USER_NOTIF` are available. `x86_64` was not tested.

**Landlock alone**, with every right handled, both scopes set and no rule:

| Attempt | Before | After |
|---|---|---|
| Open `/dev/zero`, which stands for a camera | succeeds | `EACCES` |
| Open it with `O_PATH`, which gives no access to its content | succeeds | succeeds |
| Read a device that was open before | succeeds | **succeeds** |
| Connect to a socket with a path | succeeds | **succeeds** |
| Connect to an abstract socket | succeeds | `EPERM` |
| Create an internet socket | succeeds | succeeds |
| Signal the parent | succeeds | `EPERM` |

So Landlock 8 does not keep a program from D-Bus or PipeWire, whose sockets have paths.

**A ring of `io_uring` that is older than the sandbox** goes around it. The Lean runtime makes two rings through
libuv before `main`, one of them with a kernel thread that reads requests from memory (`IORING_SETUP_SQPOLL`):

| Ring | seccomp refuses `openat` | Landlock refuses the file |
|---|---|---|
| Ordinary | the ring **opens the device** | refused |
| With a kernel thread | **opens it, without any system call** | **opens it**: the thread keeps the older rights |

So no ring may ever exist in the process. It is not enough to close the sandbox after the start.

**The prototype**, with the unchanged program under the rules of this page. Each attempt was made by native code in
the process after the seal. The control is the same attempt in the same program without the launcher.

| Attempt | Control | Sealed |
|---|---|---|
| Open the stand-in device, from the main thread of the program and from another one | succeeds | `EPERM` |
| Create a local or an internet socket, both threads | succeeds | `EPERM` |
| Connect to a mock broker | succeeds, and the broker logs it | `EPERM`, and the broker logs nothing |
| Receive a device that the display server attaches to a byte (`recvmsg`) | succeeds, and it can be read | `EPERM` |
| Take the same byte with `recvfrom` | | the byte arrives, no descriptor does |
| `execve`, `fork`, `ptrace`, a new ring, memory that is writable and executable | succeeds | `EPERM` |
| `dup`, `kill`, `pidfd_open`, `memfd_create` | succeeds | `EPERM` |
| `ioctl`, `bpf`, `unshare` | reach the kernel's own check | `EPERM` |

**Before the seal**, from a constructor that ran before `main`, stage 1 alone refused the same things: the stand-in
device, `/etc/passwd` and `/bin/true` with `EACCES`, a ring with `ENOSYS`, and with `EPERM` both kinds of socket, the
mock broker, `fork`, `ptrace`, `kill`, `memfd_create`, `recvmsg` and `ioctl`. The program then started as usual.
Without the launcher all of them succeeded, with three exceptions. `recvmsg` and `ioctl` were tried on a bad descriptor
and got `EBADF`, so they reached the kernel. A successful `execve` replaces the process and cannot report, so its
control shows only that no refusal was printed. The same holds for `execve` in the table above. 9c.test needs a
control that the started program itself confirms.

Further results:

* With the filter that ends the process on any other call, `scripts/test-restricted-hello.py` passed on a private
  Xvfb: the first frame, a click, the second frame, equal to those of `demo-hello`, and a clean end. 100 further
  starts, each ended after a quarter of a second, met no other call.
* A filter that is set for the calling thread only left the other thread free to open a permitted file. With
  `SECCOMP_FILTER_FLAG_TSYNC` it got `EPERM`. Afterwards all three threads showed `Seccomp: 2` with two filters.
* Without `epoll_ctl` in the last list, 5 of 100 starts ended with `SIGTRAP`: the event thread of the runtime calls
  it for the first time at a moment that can be before or after the seal, and libuv aborts if it fails.
* The descriptors of the sealed process were 0 to 2, the display, and six of the runtime: one `epoll`, two pipes and
  an `eventfd`.

The prototype put the seal and the attempts into a preloaded library, because the program has no seal yet. It did
**not** contain: the hashes, the check of the standard streams, `RLIMIT_CORE`, the limits on the arguments of `prctl`
and `prlimit64`, and `SO_PEERCRED`. Refused starts were tried for a missing Landlock and for ABI 4, by a pretended
answer, for a start without the launcher and for a wrong display. A filter that fails to load was not tried.

### A kernel without it

The launcher asks before it does anything else, and every answer but the expected one is a refusal: an error on
standard error, an exit code other than 0, and no `execve`.

* `landlock_create_ruleset` with the version flag gives **6 or more** (Linux 6.12). An older ABI has no scopes for
  abstract sockets and signals. `ENOSYS` and `EOPNOTSUPP` (Landlock not built or switched off) are refusals.
* `seccomp` knows the actions that are used (`SECCOMP_GET_ACTION_AVAIL`).
* The architecture is one that has a tested table. Today that is `aarch64` only.
* Each later step must succeed. `SECCOMP_FILTER_FLAG_TSYNC` can return a positive number, the thread that could not
  follow. That is a failure too.

There is no switch to go on without protection, and no retry with fewer rules. The program for its part refuses to
start if it was not started by the launcher: descriptor 3 is not the display, `no_new_privs` is not set, or no
filter is active. That finds mistakes. It is no protection against a hostile launcher, which is trusted.

## The order of the start

**Stage 1, in the launcher, before the program exists as a process image.** The launcher is one C program.

1. Check the kernel as above, and the hashes of the pinned files.
2. Connect to `/tmp/.X11-unix/X<n>` for the pinned number `n`, and make this descriptor 3.
3. Standard input is `/dev/null`. Standard output and error are `/dev/null`, a pipe or an ordinary file. A terminal
   is refused, because a program can type into its terminal with `ioctl`.
4. `close_range(4, ~0, 0)`. This covers every descriptor that somebody forgot to mark, also a device.
5. Set `RLIMIT_CORE` to 0: a core file would hold the password of the display.
6. `prctl(PR_SET_NO_NEW_PRIVS, 1)`.
7. The Landlock rules of [the table](#files), with all rights, TCP and both scopes handled.
8. The first filter.
9. `execve` with a new environment that has only `DISPLAY` and `XAUTHORITY`, both pinned, and `UV_USE_IO_URING=0`.
   In particular there is no `LD_PRELOAD` and no `LD_LIBRARY_PATH`.

**Stage 2, in the program, at the display operation of the start.**

10. The runtime starts. The module initializers run, and then `main`.
11. [`XHost.withDisplay`](../LeanGtk/Backend/X11/Host.lean) asks for the decision of
    [`NativeRequest`](../LeanGtk/Backend/X11/NativeRequest.lean), with a grant for exactly one number and one file.
12. `acquire` reads the authority file and then loads the fonts, which are part of the executable.
13. The display operation takes descriptor 3 in place of a new connection. `getpeername` must give exactly
    `/tmp/.X11-unix/X<number>` for the number of the checked `DisplayConnect`, or the start ends. The prototype
    refused a launch whose two numbers differ.
14. The second filter, for all threads.
15. Only now `acquire` calls its last argument, and `X11.Multi.startProfile` evaluates the program for the first time.

### Why no code of the application runs before that

This is true for its functions and **not for its constants**. Lean computes a closed definition when its module is
initialized, before `main`. The generated `LeanGtk/App/Hello.c` does so for `Hello.program`: its initializer computes
the value and marks it as persistent. So "seal before the first update" would be too late for a claim about all code.
Two things cover this:

* Stage 1 is complete before the first instruction of the program. It already refuses devices, new sockets, brokers,
  received descriptors, other programs and rings. This is why the launcher connects to the display, and not the
  program: with `connect` permitted during the start, an initializer could reach D-Bus.
* What stage 1 leaves for stage 2 is small: the files of the table can be opened, threads can be started and code
  can be mapped.

`acquire` is generic in its last argument and in the decision, and `connectRestricted` hands the program over only
inside that argument. The theorem `native_start_refused` says that a refused start does nothing else, and
`connectRestricted_reopen` says that what follows the display operation does not use the two operations again.

### Threads

Landlock and seccomp rules belong to a thread. A new thread and an `execve` inherit them. The launcher has one thread
when it sets the rules of stage 1, so they hold for every thread that the program will ever have.

At the time of stage 2 the prototype had three threads: the first one, which only waits, the one that runs `main`
with a larger stack, and the event thread of libuv. More can exist if the program used tasks in an initializer. The
second filter is set with `SECCOMP_FILTER_FLAG_TSYNC`, which covers all threads or fails. After it no thread can be
started, so nothing depends on the moment. Landlock needs no second set of rules, and so the flag for all threads
of ABI 8 is not needed.

## What is permitted

Both filters are lists of what is permitted. They first check the architecture, and end the process if it is another
one. On `x86_64` a number with the bit of the x32 ABI is refused too.

### Files

| File | Rights | Reason |
|---|---|---|
| The program, `ld-linux-aarch64.so.1`, `libc`, `libm`, `libpthread`, `libdl`, `librt` | read, execute | To start it. The loader finds them without `/etc/ld.so.cache` |
| The pinned authority file | read | The password of the display |
| `/dev/urandom` | read | The standard library reads 8 bytes at the start and ends the program without them. It is the only device |

Each rule is for one file and never for a folder. The runtime also asks for `/proc/sys/vm/overcommit_memory`,
`/sys/kernel/mm/transparent_hugepage/enabled` and `/sys/devices/system/cpu/online`. It runs without them.
After stage 2 no file can be opened.

### Stage 1

Other calls give `EPERM`, except two that give `ENOSYS`, so that the caller takes its older way.

| Calls | Reason |
|---|---|
| `execve` | The step into the program. Landlock permits only the files above. Stage 2 removes it |
| `openat`, `faccessat`, `fstat`, `newfstatat`, `fcntl`, `read`, `close` | Loader, authority file. Landlock decides about the path |
| `brk`, `mmap`, `mprotect`, `munmap`, `madvise` | Memory and the code of the libraries |
| `clone` with `CLONE_THREAD` and without a new namespace | Threads of the runtime. A process of its own gives `EPERM` |
| `clone3` gives `ENOSYS` | Its flags are behind a pointer. The C library then uses `clone` |
| `io_uring_setup` gives `ENOSYS` | libuv then uses `epoll`. The variable alone would be a request and no rule |
| `set_tid_address`, `set_robust_list`, `rseq`, `futex`, `sched_yield`, `sched_getaffinity`, `getcpu`, `gettid`, `getpid` | Threads |
| `rt_sigaction`, `rt_sigprocmask`, `rt_sigreturn`, `sigaltstack` | The handler for a full stack |
| `epoll_create1`, `epoll_ctl`, `epoll_pwait`, `pipe2`, `eventfd2`, `write` | The event thread of libuv, and messages on standard error |
| `ppoll`, `sendto`, `recvfrom`, `getpeername` | The display. There is no `socket` and no `connect` |
| `getrandom`, `clock_gettime`, `uname`, `sysinfo`, `prlimit64` | Runtime, and the name of the machine for the authority file. `prlimit64` only for the process itself |
| `seccomp`, `prctl` with `PR_GET_NO_NEW_PRIVS`, `PR_GET_SECCOMP` and `PR_SET_NAME` | Stage 2 |
| `exit`, `exit_group` | The end |

### Stage 2

Any other call ends the process (`SECCOMP_RET_KILL_PROCESS`). A sealed Hello has a known set of calls, so another one
is a defect or an attack, and an exit code is easier to test than an error that the program may hide.

| Calls | Arguments | Reason |
|---|---|---|
| `ppoll`, `recvfrom` | any | Wait for the display and read it. `recvfrom` drops attached descriptors |
| `sendto` | no address | Write to the display |
| `mmap` | `MAP_ANONYMOUS`, no `PROT_EXEC` | Memory |
| `mprotect` | no `PROT_EXEC` | Growth of the memory of a thread |
| `munmap`, `madvise`, `brk` | any | Memory |
| `futex`, `sched_yield`, `getcpu`, `set_robust_list`, `rseq`, `gettid`, `getpid` | any | Threads that began before the seal and do their first work after it |
| `epoll_ctl`, `epoll_pwait`, `read`, `write`, `close` | any | The event thread, standard error, the end of the connection |
| `clock_gettime`, `getrandom` | any | The clock if the kernel has no shared page for it, and the allocator |
| `rt_sigprocmask`, `rt_sigreturn`, `sigaltstack` | any | A full stack, the end of a thread |
| `exit`, `exit_group` | any | The end |

The lists fit this program. Another program that starts tasks after its first frame needs `clone` as in stage 1.
9c.launch has to repeat the measurement for its build and must not add a call without a reason in this table.

### What is refused, and by what

| Power | Refused by |
|---|---|
| Open a camera, a sound or another device | Landlock from stage 1. No `openat` after stage 2. The one exception is `/dev/urandom`, during the start |
| Use a device that the launcher or its parent had open | `close_range`. Standard streams are chosen by the launcher. No `ioctl` in either stage |
| Take a device from the display connection | No `recvmsg`, `recvmmsg`, `pidfd_getfd` in either stage, and no ring |
| A new connection: D-Bus, portals, PipeWire, PulseAudio, the network | No `socket`, `socketpair`, `connect`, `bind`, `accept` in either stage. Landlock refuses abstract sockets again |
| A message to a broker over the existing socket | It is connected to the X server. `sendto` takes no address |
| Start a program | Landlock lists seven files during the start. No `execve` and `execveat` after stage 2. No `fork` in either stage |
| Read or change another process | No `ptrace`, `process_vm_readv`, `process_vm_writev`, `kill`, `pidfd_open`. Landlock refuses the first and signals again |
| New code | No memory with `PROT_EXEC` after stage 2 |
| New rights or rules | `no_new_privs`. No `unshare`, `setns`, `mount`, `bpf`, `perf_event_open`, `userfaultfd` |

## What the display connection still allows

The connection was made for a full client of the X server, and **the kernel does not look into it**. On X11 every
client can

* read the keyboard and the pointer everywhere (`QueryKeymap`, `QueryPointer`, grabs, XInput),
* read the pixels of other windows and of the screen (`GetImage`),
* send input to other clients (`SendEvent`, XTEST) and change their windows and properties,
* read and own the selections,
* use extensions of the server. XVideo has requests that show a **video input of the server** in a window.

What follows for the claim:

* **Native case, shared server: no claim about delegated access.** Such code can type into a terminal or click in a
  browser of the same display, and that program opens the camera. It can read the picture from a window. The claim
  above stays true for the process and must not be read as "your camera cannot be used by means of this program".
* **Native case, server of its own** (a private Xvfb without other clients, and without a video input): nobody is
  there who could act. The delegated part then rests on the server.
* **Lean case:** Hello has no command for any of this. `commands_closed` says that a simple program emits no
  commands, and `hello_launch_no_clipboard` rules out the clipboard. `multi_display_footprint` says what kinds of output
  a turn has. **No theorem lists the request codes in the display bytes** of a run of Hello, so that no `SendEvent` or
  XTEST request is sent to another client rests on the review of the code and not on a proof.

**Opening a camera is not the same as receiving a picture.** A picture that arrives as pixels, a pasted image, a file
or a window of another program was taken by a party that had its own right to the camera. The claim says nothing about
such pictures. The public text has to say so next to the claim, in plain words: "It cannot switch your camera on by
itself. It can still be shown a picture, and other programs on the same X11 screen are not isolated from it."

## Enforced, proved, tested, assumed

| Statement | Kind |
|---|---|
| The process opens no device, socket, ring, program or other process | Enforced by the kernel, if both stages succeeded |
| It receives no descriptor | Enforced by the kernel |
| The start names one display and one authority file, and a refused start opens neither | Proved: `native_plan_permitted`, `native_start_permitted`, `native_start_refused`. The path is text |
| `AuthorityRead` and `DisplayConnect` are made only by the decision | Checked by the compiler and by `scripts/envscan.lean`, not proved. The compiler alone accepts the tactic `constructor` |
| Hello emits no command and no clipboard request | Proved: `commands_closed`, `hello_launch_no_clipboard` |
| The launcher and the seal do what this page says, in this order | Tested (9c.test) and reviewed. C code is not proved |
| A kernel, a runtime or a C library of another version needs no other call | Tested for the pinned versions only |
| The socket belongs to the user's X server; the server does not act for the program and offers no video input | Assumed. The launcher can check the owner of the socket with `SO_PEERCRED`, and should |
| The pinned files do not change between the hash and the start | Assumed, see the threat model |
| The kernel implements Landlock, seccomp and `no_new_privs` correctly | Assumed |

## For 9c.launch

* The launcher and the seal are C, under `c/`. The seal is one function that is called with the number of the
  display. It checks the peer, sets the filter and returns descriptor 3 or an error. After an error the start ends.
* Hello needs a start that uses this function in place of `lgtk_connect_display`. That touches `Driver/Posix.lean` and
  `Driver/Run.lean`, which the row does not own yet, and the list of foreign names in `scripts/envscan.lean`. The
  decision, its theorems and the type `XHost.Ops` stay as they are. `runRestricted` must not choose by itself
  whether it is sealed: a sealed start that is not sealed is an error.
* The grant is `⟨.only n, .only file⟩`. The default `Grant.ordinary` pins nothing.
* Name the calls by `__NR_…` of the tested architecture and refuse to compile for another one.
* The jump offsets of the filters are written by hand. Give each argument check a test of its own.

## Acceptance tests for 9c.test

All of them use private resources: an Xvfb from `scripts/with-xvfb.sh`, sockets and files in a temporary folder, and a
stand-in for the camera, because a real one must not be touched and a device cannot be made without root. `/dev/zero`
is a device that a test may open. **Each refusal has its control**, the same attempt by the same code without the
sandbox, which must succeed and be seen by the mock.

1. Start, first frame, click, second frame, clean end, with the stage 2 filter that ends the process. The frames equal
   those of `demo-hello`.
2. After the seal: every row of the table of refusals, from the thread of `main` and from a thread that is older than
   the seal.
3. **Before the seal**, from a module initializer and from a constructor in C: device, broker, `socket`, `execve`,
   `fork`, a ring. This is the test that a design with only one stage fails.
4. A device that is open in the parent of the launcher, without close-on-exec, at a low and at a high number.
5. A mock X server that attaches a descriptor of the stand-in to its first byte: `recvmsg` is refused, and after
   `recvfrom` the next free number is still free. The control receives it and reads from it.
6. The mock broker: a socket with a path and an abstract one, as D-Bus and PipeWire use them.
7. Refused starts, each with the exit code and without a process image of Hello: ABI 5, `ENOSYS`, `EOPNOTSUPP`, a rule
   that fails, a filter that fails, a changed file, a terminal as standard error, a missing display.
8. Refused by the program: no launcher, another display on descriptor 3 than the checked one, no `no_new_privs`, no
   filter, a positive result of `TSYNC`.
9. All entries of `/proc/<pid>/task/` show two filters and `NoNewPrivs: 1`, and `/proc/<pid>/fd` has no other entry
   than the expected ones and no ring.
10. A signal during `ppoll`, during the connection and between the stages. The end of the server. `SIGTERM`. No
    process and no socket is left.
11. At least 100 starts, because the event thread runs at an accidental time.
12. Mutations of the launcher, each found by a named test: no `close_range`, no `TSYNC`, no refusal of rings, a second
    filter that permits by default, one stage only, an ignored error of each step.

## Identities for 9c.pin

* SHA-256 of the program, the launcher, `ld-linux-aarch64.so.1` and the five libraries, and the interpreter and
  `NEEDED` entries of the program.
* The source revision, the Lean toolchain, the C compiler and its flags.
* Both filters as the bytes that are given to the kernel, and the list of Landlock rules with rights and paths. A hash
  of the source of the launcher is not enough, because the tables depend on the headers.
* The arguments and the whole environment of the program, the number of the display and the path of the authority file,
  **never its content or its hash**.
* Architecture, kernel release, Landlock ABI and errata, seccomp actions, page size.
* The X server with its version and its list of extensions, and whether it was private or shared.
* The results of 9c.test with their controls, what was skipped, and the results of `scripts/sanitize.sh`.

A report is refused if one of the first five is missing or differs. Then the claim is "unknown" and not "partly true".
