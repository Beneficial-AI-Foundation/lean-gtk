# The sandbox of the restricted Hello on Linux

This page specifies the sandbox for [9c](../review/PLAN.md#9-native-boundary). Row 9c.launch built it on 2026-12-29:
[`c/lgtk_launch.c`](../c/lgtk_launch.c) is stage 1, [`c/lgtk_seal.c`](../c/lgtk_seal.c) is stage 2, and
[`c/lgtk_seal.h`](../c/lgtk_seal.h) has the two filters. [`scripts/restricted-hello.sh`](../scripts/restricted-hello.sh)
builds and starts it. [`scripts/test-restricted.sh`](../scripts/test-restricted.sh) attacks it (9c.test). [`scripts/profile-evidence.py`](../scripts/profile-evidence.py)
records the exact configuration and compares an installed set with that record (9c.pin).

**Can this program open my camera?** "No, not by itself", for [a pinned installation](#a-pinned-installation) that
`profile-evidence.py verify` accepts, and with the assumptions that it prints. **For everything else the answer is "unknown"**,
also for a build in the checkout.

The program is `sealed-hello`, the same greeting with the same profile as `restricted-hello`. `restricted-hello` itself is
the ordinary program with fewer application requests, and has no sandbox.

## The claim

> The process of the pinned `sealed-hello`, started by the pinned launcher, cannot open a camera device, reach
> a camera service over a socket of its own, or receive an open device from the display connection.

The claim is about this process. What another program does for it through the X server is a separate question, see
[the display connection](#what-the-display-connection-still-allows). The claim holds only if every mechanism of
this page is present in the exact configuration of [the evidence](#a-pinned-installation). For everything else the answer is "unknown":
another architecture, kernel, C library, display server or program, a start without the launcher, `restricted-hello` and `demo-hello`.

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
| Open it with the access mode 3, neither to read nor to write | succeeds | **succeeds** |
| Read a device that was open before | succeeds | **succeeds** |
| Connect to a socket with a path | succeeds | **succeeds** |
| Connect to an abstract socket | succeeds | `EPERM` |
| Create an internet socket | succeeds | succeeds |
| Signal the parent | succeeds | `EPERM` |

So Landlock 8 does not keep a program from D-Bus or PipeWire, whose sockets have paths.

The row about the access mode 3 was found by 9c.test. Linux gives such a descriptor for `ioctl` only. Landlock asks for
the right to read or to write, by what the descriptor can do, and here that is nothing. So the driver of **any** device
that the user may read and write is opened, also `/dev/ptmx`. Up to then, code that ran before the seal could open a camera in this way. It could not read
from it or control it, but the claim says "open". The first filter now permits `openat` only to read, with no other flag
than `O_CLOEXEC` and `O_DIRECTORY`. This also refuses `O_PATH`.

**A ring of `io_uring` that is older than the sandbox** goes around it. The Lean runtime makes two rings through
libuv before `main`, one of them with a kernel thread that reads requests from memory (`IORING_SETUP_SQPOLL`):

| Ring | seccomp refuses `openat` | Landlock refuses the file |
|---|---|---|
| Ordinary | the ring **opens the device** | refused |
| With a kernel thread | **opens it, without any system call** | **opens it**: the thread keeps the older rights |

So no ring may ever exist in the process. It is not enough to close the sandbox after the start.

**A prototype**, with the unchanged `restricted-hello` under nearly the rules of this page. Each attempt was made by native code in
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
control shows only that no refusal was printed. The same holds for `execve` in the table above. 9c.test has
controls on good descriptors, and one that the started program itself confirms.

Further results:

* With the filter that ends the process on any other call, `scripts/test-restricted-hello.py` passed on a private
  Xvfb: the first frame, a click, the second frame, equal to those of `demo-hello`, and a clean end. 100 further
  starts, each ended after a quarter of a second, met no other call.
* A filter that is set for the calling thread only left the other thread free to open a permitted file. With
  `SECCOMP_FILTER_FLAG_TSYNC` it got `EPERM`. Afterwards all three threads showed `Seccomp: 2` with two filters.
* Without `epoll_ctl` in the last list, 5 of 100 starts ended with `SIGTRAP`: the event thread of the runtime calls
  it for the first time at a moment that can be before or after the seal, and libuv aborts if it fails.
* The same thread asks with `faccessat` for the memory nodes in `/sys` at its first allocation. 9c.test found that a
  start ended with `SIGSYS` if that came after the seal, which a stop of the process or a busy machine can cause.
* The descriptors of the sealed process were 0 to 2, the display, and six of the runtime: one `epoll`, two pipes and
  an `eventfd`.

The prototype put the seal and the attempts into a preloaded library, because that program has no seal.

**The start that was built** differs from the prototype. 9c.test repeated the attempts for it, see
[below](#what-9ctest-found). `scripts/test-sealed-hello.sh` shows, on the same machine:

* Two frames equal to those of `demo-hello`, a click between them and a clean end. A stop and a continuation, `SIGTERM`,
  the end of the X server, and 100 starts of which none ended by itself.
* Every thread has `NoNewPrivs: 1`, `Seccomp: 2` and two filters. The descriptors are those listed above, also when the
  parent leaves a device open on the numbers 0, 4 and 900. The environment has the three variables.
* A refused start for each exit code from 65 to 81, and for each check of the program. For this a filter around the start
  hands one chosen system call to the test, which answers in the place of the kernel.

`Tests/Backend/Seal.c` runs both filters in an interpreter against the tables of this page, written again as numbers:
every call number, with the bit of the x32 ABI, on other architectures, and every change of one bit in the arguments of
a permitted call. Each constant with one bit changed, and each jump to another place in its rule, is noticed, unless it
provably leads to the same answer.

### A kernel without it

The launcher asks before it does anything else, and every answer but the expected one is a refusal: a line on
standard error, an exit code of its own, and no `execve`.

* `landlock_create_ruleset` with the version flag gives **6 or more** (Linux 6.12). An older ABI has no scopes for
  abstract sockets and signals. `ENOSYS` and `EOPNOTSUPP` (Landlock not built or switched off) are refusals.
* `seccomp` knows the actions that are used (`SECCOMP_GET_ACTION_AVAIL`).
* The architecture is one that has a tested table. Today that is `aarch64` only. For another one the filters do not
  compile, the launcher and the seal compile to refusals, and the script refuses too.
* Each later step must succeed. `SECCOMP_FILTER_FLAG_TSYNC` can return a positive number, the thread that could not
  follow. That is a failure too.

| Code | Step that failed | Code | Step that failed |
|---|---|---|---|
| 64 | arguments | 74 | authority file |
| 65 | Landlock is missing or older than ABI 6 | 75 | `/dev/urandom` |
| 66 | seccomp has not the actions | 76 | `no_new_privs` |
| 67 | standard streams | 77 | making the Landlock rules |
| 68 | descriptors | 78 | adding a rule |
| 69 | the display | 79 | applying the rules |
| 70 | the display belongs to another user | 80 | the first filter |
| 71 | the limit for core files | 81 | `execve` |
| 72 | a pinned file cannot be read | 82 | no tested sandbox for this system |
| 73 | a pinned file has another hash | 1 | a check of the program, stage 2 |

There is no switch to go on without protection, and no retry with fewer rules. The program for its part refuses to
start if it was not started by the launcher: descriptor 3 is not the display, `no_new_privs` is not set, no filter is
active, a socket can be made, or the root folder can be opened. The last two show that the first filter and Landlock
are really there. All this finds mistakes. It is no protection against a hostile launcher, which is trusted.

## The order of the start

**Stage 1, in the launcher, before the program exists as a process image.** The launcher is one static C program,
`launch NUMBER AUTHORITY`. The pinned files are compiled into it.

1. Check the arguments and the kernel as above.
2. Standard output and error must be `/dev/null`, a pipe or an ordinary file that is open only to write. A terminal is
   refused, because a program can type into its terminal with `ioctl`. A file that can be read too could be mapped as code
   and then be written, even after the seal. The caller answers for the file: those of `/proc` and `/sys` count as
   ordinary. Standard input becomes `/dev/null`.
3. `close_range(3, ~0, 0)`. This covers every descriptor that somebody forgot to mark, also a device.
4. Connect to `/tmp/.X11-unix/X<n>` for the number `n`, which makes this descriptor 3. The process that listens there must
   belong to the same user or to root (`SO_PEERCRED`).
5. Set `RLIMIT_CORE` to 0: a core file would hold the password of the display. By core(5) the limit does not hold for a
   `core_pattern` that starts a program. That was not tested, because it is a setting of the system.
6. Open the pinned files, compare their SHA-256, and keep them open. The authority file must be an ordinary file and
   `/dev/urandom` the device 1:9.
7. `prctl(PR_SET_NO_NEW_PRIVS, 1)`.
8. The Landlock rules of [the table](#files), with all rights of ABI 6, TCP and both scopes handled. **Each rule is made
   from the descriptor that was hashed.** A file that takes the name afterwards has no rule, and `execve` fails.
9. `close_range(4, ~0, 0)`, for the launcher's own descriptors.
10. The first filter.
11. `execve` with a new environment that has only `DISPLAY`, `XAUTHORITY` and `UV_USE_IO_URING=0`. In particular there is no
    `LD_PRELOAD` and no `LD_LIBRARY_PATH`. The arguments of the program are the number and the file again.

**Stage 2, in the program, at the display operation of the start.**

12. The runtime starts. The module initializers run, and then `main`.
13. `Driver.runSealed` makes the grant from the **arguments**, `⟨.only n, .only file⟩`, and
    [`XHost.withDisplay`](../LeanGtk/Backend/X11/Host.lean) asks [`NativeRequest`](../LeanGtk/Backend/X11/NativeRequest.lean)
    for its decision about what the **environment** names. If the two differ, the start ends.
14. `acquire` reads the authority file and then loads the fonts, which are part of the executable.
15. The display operation, `Posix.withSealedDisplay`, takes descriptor 3 in place of a new connection. `getpeername` must
    give exactly `/tmp/.X11-unix/X<number>` for the number of the checked `DisplayConnect`.
16. The checks of the first stage from the program's side, see above.
17. The second filter, for all threads.
18. Only now `acquire` calls its last argument, and `X11.Multi.startProfile` evaluates the program for the first time.

### Why no code of the application runs before that

This is true for its functions and **not for its constants**. Lean computes a closed definition when its module is
initialized, before `main`. The generated `LeanGtk/App/Hello.c` does so for `Hello.program`: its initializer computes
the value and marks it as persistent. So "seal before the first update" would be too late for a claim about all code.
Two things cover this:

* Stage 1 is complete before the first instruction of the program. It already refuses devices, new sockets, brokers,
  received descriptors, other programs and rings. This is why the launcher connects to the display, and not the
  program: with `connect` permitted during the start, an initializer could reach D-Bus.
* What stage 1 leaves for stage 2 is small: the files of the table can be opened, the existence, size and times of every
  file can be asked, threads can be started, and code can be mapped from the files of the table.

**Native code that runs before the seal is held by stage 1 only.** It can set a filter of its own that answers `seccomp`
with success. Then the second filter is missing, the seal does not notice, and `/proc` shows two filters all the same.
9c.test does this. The claim still holds in that process, because each part of it is refused by stage 1 already. What it
loses is the end of the process at a forbidden call, and that nothing can be started or opened any more. Lean code cannot
do it, because it reaches no `seccomp`.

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
| The program and `ld-linux-aarch64.so.1` | read, execute | To start it |
| `libc`, `libm`, `libpthread`, `libdl`, `librt` | read | The loader finds them without `/etc/ld.so.cache`. They need no right to execute, because Landlock asks for it only in `execve` |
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
| `fcntl` with `F_GETFL` | The C library asks before it reads the authority file. `F_SETOWN` would send signals |
| `openat` with no other flag than `O_CLOEXEC` and `O_DIRECTORY` | Loader, authority file. Landlock decides about the path. It does not decide about the access mode 3 and `O_PATH` |
| `faccessat`, `fstat`, `newfstatat`, `read`, `close` | Loader, authority file. The first and the third answer for every path |
| `mmap` without `PROT_EXEC`, or of a file and without `PROT_WRITE` | Memory, and the code of the libraries |
| `mprotect` without `PROT_EXEC` | Memory. What was writable never becomes code |
| `brk`, `munmap`, `madvise` | Memory |
| `clone` with exactly the flags of a thread, `0x3d0f00` | Threads of the runtime. A process or a new namespace gives `EPERM` |
| `clone3` gives `ENOSYS` | Its flags are behind a pointer. The C library then uses `clone` |
| `io_uring_setup` gives `ENOSYS` | libuv then uses `epoll`. The variable alone would be a request and no rule |
| `set_tid_address`, `set_robust_list`, `rseq`, `futex`, `sched_yield`, `sched_getaffinity`, `getcpu`, `gettid`, `getpid` | Threads |
| `rt_sigaction`, `rt_sigprocmask`, `rt_sigreturn`, `sigaltstack` | The handler for a full stack |
| `epoll_create1`, `epoll_ctl`, `epoll_pwait`, `pipe2`, `eventfd2`, `write` | The event thread of libuv, and messages on standard error |
| `ppoll`, `sendto`, `recvfrom`, `getpeername` | The display. There is no `socket` and no `connect` |
| `getrandom`, `clock_gettime`, `uname`, `sysinfo` | Runtime, and the name of the machine for the authority file |
| `prlimit64` for the process itself, without a new limit | The size of a stack |
| `seccomp` with `SECCOMP_SET_MODE_FILTER` and the flag `TSYNC` | Stage 2 |
| `prctl` with `PR_GET_NO_NEW_PRIVS` and `PR_GET_SECCOMP` | The checks before stage 2. The runtime itself calls no `prctl` |
| `exit`, `exit_group` | The end |

### Stage 2

Any other call but `faccessat` ends the process (`SECCOMP_RET_KILL_PROCESS`). A sealed Hello has a known set of calls, so another one
is a defect or an attack, also with other arguments than here, and an exit code is easier to test than an error that the program may hide.

| Calls | Arguments | Reason |
|---|---|---|
| `faccessat` gives `EPERM` | any | The event thread may look for memory nodes after the seal, and takes this for "none" |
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
| Open a camera, a sound or another device | Landlock from stage 1, with a filter that permits `openat` only to read. No `openat` after stage 2. The one exception is `/dev/urandom`, during the start |
| Use a device that the launcher or its parent had open | `close_range`. Standard streams are chosen by the launcher. No `ioctl` in either stage |
| Take a device from the display connection | No `recvmsg`, `recvmmsg`, `pidfd_getfd` in either stage, and no ring |
| A new connection: D-Bus, portals, PipeWire, PulseAudio, the network | No `socket`, `socketpair`, `connect`, `bind`, `accept` in either stage. Landlock refuses abstract sockets again |
| A message to a broker over the existing socket | It is connected to the X server. `sendto` takes no address |
| Start a program | Landlock lets only the program and its loader be executed during the start. No `execve` and `execveat` after stage 2. No `fork` in either stage |
| Read or change another process | No `ptrace`, `process_vm_readv`, `process_vm_writev`, `kill`, `pidfd_open`. Landlock refuses the first and signals again |
| New code | No `PROT_EXEC` after stage 2. Before it only for a mapping of a file that is not writable, and only the pinned files, the authority file and `/dev/urandom` can be opened. The output files cannot be read, so not mapped |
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
| The socket belongs to the user's X server; the server does not act for the program and offers no video input | Assumed. The launcher checks only that it belongs to the same user or to root |
| Another file does not take the name of a pinned one between the hash and the start | Enforced by Landlock, and tested for the program |
| Nobody writes into a pinned file in that time | Assumed, see the threat model. 9c.test shows that the design does not stop it: the program starts with the new content, in the first stage |
| The sealed program has no other way to a display | Checked by `scripts/envscan.lean`, see [below](#how-lean-code-is-kept-on-the-sealed-path) |
| The kernel implements Landlock, seccomp and `no_new_privs` correctly | Assumed |

## How Lean code is kept on the sealed path

* `Driver.runSealed` is a function of its own and has no setting for the seal. It takes a number and a path, so its grant
  is always `⟨.only n, .only file⟩`. `runRestricted` is unchanged and never chooses the seal.
* The seal and the connection are one operation. `lgtk_seal_display` returns descriptor 3 only after the second filter is
  set for every thread. No Lean value says "connected but not sealed".
* The host of the sealed start is made without the ordinary way to the display, the bus and shared memory.
  `scripts/envscan.lean` follows what a program can reach. `SealedHello` must reach the seal, and a program that reaches
  it may not reach `openDisplay`, `openFd`, `openPair`, the shared memory or the Wayland connection. The cases
  `caps-sealed*` of `scripts/test-hygiene.sh` show both refusals.
* `runSealed_x11` says that on Linux the sealed start is `connectRestricted` with this grant and these operations, so
  `native_start_permitted` and `native_start_refused` hold for it. `sealedOperations_acquire` names its two native
  operations. What the C code does is not proved.
* If all of this failed, stage 1 would still refuse the ordinary way: there is no `socket` in it.

## What 9c.test found

`scripts/test-restricted.sh`, on the machine named above. After the seal each call is made by a thread of the unchanged
`sealed-hello`, which the test stops with `ptrace`, once by the thread of `main` and once by the event thread, which is
older than the seal. The control is the same in `restricted-hello`.

* **Two promises were false for code that runs before the seal, and are repaired.** A device could be opened with the access
  mode 3. "No new code" failed in two ways: the first filter permitted memory that can be written and executed, and an
  output file that can be read too could be mapped as code and then written through descriptor 1. Both lasted after the seal.
* `READ_IMPLIES_EXEC`, set by the parent of the launcher, does nothing here: `execve` of a 64-bit program clears it on
  `aarch64`. That is the kernel and not the launcher, so a table for another architecture has to test it again. The flag
  that switches off random addresses does stay.
* **Not stopped**: a pinned file that is written to after its hash. A file that is replaced is stopped, for the program, a
  library and the authority file, even by an equal copy.
* **Not stopped**: what an X11 client can do. Sealed code changed a property of the root window with `sendto`. `write`
  reaches the server too, and `epoll_ctl` only adds descriptors that the process has.
* Without a successful control on the machine of the developers, because its kernel does not have them: `process_vm_readv`,
  `process_vm_writev`, `userfaultfd` and `pkey_mprotect`. A run names the calls for which that holds. `setns`, `mount`, `bpf` and `perf_event_open` need rights that the user does not have,
  so their control shows only that the kernel itself answers.

## Acceptance tests for 9c.test

All of them use private resources: an Xvfb from `scripts/with-xvfb.sh`, sockets and files in a temporary folder, and a
stand-in for the camera, because a real one must not be touched and a device cannot be made without root. `/dev/zero`
is a device that a test may open. **Each refusal has its control**, the same attempt by the same code without the
sandbox, which must succeed and be seen by the mock.

`scripts/test-sealed-hello.sh` already has 1, 4, 7, 8 and 11, and most of 9 and 10. For 9c.launch each check of the
launcher was taken out once. What that script did not notice was refused by the next check, or is in `Tests/Backend/Seal.c`,
except one: that `/dev/urandom` is the device 1:9, because a false one needs root. Also without a real test: a display that
belongs to another user (the test changes the answer of `geteuid`).

`scripts/test-restricted.sh` has all twelve: 1 and 5 through a proxy that attaches the device to everything the server
sends, 2 and 6 as [above](#what-9ctest-found), 3 with a program of its own and its own pins, 4 with the kinds of standard
streams, 7 and 8 with an answer in the place of the kernel, 9 at each start, 10 with a signal before each system call of
the start (of the reads of the pinned files only before some), 11 as the sum of its starts, and 12 with changed copies of
the launcher and the seal.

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
    filter that permits by default, one stage only, an ignored error of each step. Two rules of Landlock refuse what
    the first filter refuses as well: signals and abstract sockets, and TCP. So they are tested behind a first filter that
    permits everything. There Landlock alone refuses these calls, and a launcher without one of the two rules is found.

## A pinned installation

The answer is about files, so the files must stay what they are. In a checkout the user can write to them, and so can
every program that the user starts. An installation therefore **belongs to root, with every folder above it, and
nobody else can write to it**. The path is compiled into the launcher.

```
scripts/restricted-hello.sh --stage /opt/lean-gtk FOLDER     # as the user: build for that place
sudo install -d -o root -g root -m 755 /opt/lean-gtk
sudo install -o root -g root -m 755 FOLDER/launch FOLDER/sealed-hello /opt/lean-gtk/
sudo install -o root -g root -m 644 FOLDER/lgtk_pins.h /opt/lean-gtk/
python3 -I scripts/profile-evidence.py record /opt/lean-gtk EVIDENCE     # as the user: two to four minutes
python3 -I scripts/profile-evidence.py verify /opt/lean-gtk EVIDENCE     # as the user who will start it
```

`record` needs a clean checkout. It builds the set again and refuses one that differs. Then it runs
`test-sealed-hello.sh` and `test-restricted.sh` on the installed files, and `sanitize.sh`, and writes nothing if one of
them fails. EVIDENCE belongs outside the checkout, which would not be clean with it. An evidence file is JSON with a schema version:

| Part | Content |
|---|---|
| `source`, `toolchain` | Commit, clean or not, Lean toolchain, C compiler, flags of the launcher |
| `files` | Path and SHA-256 of launcher, pins header, program, loader and the five libraries, with the package of the last six |
| `filters`, `configuration`, `policy` | Both filters as the bytes that the kernel gets, the start with its profile, the form of the arguments, the environment, and the SHA-256 of the policy |
| `system` | Architecture, kernel, page size, Landlock ABI and errata, seccomp actions, the kernel options that explain a missing control, and whether a core file goes to a program |
| `tests` | Counts and controls of each group, the list of attacks, which files were tested, calls without a control, both runs of `Seal.c`, each skip of `sanitize.sh` with its reason, and the X server with its extensions |

It has no user name, home folder or machine name; `record` refuses to write one that has. The number of the display and the path
of the authority file differ at each start, so only their form is recorded, and never the content of that file.

`verify` compares each part with the files, this checkout and this system, and ends in one of three ways:

| Exit | Meaning | Answer |
|---|---|---|
| 0 | Everything agrees, and only root can change the files | "No, not by itself", with the assumptions |
| 3 | Everything agrees, but the set is **not pinned against its user**, for example under `.lake` | "unknown" |
| 1 | Something is missing or differs. Each reason is named | "unknown", and not "partly true" |

It refuses a missing control that the kernel options do not explain, and a skip that is not in the policy or not in the
list. An update of the C library or the kernel is a refusal too, until somebody records again.

**What is committed** is only the policy, [`restricted-policy.json`](restricted-policy.json): the filters, the
Landlock rules, the configuration, the hashes of the files that make them, what the tests must have run, the permitted skips,
and the answer with its assumptions. It is the same on every machine. After a change of one of these files somebody has to
review it and run `profile-evidence.py policy`. The rules, tests and skips in it are written by hand. An evidence file is not
committed, because its hashes belong to one build on one system.

### What this does not cover

* **An evidence file has no signature.** Whoever can write one can write a false one. It is worth as much as the way by which it came.
* `verify` looks once. It cannot see a later change by root, or a start with another launcher.
* A user who can become root without being asked, with `sudo` or through the group `docker`, can change the files, and so
  can the programs of that user. `verify` does not look for this. Access lists that go beyond the mode are not read
  either, but a list that lets somebody write shows as a writable group.
* The X server of the user is not that of the tests. What programs do for an X11 client is
  [a separate question](#what-the-display-connection-still-allows).
* **A system that gives core files to a program is refused**, because the limit of the launcher does not hold there. Many
  distributions do that, for example with `apport` or `systemd-coredump`.
* Only `aarch64` Linux is tested. The developers ran `scripts/test-sealed-hello.sh` and `scripts/test-restricted.sh` on
  one machine. The CI job `sandbox` runs them on ARM Linux for every push, and there a skipped test fails the job. The
  gate of CI runs on x86-64, where the launcher refuses to start and both scripts skip.

`scripts/test-profile-evidence.sh` plants one substitution of each kind and wants exactly its reason. The results of the
tests in it are those of a real run, kept in `scripts/profile-evidence-fixtures/`. The accepted installation is a mock of
the owners there. With `LGTK_EVIDENCE_ROOT=1` it is real: a folder of root in a private mount namespace, which needs `sudo`.
