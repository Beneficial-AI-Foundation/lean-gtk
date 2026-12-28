# Phase 25: the clipboard on Wayland

The plan for copy and paste in the Wayland driver. Today that driver refuses every clipboard
command and counts it (`docs/safety.md`: "On Wayland they are refused and counted, because that
driver has no clipboard"). After this phase a program on Wayland copies and pastes text like one on
X11, macOS or Windows: with `Cmd.clipboardWrite` and `Cmd.clipboardRead`, and with Control+C, X and V
in a live text field (phase 24). The task rows are in [progress.md](../progress.md), "Phase 25"; this
document has the design that the rows cite by section ("§").

It was written by reading the code at `c0e164a` (the head of pull request #52, phase 24) with `main`
at `e7e51ab` merged in. Nothing was built for the plan. One thing was measured (§3): what a real
compositor sends and accepts for the clipboard (`scripts/wl-clip-probe.py`). The results decide
several points of the design.

## 1. How to use this document

* The ledger row says what a task owns and needs. The section named in the row says what to build,
  what to state and how to check it. A brief gets §3, §4, §6 and the section of its row.
* The defaults of §7 hold until the human says otherwise. The entry in the ledger's Blocked list for
  this phase is there to be read, not to wait for (the answer of 2026-12-27, "default it all, I'll
  trust you", is taken to cover them).
* Names of new definitions, statements and files are proposals. A task that finds a design here
  wrong stops, reports, and the orchestrator records the change in Decisions.
* A requirement that cannot be met as written is never weakened silently: leave it out, record the
  obstacle, split the row (CLAUDE.md).

## 2. What is asked, and the rows

| What | Rows | Section |
|---|---|---|
| The messages and the state of the clipboard objects, pure | 25.1 | §5.3 |
| The state of a transfer through a pipe, pure | 25.2 | §5.4 |
| Pipes in the C shim, safe against a peer that leaves | 25.3 | §5.5 |
| The seat remembers serials; the session binds and routes the clipboard objects | 25.4 | §5.6 |
| The backend carries out copy, paste and paste into a field | 25.5 | §5.7 |
| The loop and the driver move the bytes | 25.6 | §5.8 |
| A real compositor: two programs, a field, peers that misbehave | 25.7 | §5.9 |
| Documents and evidence | 25.8 | §9 |
| Checks by hand on a desktop | 25.9 | §9 |

No issue asks for this phase. The human asked for it on 2026-12-27; phase 24 had left it out by
name (`docs/requests-plan-2.md` §5, D8).

## 3. What was measured

`scripts/with-xvfb.sh python3 -I scripts/wl-clip-probe.py` starts a private Weston 14.0.2 and small
clients that speak the wire protocol themselves. On 2026-12-27, on this machine:

**The compositor for tests.** Weston without a screen (`--backend=headless-backend.so`, what
`scripts/wayland-smoke.sh` uses) offers `wl_data_device_manager` version 3 but no `wl_seat`. Without
a seat no client has the keyboard, and only the client with the keyboard is told the selection. On
the private X server of `scripts/with-xvfb.sh`, Weston with `--backend=x11-backend.so` offers
`wl_seat` version 7. With `--shell=kiosk-shell.so` the newest window gets the keyboard at once,
without any input, and when it closes the window before it gets the keyboard back. Keys made by
`xdotool key` on that X server reach the client that has the keyboard, each with its serial.

**What the clients saw** (scenario of the script, then the events in order):

| Scenario | Observed |
|---|---|
| `own` | `wl_keyboard.enter` (serial 2), then `selection` with no offer. `set_selection` with serial 2 is accepted. The client is then offered its own selection and gets two `send` events at once: one from its own read, one from Weston, which keeps a copy. The read ends with the exact bytes. |
| `two` | B's window takes the keyboard: A gets `leave` and no further `selection`. B gets `enter`, then the offer of A's text. When B copies, A's source gets `cancelled`, and after that still a `send` for B's earlier read. When B ends, A gets the keyboard back with B's offer, then `selection` with none, then a new offer from Weston's copy with one type. A's read of the dead offer ends with 0 bytes. |
| `zero` | A second `set_selection` whose serial is not newer than the selection's is ignored. The client is **not told**: no `cancelled`, and the offer it gets is still the other program's text. |
| `again` | (measured in wave 202) A second `set_selection` with the **same** serial is ignored too, without any event: the clipboard keeps the first text. |
| `gone` | After the owner ended, a new client is offered one type, `text/plain;charset=utf-8`, the **first** type the owner had offered, and reads the whole text from Weston. |
| `keys` | `xdotool key ctrl+c`: key 29 down (serial 4), key 46 down (6), key 29 up (7), key 46 up (9). `set_selection` with serial 4 is accepted. |
| `held` | (measured in row 25.12) `repeat_info` with 40 repeats a second after 400 ms, Weston's own values, comes before the keyboard enter. A key that `xdotool` holds for 1.5 s: the X server repeats it and sends Weston 21 presses, Weston sends the client one `key` down and one up. So every repeat in a program is its own. |
| `stall` | An owner that never writes: the reader gets no byte and no end, for as long as the owner lives. |
| `close` | An owner that closes the descriptor without writing: the read ends with 0 bytes. |
| `large` | 3 MiB to itself while Weston reads the same bytes: both get all of it. Weston's copy is whole. |
| `slow` | A reader that never reads takes 262,144 bytes (the pipe of this kernel) and no more. When it ends, the writer's next `write` fails with `EPIPE`. |
| `tools` | `wl-copy` of wl-clipboard 2.2.1 offers `text/plain`, `text/plain;charset=utf-8`, `TEXT`, `STRING`, `UTF8_STRING`; the probe reads its text. `wl-paste` reads the probe's text and lists its types. Each run of `wl-paste` takes the keyboard for a moment. |

**What follows from it.**

* **M1.** A test with a real compositor needs Weston on the private X server, not Weston without a
  screen. Keys come from `xdotool`, as in the X11 scripts.
* **M2.** A program cannot know that it owns the selection. A refused `set_selection` is silent. So a
  paste always reads the offer the compositor gave, also when the program copied a moment ago.
* **M3.** A program that pastes its own text reads and writes the same pipe. Its loop must serve
  `send` while its own read is open, or it waits for itself.
* **M4.** Several `send` events are open at once in the ordinary case (the compositor's copy, the
  program's own read, a clipboard tool).
* **M5.** `send` can come after `cancelled`, for a source the program has already destroyed.
* **M6.** The first type a source offers is the one that survives the program on Weston.
* **M7.** A read can end with no byte (the owner is gone) or never (the owner stalls). A write can
  stall, and it fails with `EPIPE` when the reader is gone. In a C program that `write` raises
  `SIGPIPE`, which ends the program unless something is done (§5.5). Python hides this.
* **M8.** `selection` came after `wl_keyboard.enter` here; the protocol text says before. The design
  must not depend on the order.
* **M9.** The serial of a key event, and of the keyboard enter, is accepted for `set_selection`.

Only Weston was measured. What GNOME, KDE and sway do is row 25.9.

## 4. Today

* `Wayland.Loop.declined` (`Backend/Wayland/Loop.lean`) names `.clipboardRead` and `.fieldPaste`
  as not carried out, and every `.privileged` request but a drag inside the window, so also
  `.privileged _ (.clipboardWrite _)`. `State.install` counts them in `Stats.refused`. The statement
  `wayland_refusals_harmless` (S/P `Correctness/Refusal`) says that this count is exact and that no
  such command ends the loop.
* The session (`Backend/Wayland/Session.lean`) is one connection with one window. `external` routes
  the events of `wl_seat`, `wl_keyboard`, `wl_pointer`, `wl_shm`, `wl_buffer`,
  `wp_fractional_scale_v1` and `wl_callback`; any other live sender is the error "unexpected live
  sender". The statements about the pointer shape (`Session.Path`, `receive_path`, `finish_path`)
  walk `receive` case by case.
* The seat (`Backend/Wayland/Seat.lean`) binds `wl_seat` version 5 and reads the serial of every
  keyboard and button event as `.uint _`: it is dropped. Only the pointer shape keeps a serial, the
  one of the pointer's enter.
* `Registry.State.server` already makes an object for an identifier the compositor chose, and a
  retired object stays known until `delete_id`, so an event for it is consumed.
* `Wire.Arguments` has the kind `.fd`, in both directions.
* A descriptor leaves the program in one place: `wl_shm.create_pool`. `Session.operations` holds
  `Operation.allocate pool size offset`, the loop turns it into an anchor `(offset, key)` of the
  batch, and `lgtk_wl_send` attaches the pool's descriptor to the byte at that offset.
* A descriptor reaches the program in one place: `wl_keyboard.keymap`. The backend stops at that
  frame (`State.descriptor`, `keymapBytes`), the loop plans `Action.take`, the shim reads the bytes
  of the oldest queued descriptor and closes it, and `Backend.keymap` goes on with the frame. Until
  then no later frame is looked at and no input is accepted but a lost connection.
* `c/lgtk_wl_lean.c` owns the socket, a queue of at most 28 received descriptors and two pools.
  `lgtk_wl_lean_poll` waits for the socket only.
* `Backend.accept` takes `.display`, `.clock`, `.pump`, task and effect results and a few window
  events. `.pasted` is "unvalidated host input".
* The runtime side is done (phase 24): `Clipboard.request lim ledger request` gives `.copy payload`
  (the token rechecked against the ledger), `.paste deliver` or `.fieldPaste ticket`;
  `Clipboard.decode` is the only way to a `Clipboard.Payload`; a paste into a field goes back as
  `HostInput.pasted ticket text`. The X11 loop does it in `Backend/X11/Multi.lean`
  (`beginSelection`, `delivery`), the macOS loop in `Backend/Mac/Loop.lean`
  (`pasted`, `Backend.paste`).
* Tests: `scripts/test-wayland-transport.sh` and `scripts/test-wayland-lean.sh` (the C shim),
  `scripts/test-wayland-driver.sh` (the driver against `scripts/wayland-fixtures/peer.py`, a script
  of fixed bytes), `lake exe fuzz wayland`, and `scripts/wayland-smoke.sh` in CI only.

## 5. The design

### 5.1 What is built and what is not

Built: text on the clipboard, in both directions, through the core protocol
(`wl_data_device_manager`, versions 1 to 3).

Not built, each a known limit for `docs/safety.md` (row 25.8):

* **The middle-button selection** (`zwp_primary_selection_device_manager_v1`). X11 has none either.
* **Drag and drop with other programs.** The same device reports a drag over the window. The events
  are read and nothing is accepted, so the other program sees a refused drop. Text dragged inside
  the window stays the runtime's own work, as today.
* **Other types than text.** No images, no files.
* **The clipboard without the keyboard.** A paste asked for while the window does not have the
  keyboard is refused and counted: the compositor has told the program no selection.
  `wlr-data-control` and `ext-data-control-v1`, which clipboard tools use for this, are not bound.
* **The text after the program ends.** The program is the owner while it runs. Whether the text
  outlives it is the compositor's business (Weston keeps the first type, M6).

### 5.2 The protocol in short

From `/usr/share/wayland/wayland.xml` (libwayland 1.23.1). Requests and events by number:

| Interface | Requests | Events |
|---|---|---|
| `wl_data_device_manager` | 0 `create_data_source(new)`, 1 `get_data_device(new, seat)` | |
| `wl_data_device` | 0 `start_drag`, 1 `set_selection(source?, serial)`, 2 `release` (from version 2) | 0 `data_offer(new)`, 1 `enter(serial, surface, x, y, offer?)`, 2 `leave`, 3 `motion(time, x, y)`, 4 `drop`, 5 `selection(offer?)` |
| `wl_data_source` | 0 `offer(type)`, 1 `destroy`, 2 `set_actions` (3) | 0 `target(type?)`, 1 `send(type, fd)`, 2 `cancelled`, 3 `dnd_drop_performed`, 4 `dnd_finished`, 5 `action` |
| `wl_data_offer` | 0 `accept`, 1 `receive(type, fd)`, 2 `destroy`, 3 `finish` (3), 4 `set_actions` (3) | 0 `offer(type)`, 1 `source_actions`, 2 `action` |

Copy: `create_data_source`, `offer` for each type, `set_selection(source, serial)`. Later, for every
reader, `send(type, fd)`: write the bytes to `fd` and close it. `cancelled`: the source is no longer
the selection; destroy it.

Paste: the compositor introduces an offer (`data_offer`, then its `offer` events, then `selection`).
The program makes a pipe, sends `receive(type, write end)`, closes its write end, and reads the read
end to the end.

### 5.3 The clipboard objects, pure (row 25.1)

A new module `Backend/Wayland/DataDevice.lean`, with tests `Tests/Wayland/DataDevice.lean`. It imports
`Registry` and `Wire.Arguments` and changes neither.

**Types.** Offered by a source, in this order: `text/plain;charset=utf-8`, `text/plain`,
`UTF8_STRING`, `TEXT`, `STRING` (the first one first because of M6). Read from an offer, the first
that it has of: `text/plain;charset=utf-8`, `UTF8_STRING`, `text/plain`. The bytes are checked as
UTF-8 whatever the type says.

**State.**

* the manager and the device, with the version that was agreed;
* `introduced`: the offer of the last `data_offer` that no `selection` or `enter` has named yet;
* `selection`: the current offer, or none;
* `drag`: the offer of a drag over the window, or none;
* for each of these offers, which of the three readable types it has. Nothing else of an offer is
  kept, so an offer with ten thousand types costs three bits;
* `source`: the source of the last copy, with its `Clipboard.Payload`, or none.

**Events** (each is one total step; an unknown opcode changes nothing; a known message that is
malformed is an error of the compositor, as everywhere in this backend):

| Event | Step |
|---|---|
| `data_offer(id)` | `Registry.State.server id "wl_data_offer"` with the device's version. If an introduced offer is still unnamed, it is destroyed first. |
| `wl_data_offer.offer(type)` | Marks the type if it is one of the three. Other events of an offer change nothing. |
| `selection(offer?)` | The old selection offer is destroyed. The named one must be the introduced one (else an error); none clears the selection. |
| `enter(.., offer?)` | The named offer becomes `drag`. Nothing is accepted. |
| `leave`, `drop` | The drag offer is destroyed. |
| `motion` | Nothing. |
| `wl_data_source.send(type, fd)` | One order for the descriptor, always: `sink payload` if the sender is the live source and the type is one of the five, else `discard` (close at once). This holds for a retired source too (M5). |
| `wl_data_source.cancelled` | The source is destroyed and its payload forgotten. Every other event of a source changes nothing. |

**Commands.**

* `copy payload serial`: `create_data_source`, five `offer` requests, `set_selection(source, serial)`;
  then the older source, if one lives, is destroyed. If the live source was made with the same serial, nothing
  is sent and that source carries the new payload: the compositor would ignore a second `set_selection` with that
  serial (`zero`), and the clipboard would lose both texts (changed in wave 198).
* `read`: with a selection that has a readable type, the request `receive(type, fd)` and an order
  `fetch` that says at which byte of the output the descriptor belongs (the way `Operation.allocate`
  does for a pool). Without one, the answer "nothing to read".
* `unfocus` (the keyboard left): the selection offer is destroyed. A read that is already open goes
  on: its descriptor is with the owner.
* `release`: every offer and the source are destroyed, the device is released if its version has the
  request, in this order.

**Statements** (S/P `Correctness/WaylandSelection`, B-4, B-7):

* `wayland_offers_bounded`: after any history of events and commands at most three offers live
  (introduced, selection, drag), and an offer that is replaced or left is destroyed exactly once.
* `wayland_copy_requests`: a copy makes exactly one source, offers the five types with
  `text/plain;charset=utf-8` first, and one `set_selection` with that source and the given serial; with the
  serial of the live source it sends nothing and changes that source's payload only.
* `wayland_send_answered`: every `send` frame gives exactly one order for its descriptor. It carries
  the payload's bytes exactly if the sender is the live source and the type is offered, and nothing
  otherwise.
* `wayland_read_type`: a read asks for a type the selection offer has, the first of the three in
  order, and asks for nothing if it has none.

**Tests.** The orders of events of §3 (`own`, `two`, `zero`, `gone`) as frames; `selection` before
and after an imagined `enter` of the keyboard (M8); `send` after `cancelled`; an offer with 10,000
types; a drag that enters, moves and leaves; versions 1, 2 and 3; every message cut short.

### 5.4 A transfer, pure (row 25.2)

A new module `Backend/Wayland/Transfer.lean`, with tests `Tests/Wayland/Transfer.lean`. No wire, no
descriptor: only what the loop must remember about pipes.

* `Incoming`: the bytes read so far and the time it ends at the latest. `feed chunk` appends;
  beyond `lim.clipboard` bytes the transfer ends as refused (`limitExceeded .clipboard`).
  `finish` gives the bytes. One at a time.
* `Outgoing`: a payload, how much of it is written, and the time it ends at the latest.
  `advance count`. Done when all is written.
* `Sinks`: at most 8 `Outgoing` at once, each with a key for its descriptor. A ninth is refused: its
  descriptor is closed at once, the reader sees an empty text.
* `Waiting`: at most 16 reads that wait their turn, each remembering who asked (`paste deliver` or
  `fieldPaste ticket`). A seventeenth is refused.
* A transfer has `lim.activationWindow` (5 s by default) from its start to its end, as a
  conversion on X11 has (`Backend/X11/SelectionWire.lean`, `submit`). The time is absolute: a peer
  that sends a byte now and then does not keep a transfer alive. `expired now` says so. A read
  starts when its `receive` is sent, not when it begins to wait.

**Statements** (S/P `Stability/WaylandTransfer`, B-7):

* `wayland_transfer_bounded`: an incoming transfer never holds more than `lim.clipboard` bytes;
  there are never more than 8 sinks and 16 waiting reads.
* `wayland_transfer_ends`: every transfer ends by its last byte, by the limit, by an error, or at
  its latest time, which no step moves.
* `wayland_sink_prefix`: what a sink has written is always a prefix of its payload, in order, and
  the whole payload when it is done.

### 5.5 Pipes in the C shim (row 25.3)

`c/lgtk_wl.c` and `c/lgtk_wl.h` get, in the style of the file (one nonblocking system call each, zero
or `errno`, no policy):

* `lgtk_wl_pipe(int *reader, int *writer)`: `pipe2` with `O_CLOEXEC`, and only the read end nonblocking. The write
  end goes to another program, and a simple writer there does not expect `EAGAIN` (changed in wave 198).
* `lgtk_wl_pipe_read(int fd, uint8_t *out, size_t capacity, size_t *got, int *ended)`: one `read`.
  `EAGAIN` is zero bytes and not the end.
* `lgtk_wl_sink_prepare(int fd)`: makes a received descriptor nonblocking. It is whatever the other
  program made: a pipe, a socket or a file.
* `lgtk_wl_sink_write(int fd, const uint8_t *bytes, size_t length, size_t *sent)`: one write that
  **never raises `SIGPIPE`**. For a socket, `send` with `MSG_NOSIGNAL`. Otherwise: block `SIGPIPE` for
  this thread, `write`, and if it failed with `EPIPE` and no `SIGPIPE` was pending before, take the
  pending one away with `sigtimedwait` and a zero time; then restore the mask. The disposition of the
  process is never touched (§7, D6).

`c/lgtk_wl_lean.c`: the endpoint also owns one incoming pipe (both ends until the write end is sent)
and eight sinks. Every one of them is closed by `release_all`, so on every exit. Exports for row
25.6, under names of the implementer's choice:

* make the incoming pipe under a key; `lgtk_wl_lean_send` finds a key among the pools and the pipe,
  and closes the pipe's write end once the segment that carries it is sent (the reader would never
  see the end otherwise). Pool keys and the pipe's key never collide;
* read from the incoming pipe: bytes, "nothing now", or the end; drop it;
* move the oldest queued descriptor into a sink, or close it;
* write to a sink: a count, "nothing now", or "the reader is gone"; close a sink;
* `lgtk_wl_lean_poll` also waits for the incoming pipe (readable or hung up) and for the sinks that
  have bytes left (writable or broken), and says which in new bits of its mask.

**Tests** (`Tests/Backend/WaylandTransport.c`, `Tests/Backend/WaylandLean.c`, both also under ASan
and UBSan; the table in `scripts/sanitize.sh` gets every new function):

* a write to a pipe whose reader is closed returns `EPIPE` and the process lives, with the default
  disposition of `SIGPIPE` set by the test; a `SIGPIPE` that was pending before the call is still
  pending after it;
* the same for a socket pair and for a file;
* a full pipe gives "nothing now" and never blocks; the rest is written once the reader reads;
* the end of a read; a reader that gets more than it has room for;
* after every test the number of open descriptors (`/proc/self/fd`) is what it was.

### 5.6 The seat and the session (row 25.4)

**Serials.** `Seat.State` remembers the serial of the last `wl_keyboard.enter`, `wl_keyboard.key` and
`wl_pointer.button` it was sent: the last one in order of arrival, not the largest number, because
serials wrap. This is the serial for `set_selection` (M9). A copy is always later than the input that
gave its token (C-1), so the last serial is that event's or a newer one.

**Binding.** After the seat is bound and if the compositor offers `wl_data_device_manager`:
bind it (version 1 to 3), `get_data_device(seat)`. If the seat is withdrawn: `release` of §5.3, then
the seat as today; a new seat gets a new device. At the orderly close: `release` before the seat is
left. Without the global or without a seat there is no device, and §5.7 refuses.

**Routing.** `Session.external` gives the events of `wl_data_device`, `wl_data_offer` and
`wl_data_source` to the machine of §5.3 and appends its requests. `wl_keyboard.leave` also calls
`unfocus`. The session passes the orders on:

* `Operation` gets a case for the descriptor of a `receive`, beside `allocate`;
* a `send` frame stops the backend the way `wl_keyboard.keymap` does. `Session.keymapSize` stays; a
  function beside it says which frame needs a descriptor and what for.

**Statements** (S/P `Correctness/WaylandDataDevice`, B-4, B-6):

* `wayland_serial_last`: the serial given to a copy is the serial of the last key, button or
  keyboard-enter event the seat received, and there is none before the first.
* `wayland_device_order`: the device is made only after the seat and the manager are bound; it is
  released before the seat is; after the orderly close no clipboard object lives.

The statements of the pointer shape stay as they are, with their proofs repaired for the new cases
of `receive` and `finish`. `lake exe fuzz wayland` learns the frames of the three interfaces, with
identifiers that are stale, repeated or foreign.

### 5.7 The backend (row 25.5)

`Backend.commit` reads the receipts of the step (`out.records`), in order, through
`Clipboard.request lim ledger`, with the ledger of the runtime at that moment as the X11 loop takes
it (`Backend/X11/Multi.lean`, `beginSelection`):

* `.copy payload`: `Session.copy payload serial` with the seat's serial. Without a device or without
  a serial: refused.
* `.paste deliver` and `.fieldPaste ticket`: into the queue of §5.4. The backend starts the next
  read when none is open: `Session.read`. "Nothing to read", no device and no keyboard are refused.
* A `Result` error on this path is a refusal, never the end of the step.

The end of a read comes from the loop through a new function beside `Backend.keymap`, with the bytes
or the reason of the failure:

* bytes go through `Clipboard.decode lim`. Text that is too long or not UTF-8 is refused.
* for `paste deliver`: the message `deliver payload` is put into the runtime's queue
  (`Host.enqueue`, as `confirmation` is today) and the runtime is pumped;
* for `fieldPaste ticket`: the runtime gets `HostInput.pasted ticket payload.text`;
* a failure gives the program nothing, as on X11.

A read that ends with no byte is an empty text, not a failure: the two cannot be told apart (M7).

`Backend.State.descriptor` learns the second kind of §5.6: for a `send` frame the backend says what
the loop shall do with the oldest descriptor (`sink bytes` or `discard`) and goes on with the next
frame when the loop has done it.

Refusals are reported to the loop with their reasons and counted in `Stats.refused`.

**Statements** (S/P `Security/WaylandClipboard`, C-1, B-7):

* `wayland_copy_gate`: the backend sends `set_selection` only in a step whose receipts hold a
  clipboard write that `Clipboard.write` accepts with the ledger of that moment, and the source's
  payload is exactly that text.
* `wayland_paste_checked`: a text reaches the program or a field only as the text of a
  `Clipboard.Payload` that `Clipboard.decode` made from the bytes of a finished read.
* `wayland_paste_ticket`: a finished read for `fieldPaste ticket` gives the runtime
  `HostInput.pasted ticket text` and no message for the program; one for `paste deliver` gives the
  program `deliver payload` and the field nothing.

**Tests** (`Tests/Wayland/Clipboard.lean`): `Backend.step` with frames by hand, for the orders of §3;
a copy without a token, with an old token, with a text over the limit; a paste with no selection,
without the keyboard, with bytes that are not UTF-8; 17 pastes at once.

### 5.8 The loop and the driver (row 25.6)

`Backend/Wayland/Loop.lean` plans the new native operations, one at a time as today, and
`Driver/Wayland.lean` binds them:

* the pipe of a read is made before its batch is sent, like a pool; the batch gets an anchor for it;
* while a read is open, the loop reads when `poll` says so, feeds `Incoming`, and at the end, the
  limit, an error or the latest time drops the pipe and tells the backend;
* a `send` frame: the oldest descriptor becomes a sink or is closed, then the backend goes on;
* sinks are written when `poll` says so; "the reader is gone", an error or the latest time closes
  the sink;
* **the socket, the read and the sinks are served in the same loop** (M3): no step waits for one of
  them while another is ready. A turn that only moved bytes of a pipe does not run the program.
* `poll` wakes at the latest time of every open transfer.

`declined` keeps its name and type. It no longer names a clipboard write, `.clipboardRead` or
`.fieldPaste`. What the backend refuses at run time is counted when it is refused. The statement
`wayland_refusals_harmless` keeps its text and stays proved.

**Statements** (S/P `Stability/WaylandPeers`, B-7; this is issue #47 for Wayland):

* `wayland_peer_harmless`: whatever a pipe does (bytes, no bytes, the end, an error, silence for any
  time, a byte now and then), the plan of the loop does not fail because of it. A read ends as text for the backend or as
  one refusal; a sink ends.
* `wayland_descriptor_once`: every descriptor the loop was given or made is, in every history that
  ends, closed exactly once or handed to the compositor once: the model of the loop never drops one
  and never names a closed one.

**Tests.** `Tests/Wayland/Loop.lean` with a scripted `Ops`: the plan for a read, for two sinks and a
read together, for every end of each. `scripts/test-wayland-driver.sh`: the fixture
`scripts/wayland-fixtures/peer.py` plays a compositor with a seat and a data device against the real
driver: it offers a text and writes it; it asks for the program's text twice at once; it sends
`send` after `cancelled`.

### 5.9 A real compositor (row 25.7)

`scripts/wayland-clipboard.sh`, in the gate behind `guard` and in the `gate` job of CI. It needs
Linux, `weston`, `xdotool` and `python3`; with `CI` set a missing tool is a failure, otherwise the
script says what is missing and skips. It runs under `scripts/with-xvfb.sh`, starts Weston as §3 does
(with `--renderer=pixman`, or `--use-pixman` if this Weston has no `--renderer`), and never uses
`WAYLAND_DISPLAY`, `XDG_RUNTIME_DIR` or a clipboard tool of the caller.

The program is a fixture, `scripts/wayland-fixtures/Fields.lean`: a `TextField`, a
`TextEditor.editable`, a `SecureField`, a button "Copy" (`Cmd.clipboardWrite`) and a button "Paste"
(`Cmd.clipboardRead`). An effect prints the text of every field when it changes, so the script reads
the state from the program's output. The other side is `scripts/wayland-fixtures/clip-peer.py`, made
from the client of `scripts/wl-clip-probe.py`.

| Check | What must hold |
|---|---|
| Copy from a field | Typed with `xdotool`, Control+A, Control+C. The peer reads exactly the word. |
| Paste into a field | The peer copies a word; Control+V; the program prints it. |
| Two programs | A word copied in one lean-gtk program is pasted in a second one, and one back. |
| Cut | Control+X: the peer reads the word and the field is empty. |
| A secure field | Control+C and Control+X there change nothing on the clipboard. |
| The commands | A click on "Copy" (the serial of a button) and on "Paste". |
| To itself | 3 MiB copied and pasted in the same program: the same text, in under 5 s (M3). |
| An owner that never writes | The paste is refused when its time is over (the fixture sets a short `Limits.activationWindow`), the program lives, the next paste works. |
| An owner that ends in the middle | The program lives and the next paste works. The part that was written is pasted, because nobody can tell it from a whole text; it is refused if it stops inside a character (corrected in wave 202). |
| A reader that never reads, then ends | 3 MiB: the program lives (`SIGPIPE`, M7) and still serves the next reader. |
| Nine readers at once | Eight get the text, the ninth an empty one; the program lives. |
| Not UTF-8, and one byte over the limit | Refused, nothing reaches the field. The fixture runs with a small `Limits.clipboard` for this. |
| A held letter (row 25.12) | The script gives Weston a `weston.ini` with 10 repeats a second after 700 ms, and a peer reads these numbers from `repeat_info`. No repeat comes before its time, the field has one letter for the press and one for each repeat, and none comes after the release. |
| A held Backspace | One letter goes for the press and one for each repeat, none after the release. |
| A held Shift | It gives no text and no repeat. A letter that was held before goes on, as a capital. |
| The keyboard goes while a key is held | The repeats end. When the keyboard is back and the key still down, nothing comes without a new press. |
| A held paste key (left out in 25.7) | While the owner of the clipboard is silent, the program asks it once however often the key repeats, and one paste comes (`field_paste_held`). With an owner that answers, the key pastes again, at most once for each repeat. |
| A stale serial | Another peer owns a newer selection; the program's paste gives that peer's text (M2). |
| `wl-copy` and `wl-paste` | If `/usr/bin/wl-copy` and `/usr/bin/wl-paste` exist: both directions. Never by the bare name: in the development sandbox `wl-copy` on the path is a wrapper that writes the clipboard of the host. |

CI installs `wl-clipboard` in the `gate` job beside `weston` (§7, D10). Every check prints one line
with its name; the script fails on the first that does not hold and prints the program's statistics
and Weston's log.

## 6. Rules for every row

**Base.** The branch `phase-25-wayland-clipboard` was cut from `phase-24-requests-2` (pull request
#52, `c0e164a`) and holds `main` at `e7e51ab`. At the start of every wave: if `origin/main` has new
commits, `git merge --no-edit origin/main`. Never rebase.

**Machines.** Every row is written and checked on Linux. Nothing here runs on macOS or Windows;
their CI jobs must stay green.

**The public interface only grows.** New cases and fields in `Loop.Action`, `Loop.Ops`,
`Wayland.Operation` and the state structures are additions. No name goes away or changes its type;
`Loop.declined` keeps both. After every wave `scripts/check-api.sh`, and the new names into
`docs/api-additions.tsv`.

**Nothing from outside ends the program.** Another program can stall, end, lie about a type, send too
much or send bytes that are not text. Each of these ends one transfer and is counted. A compositor
that breaks the protocol is still an error of the connection, as everywhere in this backend.

**Untrusted input.** The bytes of a read pass `Clipboard.decode` before anything else sees them. The
frames pass the decoders of §5.3. A descriptor from the compositor is only written to or closed.

**No blocking call, no descriptor lost.** Every native call is one nonblocking system call. Every
descriptor has one owner at every moment, the endpoint, and is closed on every path.

**Private servers only.** Tests start their own Weston on the private X server. In this sandbox
`/usr/local/bin/wl-copy` and `wl-paste` forward to the host: scripts never call them.

**Shared files** (subagents report the lines, the orchestrator writes them): `CHANGELOG.md`,
`docs/safety.md`, `docs/shims.md`, `docs/property-map.md`, `docs/api-additions.tsv`, `docs/api/`,
`LeanGtk.lean`, `Tests/Registry.lean`, `specs.csv`. `scripts/gate.sh`, `scripts/sanitize.sh` and
`.github/workflows/ci.yml` are lists: a row may add its lines.

**Integrity.** The new modules are in the verified tree: no `IO`, no `partial`, no `!` accessor;
loops over bytes are folds; every limit is checked and reported, never truncated silently.

## 7. Decisions with their defaults

| | Decision | Default | Why |
|---|---|---|---|
| D1 | Which protocol | The core `wl_data_device_manager` only | Every compositor has it. The data-control protocols are for tools without a window. |
| D2 | A paste right after the program's own copy | Reads the compositor's offer, through a pipe to itself | A refused copy is silent (M2): a shortcut could paste text that is not on the clipboard. |
| D3 | The serial of a copy | The last serial of a key, a button or a keyboard enter | Accepted by Weston (M9); always at least as new as the input that gave the token. |
| D4 | Types | Five offered, `text/plain;charset=utf-8` first; three read; always checked as UTF-8 | M6, and what `wl-copy` and other toolkits offer. A wrong encoding is refused, never replaced. |
| D5 | Other programs that misbehave | One refused transfer each; the program goes on | The rule of issue #47. |
| D6 | `SIGPIPE` | Blocked for the one write, in the one thread | A library must not change what a signal does in the whole program. |
| D7 | Bounds | One read at a time, 16 waiting; 8 sinks; `Limits.activationWindow` (5 s) for a whole transfer; `Limits.clipboard` bytes | Small numbers that the ordinary case (M4) stays far below. The time is the one X11 uses. |
| D8 | A drag from another program | Read and refused; not built | Its own phase: it needs the drop events of the runtime on this driver, and a way to test a drag. |
| D9 | Paste without the keyboard | Refused and counted | The compositor tells no selection then. |
| D10 | The compositor for tests | Weston on the private X server; the project's own peer; `wl-clipboard` added to CI | M1. A second, independent program on the other side. |
| D11 | An empty read | An empty text | It cannot be told from an owner that ended (M7). |
| D12 | The text after the program ends | Not kept by the program | As on X11. |

The ones that are hard to change later: D2 (it fixes how the loop must work), D6 (the C interface),
D11 (what a program hears).

## 8. Order of work

```
25.1 ──► 25.4 ──► 25.5 ──┐
25.2 ───────────► 25.5 ──┼─► 25.6 ──► 25.7 ──► 25.8 ──► 25.9
25.3 ────────────────────┘
```

A possible run: (25.1, 25.2, 25.3), then 25.4, 25.5, 25.6, 25.7, 25.8. Rows 25.1 and 25.2 make new
files only and share the checkout; 25.3 is the one worktree of the first wave. From 25.4 on the rows
touch the same files and go one after another.

A row that grows too large is split, keeping its number as the prefix: 25.6 into the plan of the loop
and the driver's bindings, 25.7 into the ordinary checks and the peers that misbehave.

## 9. The end of the phase

**Row 25.8, documents and evidence.**

* `docs/safety.md`: the sentence that Wayland has no clipboard goes; the limits of §5.1; the bounds
  of D7; an empty read (D11); what was run and what was not (only Weston); the table of file sizes
  for `c/lgtk_wl.c`, `c/lgtk_wl_lean.c` and `Driver/Wayland.lean`.
* `docs/shims.md` (the new functions), `docs/property-map.md` (B-7 on Wayland), `CHANGELOG.md`, the
  part of the tutorial that says where copy and paste work.
* The pull request body: every check of §5.9 with its line of output, the statements by name, and
  the output of `scripts/wl-clip-probe.py`.

**Row 25.9, by hand** (needs a person and a Linux desktop on Wayland; answers go to the ledger's
Blocked list, a check that is not made is listed under "Never tried"):

1. GNOME: copy in a lean-gtk program, paste in a terminal and in a browser, and back.
2. The same on KDE and on sway, or whichever of them is at hand.
3. Copy with a click on a button, not a key: does the compositor accept the serial of a button?
4. With a clipboard manager running: the program serves it and the text survives the program.
5. A program under Xwayland on the other side.
6. Paste right after switching to the window with the keyboard, and with the pointer over another
   window.
7. A password field: nothing reaches the clipboard or the clipboard manager.
