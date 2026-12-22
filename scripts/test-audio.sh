#!/usr/bin/env bash
# Sound end to end (docs/sound-plan.md section 9; Plan.md §4.15 M-7, M-8, M-10, M-11): the real
# driver against private sound servers and against the adversarial peer.
#
# Usage: scripts/test-audio.sh [NAME...]     run only the jobs whose name contains a NAME
#
# Every job has a server of its own (scripts/with-pulse.sh); at most three jobs run at a time.
# A server that is not there is skipped with a line that says so, and is a failure when CI is
# set. The jobs with the peer and without a server always run. Nothing here looks at the
# caller's sound server, session bus or display, and no process is left behind (checked).
# Every wait has a limit, and a wait that ends there is a failure that names what it waited for.
#
# What is compared, and why:
#
#   pipe sink   Exactly: the server mixes nothing and resamples nothing (its rate is 44100 Hz
#               in PulseAudio and 48000 Hz in PipeWire), so a clip comes back byte for byte
#               without a gap, silence around it. In PulseAudio this needs the whole clip in
#               the server before anybody reads the pipe, because its pipe sink has no clock.
#   null sink   Its monitor gives what the server played. Every frame of a streamed sound must
#               be there with its exact value, once and in order. How much silence is between
#               them is not compared: it depends on when the server started and on underruns,
#               which are the machine's business. Test sounds have no silent frame, so all
#               silence is the server's and can be left out.
#   the peer    Exactly: it records the bytes of each stream as they arrive.
#   conformance The counters of all streams on a real server, the bytes of all streams at the
#               peer, and the bytes of one stream at the pipe sink, each against the capture
#               device that got the same demands (Tests/Driver/Audio.lean).
#
# Underruns are never counted here: no document promises a number.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
command -v python3 >/dev/null || { echo "test-audio.sh: python3 not found" >&2; exit 1; }
lake build tests-sound-client
exec python3 -I - "$@" <<'PY'
import concurrent.futures
import contextlib
import json
import os
import pathlib
import runpy
import select
import signal
import socket
import struct
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from types import SimpleNamespace

ROOT = pathlib.Path.cwd()
WORK = pathlib.Path(tempfile.mkdtemp(prefix="lgta.", dir="/tmp"))   # short: it holds sockets
CLIENT = str(ROOT / ".lake/build/bin/tests-sound-client")
PROBE = runpy.run_path("scripts/pulse-probe.py")
MS = 1_000_000                 # nanoseconds

# Limits, in seconds. The first four are the documented ones of the driver (Pulse.Loop) plus a
# margin for a busy machine.
MARGIN = 3.0
CONNECT = 5.0 + MARGIN         # connectLimit: a server that says nothing
WRITE = 5.0 + MARGIN           # writeLimit: a server that stopped reading
END = 3.0 + MARGIN             # shutdownLimit: the end with a server that does not answer
PROMPT = 1.5                   # the end when there is nothing to wait for; measured: < 0.05
WAIT = 15.0                    # anything else that has to happen


class Failure(Exception):
    pass


def until(what, condition, limit=WAIT, step=0.01):
    """Polls until the condition gives something true, and returns that."""
    end = time.monotonic() + limit
    while True:
        value = condition()
        if value:
            return value
        if time.monotonic() >= end:
            raise Failure(f"no {what} within {limit:.0f} s")
        time.sleep(step)


def need(what, ok):
    if not ok:
        raise Failure(what)


# ---- processes: each is ended by the block that started it -------------------------------

RUNNING, LOCK, STOPPING = set(), threading.Lock(), threading.Event()


@contextlib.contextmanager
def process(args, grace=5.0, **options):
    with LOCK:
        if STOPPING.is_set():
            raise Failure("stopped")
        p = subprocess.Popen(args, **options)
        RUNNING.add(p)
    try:
        yield p
    finally:
        with LOCK:
            RUNNING.discard(p)
        if p.stdin:
            with contextlib.suppress(OSError):
                p.stdin.close()
        try:
            p.wait(grace)
        except subprocess.TimeoutExpired:
            p.terminate()
            try:
                p.wait(10)
            except subprocess.TimeoutExpired:
                p.kill()
                p.wait()
        if p.stdout:
            p.stdout.close()


class Lines:
    """Lines of a pipe, each with a time limit."""
    def __init__(self, pipe):
        self.fd, self.rest = pipe.fileno(), b""

    def next(self, what, limit=WAIT):
        end = time.monotonic() + limit
        while b"\n" not in self.rest:
            left = end - time.monotonic()
            if left <= 0 or not select.select([self.fd], [], [], left)[0]:
                raise Failure(f"no {what} within {limit:.0f} s")
            data = os.read(self.fd, 65536)
            if not data:
                raise Failure(f"the output ended before {what}")
            self.rest += data
        line, self.rest = self.rest.split(b"\n", 1)
        return line.decode()


@contextlib.contextmanager
def server(kind, sink):
    """A private server for one block; gives the variables of with-pulse.sh as attributes."""
    errors = fresh("server")
    with open(errors, "wb") as log, process(
            ["scripts/with-pulse.sh", "--server", kind, "--default-sink", sink,
             "sh", "-c", 'env | grep "^LGTK_PULSE_"; echo ready; exec cat'],
            grace=15.0, env={**os.environ, "TMPDIR": str(WORK)},
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=log) as p:
        lines, found = Lines(p.stdout), {}
        while True:
            try:
                line = lines.next("private server", 60)
            except Failure as e:
                p.stdin.close()
                p.wait(15)
                raise Failure(f"{e}: {errors.read_text()[-2000:]}") from None
            if line == "ready":
                break
            name, value = line.split("=", 1)
            found[name.removeprefix("LGTK_PULSE_").lower()] = value
        yield SimpleNamespace(**found, address="unix:" + found["socket"])


counter = iter(range(10**9))


def fresh(name):
    return WORK / f"{next(counter)}.{name}"


@contextlib.contextmanager
def peer(scenario, *options):
    """The adversarial peer. `reports(n)` waits for the summaries of n connections."""
    path = fresh("sock")
    with process([sys.executable, "-I", "scripts/pulse-peer.py", str(path), "--scenario", scenario,
                  "--timeout", "30", *map(str, options)],
                 grace=0.5, stdout=subprocess.PIPE) as p:
        lines = Lines(p.stdout)
        lines.next("peer")
        yield SimpleNamespace(address="unix:" + str(path), pid=p.pid, cookie=None,
                              report=lambda: json.loads(lines.next("summary of the peer")))


# ---- the client: Tests/Driver/Audio.lean -------------------------------------------------

class Client:
    def __init__(self, p, errors):
        self.p, self.errors, self.lines = p, errors, Lines(p.stdout)

    def ask(self, *words, limit=5.0):
        try:
            self.p.stdin.write((" ".join(map(str, words)) + "\n").encode())
            self.p.stdin.flush()
            answer = self.lines.next(f"answer to {words[0]!r}", limit)
        except (Failure, BrokenPipeError) as e:
            raise Failure(f"{e}; the client said: {self.log()}") from None
        if answer == "ok":
            return None
        state, accepted, delivered, queued, dropped, _, *reason = answer.split(" ", 6)
        s = SimpleNamespace(state=state, accepted=int(accepted), delivered=int(delivered),
                            queued=int(queued), dropped=int(dropped), reason="".join(reason))
        need(f"frames are missing in the counters: {answer}",
             s.accepted == s.delivered + s.queued + s.dropped)
        return s

    def log(self):
        return self.errors.read_text()

    def start(self, rate, channels=2, form="s16le", latency=80, queue=4000):
        """Opens stream 0; durations in milliseconds. Nothing is dropped before `queue`."""
        return self.ask("start", 0, rate, channels, form, latency * MS, queue * MS, "dropNewest")

    def status(self, what, condition, limit=WAIT):
        """Waits for a status of stream 0."""
        seen = [None]

        def look():
            seen[0] = self.ask("query", 0)
            return seen[0] if condition(seen[0]) else None
        try:
            return until(what, look, limit)
        except Failure as e:
            raise Failure(f"{e}; last status {seen[0]}; log: {self.log()}") from None

    def failed(self, limit=WAIT):
        """The server is lost: there is a reason, it was logged once, and the sound goes on."""
        reason = self.silenced(limit)
        until("line in the log", self.log, 2)
        need(f"the loss was not logged once: {self.log()!r}", self.log().count("log: ") == 1)
        return reason

    def silenced(self, limit=WAIT):
        """The stream has lost its device: there is a reason, and the sound goes on."""
        s = self.status("fall-back to silence", lambda s: s.state == "failed", limit)
        need("a failure without a reason", s.reason)
        self.goes_on()
        return s.reason

    def goes_on(self):
        """The app writes and the frames are taken, whoever plays them."""
        before = self.ask("query", 0).delivered
        self.ask("write", 0, 0, FRAME * 480)
        self.status("progress of the sound", lambda s: s.delivered > before)

    def quit(self, limit):
        """Ends the session and gives the seconds that took."""
        began = time.monotonic()
        self.p.stdin.close()
        try:
            code = self.p.wait(limit + 5)
        except subprocess.TimeoutExpired:
            raise Failure(f"the client did not end within {limit + 5:.1f} s") from None
        took = time.monotonic() - began
        need(f"the client ended with {code}: {self.log()}", code == 0)
        need(f"the end took {took:.2f} s, not {limit:.1f} s", took <= limit)
        return took


@contextlib.contextmanager
def client(where=None, cookie=None, load=None):
    """A client that knows only the server and the cookie it is given."""
    env = {"HOME": str(WORK), "XDG_RUNTIME_DIR": str(WORK)}
    if where is not None:
        env["PULSE_SERVER"] = where.address
        cookie = cookie or where.cookie
    if cookie:
        env["PULSE_COOKIE"] = str(cookie)
    errors = fresh("client")
    with open(errors, "wb") as log, process([CLIENT], env=env,
                                            stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                            stderr=log) as p:
        c = Client(p, errors)
        path = fresh("pcm")
        path.write_bytes(load or SHORT)
        c.ask("load", path)
        yield c


def paced(c, size, chunk, period=1 / 60, begin=0):
    """Writes like an app that draws 60 frames in a second."""
    began = time.monotonic()
    for i, at in enumerate(range(begin, size, chunk)):
        time.sleep(max(0.0, began + i * period - time.monotonic()))
        c.ask("write", 0, at, min(chunk, size - at))


# ---- sound -------------------------------------------------------------------------------

FRAME = 4                      # stereo, signed 16-bit


def pattern(samples, seed=13):
    """Signed 16-bit samples: never 0, and no two stretches are alike."""
    values = (((i * 7919 + seed) % 60001) - 30000 for i in range(samples))
    return b"".join(struct.pack("<h", v or 30001) for v in values)


SHORT = pattern(9600)           # 0.1 s, for the jobs that compare no sound


def heard(pcm, frame):
    """The frames that are not silent."""
    silent = bytes(frame)
    whole = len(pcm) - len(pcm) % frame
    return b"".join(pcm[i:i + frame] for i in range(0, whole, frame) if pcm[i:i + frame] != silent)


class Recorder:
    """Reads in a thread what a server plays, without the silence before the first sound."""
    def __init__(self, source):
        self.source, self.pcm, self.stop, self.error = source, bytearray(), False, None

    def __enter__(self):
        self.thread = threading.Thread(target=self.run, daemon=True)
        self.thread.start()
        return self

    def __exit__(self, *_):
        self.stop = True
        self.thread.join(5)

    def run(self):
        try:
            while not self.stop:
                b = self.source()
                if b and (self.pcm or any(b)):
                    self.pcm += b
                    if len(self.pcm) > 512 << 20:
                        raise Failure("more than 512 MiB recorded")
        except Exception as e:                        # reported by `expect`
            self.error = e

    def expect(self, what, frames, frame, exact=False):
        """Waits until the frames were heard. Exactly: without a gap between them. Nothing else
        may be heard."""
        done, sound = 0, bytearray()

        def enough():
            nonlocal done
            if self.error:
                raise Failure(f"{what}: {self.error}")
            end = len(self.pcm) - len(self.pcm) % frame
            part, done = bytes(self.pcm[done:end]), end
            sound.extend(heard(part, frame) if any(part) else b"")
            return len(sound) >= len(frames)
        try:
            until("whole sound", enough, step=0.02)
        except Failure as e:
            raise Failure(f"{what}: {e}: {len(sound)} of {len(frames)} bytes") from None
        if sound != frames:
            first = next((i for i, (a, b) in enumerate(zip(sound, frames)) if a != b), len(frames))
            raise Failure(f"{what}: {len(sound)} bytes heard, {len(frames)} played, "
                          f"the first difference is at byte {first}")
        need(f"{what}: there is a gap in the sound", not exact or bytes(self.pcm).find(frames) >= 0)


@contextlib.contextmanager
def pipe(where):
    """Records the pipe sink, from now on."""
    fd = os.open(where.fifo, os.O_RDONLY | os.O_NONBLOCK)

    def source():
        if not select.select([fd], [], [], 0.02)[0]:
            return b""
        try:
            return os.read(fd, 65536)
        except BlockingIOError:
            return b""
    try:
        with Recorder(source) as r:
            yield r
    finally:
        os.close(fd)


def connect(where):
    return PROBE["connect"](SimpleNamespace(
        socket=where.socket, cookie=where.cookie, zero_cookie=False, version=13, reply_timeout=5.0))


@contextlib.contextmanager
def monitor(where):
    """Records the monitor of the null sink (stereo, 48000 Hz) with a record stream. Only the
    test records: the toolkit has no such request (M-9)."""
    g = PROBE
    c = connect(where)
    # Create record stream, version 13: format, map, source index and name, capacity, corked,
    # fragment size, seven flags, peak detect, adjust latency, properties, one input only.
    body = (g["sample_spec"](3, 2, 48000) + g["channel_map"]([1, 2]) + g["u32"](g["NONE"])
            + g["string"]("null.monitor") + g["u32"](g["NONE"]) + g["boolean"](False)
            + g["u32"](9600) + g["boolean"](False) * 8 + g["boolean"](True)
            + g["proplist"]({"media.name": "monitor"}) + g["u32"](g["NONE"]))
    # The connection is read here from the request on, so that no sound is lost.
    c.send_control(5, body)
    state = SimpleNamespace(rest=b"", open=False)

    def source():
        if not select.select([c.s], [], [], 0.02)[0]:
            return b""
        data = c.s.recv(65536)
        if not data:
            raise Failure("the server closed the recording")
        state.rest += data
        sound = b""
        while len(state.rest) >= 20:
            size, channel = struct.unpack(">2I", state.rest[:8])
            if len(state.rest) < 20 + size:
                break
            payload, state.rest = state.rest[20:20 + size], state.rest[20 + size:]
            if channel != g["CONTROL"]:
                sound += payload
            elif payload[:5] == g["u32"](g["ERROR"]):
                raise Failure("the server refused to record")
            elif payload[:5] == g["u32"](g["REPLY"]):
                state.open = True
        return sound
    try:
        with Recorder(source) as r:
            until("record stream", lambda: state.open or r.error, 10)
            yield r
    finally:
        c.close()


def settled(where):
    """The server has handled what the client sent before: three round trips of another client,
    in each of which it also looks at the other connections."""
    c = connect(where)
    for _ in range(3):
        PROBE["default_sink"](c)
    c.close()


# ---- the jobs ----------------------------------------------------------------------------

def play_clip(where, what, clip, rate, form, expected):
    """A clip that is in the server as a whole before the pipe is read. Its latency is its
    length, so all of it is wanted at once."""
    width = {"u8": 1, "s16le": 2}[form]
    length = -(-len(clip) // width * 1000 // rate)
    with client(where, load=clip) as c:
        c.start(rate, 1, form, latency=length, queue=length)
        c.ask("write", 0, 0, len(clip))
        s = c.status("delivery of the clip", lambda s: s.queued == 0)
        need(f"{what}: {s}", s.delivered == len(clip) // width and s.state == "playing")
        settled(where)
        with pipe(where) as r:
            c.ask("stop", 0, 1)
            r.expect(what, expected, 2, exact=True)
        c.quit(END)
        need(f"{what}: the client logged {c.log()!r}", not c.log())


def conform(where, rate):
    """Runs the conformance script to the end of the session. Gives the sounds that the capture
    device allows, by stream."""
    folder = fresh("conform")
    folder.mkdir()
    with client(where) as c:
        c.ask("conform", rate, folder, limit=30)
        need(f"the client logged {c.log()!r}", not c.log())
        c.quit(END)
    sounds = {i: [f.read_bytes() for f in sorted(folder.glob(f"{i}-*.pcm"))]
              for i in range(1 if rate else 3)}
    need("the conformance script made no sound", sounds[0] and all(sounds[0]))
    return sounds


def delivery(kind):
    """Case (a), the credit after a flush, and M-11 at the pipe sink."""
    with server(kind, "cap") as where:
        rate = int(where.rate)
        clip = pattern(rate)
        play_clip(where, "clip", clip, rate, "s16le", clip)

        # A flush drops what the server holds, and the server then asks for more: a sound twice
        # as long as its buffer comes through whole. The first sound must not. The flush has half
        # a second to get there before a server with a clock has played all of it; if the machine
        # stalls that long, it is tried again.
        first, second = pattern(rate // 2, 13), pattern(rate, 4711)
        for _ in range(3):
            with client(where, load=first + second) as c:
                c.start(rate, 1, latency=500)
                c.ask("write", 0, 0, len(first))
                c.status("delivery", lambda s: s.queued == 0)
                c.ask("flush", 0)
                c.ask("write", 0, len(first), len(second))
                with pipe(where) as r:
                    c.ask("stop", 0, 1)
                    until("sound after the flush",
                          lambda: r.error or heard(bytes(r.pcm), 2).endswith(second), step=0.05)
                    need(f"after the flush: {r.error}", not r.error)
                    rest = heard(bytes(r.pcm), 2)[:-len(second)]
                    need("after the flush: sound of neither clip", rest in first)
                c.quit(END)
            if len(rest) < len(first):
                break
        else:
            raise Failure("the flush dropped nothing")

        with pipe(where) as r:
            sounds = conform(where, rate)
            until("sound of the capture device at the pipe sink",
                  lambda: heard(bytes(r.pcm), 2) in sounds[0], step=0.05)

        # Last, because PipeWire 1.6.2 (Ubuntu 26.04) plays 2048 samples of the lowest value after
        # an unsigned 8-bit stream: it fills up with zeros, which are not silence there.
        small = bytes(b if b != 128 else 7 for b in pattern(rate // 8))
        play_clip(where, "unsigned 8-bit clip", small, rate, "u8",
                  b"".join(struct.pack("<h", (b - 128) * 256) for b in small))


def streaming(kind):
    """Case (b) and M-11 with a clock."""
    with server(kind, "null") as where:
        # PulseAudio's monitor leaves out up to 0.2 s at the start of a stream: what the client
        # had ready when the server threw away the silence it had rendered ahead. The independent
        # client (pulse-probe.py play) loses it too. So the stream begins with 1 s of silence.
        silence, sound = bytes(48000 * FRAME), pattern(72000 * FRAME // 2)
        whole = silence + sound
        with monitor(where) as r, client(where, load=whole) as c:
            c.start(48000)
            paced(c, len(whole), 800 * FRAME)
            c.ask("stop", 0, 1)
            r.expect("streamed sound", sound, FRAME)
            s = c.status("end of the stream", lambda s: s.state == "closed")
            need(f"streamed sound: {s}", s.delivered == len(whole) // FRAME and s.dropped == 0)
            c.quit(END)
            need(f"the client logged {c.log()!r}", not c.log())
        conform(where, 0)


def cookies():
    """Case (c) on PulseAudio. (PipeWire ignores cookies.)

    The server asks the kernel for the user of a client and lets its own user in with any cookie.
    When it is busy it sometimes does not get to know the user, and then only the cookie helps
    (docs/sound-protocol.md section 9)."""
    zero = fresh("no-cookie")
    with server("pulse", "null") as where:
        with socket.socket(socket.AF_UNIX) as door:
            path = fresh("sock")
            door.bind(str(path))
            door.listen()
            with client(SimpleNamespace(address=f"unix:{path}", cookie=where.cookie)) as c:
                c.start(48000)
                arrived = lambda s: select.select([s], [], [], WAIT)[0]
                need("the driver did not connect", arrived(door))
                guest, _ = door.accept()
                with guest:
                    said = b""
                    while len(said) < 20 + 20 + 256:  # frame header; command, tag, version, length
                        need("the driver sent no greeting", arrived(guest))
                        more = guest.recv(4096)
                        need("the client left during the handshake", more)
                        said += more
                    need("the driver did not send the cookie of the file",
                         pathlib.Path(where.cookie).read_bytes() in said)

        # With the cookie the driver always gets in. Without one this server, kept as busy as two
        # clients can, refused 1 of 10 sessions of the driver, and 3 of 300 again at the retry.
        # Such a session has to say so. Up to 3 of 14 pass: more by chance is 1 of 30 000 runs.
        twice = 0
        with contextlib.ExitStack() as load:
            for _ in range(2):
                load.enter_context(process(
                    [sys.executable, "-I", "scripts/pulse-probe.py", "auth-race", "1000000",
                     "--zero-cookie", "--socket", where.socket],
                    grace=0, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL))
            for i in range(21):
                with client(where, cookie=zero if i % 3 else None) as c:
                    c.start(48000)
                    s = c.status("answer of the server", lambda s: s.state != "starting")
                    if s.state == "failed" and i % 3 and "access denied" in s.reason:
                        twice += 1
                    else:
                        need(f"the busy server: {s}; log: {c.log()!r}",
                             s.state == "playing" and not c.log())
        need(f"{twice} of 14 sessions without a cookie were refused twice", twice <= 3)
        seen = pathlib.Path(where.dir, "pulse.log").read_text()
        unknown, known = seen.count("success=0"), seen.count("success=1")

    # The retry, for certain: the peer refuses the first connection.
    with peer("auth-denied", "--deny", 1, "--connections", 2) as where, client(where) as c:
        c.start(48000)
        c.status("playing stream", lambda s: s.state == "playing")
        c.quit(PROMPT)
        first, second = where.report(), where.report()
        need("the first cookie was not zero", first["received"]["cookie_zero"])
        need("the retry was not accepted", second["sent"]["errors"] == 0)
    # Twice refused is refused.
    with peer("auth-denied", "--connections", 2) as where, client(where) as c:
        c.start(48000)
        reason = c.failed()
        need(f"refused for another reason: {reason}", "access denied" in reason)
        c.quit(PROMPT)
        where.report(), where.report()
    # The files are read again before the retry. The cookie has to appear in the 200 ms before
    # it, so a busy machine may miss it: five attempts, one must succeed.
    for _ in range(5):
        path = fresh("cookie")
        with peer("auth-denied", "--deny", 1, "--connections", 2) as where, \
                client(where, cookie=path) as c:
            c.start(48000)
            where.report()
            path.write_bytes(b"\x5a" * 256)
            c.status("playing stream", lambda s: s.state == "playing")
            c.quit(PROMPT)
            if not where.report()["received"]["cookie_zero"]:
                break
    else:
        raise Failure("the cookie that appeared before the retry was never used")
    return [f"the busy server did not know the user of {unknown} of {unknown + known} connections; "
            f"{twice} of 14 sessions without a cookie were refused twice"]


def loss(kind):
    """Case (d): first a server that hangs, then one that dies, both in mid-stream."""
    size = 48000 * FRAME
    sound = pattern(size // 2)
    with server(kind, "null") as where, client(where, load=sound) as hung, \
            client(where, load=sound) as c:
        for x in (hung, c):
            x.start(48000)
            x.ask("write", 0, 0, 4800 * FRAME)
            x.status("playing stream", lambda s: s.state == "playing" and s.delivered > 0)
        pid = int(where.pid)
        os.kill(pid, signal.SIGSTOP)
        try:
            slow = hung.quit(END)
        finally:
            os.kill(pid, signal.SIGCONT)
        paced(c, 12000 * FRAME, 800 * FRAME, begin=4800 * FRAME)
        os.kill(pid, signal.SIGKILL)
        paced(c, 24000 * FRAME, 800 * FRAME, begin=12000 * FRAME)
        reason = c.failed()
        quick = c.quit(PROMPT)
        return [f"{reason!r}; end {quick * 1000:.0f} ms, with a hung server {slow:.1f} s"]


def switches(pid):
    """How often each thread has gone to sleep or was put off a processor."""
    found = {}
    for t in pathlib.Path(f"/proc/{pid}/task").iterdir():
        text = (t / "status").read_text().splitlines()
        found[t.name] = sum(int(x.split()[1]) for x in text if "ctxt_switches" in x)
    return found


def quiet(kind):
    """Case (e): no thread of the process runs in 5 s, before the first stream and after the
    last one. (A thread that wakes up goes to sleep again, and the kernel counts that.)"""
    with server(kind, "null") as where, client(where) as fresh, \
            client(where) as used:
        used.start(48000)
        used.ask("write", 0, 0, 4800 * FRAME)
        used.status("playing stream", lambda s: s.state == "playing" and s.queued == 0)
        used.ask("stop", 0, 1)
        used.status("closed stream", lambda s: s.state == "closed")
        fresh.ask("query", 0)

        def rest():
            before = [switches(x.p.pid) for x in (fresh, used)]
            time.sleep(0.5)
            return before == [switches(x.p.pid) for x in (fresh, used)]
        until("rest after the last stream", rest)
        before = [switches(x.p.pid) for x in (fresh, used)]
        time.sleep(5)                                 # the time the exit criterion names
        after = [switches(x.p.pid) for x in (fresh, used)]
        need(f"wake-ups in 5 s without a stream: {before} then {after}", before == after)
        fresh.quit(PROMPT)
        used.quit(PROMPT)


def nobody():
    """No sound server at all."""
    dead = fresh("dead.sock")
    s = socket.socket(socket.AF_UNIX)
    s.bind(str(dead))                                 # the file is there, nobody listens
    s.close()
    notes = []
    for where in (None, WORK / "nowhere.sock", dead):
        with client(where and SimpleNamespace(address=f"unix:{where}", cookie=None),
                    load=pattern(48000)) as c:
            c.start(48000)
            paced(c, 9600 * FRAME, 800 * FRAME)
            notes.append(c.failed(limit=2))
            c.quit(PROMPT)
    return ["; ".join(notes)]


def honest():
    """Every byte of a paced stream and of the conformance script, as the peer got them."""
    folder = fresh("record")
    folder.mkdir()
    size = 24000 * FRAME
    sound = pattern(size // 2)

    def clean(report):
        need(f"broken rules: {report['violations']}", not report["violations"])
        need(f"the client left with {report['left']}", report["left"] == "eof")
    with peer("honest", "--connections", 2, "--record", folder) as where:
        with client(where, load=sound) as c:
            c.start(48000)
            paced(c, size, 800 * FRAME)
            c.ask("stop", 0, 1)
            c.quit(END)
            clean(where.report())
        need("the peer got another sound", (folder / "conn0-ch0.pcm").read_bytes() == sound)
        sounds = conform(where, 0)
        clean(where.report())
        for i, allowed in sounds.items():
            # The script opens its streams in the order of their numbers.
            # Stream 2 is stopped without a drain, perhaps before the peer has opened it.
            file = folder / f"conn1-ch{i}.pcm"
            got = file.read_bytes() if i < 2 or file.exists() else b""
            need(f"stream {i} of the conformance script: the peer got {len(got)} bytes, and the "
                 f"capture device gives others ({[len(x) for x in allowed]})",
                 got in allowed and (got or i == 2))


def hostile():
    """A peer that breaks the protocol is lost; one that is only odd is not."""
    lost = [("malformed-frame", v) for v in range(4)] + [("bad-reply", v) for v in range(3)] + \
        [("oversized-length", v) for v in range(3)] + [("eof-in-frame", v) for v in range(2)] + \
        [("unknown-tag", 0), ("hangup", 0), ("kill-stream", 0)]
    for scenario, variant in lost:
        try:
            with peer(scenario, "--variant", variant) as where, \
                    client(where) as c:
                c.start(48000)
                c.ask("write", 0, 0, 960 * FRAME)
                c.silenced()
                c.quit(PROMPT)
        except Failure as e:
            raise Failure(f"{scenario} {variant}: {e}") from None
    # Variants 4 and 5 are broken behind the channel of a "moved" message, and the driver reads no
    # further (docs/sound-protocol.md section 7).
    for scenario, variant in (("malformed-frame", 4), ("malformed-frame", 5), ("events", 0),
                              ("unknown-command", 0), ("stray-memblock", 0), ("dribble", 0)):
        try:
            with peer(scenario, "--variant", variant) as where, client(where) as c:
                c.start(48000)
                c.status("playing stream", lambda s: s.state == "playing")
                c.goes_on()
                c.ask("stop", 0, 1)
                c.quit(END)
                need(f"the client logged {c.log()!r}", not c.log())
                rules = where.report()["violations"]
                need(f"broken rules: {rules}", not rules)
        except Failure as e:
            raise Failure(f"{scenario} {variant}: {e}") from None


def silent():
    """A peer that never answers: the app is not held up, not while it waits and not at the
    end."""
    with peer("stall") as one, peer("stall") as two, client(one, load=pattern(48000)) as c, \
            client(two) as leaver:
        began = time.monotonic()
        c.start(48000)
        leaver.start(48000)
        leaver.quit(END)
        need("the sound played without a server", c.ask("query", 0).state == "starting"
             or time.monotonic() - began > 4.5)
        reason = c.failed(CONNECT)
        c.quit(PROMPT)
        return [repr(reason)]


def stalled():
    """A peer that grants everything and then stops reading in mid-stream."""
    size = 1 << 20
    with peer("huge-credit") as where, client(where, load=pattern(size // 2)) as c:
        c.start(48000)
        c.ask("write", 0, 0, 4800 * FRAME)
        c.status("playing stream", lambda s: s.state == "playing" and s.delivered > 0)
        os.kill(where.pid, signal.SIGSTOP)
        try:
            # More than a socket holds (about 200 KiB); the driver takes it all at once.
            for at in range(0, size // 2, 9600 * FRAME):
                c.ask("write", 0, at, 9600 * FRAME)
            reason = c.failed(WRITE)
            c.quit(PROMPT)
        finally:
            os.kill(where.pid, signal.SIGCONT)
        return [repr(reason)]


# ---- running them ------------------------------------------------------------------------

JOBS = [("quiet", quiet), ("loss", loss), ("streaming", streaming), ("delivery", delivery)]
ALONE = [("peer silent", silent), ("peer stalled", stalled), ("peer hostile", hostile),
         ("peer honest", honest), ("no server", nobody)]


def present(kind):
    """Whether there is such a server. The first run may have to fetch it."""
    r = subprocess.run(["scripts/with-pulse.sh", "--server", kind, "true"], timeout=700,
                       env={**os.environ, "TMPDIR": str(WORK)}, stdin=subprocess.DEVNULL,
                       stderr=subprocess.PIPE, text=True)
    if r.returncode == 77:
        print(f"test-audio: {kind}: {r.stderr.strip()}", flush=True)
        return False
    if r.returncode:
        raise SystemExit(f"test-audio: FAILED: {kind}: {r.stderr.strip()}")
    return True


def run(name, job, args):
    began = time.monotonic()
    try:
        notes, error = job(*args) or [], None
    except Exception as e:
        notes, error = [], f"{type(e).__name__}: {e}" if not isinstance(e, Failure) else str(e)
    took = time.monotonic() - began
    print(f"test-audio: {name}: {'ok' if error is None else 'FAILED: ' + error} ({took:.1f} s)"
          + "".join("\n    " + n for n in notes), flush=True)
    return error is None


def leftovers():
    """Processes that came from here: they have the work directory in their arguments or in
    their environment."""
    found = []
    for p in pathlib.Path("/proc").iterdir():
        if p.name.isdigit() and int(p.name) != os.getpid():
            with contextlib.suppress(OSError):
                if str(WORK).encode() in (p / "cmdline").read_bytes() + (p / "environ").read_bytes():
                    found.append((int(p.name), (p / "cmdline").read_bytes().replace(b"\0", b" ")))
    return found


def stop(signum, _frame):
    raise SystemExit(128 + signum)


def main():
    for s in (signal.SIGTERM, signal.SIGHUP):
        signal.signal(s, stop)
    began = time.monotonic()
    pool = concurrent.futures.ThreadPoolExecutor(3)
    wanted = lambda name: not sys.argv[1:] or any(x in name for x in sys.argv[1:])
    try:
        kinds = ["pulse", "pipewire"]
        there = dict(zip(kinds, pool.map(present, kinds)))
        jobs = [(f"{kind} {name}", job, (kind,)) for name, job in JOBS for kind in kinds if there[kind]]
        jobs[2:2] = [("pulse cookies", cookies, ())] if there["pulse"] else []
        jobs += [(name, job, ()) for name, job in ALONE]
        jobs = [j for j in jobs if wanted(j[0])]
        if not jobs:
            raise SystemExit("test-audio: no job to run has such a name")
        good = [f.result() for f in [pool.submit(run, *j) for j in jobs]]
    finally:
        # Reached early only by a signal: then the threads end because their processes do.
        STOPPING.set()
        with LOCK:
            for p in RUNNING:
                p.terminate()
        pool.shutdown(cancel_futures=True)
    end = time.monotonic() + 5
    while (left := leftovers()) and time.monotonic() < end:
        time.sleep(0.05)
    for pid, args in left:
        print(f"test-audio: FAILED: still running: {pid} {args.decode(errors='replace')}")
    skipped = [k for k in kinds if not there[k]]
    print(f"test-audio: {'PASS' if all(good) and not left else 'FAILED'}: {sum(good)} of {len(good)} "
          f"jobs in {time.monotonic() - began:.0f} s"
          + (f"; skipped, no server: {', '.join(skipped)}" if skipped else ""))
    return 0 if all(good) and not left else 1


try:
    code = main()
finally:
    shutil.rmtree(WORK, ignore_errors=True)
sys.exit(code)
PY
