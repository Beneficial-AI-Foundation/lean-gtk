"""Independent probe client for a sound server that speaks the PulseAudio native protocol
(docs/sound-plan.md sections 3, 7 and 9).

It uses the standard library only: no libpulse, no shared memory, no ancillary data. The
end-to-end tests use it to cross-check the Lean client and to capture a pipe sink. It shares
no code with the toolkit and none with scripts/pulse-peer.py. Nothing here is copied from
PulseAudio or PipeWire: message numbers and field orders are facts of the protocol, written
down from observation.

Run it with `python3 -I`, normally under scripts/with-pulse.sh, which provides the defaults
through LGTK_PULSE_SOCKET, LGTK_PULSE_COOKIE, LGTK_PULSE_FIFO and LGTK_PULSE_RATE:

  scripts/with-pulse.sh python3 -I scripts/pulse-probe.py play
  scripts/with-pulse.sh python3 -I scripts/pulse-probe.py ctl
  scripts/with-pulse.sh python3 -I scripts/pulse-probe.py events

Subcommands (each has --help):

  play          play a known pattern; with a FIFO, capture the pipe sink and require the
                server to have rendered exactly those bytes
  ctl           cork, flush, latency indices, delete, and a request on a closed stream
  events        provoke overflow, suspended, moved and killed, and report the message
                numbers the server used
  wait          wait until the server authenticates the probe and knows a sink
  default-sink  make a sink the default and wait until the server reports it
  auth-race     count the outcomes of authentication over many fresh connections

The probe never looks at $PULSE_SERVER, $PULSE_COOKIE or $XDG_RUNTIME_DIR.

Exit status: 0 the check passed; 1 it failed (a mismatch, a server error, a deadline);
2 usage. Every wait has a deadline.
"""
import argparse
import os
import select
import socket
import struct
import sys
import threading
import time

CONTROL = 0xFFFFFFFF
NONE = 0xFFFFFFFF            # "no index", "default" in u32 fields
ERROR, REPLY = 0, 2
CREATE_PLAYBACK, DELETE_PLAYBACK, AUTH, SET_CLIENT_NAME = 3, 4, 8, 9
DRAIN, GET_LATENCY, GET_SERVER_INFO, GET_SINK_INFO = 12, 14, 20, 21
CORK, FLUSH, SET_DEFAULT_SINK, KILL_SINK_INPUT = 41, 42, 44, 49
REQUEST, OVERFLOW, UNDERFLOW, KILLED = 61, 62, 63, 64
MOVE_SINK_INPUT, SUSPEND_SINK, SUSPENDED, MOVED, STARTED = 67, 70, 76, 78, 86
NAMES = {ERROR: "ERROR", REPLY: "REPLY", REQUEST: "REQUEST", OVERFLOW: "OVERFLOW",
         UNDERFLOW: "UNDERFLOW", KILLED: "KILLED", SUSPENDED: "SUSPENDED", MOVED: "MOVED",
         STARTED: "STARTED", 89: "BUFFER_ATTR_CHANGED", 90: "CLIENT_EVENT",
         91: "STREAM_EVENT"}
ERR_NOENTITY = 5
S16LE = 3
MAX_FRAME = 1 << 20          # the probe refuses a server frame above 1 MiB


class Failure(Exception):
    """The check failed: reported as `FAIL: ...`, exit status 1."""


def u32(v): return b"L" + struct.pack(">I", v)
def string(s): return b"N" if s is None else b"t" + s.encode() + b"\0"
def boolean(b): return b"1" if b else b"0"
def arbitrary(b): return b"x" + struct.pack(">I", len(b)) + b
def timeval(sec=0, usec=0): return b"T" + struct.pack(">II", sec, usec)
def sample_spec(fmt, ch, rate): return b"a" + struct.pack(">BBI", fmt, ch, rate)
def channel_map(positions): return b"m" + bytes([len(positions)] + positions)
def cvolume(vols): return b"v" + bytes([len(vols)]) + b"".join(struct.pack(">I", v) for v in vols)


def proplist(d):
    out = b"P"
    for k, v in d.items():
        data = v.encode() + b"\0"
        out += string(k) + u32(len(data)) + arbitrary(data)
    return out + b"N"


class Reader:
    """Tagged-value reader for the tags the probe needs."""
    def __init__(self, b): self.b, self.i = b, 0
    def done(self): return self.i >= len(self.b)
    def take(self, n):
        v = self.b[self.i:self.i + n]
        if len(v) != n: raise ValueError("short tagged value")
        self.i += n
        return v
    def get(self):
        t = self.take(1)
        if t == b"L": return struct.unpack(">I", self.take(4))[0]
        if t == b"V": return struct.unpack(">I", self.take(4))[0]
        if t == b"B": return self.take(1)[0]
        if t == b"R": return struct.unpack(">Q", self.take(8))[0]
        if t == b"r": return struct.unpack(">q", self.take(8))[0]
        if t == b"U": return struct.unpack(">Q", self.take(8))[0]
        if t == b"T": return struct.unpack(">II", self.take(8))
        if t == b"1": return True
        if t == b"0": return False
        if t == b"N": return None
        if t == b"t":
            end = self.b.index(b"\0", self.i)
            v = self.b[self.i:end].decode(errors="replace")
            self.i = end + 1
            return v
        if t == b"a": return ("spec",) + struct.unpack(">BBI", self.take(6))
        if t == b"m":
            n = self.take(1)[0]
            return ("map", list(self.take(n)))
        if t == b"v":
            n = self.take(1)[0]
            return ("vol", list(struct.unpack(">%dI" % n, self.take(4 * n))))
        if t == b"x":
            n = struct.unpack(">I", self.take(4))[0]
            return self.take(n)
        if t == b"P":
            props = {}
            while True:
                key = self.get()
                if key is None: return props
                self.get()
                props[key] = self.get()
        raise ValueError("unknown tag %r at %d" % (t, self.i - 1))
    def rest(self):
        out = []
        while not self.done(): out.append(self.get())
        return out


class ServerError(Failure):
    def __init__(self, command, code):
        Failure.__init__(self, "server error %d for command %d" % (code, command))
        self.command, self.code = command, code


class Client:
    """One connection. Every read is bounded by the caller's timeout."""
    def __init__(self, path, timeout=5.0):
        self.s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        self.s.settimeout(timeout)
        self.s.connect(path)
        self.timeout = timeout
        self.buf = b""
        self.tag = 0
        self.log = []          # unsolicited messages: (command number, fields or raw bytes)
        self.credit = 0
        self.replies = {}

    def close(self):
        try: self.s.close()
        except OSError: pass

    def send_control(self, command, body):
        self.tag += 1
        payload = u32(command) + u32(self.tag) + body
        self.s.sendall(struct.pack(">5I", len(payload), CONTROL, 0, 0, 0) + payload)
        return self.tag

    def send_audio(self, channel, data):
        self.s.sendall(struct.pack(">5I", len(data), channel, 0, 0, 0) + data)

    def pump(self, timeout):
        """Read whatever arrives within the timeout and dispatch complete frames."""
        r, _, _ = select.select([self.s], [], [], max(0.0, timeout))
        if not r: return False
        chunk = self.s.recv(65536)
        if not chunk: raise Failure("the server closed the connection")
        self.buf += chunk
        while len(self.buf) >= 20:
            length, channel, _, _, _ = struct.unpack(">5I", self.buf[:20])
            if length > MAX_FRAME: raise Failure("server frame of %d bytes" % length)
            if len(self.buf) < 20 + length: break
            payload, self.buf = self.buf[20:20 + length], self.buf[20 + length:]
            if channel != CONTROL: continue
            rd = Reader(payload)
            command, tag = rd.get(), rd.get()
            if command in (REPLY, ERROR):
                self.replies[tag] = (command, payload[rd.i:])
            else:
                try: fields = rd.rest()
                except (ValueError, struct.error): fields = payload[rd.i:]
                if command == REQUEST and isinstance(fields, list) and len(fields) == 2:
                    self.credit += fields[1]
                self.log.append((command, fields))
        return True

    def call_raw(self, command, body, timeout=None):
        tag = self.send_control(command, body)
        deadline = time.monotonic() + (self.timeout if timeout is None else timeout)
        while tag not in self.replies:
            left = deadline - time.monotonic()
            if left <= 0: raise Failure("no reply to command %d" % command)
            self.pump(left)
        kind, raw = self.replies.pop(tag)
        if kind == ERROR:
            fields = Reader(raw).rest()
            raise ServerError(command, fields[0] if fields else -1)
        return raw

    def call(self, command, body, timeout=None):
        return Reader(self.call_raw(command, body, timeout)).rest()

    def hello(self, cookie, version=13, name="lgtk-probe"):
        reply = self.call(AUTH, u32(version) + arbitrary(cookie))
        self.server_word = reply[0]
        self.version = min(version, reply[0] & 0xFFFF)
        self.client_index = self.call(SET_CLIENT_NAME, proplist({"application.name": name}))
        return self.server_word

    def create(self, sink, rate, channels, tlength, corked=False, maxlength=NONE, name="probe"):
        """Create a signed 16-bit playback stream; returns (channel, index, missing, rest)."""
        v = self.version
        body = b""
        if v < 13: body += string(name)
        body += (sample_spec(S16LE, channels, rate)
                 + channel_map([0] if channels == 1 else [1, 2]) + u32(NONE) + string(sink)
                 + u32(maxlength) + boolean(corked)
                 + u32(tlength) + u32(NONE) + u32(NONE) + u32(0)
                 + cvolume([0x10000] * channels))
        if v >= 12: body += b"".join(boolean(False) for _ in range(7))
        if v >= 13: body += boolean(False) + boolean(False) + proplist({"media.name": name})
        if v >= 14: body += boolean(True) + boolean(False)
        if v >= 15: body += boolean(False) + boolean(False) + boolean(False)
        if v >= 17: body += boolean(False)
        if v >= 18: body += boolean(False)
        if v >= 21: body += b"B" + bytes([0])
        reply = self.call(CREATE_PLAYBACK, body)
        self.credit += reply[2]
        return reply[0], reply[1], reply[2], reply[3:]

    def latency(self, channel):
        l = self.call(GET_LATENCY, u32(channel) + timeval())
        return {"playing": l[2], "write": l[5], "read": l[6], "raw": l}

    def await_message(self, command, timeout):
        """Wait for an unsolicited message with this number; returns its fields or None."""
        seen = len(self.log)
        deadline = time.monotonic() + timeout
        while True:
            for cmd, fields in self.log[seen:]:
                if cmd == command: return fields
            seen = len(self.log)
            left = deadline - time.monotonic()
            if left <= 0: return None
            self.pump(left)


def name_of(command): return NAMES.get(command, str(command))


def read_cookie(a):
    """The cookie to send: the file named by --cookie or LGTK_PULSE_COOKIE, else zeros."""
    if a.zero_cookie or not a.cookie: return bytes(256)
    try:
        with open(a.cookie, "rb") as f: cookie = f.read(257)
    except OSError as e:
        raise Failure("cannot read the cookie %s: %s" % (a.cookie, e))
    if len(cookie) != 256: raise Failure("the cookie %s is not 256 bytes" % a.cookie)
    return cookie


def connect(a, name="lgtk-probe"):
    if not a.socket: raise Failure("no socket: give --socket or set LGTK_PULSE_SOCKET")
    try:
        c = Client(a.socket, a.reply_timeout)
    except OSError as e:
        raise Failure("cannot connect to %s: %s" % (a.socket, e))
    c.hello(read_cookie(a), a.version, name)
    return c


def sink_arg(name): return None if name in ("", "@default") else name


def pattern(frames, channels):
    """A pattern that cannot be confused with silence or with itself shifted."""
    return b"".join(struct.pack("<h", ((i * 7919 + 13) % 60001) - 30000)
                    for i in range(frames * channels))


def capture(fifo, sink, stop, ready, state):
    """Drain the pipe sink. Leading silence is counted, not kept."""
    try:
        fd = os.open(fifo, os.O_RDONLY | os.O_NONBLOCK)
    except OSError as e:
        state["error"] = "cannot open the FIFO %s: %s" % (fifo, e)
        ready.set()
        return
    ready.set()
    try:
        while not stop.is_set():
            r, _, _ = select.select([fd], [], [], 0.02)
            if not r: continue
            try:
                b = os.read(fd, 65536)
            except BlockingIOError:
                continue
            if not b:
                time.sleep(0.01)          # no writer yet
                continue
            if not sink and not any(b):
                state["lead"] += len(b)   # silence before the first sound
                continue
            sink.append(b)
            state["kept"] += len(b)
            if state["kept"] > state["limit"]:
                state["error"] = "captured more than %d bytes" % state["limit"]
                return
    finally:
        os.close(fd)


def cmd_play(a):
    rate = a.rate
    frame = 2 * a.channels
    frames = rate if a.frames is None else a.frames
    pcm = pattern(frames, a.channels)
    tlength = len(pcm) if a.tlength is None else a.tlength
    if a.pattern_out:
        with open(a.pattern_out, "wb") as f: f.write(pcm)

    got, stop, ready = [], threading.Event(), threading.Event()
    state = {"lead": 0, "kept": 0, "error": None, "limit": len(pcm) + (64 << 20)}
    th = None
    if a.fifo and a.fifo != "-":
        th = threading.Thread(target=capture, args=(a.fifo, got, stop, ready, state), daemon=True)
        th.start()
        if not ready.wait(5.0): raise Failure("the capture thread did not start")
        if state["error"]: raise Failure(state["error"])
    try:
        c = connect(a)
        t0 = time.monotonic()
        print("auth: server version word 0x%08x (protocol %d), speaking %d"
              % (c.server_word, c.server_word & 0xFFFF, c.version))
        channel, index, missing, rest = c.create(sink_arg(a.sink), rate, a.channels, tlength)
        print("stream: channel=%d index=%d missing=%d rest=%r" % (channel, index, missing, rest))

        sent = 0
        deadline = time.monotonic() + a.timeout
        while sent < len(pcm):
            if time.monotonic() > deadline: raise Failure("playback stalled at byte %d" % sent)
            if state["error"]: raise Failure(state["error"])
            if c.credit < frame:
                c.pump(0.2)
                continue
            n = min(c.credit, len(pcm) - sent, a.chunk)
            n -= n % frame
            c.send_audio(channel, pcm[sent:sent + n])
            sent += n
            c.credit -= n
            if a.chunk_delay: time.sleep(a.chunk_delay)
            while c.pump(0): pass
        print("latency reply:", c.latency(channel)["raw"])
        c.call(DRAIN, u32(channel), timeout=max(1.0, deadline - time.monotonic()))
        t1 = time.monotonic()
        c.call(DELETE_PLAYBACK, u32(channel))
        kinds = {}
        for k, _ in c.log: kinds[name_of(k)] = kinds.get(name_of(k), 0) + 1
        print("played %d bytes in %.3f s; unsolicited: %r" % (sent, t1 - t0, kinds))
        print("first REQUEST sizes:", [f[1] for k, f in c.log if k == REQUEST][:6])
        c.close()

        if th is None:
            print("OK: played (no capture)")
            return 0
        # The pattern is in the pipe once the drain is answered; give the reader time to
        # take it, and a little more to see what follows it.
        end = time.monotonic() + a.settle + 5.0
        need = None
        while time.monotonic() < end:
            if state["error"]: raise Failure(state["error"])
            if need is None and state["kept"] >= len(pcm): need = time.monotonic() + a.settle
            if need is not None and time.monotonic() >= need: break
            time.sleep(0.02)
    finally:
        stop.set()
        if th is not None: th.join(5.0)
    if th.is_alive(): raise Failure("the capture thread did not stop")
    if state["error"]: raise Failure(state["error"])
    data = b"".join(got)
    if a.capture_out:
        with open(a.capture_out, "wb") as f: f.write(data)
    at = data.find(pcm)
    print("captured %d bytes after %d bytes of leading silence; pattern at byte %d"
          % (len(data), state["lead"], at))
    if at < 0:
        raise Failure("exact pattern not found (its first 64 bytes are at %d)" % data.find(pcm[:64]))
    before, after = not any(data[:at]), not any(data[at + len(pcm):])
    if not (before and after) and not a.lenient:
        raise Failure("sound other than the pattern: silence before=%s after=%s" % (before, after))
    print("OK: byte-exact, %d bytes; silence before=%s after=%s" % (len(pcm), before, after))
    return 0


def cmd_ctl(a):
    """Cork, flush, latency indices and delete on a clocked sink (sound-plan section 3)."""
    c = connect(a, "lgtk-probe-ctl")
    bad = []
    def check(name, ok, detail):
        print("%-28s %s  %s" % (name, "ok  " if ok else "FAIL", detail))
        if not ok: bad.append(name)
    ch, _, missing, _ = c.create(sink_arg(a.sink), a.rate, 2, a.tlength, corked=True, name="ctl")
    check("created corked", missing > 0, "missing=%d" % missing)
    c.send_audio(ch, bytes(missing - missing % 4))
    time.sleep(0.2)
    i0 = c.latency(ch); time.sleep(0.2); i1 = c.latency(ch)
    check("corked: read index holds", i0["read"] == i1["read"] and not i1["playing"],
          "write=%d read=%d playing=%s" % (i1["write"], i1["read"], i1["playing"]))
    c.call(CORK, u32(ch) + boolean(False))
    # PulseAudio's null sink renders in blocks of up to 2 s while it has no stream, so the
    # first byte can be taken that much later; poll instead of sleeping a fixed time.
    t0 = time.monotonic()
    while True:
        time.sleep(0.05)
        while c.pump(0): pass
        i2 = c.latency(ch)
        if i2["read"] > i1["read"] or time.monotonic() - t0 > a.start_timeout: break
    check("uncorked: read index moves", i2["read"] > i1["read"],
          "read %d -> %d after %.2f s" % (i1["read"], i2["read"], time.monotonic() - t0))
    c.call(CORK, u32(ch) + boolean(True))
    i3 = c.latency(ch); time.sleep(0.2); i4 = c.latency(ch)
    check("re-corked: read index holds", i3["read"] == i4["read"], "read=%d" % i4["read"])
    c.call(FLUSH, u32(ch))
    i5 = c.latency(ch)
    check("flushed: write = read", i5["write"] == i5["read"],
          "write=%d read=%d" % (i5["write"], i5["read"]))
    c.call(DELETE_PLAYBACK, u32(ch))
    check("deleted", True, "channel %d" % ch)
    for name, command, body in (("latency", GET_LATENCY, u32(ch) + timeval()),
                                ("cork", CORK, u32(ch) + boolean(True)),
                                ("flush", FLUSH, u32(ch)),
                                ("drain", DRAIN, u32(ch)),
                                ("delete", DELETE_PLAYBACK, u32(ch))):
        try:
            c.call(command, body)
            check("closed stream: " + name, False, "still answered")
        except ServerError as e:
            check("closed stream: " + name, e.code == ERR_NOENTITY, "error %d" % e.code)
    print("unsolicited kinds: %s" % sorted({name_of(k) for k, _ in c.log}))
    c.close()
    if bad: raise Failure("control checks failed: " + ", ".join(bad))
    print("OK: control checks")
    return 0


def cmd_events(a):
    """Provoke the unsolicited stream messages and report the numbers the server used."""
    c = connect(a, "lgtk-probe-events")       # owns the stream
    k = connect(a, "lgtk-probe-events-ctl")   # provokes
    results = []
    def record(name, expected, fields, want):
        seen = fields is not None and (want is None or want(fields))
        results.append((name, expected, seen))
        print("%-10s number %-3d %s  fields=%r"
              % (name, expected, "observed" if seen else "NOT OBSERVED", fields))
    def since(mark):
        return [(cmd, f) for cmd, f in c.log[mark:] if cmd != REQUEST]

    ch, index, missing, _ = c.create(a.sink, a.rate, 2, 16384, corked=True, maxlength=32768,
                                     name="events")
    print("stream: channel=%d index=%d missing=%d" % (ch, index, missing))
    mark = len(c.log)
    for _ in range(4): c.send_audio(ch, bytes(32768))      # four times the buffer: overflow
    record("overflow", OVERFLOW, c.await_message(OVERFLOW, a.wait), lambda f: f[:1] == [ch])
    c.call(FLUSH, u32(ch))
    c.call(CORK, u32(ch) + boolean(False))

    for name, command, body, expected, want in (
            ("suspended", SUSPEND_SINK, u32(NONE) + string(a.sink) + boolean(True), SUSPENDED,
             lambda f: f[:2] == [ch, True]),
            ("resumed", SUSPEND_SINK, u32(NONE) + string(a.sink) + boolean(False), SUSPENDED,
             lambda f: f[:2] == [ch, False]),
            ("moved", MOVE_SINK_INPUT, u32(index) + u32(NONE) + string(a.other), MOVED,
             lambda f: f[0] == ch and a.other in f),
            ("killed", KILL_SINK_INPUT, u32(index), KILLED, lambda f: f[:1] == [ch])):
        try:
            k.call(command, body)
        except ServerError as e:
            print("%-10s the server refused command %d with error %d" % (name, command, e.code))
        record(name, expected, c.await_message(expected, a.wait), want)
    try:
        c.latency(ch)
        gone = False
    except ServerError as e:
        gone = e.code == ERR_NOENTITY
    print("after killed: the stream is %s" % ("gone (error 5)" if gone else "STILL THERE"))
    print("all unsolicited messages on the stream's connection: %r"
          % sorted({cmd for cmd, _ in since(mark)}))
    c.close(); k.close()
    expect = [n for n in a.expect.split(",") if n]
    unknown = [n for n in expect if n not in [name for name, _, _ in results]]
    if unknown: raise Failure("--expect names no step: " + ", ".join(unknown))
    missing_names = [name for name, _, seen in results if not seen and name in expect]
    if missing_names or not gone:
        raise Failure("not observed: " + ", ".join(missing_names + ([] if gone else ["stream gone"])))
    print("OK: observed %s"
          % ", ".join("%s=%d" % (name, number) for name, number, seen in results if seen))
    return 0


def cmd_wait(a):
    """Wait until the server authenticates the probe and knows the sink."""
    deadline = time.monotonic() + a.timeout
    last = "no attempt"
    while True:
        c = None
        try:
            c = connect(a, "lgtk-probe-wait")
            if a.sink: c.call_raw(GET_SINK_INFO, u32(NONE) + string(a.sink))
            print("OK: server ready (protocol %d)%s"
                  % (c.server_word & 0xFFFF, ", sink %s" % a.sink if a.sink else ""))
            return 0
        except Failure as e:
            last = str(e)
        finally:
            if c is not None: c.close()
        if time.monotonic() >= deadline: raise Failure("server not ready: " + last)
        time.sleep(0.05)


def default_sink(c):
    info = c.call(GET_SERVER_INFO, b"")
    return info[5]


def cmd_default_sink(a):
    """Make a sink the default and wait until the server reports it."""
    deadline = time.monotonic() + a.timeout
    c = connect(a, "lgtk-probe-default")
    last = "no attempt"
    while True:
        try:
            if default_sink(c) == a.name:
                print("OK: default sink %s" % a.name)
                return 0
            c.call_raw(SET_DEFAULT_SINK, string(a.name))
            last = "the server still reports %r" % default_sink(c)
        except ServerError as e:
            last = str(e)
        if time.monotonic() >= deadline: raise Failure("default sink not set: " + last)
        time.sleep(0.1)


def cmd_auth_race(a):
    """Count AUTH outcomes over many fresh connections (zero cookie or the real one)."""
    cookie = read_cookie(a)
    ok = denied = other = 0
    for _ in range(a.attempts):
        c = None
        try:
            c = Client(a.socket, a.reply_timeout)
            c.call(AUTH, u32(a.version) + arbitrary(cookie))
            ok += 1
        except ServerError:
            denied += 1
        except (Failure, OSError):
            other += 1
        finally:
            if c is not None: c.close()
    print("cookie=%s attempts=%d ok=%d denied=%d other=%d"
          % ("zero" if not any(cookie) else "real", a.attempts, ok, denied, other))
    if a.expect_all and ok != a.attempts: raise Failure("%d of %d attempts failed" % (a.attempts - ok, a.attempts))
    return 0


def main():
    env = os.environ.get
    common = argparse.ArgumentParser(add_help=False)
    common.add_argument("--socket", default=env("LGTK_PULSE_SOCKET"),
                        help="the server's Unix socket (default: $LGTK_PULSE_SOCKET)")
    common.add_argument("--cookie", default=env("LGTK_PULSE_COOKIE"),
                        help="cookie file of exactly 256 bytes (default: $LGTK_PULSE_COOKIE; "
                             "zeros when neither is given)")
    common.add_argument("--zero-cookie", action="store_true", help="send 256 zero bytes")
    common.add_argument("--version", type=int, default=13, help="protocol version to ask for")
    common.add_argument("--reply-timeout", type=float, default=5.0,
                        help="seconds to wait for one reply (default 5)")
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="command", metavar="COMMAND")

    p = sub.add_parser("play", parents=[common], help="play a pattern; compare the capture",
                       description="Play a known pattern and, with a FIFO, require the pipe "
                       "sink to have rendered exactly those bytes. The default target length "
                       "is the whole clip, so the server starts only when everything is queued.")
    p.add_argument("--fifo", default=env("LGTK_PULSE_FIFO", "-"),
                   help="the pipe sink's FIFO, or - for no capture (default: $LGTK_PULSE_FIFO)")
    p.add_argument("--sink", default="cap", help="sink name; @default for the default sink")
    p.add_argument("--rate", type=int, default=int(env("LGTK_PULSE_RATE", "44100")),
                   help="sample rate; must equal the sink's (default: $LGTK_PULSE_RATE or 44100)")
    p.add_argument("--channels", type=int, default=1, choices=(1, 2))
    p.add_argument("--frames", type=int, help="clip length (default: one second)")
    p.add_argument("--tlength", type=int, help="target length in bytes (default: the clip)")
    p.add_argument("--chunk", type=int, default=4096, help="largest write (default 4096)")
    p.add_argument("--chunk-delay", type=float, default=0.0, help="seconds between writes")
    p.add_argument("--timeout", type=float, default=30.0, help="deadline for playback")
    p.add_argument("--settle", type=float, default=0.3,
                   help="seconds of capture after the pattern (default 0.3)")
    p.add_argument("--lenient", action="store_true",
                   help="accept sound other than the pattern around it")
    p.add_argument("--pattern-out", help="write the pattern to this file")
    p.add_argument("--capture-out", help="write the capture to this file")
    p.set_defaults(run=cmd_play)

    p = sub.add_parser("ctl", parents=[common], help="cork, flush, latency, delete",
                       description=cmd_ctl.__doc__)
    p.add_argument("--sink", default="null", help="a clocked sink (default: null)")
    p.add_argument("--rate", type=int, default=48000)
    p.add_argument("--tlength", type=int, default=19200)
    p.add_argument("--start-timeout", type=float, default=4.0,
                   help="seconds to wait for playback to start after the uncork (default 4)")
    p.set_defaults(run=cmd_ctl)

    p = sub.add_parser("events", parents=[common], help="provoke overflow, suspended, moved, killed",
                       description=cmd_events.__doc__)
    p.add_argument("--sink", default="null", help="the stream's sink (default: null)")
    p.add_argument("--other", default="cap", help="the sink to move it to (default: cap)")
    p.add_argument("--rate", type=int, default=48000)
    p.add_argument("--wait", type=float, default=3.0, help="seconds to wait for each message")
    p.add_argument("--expect", default="overflow,suspended,resumed,moved,killed",
                   help="the steps that must be observed (default: all five; pipewire-pulse "
                        "1.4.2 sends only overflow and moved)")
    p.set_defaults(run=cmd_events)

    p = sub.add_parser("wait", parents=[common], help="wait for the server",
                       description=cmd_wait.__doc__)
    p.add_argument("--sink", default="", help="also require this sink")
    p.add_argument("--timeout", type=float, default=10.0)
    p.set_defaults(run=cmd_wait)

    p = sub.add_parser("default-sink", parents=[common], help="set the default sink",
                       description=cmd_default_sink.__doc__)
    p.add_argument("name")
    p.add_argument("--timeout", type=float, default=10.0)
    p.set_defaults(run=cmd_default_sink)

    p = sub.add_parser("auth-race", parents=[common], help="count authentication outcomes",
                       description=cmd_auth_race.__doc__)
    p.add_argument("attempts", type=int)
    p.add_argument("--expect-all", action="store_true", help="fail unless every attempt succeeds")
    p.set_defaults(run=cmd_auth_race)

    a = ap.parse_args()
    if not a.command:
        ap.print_usage(sys.stderr)
        return 2
    try:
        return a.run(a)
    except Failure as e:
        print("FAIL: %s" % e)
    except (OSError, ValueError, struct.error, IndexError) as e:
        print("FAIL: %s: %s" % (type(e).__name__, e))
    return 1


if __name__ == "__main__":
    sys.exit(main())
