"""Adversarial peer: a fake sound server for tests (docs/sound-plan.md sections 7 and 9).

It listens on a Unix socket and speaks the server side of the PulseAudio native protocol,
version 13, far enough to take a client through auth, set client name, create playback
stream, credit, writes, cork, flush, drain, latency and delete. A named scenario chooses
how it misbehaves. Standard library only; run it with `python3 -I`. It shares no code with
the toolkit and none with scripts/pulse-probe.py, and nothing here is copied from
PulseAudio or PipeWire: message numbers and field orders are facts of the protocol.

  pulse-peer.py SOCKET --scenario NAME [--variant K] [--seed N] [--connections N]
                [--timeout S] [--accept-timeout S] [--record DIR] [--after BYTES]
                [--deny N] [--dribble-delay S] [--reply-delay S]
  pulse-peer.py --list
  pulse-peer.py --self-test [-v]

Output, one JSON object per line on standard output: first {"ready": true, ...} once the
socket listens, then one summary per connection: what the peer received (commands in
order, PCM bytes, cookie length, version), what it sent (replies, errors, credit, what it
injected), each stream with the SHA-256 of its PCM (and the file, with --record), the
rules the client broke ("violations": writing beyond the credit, part of a frame, more
than 64 KiB in one frame, a command outside the closed set, a cookie that is not 256
bytes, ...), and how the client left ("left": eof, eof-in-frame, reset, timeout,
peer-closed, protocol-error).

Connections are served one after another. A scenario with several variants uses variant
(connection number mod count) unless --variant fixes it; --seed makes the junk bytes and
the cut positions reproducible. Every wait has a deadline: --timeout bounds a connection
(default 10 s), --accept-timeout the wait for a client (default 30 s).

Exit status: 0 served the connections; 1 no client came in time, or the self-test failed;
2 usage.

Message numbers used here. Observed on PulseAudio 17.0 and pipewire-pulse 1.4.2: 0 error,
2 reply, 3 create playback stream, 4 delete, 8 auth, 9 set client name, 12 drain,
14 latency, 41 cork, 42 flush, 61 request, 62 overflow, 63 underflow, 78 moved,
86 started. Observed on PulseAudio 17.0 only: 64 killed, 76 suspended
(`pulse-probe.py events`). Error 5 (no such entity) was observed; errors 1 (access),
7 (protocol) and 19 (not supported) are from memory.
"""
import argparse
import hashlib
import json
import os
import random
import select
import signal
import socket
import struct
import subprocess
import sys
import tempfile
import threading
import time

CONTROL = 0xFFFFFFFF
NONE = 0xFFFFFFFF
ERROR, REPLY = 0, 2
CREATE, DELETE, AUTH, SET_NAME = 3, 4, 8, 9
DRAIN, LATENCY, CORK, FLUSH = 12, 14, 41, 42
REQUEST, OVERFLOW, UNDERFLOW, KILLED, SUSPENDED, MOVED, STARTED = 61, 62, 63, 64, 76, 78, 86
ERR_ACCESS, ERR_NOENTITY, ERR_PROTOCOL, ERR_NOTSUPPORTED = 1, 5, 7, 19
SERVER_VERSION = 35          # what both real servers report
MAX_PCM = 65536              # a client frame carries at most 64 KiB (sound-plan section 7)
MAX_CLIENT_FRAME = 1 << 20   # the peer stops reading a client that announces more
# Bytes per sample by format number. 3 (signed 16-bit little-endian) was observed; the
# others are from memory.
SAMPLE_BYTES = {0: 1, 1: 1, 2: 1, 3: 2, 4: 2, 5: 4, 6: 4, 7: 4, 8: 4, 9: 3, 10: 3, 11: 4, 12: 4}

SCENARIOS = {
    "honest": (1, "a correct minimal server; records the PCM of each stream"),
    "malformed-frame": (6, "after the creation reply, one malformed control packet: 0 unknown "
                           "tag, 1 truncated value, 2 empty packet, 3 wrong type, "
                           "4 unterminated string, 5 value longer than the packet"),
    "bad-reply": (3, "the creation reply is malformed: 0 no fields, 1 wrong type, 2 truncated"),
    "oversized-length": (3, "after the creation reply, a descriptor that announces 0: 1 MiB "
                            "(and sends it), 1: more than 2^31 bytes, 2: 2^32-1 bytes"),
    "unknown-tag": (1, "replies and errors to tags never sent, and a second reply to an "
                       "answered tag, before every real reply"),
    "unknown-command": (1, "unsolicited commands the client does not know, before every reply"),
    "zero-credit": (1, "the creation reply grants nothing, and so do the two requests "
                       "(of 0 bytes) that follow it"),
    "huge-credit": (1, "requests of 2^32-1 bytes, twice, and one for an unknown channel"),
    "kill-stream": (1, "sends killed once --after bytes of PCM have arrived (default: the "
                       "first write); the stream is then gone"),
    "events": (1, "after the creation reply: started, underflow, overflow, suspended, "
                  "resumed and moved for the stream"),
    "stray-memblock": (1, "sends audio frames to the client, on its channel and on another"),
    "eof-in-frame": (2, "closes inside the creation reply: 0 inside the descriptor, "
                        "1 inside the payload"),
    "hangup": (1, "closes between frames once --after bytes of PCM have arrived"),
    "dribble": (1, "correct bytes, one byte per write, --dribble-delay apart"),
    "auth-denied": (1, "error reply to auth, for the first --deny connections (default all)"),
    "stall": (1, "accepts and never replies"),
}


def u32(v): return b"L" + struct.pack(">I", v & 0xFFFFFFFF)
def u64(v): return b"R" + struct.pack(">Q", v)
def s64(v): return b"r" + struct.pack(">q", v)
def usec(v): return b"U" + struct.pack(">Q", v)
def boolean(b): return b"1" if b else b"0"
def string(s): return b"N" if s is None else b"t" + s.encode() + b"\0"
def arbitrary(b): return b"x" + struct.pack(">I", len(b)) + b
def timeval(sec, us): return b"T" + struct.pack(">II", sec & 0xFFFFFFFF, us)
def sample_spec(fmt, ch, rate): return b"a" + struct.pack(">BBI", fmt, ch, rate)
def channel_map(positions): return b"m" + bytes([len(positions)]) + bytes(positions)
def cvolume(vols): return b"v" + bytes([len(vols)]) + b"".join(struct.pack(">I", v) for v in vols)
def descriptor(length, channel, hi=0, lo=0, flags=0): return struct.pack(">5I", length, channel, hi, lo, flags)


def proplist(d):
    out = b"P"
    for k, v in d.items():
        data = v.encode() + b"\0"
        out += string(k) + u32(len(data)) + arbitrary(data)
    return out + b"N"


class Malformed(Exception):
    """A tagged value that does not parse."""


class Reader:
    """Strict reader of tagged values."""
    def __init__(self, b): self.b, self.i = b, 0
    def done(self): return self.i >= len(self.b)
    def take(self, n):
        v = self.b[self.i:self.i + n]
        if len(v) != n: raise Malformed("truncated at byte %d" % self.i)
        self.i += n
        return v
    def expect(self, tag):
        t = self.take(1)
        if t != tag: raise Malformed("tag %r where %r was expected at byte %d" % (t, tag, self.i - 1))
    def u32(self):
        self.expect(b"L")
        return struct.unpack(">I", self.take(4))[0]
    def boolean(self):
        t = self.take(1)
        if t not in (b"0", b"1"): raise Malformed("tag %r where a boolean was expected" % t)
        return t == b"1"
    def string(self):
        t = self.take(1)
        if t == b"N": return None
        if t != b"t": raise Malformed("tag %r where a string was expected" % t)
        end = self.b.find(b"\0", self.i)
        if end < 0: raise Malformed("string without an end")
        v = self.b[self.i:end].decode(errors="replace")
        self.i = end + 1
        return v
    def arbitrary(self):
        self.expect(b"x")
        return self.take(struct.unpack(">I", self.take(4))[0])
    def spec(self):
        self.expect(b"a")
        return struct.unpack(">BBI", self.take(6))
    def cmap(self):
        self.expect(b"m")
        return list(self.take(self.take(1)[0]))
    def cvol(self):
        self.expect(b"v")
        n = self.take(1)[0]
        return list(struct.unpack(">%dI" % n, self.take(4 * n)))
    def timeval(self):
        self.expect(b"T")
        return struct.unpack(">II", self.take(8))
    def proplist(self):
        self.expect(b"P")
        props = {}
        while True:
            key = self.string()
            if key is None: return props
            n = self.u32()
            data = self.arbitrary()
            if len(data) != n: raise Malformed("property length mismatch")
            props[key] = data
    def any(self):
        """One value of any known tag (for the self-test client)."""
        t = self.b[self.i:self.i + 1]
        if t == b"L": return self.u32()
        if t in (b"0", b"1"): return self.boolean()
        if t in (b"t", b"N"): return self.string()
        if t == b"x": return self.arbitrary()
        if t == b"a": return self.spec()
        if t == b"m": return self.cmap()
        if t == b"v": return self.cvol()
        if t == b"T": return self.timeval()
        if t == b"P": return self.proplist()
        if t in (b"R", b"U"):
            self.take(1)
            return struct.unpack(">Q", self.take(8))[0]
        if t == b"r":
            self.take(1)
            return struct.unpack(">q", self.take(8))[0]
        raise Malformed("unknown tag %r at byte %d" % (t, self.i))
    def rest(self):
        out = []
        while not self.done(): out.append(self.any())
        return out


class Left(Exception):
    """The connection is over; `how` goes into the summary."""
    def __init__(self, how):
        Exception.__init__(self, how)
        self.how = how


class Stream:
    def __init__(self, channel, index, spec, tlength, corked, path):
        self.channel, self.index, self.spec = channel, index, spec
        self.frame = max(1, SAMPLE_BYTES.get(spec[0], 1) * spec[1])
        self.tlength, self.corked = tlength, corked
        self.minreq = max(self.frame, (tlength // 4) - (tlength // 4) % self.frame)
        self.credit = tlength
        self.frozen = False       # zero-credit: never grant
        self.pending = 0          # consumed, not yet granted back
        self.write = self.read = 0
        self.started = False
        self.state = "open"
        self.sha = hashlib.sha256()
        self.path = path
        self.file = open(path, "wb") if path else None

    def close(self, state):
        self.state = state
        if self.file:
            self.file.close()
            self.file = None


class Session:
    """One client connection served according to the scenario."""
    def __init__(self, sock, index, o):
        self.sock, self.index, self.o = sock, index, o
        self.sc = o.scenario
        count = SCENARIOS[self.sc][0]
        self.variant = (index if o.variant is None else o.variant) % count
        self.rng = random.Random("%d/%d" % (o.seed, index))
        self.deadline = time.monotonic() + o.timeout
        self.authed = False
        self.streams, self.dead, self.all_streams = {}, {}, []
        self.tags, self.last_tag = set(), 0
        self.left = None
        self.commands, self.violations, self.injected, self.unsolicited = [], [], [], []
        self.recv_bytes = self.sent_bytes = self.pcm_bytes = self.pcm_frames = 0
        self.after_kill_pcm = 0
        self.replies = self.errors = self.requests = self.credit_granted = 0
        self.cookie_len = self.cookie_zero = self.version = self.client_name = None
        self.denied = self.sc == "auth-denied" and (o.deny is None or index < o.deny)
        self.injecting = False

    # ---- transport -------------------------------------------------------------------

    def violation(self, text):
        if len(self.violations) < 50: self.violations.append(text)

    def recv_exact(self, n, boundary):
        buf = b""
        while len(buf) < n:
            left = self.deadline - time.monotonic()
            if left <= 0: raise Left("timeout")
            r, _, _ = select.select([self.sock], [], [], left)
            if not r: raise Left("timeout")
            try:
                chunk = self.sock.recv(n - len(buf))
            except (ConnectionResetError, BrokenPipeError):
                raise Left("reset")
            if not chunk: raise Left("eof" if boundary and not buf else "eof-in-frame")
            buf += chunk
            self.recv_bytes += len(chunk)
        return buf

    def read_frame(self):
        head = self.recv_exact(20, True)
        length, channel, hi, lo, flags = struct.unpack(">5I", head)
        if length > MAX_CLIENT_FRAME:
            self.violation("frame-over-1MiB:%d" % length)
            raise Left("protocol-error")
        return channel, (hi, lo, flags), self.recv_exact(length, False)

    def out(self, data):
        """Send bytes; whole, or one at a time in the dribble scenario."""
        pieces = [data] if self.sc != "dribble" else [data[i:i + 1] for i in range(len(data))]
        for piece in pieces:
            left = self.deadline - time.monotonic()
            if left <= 0: raise Left("timeout")
            self.sock.settimeout(left)
            try:
                self.sock.sendall(piece)
            except socket.timeout:
                raise Left("timeout")
            except (BrokenPipeError, ConnectionResetError):
                raise Left("reset")
            self.sent_bytes += len(piece)
            if self.sc == "dribble" and self.o.dribble_delay: time.sleep(self.o.dribble_delay)

    def control(self, command, tag, body=b""):
        payload = u32(command) + u32(tag) + body
        self.out(descriptor(len(payload), CONTROL) + payload)

    def before_reply(self):
        """Noise that goes out in front of every real reply."""
        if self.injecting: return
        self.injecting = True
        try:
            if self.sc == "unknown-tag" and self.authed:
                self.control(REPLY, self.last_tag + 1000 + self.rng.randrange(1000), u32(7))
                self.control(ERROR, 0xFFFFFFFE, u32(ERR_NOENTITY))
                answered = sorted(self.tags - {self.last_tag})
                if answered: self.control(REPLY, answered[-1], u32(0) + u32(0) + u32(123456))
                self.note("unknown-tag")
            if self.sc == "unknown-command" and self.authed:
                self.control(66, NONE, u32(self.rng.randrange(256)) + u32(self.rng.randrange(64)))
                self.control(91, NONE, u32(0) + string("x-lgtk-event") + proplist({"k": "v"}))
                self.control(250, NONE)
                self.control(0xFFFF0000, 5, string(None) + boolean(True) + u64(1) + s64(-1))
                self.note("unknown-command")
        finally:
            self.injecting = False

    def note(self, what):
        if what not in self.injected: self.injected.append(what)

    def reply(self, tag, body=b""):
        if self.o.reply_delay: time.sleep(self.o.reply_delay)
        self.before_reply()
        self.control(REPLY, tag, body)
        self.replies += 1

    def error(self, tag, code):
        if self.o.reply_delay: time.sleep(self.o.reply_delay)
        self.before_reply()
        self.control(ERROR, tag, u32(code))
        self.errors += 1

    def event(self, command, body):
        self.control(command, NONE, body)
        self.unsolicited.append(command)

    def grant(self, st, n):
        self.event(REQUEST, u32(st.channel) + u32(n))
        self.unsolicited.pop()
        self.requests += 1
        self.credit_granted += n

    # ---- the honest server -----------------------------------------------------------

    def run(self):
        try:
            if self.sc == "stall":
                while True: self.read_frame_counting()
            while True:
                channel, words, payload = self.read_frame()
                if channel == CONTROL: self.on_control(payload)
                else: self.on_pcm(channel, words, payload)
        except Left as e:
            self.left = e.how
        finally:
            try: self.sock.close()
            except OSError: pass
            for st in self.all_streams: st.close(st.state)
        return self.summary()

    def read_frame_counting(self):
        channel, _, payload = self.read_frame()
        if channel != CONTROL:
            self.pcm_bytes += len(payload)
            return
        rd = Reader(payload)
        try:
            self.commands.append(rd.u32())
            rd.u32()
            if self.commands[-1] == AUTH: self.see_auth(rd)
        except Malformed:
            pass

    def see_auth(self, rd):
        word = rd.u32()
        cookie = rd.arbitrary()
        self.version = word & 0xFFFF
        self.cookie_len, self.cookie_zero = len(cookie), not any(cookie)
        if word >> 16: self.violation("shared-memory-bits:0x%08x" % word)
        if self.version != 13: self.violation("version-not-13:%d" % self.version)
        if len(cookie) != 256: self.violation("cookie-length:%d" % len(cookie))

    def on_control(self, payload):
        rd = Reader(payload)
        try:
            command, tag = rd.u32(), rd.u32()
        except Malformed as e:
            self.violation("malformed-request:%s" % e)
            raise Left("protocol-error")
        if len(self.commands) < 500: self.commands.append(command)
        if tag in self.tags: self.violation("duplicate-tag:%d" % tag)
        self.tags.add(tag)
        self.last_tag = tag
        handler = {AUTH: self.h_auth, SET_NAME: self.h_name, CREATE: self.h_create,
                   DELETE: self.h_delete, DRAIN: self.h_drain, LATENCY: self.h_latency,
                   CORK: self.h_cork, FLUSH: self.h_flush}.get(command)
        try:
            if handler is None:
                self.violation("outside-closed-set:%d" % command)
                return self.error(tag, ERR_NOTSUPPORTED)
            if command != AUTH and not self.authed:
                if not self.denied: self.violation("before-auth:%d" % command)
                return self.error(tag, ERR_ACCESS)
            handler(tag, rd)
            if not rd.done(): self.violation("trailing-bytes:%d" % command)
        except Malformed as e:
            self.violation("malformed-request:%d:%s" % (command, e))
            self.error(tag, ERR_PROTOCOL)
            raise Left("protocol-error")

    def h_auth(self, tag, rd):
        if self.authed: self.violation("second-auth")
        self.see_auth(rd)
        if self.denied:
            self.note("auth-denied")
            return self.error(tag, ERR_ACCESS)
        self.authed = True
        self.reply(tag, u32(SERVER_VERSION))

    def h_name(self, tag, rd):
        props = rd.proplist()
        name = props.get("application.name")
        self.client_name = name.rstrip(b"\0").decode(errors="replace") if name else None
        if name is None: self.violation("no-application-name")
        self.reply(tag, u32(self.index))

    def h_create(self, tag, rd):
        spec, cmap = rd.spec(), rd.cmap()
        rd.u32()                                   # sink index
        sink = rd.string()
        maxlength, corked = rd.u32(), rd.boolean()
        tlength, prebuf, minreq, _sync = rd.u32(), rd.u32(), rd.u32(), rd.u32()
        volume = rd.cvol()
        for _ in range(7): rd.boolean()            # the seven flags of version 12
        rd.boolean(); rd.boolean()                 # muted, adjust latency
        props = rd.proplist()
        if spec[1] == 0 or spec[2] == 0: self.violation("bad-sample-spec:%r" % (spec,))
        if len(cmap) != spec[1]: self.violation("channel-map-length:%d" % len(cmap))
        if any(v != 0x10000 for v in volume): self.violation("volume-not-unity:%r" % volume)
        if "media.name" not in props: self.violation("no-media-name")
        frame = max(1, SAMPLE_BYTES.get(spec[0], 1) * spec[1])
        if tlength in (0, NONE) or tlength > (4 << 20): tlength = 16384
        tlength = max(frame, tlength - tlength % frame)
        channel = len(self.all_streams)
        path = None
        if self.o.record:
            path = os.path.join(self.o.record, "conn%d-ch%d.pcm" % (self.index, channel))
        st = Stream(channel, 100 + channel, spec, tlength, corked, path)
        self.streams[channel] = st
        self.all_streams.append(st)
        if self.sc == "zero-credit":
            st.credit, st.frozen = 0, True
            self.note("zero-credit")
        body = (u32(channel) + u32(st.index) + u32(st.credit)
                + u32(4 << 20) + u32(tlength) + u32(tlength - st.minreq) + u32(st.minreq)
                + sample_spec(*spec) + channel_map(cmap) + u32(0) + string(sink or "peer")
                + boolean(False) + usec(0))
        if self.sc == "bad-reply":
            bad = [b"", u32(channel) + string("oops") + u32(st.credit), body[:12]][self.variant]
            self.note("bad-reply:%d" % self.variant)
            self.control(REPLY, tag, bad)
            return
        if self.sc == "eof-in-frame":
            payload = u32(REPLY) + u32(tag) + body
            whole = descriptor(len(payload), CONTROL) + payload
            cut = self.rng.randrange(1, 20) if self.variant == 0 else self.rng.randrange(21, len(whole))
            self.note("eof-in-%s:%d" % ("descriptor" if self.variant == 0 else "payload", cut))
            self.out(whole[:cut])
            raise Left("peer-closed")
        self.reply(tag, body)
        self.after_create(st)

    def after_create(self, st):
        ch = st.channel
        junk = bytes(self.rng.randrange(256) for _ in range(64))
        if self.sc == "malformed-frame":
            packets = [b"Z" + junk[:4] + u32(NONE),
                       u32(REQUEST) + b"L\xff\xff",
                       b"",
                       u32(REQUEST) + u32(NONE) + string("channel") + u32(4096),
                       u32(MOVED) + u32(NONE) + u32(ch) + u32(0) + b"tno-end",
                       u32(MOVED) + u32(NONE) + u32(ch) + u32(0) + b"x"
                       + struct.pack(">I", 0xFFFFFFF0) + junk[:8]]
            packet = packets[self.variant]
            self.note("malformed-frame:%d" % self.variant)
            self.out(descriptor(len(packet), CONTROL) + packet)
        elif self.sc == "oversized-length":
            length = [1 << 20, 0x80000010, 0xFFFFFFFF][self.variant]
            self.note("oversized-length:%d" % length)
            if self.variant == 0:
                self.out(descriptor(length, CONTROL) + u32(250) + u32(NONE) + bytes(length - 10))
            else:
                self.out(descriptor(length, CONTROL) + junk)
        elif self.sc == "zero-credit":
            self.grant(st, 0)
            self.grant(st, 0)
        elif self.sc == "huge-credit":
            self.event(REQUEST, u32(ch) + u32(0xFFFFFFFF))
            self.event(REQUEST, u32(ch) + u32(0xFFFFFFFF))
            self.event(REQUEST, u32(ch + 7) + u32(4096))
            st.credit = 1 << 40
            self.note("huge-credit")
        elif self.sc == "events":
            self.event(STARTED, u32(ch))
            self.event(UNDERFLOW, u32(ch))
            self.event(OVERFLOW, u32(ch))
            self.event(SUSPENDED, u32(ch) + boolean(True))
            self.event(SUSPENDED, u32(ch) + boolean(False))
            self.event(MOVED, u32(ch) + u32(1) + string("elsewhere") + boolean(False)
                       + u32(4 << 20) + u32(st.tlength) + u32(st.tlength - st.minreq)
                       + u32(st.minreq) + usec(0))
            self.note("events")
        elif self.sc == "stray-memblock":
            self.out(descriptor(4096, ch) + bytes(self.rng.randrange(256) for _ in range(4096)))
            self.out(descriptor(64, 0x7FFFFFFF) + junk)
            self.out(descriptor(64, ch, 1, 2, 3) + junk)
            self.note("stray-memblock")

    def lookup(self, tag, rd):
        channel = rd.u32()
        st = self.streams.get(channel)
        if st is None: self.error(tag, ERR_NOENTITY)
        return st

    def h_delete(self, tag, rd):
        st = self.lookup(tag, rd)
        if st is None: return
        del self.streams[st.channel]
        self.dead[st.channel] = "deleted"
        st.close("deleted")
        self.reply(tag)

    def h_drain(self, tag, rd):
        if self.lookup(tag, rd) is not None: self.reply(tag)

    def h_cork(self, tag, rd):
        st = self.lookup(tag, rd)
        corked = rd.boolean()
        if st is None: return
        st.corked = corked
        self.reply(tag)
        self.consume(st)

    def h_flush(self, tag, rd):
        st = self.lookup(tag, rd)
        if st is None: return
        st.pending += st.write - st.read
        st.read = st.write
        self.reply(tag)
        self.settle(st)

    def h_latency(self, tag, rd):
        st = self.lookup(tag, rd)
        sent = rd.timeval()
        if st is None: return
        now = time.time()
        self.reply(tag, usec(0) + usec(0) + boolean(st.started and not st.corked)
                   + timeval(*sent) + timeval(int(now), int(now % 1 * 1e6))
                   + s64(st.write) + s64(st.read) + u64(0) + u64(0))

    def consume(self, st):
        """The honest server plays at once: what is queued is taken and granted back."""
        if st.corked or st.state != "open": return
        if st.write > st.read:
            if not st.started:
                st.started = True
                self.event(STARTED, u32(st.channel))
            st.pending += st.write - st.read
            st.read = st.write
        self.settle(st)

    def settle(self, st):
        if st.frozen or st.pending < st.minreq: return
        n, st.pending = st.pending, 0
        st.credit += n
        self.grant(st, n)

    def on_pcm(self, channel, words, data):
        self.pcm_bytes += len(data)
        self.pcm_frames += 1
        if len(data) > MAX_PCM: self.violation("pcm-over-64KiB:%d" % len(data))
        st = self.streams.get(channel)
        if st is None:
            if self.dead.get(channel) == "killed": self.after_kill_pcm += len(data)
            elif channel in self.dead: self.violation("pcm-after-delete:%d" % channel)
            else: self.violation("pcm-unknown-channel:%d" % channel)
            return
        if words != (0, 0, 0): self.violation("pcm-offset-or-flags:%r" % (words,))
        if len(data) % st.frame: self.violation("partial-frame:%d" % len(data))
        if len(data) > st.credit:
            self.violation("beyond-credit:%d>%d" % (len(data), st.credit))
        st.credit = max(0, st.credit - len(data))
        st.write += len(data)
        st.sha.update(data)
        if st.file: st.file.write(data)
        if self.sc == "kill-stream" and st.write >= self.o.after:
            self.note("kill-stream:%d" % st.write)
            del self.streams[channel]
            self.dead[channel] = "killed"
            st.close("killed")
            self.event(KILLED, u32(channel))
            return
        if self.sc == "hangup" and st.write >= self.o.after:
            self.note("hangup:%d" % st.write)
            raise Left("peer-closed")
        self.consume(st)

    def summary(self):
        return {
            "peer": "pulse-peer", "connection": self.index, "scenario": self.sc,
            "variant": self.variant, "seed": self.o.seed,
            "received": {"bytes": self.recv_bytes, "commands": self.commands,
                         "version": self.version, "cookie_len": self.cookie_len,
                         "cookie_zero": self.cookie_zero, "client_name": self.client_name,
                         "pcm_bytes": self.pcm_bytes, "pcm_frames": self.pcm_frames,
                         "pcm_after_kill": self.after_kill_pcm},
            "sent": {"bytes": self.sent_bytes, "replies": self.replies, "errors": self.errors,
                     "requests": self.requests, "credit": self.credit_granted,
                     "unsolicited": self.unsolicited, "injected": self.injected},
            "streams": [{"channel": st.channel, "format": st.spec[0], "channels": st.spec[1],
                         "rate": st.spec[2], "tlength": st.tlength, "pcm_bytes": st.write,
                         "sha256": st.sha.hexdigest(), "file": st.path, "state": st.state}
                        for st in self.all_streams],
            "violations": self.violations,
            "left": self.left,
        }


def listen(path):
    srv = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    srv.bind(path)
    srv.listen(8)
    return srv


def serve(srv, o, emit):
    """Serve o.connections connections one after another; returns False on an accept timeout."""
    n = 0
    while o.connections == 0 or n < o.connections:
        srv.settimeout(o.accept_timeout)
        try:
            conn, _ = srv.accept()
        except socket.timeout:
            return False
        emit(Session(conn, n, o).run())
        n += 1
    return True


# ---- the self-test -------------------------------------------------------------------


class TFail(Exception):
    """The self-test client stopped; `kind` names why."""
    def __init__(self, kind, detail=""):
        Exception.__init__(self, kind + (": " + detail if detail else ""))
        self.kind = kind


class TClient:
    """A small strict client, used only by --self-test."""
    LIMIT = 65536

    def __init__(self, path, timeout=3.0):
        self.s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        self.s.settimeout(timeout)
        self.s.connect(path)
        self.timeout = timeout
        self.buf, self.tag = b"", 0
        self.pending, self.replies, self.credit = set(), {}, {}
        self.events, self.skipped, self.killed = [], [], set()
        self.early = {}           # credit for a channel the caller has not registered yet
        self.unmatched = self.memblocks = self.one_byte_reads = 0

    def close(self):
        try: self.s.close()
        except OSError: pass

    def send(self, command, body):
        self.tag += 1
        self.pending.add(self.tag)
        payload = u32(command) + u32(self.tag) + body
        self.s.sendall(descriptor(len(payload), CONTROL) + payload)
        return self.tag

    def pcm(self, channel, data):
        self.s.sendall(descriptor(len(data), channel) + data)

    def pump(self, timeout):
        r, _, _ = select.select([self.s], [], [], max(0.0, timeout))
        if not r: return False
        try:
            chunk = self.s.recv(4096)
        except ConnectionResetError:
            chunk = b""
        if not chunk:
            if not self.buf: raise TFail("eof")
            raise TFail("eof-in-descriptor" if len(self.buf) < 20 else "eof-in-payload")
        if len(chunk) == 1: self.one_byte_reads += 1
        self.buf += chunk
        while len(self.buf) >= 20:
            length, channel = struct.unpack(">II", self.buf[:8])
            if length > self.LIMIT: raise TFail("oversized", str(length))
            if len(self.buf) < 20 + length: break
            payload, self.buf = self.buf[20:20 + length], self.buf[20 + length:]
            if channel != CONTROL:
                self.memblocks += 1
                continue
            self.dispatch(payload)
        return True

    def dispatch(self, payload):
        rd = Reader(payload)
        try:
            command, tag = rd.u32(), rd.u32()
            if command in (REPLY, ERROR):
                if tag in self.pending:
                    self.pending.discard(tag)
                    self.replies[tag] = (command, rd.rest())
                else:
                    self.unmatched += 1
            elif command == REQUEST:
                channel, n = rd.u32(), rd.u32()
                held = self.credit if channel in self.credit else self.early
                held[channel] = min(held.get(channel, 0) + n, 1 << 31)
            elif command in (STARTED, UNDERFLOW, OVERFLOW, KILLED, SUSPENDED, MOVED):
                channel = rd.u32()
                rd.rest()
                self.events.append(command)
                if command == KILLED: self.killed.add(channel)
            else:
                self.skipped.append(command)      # skipped by its length, never interpreted
        except Malformed as e:
            raise TFail("malformed", str(e))

    def call(self, command, body, timeout=None):
        tag = self.send(command, body)
        deadline = time.monotonic() + (self.timeout if timeout is None else timeout)
        while tag not in self.replies:
            left = deadline - time.monotonic()
            if left <= 0: raise TFail("timeout", "command %d" % command)
            self.pump(left)
        kind, fields = self.replies.pop(tag)
        if kind == ERROR: raise TFail("error:%s" % (fields[0] if fields else "?"))
        return fields


def test_pattern(nbytes):
    return b"".join(struct.pack("<h", ((i * 7919 + 13) % 60001) - 30000) for i in range(nbytes // 2))


def create_body(channels, rate, tlength):
    return (sample_spec(3, channels, rate) + channel_map([0] if channels == 1 else [1, 2])
            + u32(NONE) + string(None) + u32(NONE) + boolean(False)
            + u32(tlength) + u32(NONE) + u32(NONE) + u32(0) + cvolume([0x10000] * channels)
            + b"".join(boolean(False) for _ in range(9)) + proplist({"media.name": "self-test"}))


def run_client(path, pcm, mode="good", call_timeout=3.0):
    """Drive one connection; returns (outcome, client). `mode` picks a rule to break."""
    c = TClient(path, call_timeout)
    try:
        c.call(AUTH, u32(13) + arbitrary(bytes(16 if mode == "short-cookie" else 256)))
        c.call(SET_NAME, proplist({"application.name": "pulse-peer self-test"}))
        if mode == "outside-set":
            try: c.call(20, b"")
            except TFail as e:
                if not e.kind.startswith("error:"): raise
        channels = 2 if mode == "partial-frame" else 1
        r = c.call(CREATE, create_body(channels, 44100, 4096))
        if len(r) < 3 or not all(isinstance(v, int) and not isinstance(v, bool) for v in r[:3]):
            raise TFail("malformed", "creation reply %r" % (r,))
        ch, missing = r[0], r[2]
        c.credit[ch] = min(missing + c.early.pop(ch, 0), 1 << 31)
        if mode == "beyond-credit":
            c.pcm(ch, bytes(missing + 2))
            c.credit[ch] = 0
        if mode == "partial-frame":
            c.pcm(ch, bytes(6))
            c.credit[ch] -= 6
        if mode == "idle":
            while c.pump(5.0): pass
            raise TFail("timeout", "the peer kept an idle connection")
        sent, outcome = 0, "done"
        while sent < len(pcm) and mode in ("good", "short-cookie", "outside-set"):
            if ch in c.killed:
                outcome = "killed"
                break
            if c.credit[ch] < 2:
                if not c.pump(0.4) and c.credit[ch] < 2 and ch not in c.killed:
                    outcome = "no-credit"
                    break
                continue
            n = min(c.credit[ch], len(pcm) - sent, 1024)
            n -= n % 2
            c.pcm(ch, pcm[sent:sent + n])
            sent += n
            c.credit[ch] -= n
            while c.pump(0): pass
        c.sent = sent
        if outcome == "killed":
            try: c.call(LATENCY, u32(ch) + timeval(0, 0))
            except TFail as e:
                if e.kind != "error:5": raise
            return outcome, c
        lat = c.call(LATENCY, u32(ch) + timeval(1, 2))
        c.indices = (lat[5], lat[6])
        c.call(CORK, u32(ch) + boolean(True))
        c.call(CORK, u32(ch) + boolean(False))
        c.call(FLUSH, u32(ch))
        c.call(DRAIN, u32(ch))
        c.call(DELETE, u32(ch))
        try:
            c.call(LATENCY, u32(ch) + timeval(0, 0))
            raise TFail("closed-stream-answered")
        except TFail as e:
            if e.kind != "error:5": raise
        return outcome, c
    except TFail as e:
        return e.kind, c
    except (BrokenPipeError, ConnectionResetError):
        return "reset", c
    except socket.timeout:
        return "timeout", c
    finally:
        c.close()


def options(**kw):
    o = argparse.Namespace(scenario="honest", variant=None, seed=0, connections=1, timeout=6.0,
                           accept_timeout=6.0, record=None, after=1, deny=None,
                           dribble_delay=0.0005, reply_delay=0.0)
    for k, v in kw.items(): setattr(o, k, v)
    return o


def one_case(base, o, mode="good", call_timeout=3.0, pcm=None):
    """Run one connection of the peer in a thread against the self-test client."""
    path = os.path.join(base, "s")
    if os.path.exists(path): os.unlink(path)
    srv = listen(path)
    summaries = []
    th = threading.Thread(target=serve, args=(srv, o, summaries.append), daemon=True)
    th.start()
    outcome, c = run_client(path, test_pattern(8192) if pcm is None else pcm, mode, call_timeout)
    th.join(o.timeout + o.accept_timeout + 2.0)
    srv.close()
    if th.is_alive() or len(summaries) != 1: return outcome, c, None
    json.loads(json.dumps(summaries[0]))          # the summary is one JSON line
    return outcome, c, summaries[0]


def self_test(verbose):
    pcm = test_pattern(8192)
    digest = hashlib.sha256(pcm).hexdigest()
    results = []

    def case(name, o, check, **kw):
        t0 = time.monotonic()
        outcome, c, s = one_case(base, o, **kw)
        try:
            ok = s is not None and bool(check(outcome, c, s))
        except (KeyError, IndexError, TypeError, AttributeError) as e:
            ok = False
            outcome += " (%s: %s)" % (type(e).__name__, e)
        results.append(ok)
        left = s["left"] if s else "PEER DID NOT FINISH"
        print("%-4s %-22s client=%-18s left=%-14s %.2f s"
              % ("ok" if ok else "FAIL", name, outcome, left, time.monotonic() - t0))
        if verbose or not ok: print("     " + json.dumps(s))

    def whole(s): return s["streams"][0]["pcm_bytes"] == len(pcm) and s["streams"][0]["sha256"] == digest
    def clean(s): return s["violations"] == [] and s["left"] == "eof"

    # A Unix socket path holds at most 107 bytes: fall back to /tmp under a long TMPDIR.
    short = None if len(tempfile.gettempdir()) < 80 else "/tmp"
    with tempfile.TemporaryDirectory(prefix="lgpp.", dir=short) as base:
        rec = os.path.join(base, "rec")
        os.mkdir(rec)

        def honest(outcome, c, s):
            with open(s["streams"][0]["file"], "rb") as f: recorded = f.read()
            return (outcome == "done" and clean(s) and whole(s) and recorded == pcm
                    and s["received"]["commands"][:3] == [AUTH, SET_NAME, CREATE]
                    and s["received"]["cookie_len"] == 256 and s["received"]["version"] == 13
                    and s["streams"][0]["state"] == "deleted" and c.indices == (8192, 8192)
                    and s["sent"]["unsolicited"] == [STARTED] and s["sent"]["errors"] == 1)
        case("honest", options(record=rec), honest)
        for v in range(SCENARIOS["malformed-frame"][0]):
            case("malformed-frame/%d" % v, options(scenario="malformed-frame", variant=v),
                 lambda outcome, c, s, v=v: outcome == "malformed"
                 and s["sent"]["injected"] == ["malformed-frame:%d" % v] and s["violations"] == [])
        for v in range(SCENARIOS["bad-reply"][0]):
            case("bad-reply/%d" % v, options(scenario="bad-reply", variant=v),
                 lambda outcome, c, s, v=v: outcome == "malformed"
                 and s["sent"]["injected"] == ["bad-reply:%d" % v] and s["received"]["pcm_bytes"] == 0)
        for v, length in enumerate((1 << 20, 0x80000010, 0xFFFFFFFF)):
            case("oversized-length/%d" % v, options(scenario="oversized-length", variant=v),
                 lambda outcome, c, s, length=length: outcome == "oversized"
                 and s["sent"]["injected"] == ["oversized-length:%d" % length]
                 and s["left"] in ("eof", "reset"))
        case("unknown-tag", options(scenario="unknown-tag"),
             lambda outcome, c, s: outcome == "done" and clean(s) and whole(s) and c.unmatched >= 6
             and s["sent"]["injected"] == ["unknown-tag"])
        case("unknown-command", options(scenario="unknown-command"),
             lambda outcome, c, s: outcome == "done" and clean(s) and whole(s)
             and set(c.skipped) == {66, 91, 250, 0xFFFF0000} and len(c.skipped) >= 8)
        case("zero-credit", options(scenario="zero-credit"),
             lambda outcome, c, s: outcome == "no-credit" and clean(s)
             and s["received"]["pcm_bytes"] == 0 and s["sent"]["requests"] == 2
             and s["sent"]["credit"] == 0
             and s["streams"][0]["state"] == "deleted")
        case("huge-credit", options(scenario="huge-credit"),
             lambda outcome, c, s: outcome == "done" and clean(s) and whole(s)
             and list(c.early) == [7] and c.credit[0] <= 1 << 31)
        case("kill-stream", options(scenario="kill-stream", after=4096),
             lambda outcome, c, s: outcome == "killed" and s["streams"][0]["state"] == "killed"
             and 4096 <= s["streams"][0]["pcm_bytes"] < len(pcm) and KILLED in s["sent"]["unsolicited"]
             and s["violations"] == [] and s["sent"]["errors"] == 1)
        case("events", options(scenario="events"),
             lambda outcome, c, s: outcome == "done" and clean(s) and whole(s)
             and c.events[:6] == [STARTED, UNDERFLOW, OVERFLOW, SUSPENDED, SUSPENDED, MOVED])
        case("stray-memblock", options(scenario="stray-memblock"),
             lambda outcome, c, s: outcome == "done" and clean(s) and whole(s) and c.memblocks == 3)
        case("eof-in-frame/0", options(scenario="eof-in-frame", variant=0),
             lambda outcome, c, s: outcome == "eof-in-descriptor" and s["left"] == "peer-closed"
             and s["sent"]["injected"][0].startswith("eof-in-descriptor:"))
        case("eof-in-frame/1", options(scenario="eof-in-frame", variant=1),
             lambda outcome, c, s: outcome == "eof-in-payload" and s["left"] == "peer-closed"
             and s["sent"]["injected"][0].startswith("eof-in-payload:"))
        case("hangup", options(scenario="hangup", after=2048),
             lambda outcome, c, s: outcome in ("eof", "reset") and s["left"] == "peer-closed"
             and 2048 <= s["streams"][0]["pcm_bytes"] < len(pcm))
        case("dribble", options(scenario="dribble"),
             lambda outcome, c, s: outcome == "done" and clean(s) and whole(s)
             and c.one_byte_reads >= 100)
        case("auth-denied", options(scenario="auth-denied"),
             lambda outcome, c, s: outcome == "error:1" and s["sent"]["errors"] == 1
             and s["sent"]["replies"] == 0 and s["received"]["commands"] == [AUTH]
             and s["violations"] == [])
        case("auth-denied --deny 0", options(scenario="auth-denied", deny=0),
             lambda outcome, c, s: outcome == "done" and clean(s) and whole(s))
        case("stall", options(scenario="stall", timeout=3.0),
             lambda outcome, c, s: outcome == "timeout" and s["sent"]["bytes"] == 0
             and s["received"]["commands"] == [AUTH] and s["left"] == "eof",
             call_timeout=0.4)
        case("peer deadline", options(timeout=0.5), mode="idle",
             check=lambda outcome, c, s: outcome == "eof" and s["left"] == "timeout")
        # The same seed gives the same choices; another seed may differ.
        cuts = [one_case(base, options(scenario="eof-in-frame", variant=1, seed=seed))[2]
                for seed in (7, 7, 8, 9, 10)]
        ok = (all(s is not None for s in cuts)
              and cuts[0]["sent"]["injected"] == cuts[1]["sent"]["injected"]
              and len({s["sent"]["injected"][0] for s in cuts}) > 1)
        results.append(ok)
        print("%-4s %-22s %s" % ("ok" if ok else "FAIL", "seed",
                                 [s and s["sent"]["injected"][0] for s in cuts]))
        # The peer must notice a client that breaks the rules.
        case("client: beyond credit", options(), mode="beyond-credit",
             check=lambda outcome, c, s: any(v.startswith("beyond-credit:") for v in s["violations"]))
        case("client: partial frame", options(), mode="partial-frame",
             check=lambda outcome, c, s: s["violations"] == ["partial-frame:6"])
        case("client: short cookie", options(), mode="short-cookie",
             check=lambda outcome, c, s: s["violations"] == ["cookie-length:16"] and whole(s))
        case("client: other command", options(), mode="outside-set",
             check=lambda outcome, c, s: s["violations"] == ["outside-closed-set:20"] and whole(s))

        # The independent probe client against the honest peer, when it is next to this file.
        probe = os.path.join(os.path.dirname(os.path.abspath(__file__)), "pulse-probe.py")
        if os.path.exists(probe):
            path = os.path.join(base, "s")
            if os.path.exists(path): os.unlink(path)
            srv = listen(path)
            summaries = []
            th = threading.Thread(target=serve, args=(srv, options(record=rec), summaries.append),
                                  daemon=True)
            th.start()
            want = os.path.join(base, "pattern")
            try:
                run = subprocess.run([sys.executable, "-I", probe, "play", "--socket", path,
                                      "--fifo", "-", "--zero-cookie", "--rate", "44100",
                                      "--frames", "4410", "--pattern-out", want],
                                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=20)
                status, text = run.returncode, run.stdout.decode(errors="replace")
            except subprocess.TimeoutExpired:
                status, text = -1, "the probe did not finish in 20 s"
            th.join(15.0)
            srv.close()
            ok = False
            if status == 0 and len(summaries) == 1 and not th.is_alive():
                s = summaries[0]
                with open(want, "rb") as f: expected = f.read()
                with open(s["streams"][0]["file"], "rb") as f: recorded = f.read()
                ok = recorded == expected and len(expected) == 8820 and clean(s)
            results.append(ok)
            print("%-4s %-22s probe exit %d" % ("ok" if ok else "FAIL", "probe vs honest", status))
            if verbose or not ok:
                print("     " + text.strip().replace("\n", "\n     "))
                print("     " + json.dumps(summaries))
        else:
            print("skip probe vs honest      (no pulse-probe.py next to this file)")

    bad = results.count(False)
    print("%s: %d of %d cases passed" % ("FAIL" if bad else "OK", len(results) - bad, len(results)))
    return 1 if bad else 0


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("socket", nargs="?", help="path of the Unix socket to listen on")
    ap.add_argument("--scenario", default="honest", choices=sorted(SCENARIOS))
    ap.add_argument("--variant", type=int, help="fix the variant (default: connection number)")
    ap.add_argument("--seed", type=int, default=0, help="seed of every random choice (default 0)")
    ap.add_argument("--connections", type=int, default=1,
                    help="connections to serve, one after another; 0 = until the accept timeout")
    ap.add_argument("--timeout", type=float, default=10.0, help="seconds per connection")
    ap.add_argument("--accept-timeout", type=float, default=30.0, help="seconds to wait for a client")
    ap.add_argument("--record", metavar="DIR", help="write each stream's PCM to DIR/connN-chM.pcm")
    ap.add_argument("--after", type=int, default=1,
                    help="kill-stream, hangup: act once this many PCM bytes arrived (default 1)")
    ap.add_argument("--deny", type=int, help="auth-denied: deny only the first N connections")
    ap.add_argument("--dribble-delay", type=float, default=0.001, help="dribble: seconds per byte")
    ap.add_argument("--reply-delay", type=float, default=0.0, help="delay every reply by S seconds")
    ap.add_argument("--list", action="store_true", help="print the scenarios and exit")
    ap.add_argument("--self-test", action="store_true",
                    help="run every scenario against a built-in client; needs no sound server")
    ap.add_argument("-v", "--verbose", action="store_true", help="self-test: print every summary")
    o = ap.parse_args()
    if o.list:
        for name, (count, text) in SCENARIOS.items():
            print("%-17s %d  %s" % (name, count, text))
        return 0
    if o.self_test: return self_test(o.verbose)
    if not o.socket: ap.error("SOCKET is required")
    if len(os.fsencode(o.socket)) > 107: ap.error("the socket path is longer than 107 bytes")
    if o.record: os.makedirs(o.record, exist_ok=True)

    def emit(obj):
        print(json.dumps(obj), flush=True)
    def stop(signum, _frame):
        raise SystemExit(128 + signum)
    signal.signal(signal.SIGTERM, stop)
    srv = listen(o.socket)
    try:
        emit({"peer": "pulse-peer", "ready": True, "socket": o.socket, "scenario": o.scenario,
              "seed": o.seed, "pid": os.getpid()})
        served = serve(srv, o, emit)
    finally:
        srv.close()
        try: os.unlink(o.socket)
        except OSError: pass
    if not served and o.connections != 0:
        print("pulse-peer.py: no client within %.0f s" % o.accept_timeout, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
