#!/usr/bin/env python3
"""Feasibility probe: speak the PulseAudio native protocol over a Unix socket with nothing
but the standard library (no libpulse, no shared memory, no ancillary data), play a known
PCM pattern into a pipe sink and check that the server rendered exactly those bytes.

usage: pulse_probe.py SOCKET FIFO|- [--version N] [--cookie FILE] [--sink NAME]
       [--rate HZ] [--channels N] [--frames N] [--tlength BYTES] [--chunk-delay S]

FIFO is the pipe sink's file; `-` skips the capture and only exercises the protocol.
For a byte-exact comparison give --tlength the whole clip (frames * channels * 2), so the
server starts playing only when everything is queued, and use the sink's own rate.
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
ERROR, REPLY = 0, 2
CREATE_PLAYBACK, DELETE_PLAYBACK, AUTH, SET_CLIENT_NAME = 3, 4, 8, 9
DRAIN, GET_LATENCY, CORK, FLUSH = 12, 14, 41, 42
REQUEST, OVERFLOW, UNDERFLOW, KILLED, STARTED = 61, 62, 63, 64, 86
NAMES = {0: "ERROR", 2: "REPLY", 61: "REQUEST", 62: "OVERFLOW", 63: "UNDERFLOW",
         64: "KILLED", 76: "SUSPENDED", 78: "MOVED", 86: "STARTED", 89: "BUFFER_ATTR_CHANGED",
         90: "CLIENT_EVENT", 91: "STREAM_EVENT"}


def u32(v): return b"L" + struct.pack(">I", v)
def string(s): return b"N" if s is None else b"t" + s.encode() + b"\0"
def boolean(b): return b"1" if b else b"0"
def arbitrary(b): return b"x" + struct.pack(">I", len(b)) + b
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
    """Tagstruct reader for the handful of tags the probe needs."""
    def __init__(self, b): self.b, self.i = b, 0
    def done(self): return self.i >= len(self.b)
    def take(self, n):
        v = self.b[self.i:self.i + n]
        if len(v) != n: raise ValueError("short tagstruct")
        self.i += n
        return v
    def get(self):
        t = self.take(1)
        if t == b"L": return struct.unpack(">I", self.take(4))[0]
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
            v = self.b[self.i:end].decode()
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
        raise ValueError("unknown tag %r at %d" % (t, self.i - 1))
    def rest(self):
        out = []
        while not self.done(): out.append(self.get())
        return out


class Client:
    def __init__(self, path):
        self.s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        self.s.connect(path)
        self.buf = b""
        self.tag = 0
        self.log = []          # unsolicited messages
        self.credit = 0
        self.replies = {}

    def send_control(self, command, body):
        self.tag += 1
        payload = u32(command) + u32(self.tag) + body
        self.s.sendall(struct.pack(">5I", len(payload), CONTROL, 0, 0, 0) + payload)
        return self.tag

    def send_audio(self, channel, data):
        self.s.sendall(struct.pack(">5I", len(data), channel, 0, 0, 0) + data)

    def pump(self, timeout):
        """Read whatever arrives within the timeout and dispatch complete frames."""
        r, _, _ = select.select([self.s], [], [], timeout)
        if not r: return False
        chunk = self.s.recv(65536)
        if not chunk: raise EOFError("server closed the connection")
        self.buf += chunk
        while len(self.buf) >= 20:
            length, channel, _, _, _ = struct.unpack(">5I", self.buf[:20])
            if len(self.buf) < 20 + length: break
            payload, self.buf = self.buf[20:20 + length], self.buf[20 + length:]
            if channel != CONTROL: continue
            rd = Reader(payload)
            command, tag = rd.get(), rd.get()
            if command in (REPLY, ERROR):
                self.replies[tag] = (command, rd.rest())
            elif command == REQUEST:
                ch, n = rd.get(), rd.get()
                self.credit += n
                self.log.append(("REQUEST", n))
            else:
                self.log.append((NAMES.get(command, command), rd.rest()))
        return True

    def call(self, command, body, timeout=5.0):
        tag = self.send_control(command, body)
        deadline = time.monotonic() + timeout
        while tag not in self.replies:
            left = deadline - time.monotonic()
            if left <= 0: raise TimeoutError("no reply to command %d" % command)
            self.pump(left)
        kind, fields = self.replies.pop(tag)
        if kind == ERROR: raise RuntimeError("server error %r for command %d" % (fields, command))
        return fields


def capture(fifo, sink, stop):
    fd = os.open(fifo, os.O_RDONLY | os.O_NONBLOCK)
    try:
        while not stop.is_set():
            r, _, _ = select.select([fd], [], [], 0.05)
            if r:
                try:
                    b = os.read(fd, 65536)
                except BlockingIOError:
                    continue
                if b: sink.append(b)
    finally:
        os.close(fd)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("socket"); ap.add_argument("fifo")
    ap.add_argument("--version", type=int, default=13)
    ap.add_argument("--cookie")
    ap.add_argument("--sink", default="cap")
    ap.add_argument("--chunk-delay", type=float, default=0.0)
    ap.add_argument("--frames", type=int, default=44100)
    ap.add_argument("--tlength", type=int, default=8820)
    ap.add_argument("--rate", type=int, default=44100)
    ap.add_argument("--channels", type=int, default=1)
    a = ap.parse_args()

    got, stop = [], threading.Event()
    th = None
    if a.fifo != "-":
        th = threading.Thread(target=capture, args=(a.fifo, got, stop)); th.start()
        time.sleep(0.3)

    cookie = open(a.cookie, "rb").read() if a.cookie else bytes(256)
    c = Client(a.socket)
    t0 = time.monotonic()
    reply = c.call(AUTH, u32(a.version) + arbitrary(cookie))
    print("auth: server version word 0x%08x (protocol %d)" % (reply[0], reply[0] & 0xFFFF))
    version = min(a.version, reply[0] & 0xFFFF)
    reply = c.call(SET_CLIENT_NAME, proplist({"application.name": "lgtk-probe"}))
    print("client index:", reply)

    rate, tlength = a.rate, a.tlength
    body = b""
    if version < 13: body += string("probe")
    body += (sample_spec(3, a.channels, rate) + channel_map([0] if a.channels == 1 else [1, 2]) + u32(0xFFFFFFFF) + string(a.sink)
             + u32(0xFFFFFFFF) + boolean(False)
             + u32(tlength) + u32(0xFFFFFFFF) + u32(0xFFFFFFFF) + u32(0)
             + cvolume([0x10000] * a.channels))
    if version >= 12: body += b"".join(boolean(False) for _ in range(7))
    if version >= 13: body += boolean(False) + boolean(False) + proplist({"media.name": "probe"})
    if version >= 14: body += boolean(True) + boolean(False)
    if version >= 15: body += boolean(False) + boolean(False) + boolean(False)
    if version >= 17: body += boolean(False)
    if version >= 18: body += boolean(False)
    if version >= 21: body += b"B" + bytes([0])
    reply = c.call(CREATE_PLAYBACK, body)
    channel, index, missing = reply[0], reply[1], reply[2]
    print("stream: channel=%d index=%d missing=%d rest=%r" % (channel, index, missing, reply[3:]))
    c.credit += missing

    # A pattern that cannot be confused with silence or with itself shifted.
    pcm = b"".join(struct.pack("<h", ((i * 7919 + 13) % 60001) - 30000) for i in range(a.frames * a.channels))
    sent, over = 0, 0
    deadline = time.monotonic() + 30
    while sent < len(pcm):
        if time.monotonic() > deadline: raise TimeoutError("playback stalled at %d" % sent)
        if c.credit <= 0:
            c.pump(1.0)
            continue
        n = min(c.credit, len(pcm) - sent, 4096)
        n -= n % (2 * a.channels)
        c.send_audio(channel, pcm[sent:sent + n])
        sent += n
        c.credit -= n
        if a.chunk_delay: time.sleep(a.chunk_delay)
        while c.pump(0): pass
    lat = c.call(GET_LATENCY, u32(channel) + b"T" + struct.pack(">II", 0, 0))
    print("latency reply:", lat)
    c.call(DRAIN, u32(channel), timeout=10)
    t1 = time.monotonic()
    c.call(DELETE_PLAYBACK, u32(channel))
    kinds = {}
    for k, _ in c.log: kinds[k] = kinds.get(k, 0) + 1
    print("played %d bytes in %.3f s; unsolicited: %r" % (sent, t1 - t0, kinds))
    first_requests = [v for k, v in c.log if k == "REQUEST"][:6]
    print("first REQUEST sizes:", first_requests)

    if th:
        time.sleep(0.5)
        stop.set(); th.join()
        data = b"".join(got)
        at = data.find(pcm)
        print("captured %d bytes; pattern at byte %d" % (len(data), at))
        if at < 0:
            # Report how much of the pattern survived, for diagnosis.
            head = data.find(pcm[:64])
            print("FAIL: exact pattern not found (head at %d)" % head)
            return 1
        tail = data[at + len(pcm):]
        print("OK: byte-exact; silence before=%s after=%s"
              % (not any(data[:at]), not any(tail)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
