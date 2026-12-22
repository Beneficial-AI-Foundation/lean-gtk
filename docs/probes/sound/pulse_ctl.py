"""Check cork, flush, latency indices and delete on a clocked sink.

usage: pulse_ctl.py SOCKET SINK [COOKIE]
"""
import os
import struct
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pulse_probe import (AUTH, CORK, CREATE_PLAYBACK, DELETE_PLAYBACK, FLUSH, GET_LATENCY,
                         SET_CLIENT_NAME, Client, arbitrary, boolean, channel_map, cvolume,
                         proplist, sample_spec, string, u32)

path, sink = sys.argv[1], sys.argv[2]
cookie = open(sys.argv[3], "rb").read() if len(sys.argv) > 3 else bytes(256)
c = Client(path)
v = c.call(AUTH, u32(13) + arbitrary(cookie))[0] & 0xFFFF
c.call(SET_CLIENT_NAME, proplist({"application.name": "lgtk-ctl"}))
body = (sample_spec(3, 2, 48000) + channel_map([1, 2]) + u32(0xFFFFFFFF) + string(sink)
        + u32(0xFFFFFFFF) + boolean(True)                      # start corked
        + u32(19200) + u32(0xFFFFFFFF) + u32(0xFFFFFFFF) + u32(0) + cvolume([0x10000] * 2)
        + b"".join(boolean(False) for _ in range(7)) + boolean(False) + boolean(False)
        + proplist({"media.name": "ctl"}))
r = c.call(CREATE_PLAYBACK, body)
ch, missing = r[0], r[2]
def idx():
    l = c.call(GET_LATENCY, u32(ch) + b"T" + struct.pack(">II", 0, 0))
    return {"playing": l[2], "write": l[5], "read": l[6]}
c.send_audio(ch, bytes(missing))
time.sleep(0.2); print("corked after write :", missing, idx())
c.call(CORK, u32(ch) + boolean(False)); time.sleep(0.25)
while c.pump(0): pass
print("uncorked 250 ms     :", idx())
c.call(CORK, u32(ch) + boolean(True)); a = idx(); time.sleep(0.2); b = idx()
print("re-corked stable    :", a["read"] == b["read"], b)
c.call(FLUSH, u32(ch)); f = idx()
print("flushed             :", f, "empty" if f["write"] == f["read"] else "NOT EMPTY")
c.call(DELETE_PLAYBACK, u32(ch))
try:
    c.call(GET_LATENCY, u32(ch) + b"T" + struct.pack(">II", 0, 0)); print("after delete: still answered")
except RuntimeError as e:
    print("after delete        :", e)
print("unsolicited kinds   :", sorted({k for k, _ in c.log}))
