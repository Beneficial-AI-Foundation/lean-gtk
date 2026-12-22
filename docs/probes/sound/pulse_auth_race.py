"""Count AUTH outcomes over many fresh connections, with a zero cookie or the real one.

usage: pulse_auth_race.py SOCKET ATTEMPTS [COOKIE]
"""
import socket, struct, sys
path, n, cookie_path = sys.argv[1], int(sys.argv[2]), (sys.argv[3] if len(sys.argv) > 3 else None)
cookie = open(cookie_path, "rb").read() if cookie_path else bytes(256)
assert len(cookie) == 256
ok = denied = other = 0
for _ in range(n):
    s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    s.connect(path)
    payload = b"L" + struct.pack(">I", 8) + b"L" + struct.pack(">I", 1) + b"L" + struct.pack(">I", 13) + b"x" + struct.pack(">I", 256) + cookie
    s.sendall(struct.pack(">5I", len(payload), 0xFFFFFFFF, 0, 0, 0) + payload)
    buf = b""
    s.settimeout(5)
    try:
        while len(buf) < 20 or len(buf) < 20 + struct.unpack(">I", buf[:4])[0]:
            b = s.recv(4096)
            if not b: break
            buf += b
    except socket.timeout:
        pass
    cmd = struct.unpack(">I", buf[21:25])[0] if len(buf) >= 25 else None
    if cmd == 2: ok += 1
    elif cmd == 0: denied += 1
    else: other += 1
    s.close()
print(f"cookie={'real' if cookie_path else 'zero'} attempts={n} ok={ok} denied={denied} other={other}")
