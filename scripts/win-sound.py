"""tests-sound-client on the default sound device of Windows (docs/windows.md, task 22.10).

Run by scripts/test-win-sound.sh. The sound is a square wave of amplitude 1 of 32767, which nobody
hears. Two outcomes are right: the device plays it, or the session goes on in silence and says why.
The last line tells which. The counters, the time and the end of the process are checked in both.
"""
import subprocess, sys, tempfile, time, os

FRAMES = 48000
PIECE = 4800 * 4


def main(program):
    folder = tempfile.mkdtemp(prefix="lgtk-sound-")
    file = os.path.join(folder, "tone.pcm")
    with open(file, "wb") as f:
        f.write(b"".join((b"\1\0" if i % 96 < 48 else b"\xff\xff") * 2 for i in range(FRAMES)))
    p = subprocess.Popen([program], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                         text=True, encoding="utf-8")

    def ask(*words):
        p.stdin.write(" ".join(map(str, words)) + "\n")
        p.stdin.flush()
        line = p.stdout.readline().split(maxsplit=6)
        if not line:
            sys.exit("win-sound: the client ended: " + p.stderr.read())
        return line

    def counters(line):
        accepted, delivered, queued, dropped, _ = map(int, line[1:6])
        assert accepted == delivered + queued + dropped, line
        return line[0], accepted, delivered, queued, dropped

    def until(what, done, limit):
        begin = time.monotonic()
        while True:
            now = counters(ask("query", 0))
            if done(now):
                return now, time.monotonic() - begin
            assert time.monotonic() - begin < limit, (what, now)
            time.sleep(0.01)

    try:
        ask("load", file)
        ask("start", 0, 48000, 2, "s16le", 80000000, 2000000000, "dropNewest")
        begin = time.monotonic()
        for i in range(10):
            ask("write", 0, i * PIECE, PIECE)
        # The answer to `start` comes before the device is asked, so only now is it known.
        known = ask("query", 0)
        counters(known)
        assert known[0] in ("failed", "playing"), known
        silent = known[0] == "failed"
        end, _ = until("one second of sound", lambda s: s[3] == 0, 5)
        took = time.monotonic() - begin
        assert end[1:] == (FRAMES, FRAMES, 0, 0), end
        assert 0.7 < took < 2, took  # at the pace of a device, and not at once
        # Held, nothing moves. A flush drops the rest.
        ask("write", 0, 0, 4 * PIECE)
        ask("pause", 0, 1)
        held = counters(ask("query", 0))
        time.sleep(0.2)
        assert counters(ask("query", 0))[1:] == held[1:] and held[3] > 0, held
        ask("flush", 0)
        ask("pause", 0, 0)
        after = counters(ask("query", 0))
        assert after[3] == 0 and after[1] == FRAMES + 4 * 4800 and after[4] > 0, after
        ask("write", 0, 0, PIECE)
        until("sound after the flush", lambda s: s[3] == 0, 3)
        assert ask("stop", 0, 0)[0] == "closed"
        # A second stream is a new one for the device.
        ask("start", 1, 22050, 1, "u8", 80000000, 1000000000, "flush")
        ask("stop", 1, 0)
        p.stdin.close()
        begin = time.monotonic()
        assert p.wait(10) == 0
        assert time.monotonic() - begin < 2, "the end is slow"
        log = p.stderr.read()
        assert ("log: " in log) == silent, log
        if silent:
            assert known[6].strip() in log, (known, log)
            print("win-sound: ok, no device here and so silence: " + known[6].strip())
        else:
            print(f"win-sound: ok, the device played one second in {took:.2f} s")
    finally:
        p.kill()
        os.remove(file)
        os.rmdir(folder)


main(sys.argv[1])
