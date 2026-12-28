#!/usr/bin/env bash
# Copy, paste and held keys of the live Wayland driver under a real compositor (Plan.md §4.10 B-6, B-7;
# docs/wayland-clipboard-plan.md §5.9). Linux only. A private Weston runs on a private X server, because
# Weston without a screen has no seat. scripts/wayland-fixtures/Fields.lean is the program, its output
# says what is in its fields; scripts/wayland-fixtures/clip-peer.py plays the other programs, also those
# that misbehave. Keys and clicks come from xdotool. Never uses the caller's display, compositor or
# clipboard: wl-copy and wl-paste are called by their full path and with the private socket only.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
if [[ "$(uname -s)" != Linux ]]; then
  echo "wayland-clipboard: skipped (requires Linux)"
  exit 0
fi
for tool in weston xdotool python3 xvfb-run /usr/bin/wl-copy /usr/bin/wl-paste; do
  if ! command -v "$tool" >/dev/null; then
    if [[ ${CI:-} == 1 || ${CI:-} == true ]]; then
      echo "wayland-clipboard: missing $tool" >&2
      exit 1
    fi
    if [[ $tool != /* ]]; then
      echo "wayland-clipboard: skipped (missing $tool)"
      exit 0
    fi
  fi
done
unset WAYLAND_DISPLAY WAYLAND_SOCKET XDG_RUNTIME_DIR
tmp="$(mktemp -d /tmp/lgtk-wl-clip.XXXXXXXXXX)"
trap 'rm -rf "$tmp"' EXIT
library=$(lake query LeanGtk:static)
lake env lean -R scripts/wayland-fixtures -c "$tmp/main.c" scripts/wayland-fixtures/Fields.lean
# leanc has no headers of the C library. 13 is SIGPIPE, 0 is SIG_DFL.
cat >"$tmp/mortal.c" <<'C'
#include <lean/lean.h>
extern void (*signal(int, void (*)(int)))(int);
LEAN_EXPORT lean_obj_res fields_mortal(void) {
    signal(13, 0);
    return lean_io_result_mk_ok(lean_box(0));
}
C
lake env leanc "$tmp/main.c" "$tmp/mortal.c" "$library" -pthread -o "$tmp/fields"
mkdir -m 700 "$tmp/run"
timeout -k 10 150 scripts/with-xvfb.sh python3 -I - "$tmp/fields" "$tmp/run" <<'PY'
import os
import runpy
import select
import signal
import subprocess
import sys
import time
from pathlib import Path

shared = runpy.run_path("scripts/wayland-fixtures/clip-peer.py")
Peer = shared["Peer"]
fields, root = sys.argv[1], Path(sys.argv[2])
if os.environ.get("LGTK_XVFB") != f"{os.environ['DISPLAY']}:{os.environ['XAUTHORITY']}":
    raise SystemExit("wayland-clipboard: not a private display")
SOCKET = str(root / "clip")
ENV = dict(PATH=os.environ["PATH"], HOME=str(root), XDG_RUNTIME_DIR=str(root),
           DISPLAY=os.environ["DISPLAY"], XAUTHORITY=os.environ["XAUTHORITY"])
# A transfer may take this long. Only the check of an owner that never writes waits for it.
WINDOW = 3.0
MOST = 16 << 20
# What Weston is told to ask for a held key: repeats per second, and milliseconds before the first. Slower
# than its own 40 and 400 and the 25 and 660 of the driver, so a repeat that ignores them comes too early.
RATE, DELAY = 10, 700
LONG = "0123456789abcd\u00e9".encode() * 196608
ROWS = {"line": 30, "secret": 90, "area": 150, "Copy": 217, "Twice": 292, "Paste": 367, "Long": 442}


class Fail(Exception):
    pass


def stop(signum, _frame):
    raise SystemExit(128 + signum)


signal.signal(signal.SIGTERM, stop)
signal.signal(signal.SIGHUP, stop)
peers, programs, tools = [], [], []


def pump(seconds=0.05):
    """Serve everybody once: the peers' connections and pipes, and the output of the programs."""
    poll, who = select.poll(), {}
    for p in peers:
        for fd, events in p.polled().items():
            poll.register(fd, events)
            who[fd] = p
    for p in programs:
        if p.open:
            poll.register(p.proc.stdout, select.POLLIN)
            who[p.proc.stdout.fileno()] = p
    for fd, mask in poll.poll(seconds * 1000):
        who[fd].handle(fd, mask)


def wait(what, ready, limit=20):
    end = time.monotonic() + limit
    while not ready():
        for p in programs:
            if not p.open and not p.leaving:
                # A refused keymap of the compositor names the declaration here.
                last = (p.lines[-1:] or [""])[0][:400]
                raise Fail(f"{what}: the program {p.name} ended with {p.proc.wait()}: {last}")
        if time.monotonic() >= end:
            raise Fail(f"{what}: not within {limit} s")
        pump()


def expect(what, truth):
    if not truth:
        raise Fail(what)


def xdo(*args):
    subprocess.run(["xdotool", *args], env=ENV, check=True, timeout=10)


class Program:
    """The fixture. It has the keyboard when it starts, and again when the windows after it are gone."""

    def __init__(self, name, most=MOST):
        self.name, self.lines, self.now, self.focused = name, [], {}, 0
        self.rest, self.open, self.leaving = b"", True, False
        self.keys = self.clicks = self.refusals = 0
        self.proc = subprocess.Popen([fields, SOCKET, str(int(WINDOW * 1000)), str(most)], env=ENV, cwd=root,
                                     stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        programs.append(self)
        wait(f"start of {name}", lambda: self.focused == 1)

    def handle(self, fd, _mask):
        part = os.read(fd, 65536)
        self.open = bool(part)
        *lines, self.rest = (self.rest + part).split(b"\n")
        for line in lines:
            text = line.decode()
            self.lines.append(text)
            key, _, value = text.partition("=")
            self.now[key] = value
            self.focused += text == "focus=true"

    def press(self, *combinations):
        """Return when the program has heard the release of every key, so it has done its work."""
        self.keys += sum(len(c.split("+")) for c in combinations)
        xdo("key", *combinations)
        wait(f"{self.name} hears {' '.join(combinations)}", lambda: int(self.now.get("keys", 0)) >= self.keys)

    def click(self, row):
        """Weston looks for the window below the pointer only when it moves, and knows a new window only
        after it has drawn. So move beside the buttons until this program has the pointer."""
        end, side = time.monotonic() + 20, 0
        while self.now.get("over") != "true":
            if time.monotonic() > end:
                raise Fail(f"{self.name} does not get the pointer")
            side ^= 1
            xdo("mousemove", str(30 + side), "240")
            pump()
        self.clicks += 1
        xdo("mousemove", "320", str(ROWS[row]), "click", "1")
        wait(f"{self.name} hears a click in the row {row}", lambda: int(self.now.get("clicks", 0)) >= self.clicks)

    def focus(self, field):
        self.click(field)
        self.press("End")

    def paste(self):
        """A field loses the focus with its window, so it needs a click first."""
        self.focus("line")
        self.press("ctrl+v")

    def shows(self, what, key, text, limit=20):
        wait(f"{what}: {key} should be {text[:40]!r}", lambda: self.now.get(key) == text, limit)

    def heard(self, what, text, limit=20):
        self.shows(what, "heard", text, limit)
        del self.now["heard"]

    def descriptors(self):
        return len(os.listdir(f"/proc/{self.proc.pid}/fd"))

    def quit(self):
        """Every refusal must be one that a check expected."""
        self.leaving = True
        xdo("key", "Escape")
        wait(f"end of {self.name}", lambda: not self.open)
        code, last = self.proc.wait(timeout=10), self.lines[-1]
        want = f"stats refused={self.refusals} code=0 disconnected=false "
        expect(f"end of {self.name}: exit {code}, {last!r}, expected {want!r}", code == 0 and last.startswith(want))


def another():
    peers.append(Peer(SOCKET))
    return peers[-1]


def show(p):
    p.show()
    wait("a peer gets the keyboard", lambda: p.serial is not None and p.told)


def hide(p, program):
    """The peer's window goes, and the program below it has the keyboard again."""
    before = program.focused
    p.hide()
    wait(f"{program.name} gets the keyboard back", lambda: program.focused > before)


def end(p):
    p.end()
    peers.remove(p)


def offer(program, data, **how):
    """Another program that owns the clipboard. Its window is gone, the program has the keyboard."""
    p = another()
    show(p)
    told = p.told
    p.copy(data, **how)
    wait("the peer owns the clipboard", lambda: p.told > told and p.offer)
    hide(p, program)
    return p


def fetch(p, what, limit=20):
    r = p.read()
    expect(f"{what}: there is a text to read", r)
    wait(f"{what}: the end of a read", lambda: r.ended, limit)
    return bytes(r.got)


def clipboard(program, what, data):
    """What any other program finds on the clipboard now."""
    p = another()
    show(p)
    got = fetch(p, what)
    hide(p, program)
    end(p)
    expect(f"{what}: another program reads {got[:40]!r} ({len(got)} bytes), expected {data[:40]!r}", got == data)


def ok(what):
    print(f"  ok {what} ({time.monotonic() - began:.1f} s)", flush=True)


def ordinary(a):
    a.focus("line")
    a.press(*"word")
    a.shows("typed", "line", "word")
    a.press("ctrl+a", "ctrl+c")
    clipboard(a, "copy from a field", b"word")
    ok("copy from a field")

    p = offer(a, "pasted é".encode())
    a.paste()
    a.shows("paste into a field", "line", "wordpasted é")
    ok("paste into a field")
    end(p)

    a.press("ctrl+a", *"from", "ctrl+a", "ctrl+c")
    b = Program("B")
    b.paste()
    b.shows("copied in A, pasted in B", "line", "from")
    b.focus("area")
    b.press(*"back", "ctrl+a", "ctrl+c")
    clipboard(b, "copy from the editor of B", b"back")
    # B ends, and with it its source. A then reads what Weston kept, and only after Weston has said so.
    b.quit()
    clipboard(a, "Weston keeps the text of B", b"back")
    a.focus("line")
    a.press("ctrl+a", "ctrl+v")
    a.shows("copied in B, pasted in A", "line", "back")
    ok("two programs, one to the other and back")

    a.press("ctrl+a", *"cut", "ctrl+a", "ctrl+x")
    a.shows("cut", "line", "")
    clipboard(a, "cut", b"cut")
    a.focus("area")
    a.press(*"lines", "ctrl+a", "ctrl+x")
    a.shows("cut in the editor", "area", "")
    clipboard(a, "cut in the editor", b"lines")
    ok("cut, in a field and in the editor")

    a.focus("secret")
    a.press(*"key")
    a.shows("typed a password", "secret", "key")
    a.press("ctrl+a", "ctrl+c", "ctrl+a", "ctrl+x")
    clipboard(a, "copy and cut in a secure field", b"lines")
    a.focus("secret")
    a.press("ctrl+v")
    a.shows("a secure field keeps its text and takes a paste", "secret", "keylines")
    ok("a secure field")


def commands(a):
    a.click("Copy")
    a.click("Paste")
    a.heard("a click on Paste", "by a click")
    clipboard(a, "a click on Copy", b"by a click")
    ok("the commands by a click")

    a.click("Twice")
    a.click("Paste")
    a.heard("two copies from one click", "the second")
    clipboard(a, "two copies from one click", b"the second")
    # The button that was clicked has the focus, and Twice is the one after it.
    a.click("Copy")
    a.press("Tab", "space")
    clipboard(a, "two copies from one key", b"the second")
    ok("two copies from one click, and from one key")


def large(a):
    a.click("Long")
    start = time.monotonic()
    a.click("Paste")
    a.heard("3 MiB to itself", f"#{len(LONG)} long", 5)
    took = time.monotonic() - start
    p = another()
    show(p)
    expect("3 MiB to another program", fetch(p, "3 MiB to another program") == LONG)
    ok(f"3 MiB to itself in {took:.2f} s, and to another program")

    status = Path(f"/proc/{a.proc.pid}/status").read_text()
    ignored = int(status.split("SigIgn:")[1].split()[0], 16)
    expect("the fixture must not ignore SIGPIPE", not ignored >> (signal.SIGPIPE - 1) & 1)
    r = p.read(held=True)
    wait("a reader that never reads: its pipe is full", lambda: 2 * r.waiting()[0] >= r.waiting()[1])
    r.close()
    a.refusals += 1
    expect("the next reader gets the text", fetch(p, "the next reader") == LONG)
    ok("a reader that never reads, then ends; the next one gets the text")

    # The ninth has to end while the others still wait, so none of them reads before.
    nine = [p.read(held=i < 8) for i in range(9)]
    wait("nine readers: the ninth ends", lambda: nine[8].ended)
    expect("nine readers: the ninth gets an empty text", not nine[8].got)
    a.refusals += 1
    for r in nine:
        r.held = False
    wait("nine readers: the others end", lambda: all(r.ended for r in nine))
    expect("nine readers: eight get the text", all(r.got == LONG for r in nine[:8]))
    hide(p, a)
    end(p)
    ok("nine readers at once")


def owners(a):
    a.focus("line")
    a.press("ctrl+a", "x")

    def next_paste(what, old):
        q = offer(a, b"n")
        a.paste()
        a.shows(f"{what}, then a paste", "line", old + "n")
        end(q)

    # Weston's own copy is the first `send`, the program's read the second.
    p = offer(a, b"", hold=True)
    start = time.monotonic()
    a.paste()
    wait("the program asks the owner", lambda: len(p.sinks) == 2)
    wait("the program gives up on an owner that never writes", lambda: p.sinks[1].gone)
    took = time.monotonic() - start
    expect(f"an owner that never writes: refused after {took:.1f} s, not {WINDOW:.0f}", took > WINDOW - 0.1)
    a.refusals += 1
    next_paste("an owner that never writes", "x")
    end(p)
    ok(f"an owner that never writes, refused after {took:.1f} s; the next paste works")

    # It ends inside the character é.
    p = offer(a, b"half \xc3", hold=True)
    a.paste()
    wait("the program asks the owner", lambda: len(p.sinks) == 2 and not any(s.left for s in p.sinks))
    end(p)
    a.refusals += 1
    next_paste("an owner that ends inside a character", "xn")
    # Between two characters nobody can tell this from a whole text (M7, D11).
    p = offer(a, b"half ", hold=True)
    a.paste()
    wait("the program asks the owner", lambda: len(p.sinks) == 2 and not any(s.left for s in p.sinks))
    end(p)
    a.shows("an owner that ends between two characters", "line", "xnnhalf ")
    ok("an owner that ends in the middle; the next paste works")

    p = offer(a, b"bad \xff\xfe")
    a.paste()
    a.refusals += 1
    next_paste("not UTF-8", "xnnhalf ")
    end(p)
    ok("not UTF-8")


class Hold:
    """Keys that go down now and stay down. Weston tells only of one press and one release, whatever the X
    server repeats, and the fixture counts apart what the driver marked as a repeat."""

    def __init__(self, program, what, *keys):
        self.program, self.what, self.down = program, what, list(keys)
        self.repeats, self.presses = self.count("repeats"), self.count("presses") + len(keys)
        self.start, self.seen = time.monotonic(), 0
        xdo("keydown", *keys)

    def count(self, key):
        return int(self.program.now.get(key, 0))

    def made(self):
        return self.count("repeats") - self.repeats

    def until(self, repeats):
        """Wait for this many repeats. None may come before its time; how late one is depends on the machine."""
        while self.seen < repeats:
            wait(f"{self.what}: repeat {self.seen + 1}", lambda: self.made() > self.seen, 5)
            took = time.monotonic() - self.start
            # Several lines may come at once, and then the last one says the most.
            self.seen = self.made()
            least = DELAY / 1000 + (self.seen - 1) / RATE
            expect(f"{self.what}: repeat {self.seen} after {took:.3f} s, not before {least:.3f}", took >= least)

    def press(self, key):
        self.down.append(key)
        self.presses += 1
        xdo("keydown", key)
        wait(f"{self.what}: hears {key}", lambda: self.count("presses") == self.presses)

    def release(self, *keys):
        """Return the number of repeats when the program has heard the release."""
        for key in keys:
            self.down.remove(key)
        self.program.keys += len(keys)
        xdo("keyup", *keys)
        wait(f"{self.what}: hears the release", lambda: self.count("keys") >= self.program.keys)
        # The line of the last release: a repeat after it would be in `lines` already.
        lines = self.program.lines
        after = lines[lines.index(f"keys={self.program.keys}"):]
        expect(f"{self.what}: a repeat after the release", not any(x.startswith("repeats=") for x in after))
        return self.made()

    def quiet(self, seconds=3.5 / RATE):
        """No repeat comes for this long, and no press that the script did not make."""
        made, end = self.made(), time.monotonic() + seconds
        while time.monotonic() < end:
            pump()
            expect(f"{self.what}: a repeat too many", self.made() == made)
        expect(f"{self.what}: {self.count('presses')} presses, expected {self.presses}",
               self.count("presses") == self.presses)


def held(a):
    p = another()
    show(p)
    expect(f"Weston asks for {p.pace}, not {(RATE, DELAY)}", p.pace == (RATE, DELAY))
    hide(p, a)
    end(p)

    def line():
        return a.now["line"]

    a.focus("line")
    a.press("ctrl+a", "x")
    h = Hold(a, "a held letter", "a")
    h.until(3)
    n = h.release("a")
    h.quiet()
    a.shows("a held letter", "line", "x" + "a" * (1 + n))
    ok(f"a held letter: {n} repeats at {RATE} a second after {DELAY} ms, none after the release")

    a.press(*"bcdefghijklmnopqrstuvwxyz")
    before = line()
    h = Hold(a, "a held Backspace", "BackSpace")
    h.until(3)
    n = h.release("BackSpace")
    h.quiet()
    a.shows("a held Backspace", "line", before[:max(0, len(before) - 1 - n)])
    ok(f"a held Backspace: {1 + n} letters gone, none after the release")

    a.press("ctrl+a", "x")
    h = Hold(a, "Shift with a held letter", "a")
    h.until(1)
    h.press("shift")
    shifted = time.monotonic()
    h.until(h.made() + 2)
    n = h.release("a")
    # Shift stays down for longer than the delay.
    h.quiet(max(0, shifted + DELAY / 1000 - time.monotonic()) + 2.5 / RATE)
    h.release("shift")
    h.quiet(0)
    text = line()
    small = len(text) - len(text.lstrip("xa"))
    expect(f"Shift with a held letter: {text!r} after {n} repeats",
           text == "x" + "a" * (small - 1) + "A" * (2 + n - small) and 2 < small < 2 + n)
    ok(f"a held Shift: no text and no repeat of its own, and the held letter goes on, as {text!r}")

    a.press("ctrl+a", "x")
    h = Hold(a, "the keyboard goes while a key is held", "a")
    h.until(1)
    p = another()
    show(p)
    wait("the program loses the keyboard", lambda: a.now["focus"] == "false")
    n = h.made()
    text = "x" + "a" * (1 + n)
    a.shows("the keyboard goes while a key is held", "line", text)
    h.quiet()
    hide(p, a)
    end(p)
    # The key is still down. The field has the focus again, and longer than the delay.
    a.click("line")
    h.quiet(DELAY / 1000 + 1.5 / RATE)
    expect("the keyboard is back: no text without a new press", line() == text)
    xdo("keyup", "a")
    a.press("End", "b")
    a.shows("the keyboard is back: a new press", "line", text + "b")
    ok("the keyboard goes while a key is held: the repeats end, and none comes when it is back")

    # The keys of a held paste do nothing while a paste is open (`field_paste_held`), else each asks again.
    p = offer(a, b"p", hold=True)
    a.focus("line")
    a.press("ctrl+a", "x")
    h = Hold(a, "a held paste key, no answer yet", "ctrl", "v")
    h.until(3)
    expect(f"a held paste key asks once while the owner is silent, not {len(p.sinks) - 1} times",
           len(p.sinks) == 2 and not p.sinks[1].gone)
    h.release("v", "ctrl")
    end(p)
    a.shows("a held paste key, one answer", "line", "xp")
    h.quiet()
    p = offer(a, b"p")
    a.focus("line")
    a.press("ctrl+a", "x")
    h = Hold(a, "a held paste key", "ctrl", "v")
    h.until(3)
    n = h.release("v", "ctrl")
    h.quiet()
    text = line()
    expect(f"a held paste key: {text!r} after {n} repeats", text == "x" + "p" * (len(text) - 1) and 3 <= len(text) <= 2 + n)
    end(p)
    ok(f"a held paste key: once while the owner is silent, {len(text) - 1} times for {1 + n} with answers")


def limit(a):
    c = Program("C", 1000)
    p = offer(c, b"y" * 1001)
    c.paste()
    c.refusals += 1
    q = offer(c, "é".encode() * 50)
    c.paste()
    c.shows("one byte over the limit, then a paste", "line", "é" * 50)
    c.click("Paste")
    c.heard("the same by the command", "é" * 50)
    end(p)
    end(q)
    p = offer(c, b"z" * 1000)
    c.click("Paste")
    c.heard("as much as the limit", "#1000 other")
    end(p)
    before = a.focused
    c.quit()
    wait("A gets the keyboard back", lambda: a.focused > before)
    ok("one byte over the limit, and as much as the limit")


def wl_clipboard(a):
    def tool(name, *args):
        """In the foreground, so that it is ours to end."""
        out = open(root / name, "w+b")
        proc = subprocess.Popen(["/usr/bin/" + name, *args], env=dict(ENV, WAYLAND_DISPLAY="clip"), cwd=root,
                                stdin=subprocess.DEVNULL, stdout=out, stderr=out)
        tools.append(proc)
        return proc, out

    before = a.focused
    copy, _ = tool("wl-copy", "--foreground", "from wl-copy")
    wait("wl-copy takes the keyboard and gives it back", lambda: a.focused > before)
    a.focus("line")
    a.press("ctrl+a", "ctrl+v")
    a.shows("wl-copy, then a paste", "line", "from wl-copy")
    a.press("ctrl+a", *"tool", "ctrl+a", "ctrl+c")
    # Its text is not on the clipboard any more, so it ends by itself.
    wait("wl-copy loses the clipboard", lambda: copy.poll() is not None)
    before = a.focused
    paste, out = tool("wl-paste", "--no-newline")
    wait("wl-paste ends", lambda: paste.poll() is not None)
    out.seek(0)
    got = out.read()
    expect(f"wl-paste: exit {paste.returncode}, {got!r}", (paste.returncode, got) == (0, b"tool"))
    wait("A gets the keyboard back", lambda: a.focused > before)
    ok("wl-copy and wl-paste")


def stale(a):
    """The last check with this compositor: later copies are older than this one as well."""
    p = offer(a, b"newer", ahead=1 << 20)
    a.focus("line")
    a.press("ctrl+a", *"older", "ctrl+a", "ctrl+c", "End", "ctrl+v")
    a.shows("a stale serial", "line", "oldernewer")
    expect("a stale serial: the peer lost the clipboard", not p.cancelled)
    end(p)
    ok("a stale serial: the paste gives the text of the newer owner")


def quietly(p):
    if p.poll() is None:
        p.terminate()
        try:
            p.wait(timeout=5)
        except subprocess.TimeoutExpired:
            p.kill()
            p.wait()


began = time.monotonic()
(root / "weston.ini").write_text(f"[keyboard]\nrepeat-rate={RATE}\nrepeat-delay={DELAY}\n")
weston = subprocess.Popen(shared["weston_args"](root, "clip", root / "weston.ini"), cwd=root, env=ENV)
try:
    limit_ = time.monotonic() + 20
    while not Path(SOCKET).is_socket():
        if weston.poll() is not None or time.monotonic() > limit_:
            raise Fail("Weston did not start")
        time.sleep(0.03)
    # The X server gives keys to the window below the pointer.
    xdo("mousemove", "320", "470")
    a = Program("A")
    a.press("End")
    descriptors = a.descriptors()
    ordinary(a)
    commands(a)
    large(a)
    owners(a)
    held(a)
    limit(a)
    if os.access("/usr/bin/wl-copy", os.X_OK) and os.access("/usr/bin/wl-paste", os.X_OK):
        wl_clipboard(a)
    else:
        print("  not checked: wl-copy and wl-paste (install wl-clipboard)")
    stale(a)
    wait(f"A has {a.descriptors()} descriptors open, {descriptors} at the start",
         lambda: a.descriptors() == descriptors)
    a.quit()
    ok(f"every descriptor closed, and exactly the {a.refusals} expected refusals counted")
    print("wayland-clipboard: OK")
except Exception as error:
    print(f"wayland-clipboard: FAIL {error or type(error).__name__}", file=sys.stderr)
    if not isinstance(error, (Fail, subprocess.SubprocessError)):
        import traceback
        traceback.print_exc()
    # The programs lose their compositor and say what they counted.
    quietly(weston)
    limit_ = time.monotonic() + 5
    while any(p.open for p in programs) and time.monotonic() < limit_:
        peers.clear()
        pump()
    for p in programs:
        print(f"-- {p.name} (exit {p.proc.poll()}):", *p.lines[-60:], p.rest.decode(errors="replace"),
              sep="\n", file=sys.stderr)
    log = root / "weston.log"
    print("-- Weston:", log.read_text() if log.exists() else "no log", sep="\n", file=sys.stderr)
    sys.exit(1)
finally:
    for p in [p.proc for p in programs] + tools + [weston]:
        quietly(p)
PY
