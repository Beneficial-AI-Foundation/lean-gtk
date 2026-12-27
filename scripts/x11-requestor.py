"""A program that asks for the clipboard text and closes, for scripts/x11-clipboard.sh.

Run with python3 -I inside scripts/with-xvfb.sh.
  ask   closes right after the question
  part  closes after it took the first part of a long (INCR) text
"""
import ctypes as c
import os
import sys
import time

display = os.environ.get("DISPLAY")
if not display or os.environ.get("LGTK_XVFB") != f"{display}:{os.environ.get('XAUTHORITY')}":
    raise SystemExit("x11-requestor: requires scripts/with-xvfb.sh")
if sys.argv[1:] not in (["ask"], ["part"]):
    raise SystemExit("usage: x11-requestor.py ask|part")

I, U, L, D = c.c_int, c.c_ulong, c.c_long, c.c_void_p
x = c.CDLL("libX11.so.6")


def bind(name, result, *args):
    func = getattr(x, "X" + name)
    func.argtypes = args
    func.restype = result
    return func


d = bind("OpenDisplay", D, c.c_char_p)(None)
if not d:
    raise SystemExit("x11-requestor: cannot open the private display")
root = bind("DefaultRootWindow", U, D)(d)
intern = bind("InternAtom", U, D, c.c_char_p, I)
create = bind("CreateSimpleWindow", U, D, U, I, I, c.c_uint, c.c_uint, c.c_uint, U, U)
destroy = bind("DestroyWindow", I, D, U)
# The server gives a new client the IDs of one that closed. Leave some out, so that a late
# answer to the last test process does not reach this one.
for _ in range(1 + os.getpid() % 997):
    destroy(d, create(d, root, 0, 0, 1, 1, 0, 0, 0))
window = create(d, root, 0, 0, 1, 1, 0, 0, 0)
pending = bind("Pending", I, D)
next_event = bind("NextEvent", I, D, D)
event = (L * 24)()
answer = intern(d, b"LGTK_TEST_ANSWER", 0)
bind("ConvertSelection", I, D, U, U, U, U, U)(
    d, intern(d, b"CLIPBOARD", 0), intern(d, b"UTF8_STRING", 0), answer, window, 0)
bind("Flush", I, D)(d)
if sys.argv[1] == "part":
    end = time.monotonic() + 8
    while True:
        if time.monotonic() > end:
            raise SystemExit("x11-requestor: no answer")
        if not pending(d):
            time.sleep(0.002)
            continue
        next_event(d, event)
        if c.cast(event, c.POINTER(I))[0] == 31:  # SelectionNotify
            break
    # Deleting the announcement asks for the first part.
    bind("DeleteProperty", I, D, U, U)(d, window, answer)
    bind("Flush", I, D)(d)
bind("CloseDisplay", I, D)(d)
