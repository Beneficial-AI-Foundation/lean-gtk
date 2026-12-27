"""What the X server sends for AltGr and for a second layout (issue #48, docs/requests-plan-2.md §4.2).

Run with python3 -I inside scripts/with-xvfb.sh:
  scripts/with-xvfb.sh python3 -I scripts/xkb-probe.py de de,ru us,de

For each layout it prints the core key table of some keys, the modifier table, and the state of a
key press as two clients see it: one that never turned XKB on (as lean-gtk before task 24.2) and one
that did. It changes the layout of the display, so it refuses any display but the private one.
"""
import ctypes as c, os, shutil, subprocess, sys, time

display = os.environ.get("DISPLAY")
if not display or os.environ.get("LGTK_XVFB") != f"{display}:{os.environ.get('XAUTHORITY')}":
    raise SystemExit("xkb-probe: requires scripts/with-xvfb.sh")
if not shutil.which("setxkbmap"):
    print("xkb-probe: setxkbmap not found, skipped")
    raise SystemExit(0)
I, U, L, D = c.c_int, c.c_ulong, c.c_long, c.c_void_p
x = c.CDLL("libX11.so.6"); t = c.CDLL("libXtst.so.6")
def bind(lib, name, result, *args):
    f = getattr(lib, name); f.argtypes = args; f.restype = result; return f
opend = bind(x, "XOpenDisplay", D, c.c_char_p)
root_of = bind(x, "XDefaultRootWindow", U, D)
select = bind(x, "XSelectInput", I, D, U, L)
pending = bind(x, "XPending", I, D)
nextev = bind(x, "XNextEvent", I, D, D)
sync = bind(x, "XSync", I, D, I)
getmap = bind(x, "XGetKeyboardMapping", c.POINTER(U), D, c.c_ubyte, I, c.POINTER(I))
class ModMap(c.Structure):
    _fields_ = [("max", I), ("codes", c.POINTER(c.c_ubyte))]
getmod = bind(x, "XGetModifierMapping", c.POINTER(ModMap), D)
symname = bind(x, "XKeysymToString", c.c_char_p, U)
fake = bind(t, "XTestFakeKeyEvent", I, D, c.c_uint, I, U)
lock = bind(x, "XkbLockGroup", I, D, c.c_uint, c.c_uint)
class KeyEvent(c.Structure):
    _fields_ = [("type", I), ("serial", U), ("send", I), ("display", D), ("window", U), ("root", U),
                ("sub", U), ("time", U), ("x", I), ("y", I), ("xr", I), ("yr", I), ("state", c.c_uint),
                ("keycode", c.c_uint), ("same", I)]
class Ev(c.Union):
    _fields_ = [("type", I), ("key", KeyEvent), ("pad", L * 24)]

os.environ["XKB_DISABLE"] = "1"
plain = opend(None)            # no XKB
del os.environ["XKB_DISABLE"]
aware = opend(None)            # Xlib turns XKB on
ctl = opend(None)
for d in (plain, aware):
    select(d, root_of(d), 1)   # KeyPressMask
    sync(d, 0)

def name(k):
    s = symname(k); return s.decode() if s else ("0" if k == 0 else hex(k))
def table(d):
    n = I(0); m = getmap(d, 8, 248, c.byref(n)); w = n.value
    rows = {code: [m[(code - 8) * w + i] for i in range(w)] for code in range(8, 256)}
    return w, rows
def drain(d):
    out = []
    while pending(d):
        e = Ev(); nextev(d, c.byref(e))
        if e.type == 2: out.append((e.key.keycode, e.key.state))
    return out
def press(codes):
    for k in codes: fake(ctl, k, 1, 0)
    for k in reversed(codes): fake(ctl, k, 0, 0)
    sync(ctl, 0); time.sleep(0.15)
    sync(plain, 0); sync(aware, 0)
    a = [(k, hex(s)) for k, s in drain(plain) if k == codes[-1]]
    b = [(k, hex(s)) for k, s in drain(aware) if k == codes[-1]]
    return a, b

for layout in sys.argv[1:]:
    subprocess.run(["setxkbmap", layout], check=True); time.sleep(0.3)
    for d in (plain, aware, ctl): sync(d, 0)
    drain(plain); drain(aware)
    w, rows = table(plain)
    print(f"== layout {layout}: {w} keysyms per keycode")
    for code in (24, 26, 38, 11, 16, 108, 92, 203):
        print(f"  keycode {code}:", " ".join(name(k) for k in rows[code]))
    mm = getmod(plain).contents
    for r in range(8):
        codes = [mm.codes[r * mm.max + i] for i in range(mm.max) if mm.codes[r * mm.max + i]]
        print(f"  modifier row {r}:", ", ".join(f"{k}={name(rows[k][0])}" for k in codes))
    l3 = [k for k, v in rows.items() if v[0] == 0xfe03]
    print("  ISO_Level3_Shift keycodes:", l3)
    for group in (0, 1) if "," in layout else (0,):
        lock(ctl, 0x100, group); sync(ctl, 0); time.sleep(0.2)
        print(f"  group {group+1}: Q            no-XKB {press([24])[0]}  XKB {press([24])[1]}")
        print(f"  group {group+1}: AltGr+Q      no-XKB {press([l3[0], 24])[0]}  XKB {press([l3[0], 24])[1]}")
        print(f"  group {group+1}: Shift+AltGr+Q no-XKB {press([50, l3[0], 24])[0]}  XKB {press([50, l3[0], 24])[1]}")
    lock(ctl, 0x100, 0); sync(ctl, 0)
