"""Which events report a change of the keyboard layout, with and without the XKB extension?

Run with scripts/with-xvfb.sh python3 -I scripts/xkb-notify-probe.py. The three clients speak the
protocol on a bare socket, because Xlib turns XKB on by itself. See docs/requests-plan-2.md, 4.2.
"""
import os,shutil,socket,struct,subprocess,sys,time
if not os.environ.get("LGTK_XVFB"): sys.exit("xkb-notify-probe: requires scripts/with-xvfb.sh")
if not shutil.which("setxkbmap"): print("xkb-notify-probe: setxkbmap not found, skipped"); sys.exit(0)
disp=os.environ["DISPLAY"]; num=disp.split(":")[1].split(".")[0]
raw=open(os.environ["XAUTHORITY"],"rb").read(); i=0; cookie=b""
while i<len(raw):
    i+=2; f=[]
    for _ in range(4):
        n=struct.unpack(">H",raw[i:i+2])[0]; f.append(raw[i+2:i+2+n]); i+=2+n
    if f[2]==b"MIT-MAGIC-COOKIE-1": cookie=f[3]
def rd(s,n):
    b=b""
    while len(b)<n:
        c=s.recv(n-len(b)); assert c; b+=c
    return b
def client(xkb,select=0):
    s=socket.socket(socket.AF_UNIX); s.connect("/tmp/.X11-unix/X"+num)
    nm=b"MIT-MAGIC-COOKIE-1"
    s.sendall(struct.pack("<BxHHHHxx",108,11,0,len(nm),len(cookie))+nm+b"\0"*(-len(nm)%4)+cookie)
    h=rd(s,8); assert h[0]==1; rd(s,4*struct.unpack("<H",h[6:8])[0])
    if xkb:
        n=b"XKEYBOARD"; s.sendall(struct.pack("<BxHHxx",98,2+3,len(n))+n+b"\0"*3)
        r=rd(s,32); assert r[8]; op,ev=r[9],r[10]
        s.sendall(struct.pack("<BBHHH",op,0,2,1,0)); r=rd(s,32); assert r[1],"XKB refused"
        if select:  # SelectEvents: affectWhich=clear=0 -> selectAll for NewKeyboard|Map
            s.sendall(struct.pack("<BBHHHHHHH",op,1,4,0x100,3,0,3,0xff,0xff))
    return s
def events(s):
    s.settimeout(0.7); out=[]
    try:
        while True:
            e=rd(s,32); k=e[0]&127
            out.append({34:f"MappingNotify({e[4]})",0:f"ERROR({e[1]})"}.get(k,f"xkb({e[1]})" if k>=64 else str(k)))
    except TimeoutError: pass
    return out
cs={"no XKB":client(0),"XKB":client(1),"XKB + SelectEvents":client(1,1)}
for s in cs.values(): print("start",events(s))
def show(what):
    for n,s in cs.items():
        ev=events(s); print(f"{what:22} {n:20} {len(ev):3} {sorted(set(ev))}")
for lay in ("de","us,de"):
    subprocess.run(["setxkbmap",lay],check=True); time.sleep(.5); show("setxkbmap "+lay)
# One key changed with ChangeKeyboardMapping, the request that xmodmap sends, on a client of its own.
one=client(0); one.sendall(struct.pack("<BBHBBxxII",100,1,4,24,2,0x7a,0x5a)); time.sleep(.3); show("one key changed")
