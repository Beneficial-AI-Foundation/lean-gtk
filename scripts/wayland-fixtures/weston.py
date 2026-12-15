"""Compare the private kiosk shell's output to the two headless fronts (Plan §4.10)."""

from contextlib import contextmanager
import os
from pathlib import Path
import runpy
import select
import shutil
import signal
import struct
import subprocess
import sys
import tempfile
import time
import zlib

png = runpy.run_path("scripts/png-check.py")


@contextmanager
def running(*args, **kwargs):
    process = subprocess.Popen(*args, **kwargs)
    try:
        yield process
    finally:
        if process.poll() is None:
            process.terminate()
            try:
                process.wait(timeout=3)
            except subprocess.TimeoutExpired:
                process.kill()
                process.wait()


def rgb(data):
    pixels = bytearray(data)
    del pixels[3::4]
    return pixels


def screenshot(tool, env):
    # Each capture has its own directory even on versions naming by second.
    with tempfile.TemporaryDirectory(dir=env["XDG_RUNTIME_DIR"]) as folder:
        subprocess.run([tool], cwd=folder, env=env, check=True, timeout=4)
        [image] = Path(folder).glob("*.png")
        chunks = png["read_chunks"](image.read_bytes())
    w, h, bits, colour, compression, filt, interlace = struct.unpack(">IIBBBBB", chunks[0][1])
    if (w, h, bits, compression, filt, interlace) != (640, 480, 8, 0, 0, 0) or colour not in (2, 6):
        raise RuntimeError("unexpected Weston screenshot format")
    stream = b"".join(data for tag, data in chunks if tag == b"IDAT")
    data, _ = png["unfilter"](zlib.decompress(stream), w, h, 3 if colour == 2 else 4)
    return data if colour == 2 else rgb(data)


def observe(stage, tool, env, root, client):
    expected = rgb((root / (stage + ".rgba")).read_bytes())
    deadline = time.monotonic() + 5
    while client.poll() is None and time.monotonic() < deadline:
        if screenshot(tool, env) == expected:
            print(f"wayland-smoke: {stage} 640x480 pixels match headless", flush=True)
            return
        time.sleep(.04)
    raise RuntimeError(f"Weston output did not match {stage} headless image")


def exercise(root):
    # No inherited sockets, display, bus or configuration. Debug capture
    # is enabled only on this private socket and only with a screenshot tool.
    env = dict(PATH=os.environ["PATH"], HOME=str(root), XDG_RUNTIME_DIR=str(root))
    tool = shutil.which("weston-screenshooter")
    socket = root / "gtk-test"
    args = ["weston", "--backend=headless-backend.so", "--use-pixman",
            "--shell=kiosk-shell.so", "--width=640", "--height=480",
            "--idle-time=0", "--no-config", "--socket=" + socket.name,
            "--log=" + str(root / "weston.log")]
    if tool:
        args.append("--debug")
    else:
        print("wayland-smoke: no weston-screenshooter, checking uploads without readback", flush=True)
    with running(args, cwd=root, env=env) as weston:
        deadline = time.monotonic() + 6
        while not socket.is_socket():
            if weston.poll() is not None or time.monotonic() >= deadline:
                raise RuntimeError("headless Weston failed to start")
            time.sleep(.03)
        with running([sys.argv[1], str(socket)], cwd=root, env=env, stdin=subprocess.PIPE,
                     stdout=subprocess.PIPE, text=True) as client:
            ready, _, _ = select.select([client.stdout], [], [], 15)
            if not ready or client.stdout.readline() != "initial\n":
                raise RuntimeError("missing initial application effect")
            capture_env = dict(env, WAYLAND_DISPLAY=socket.name)
            # Even an unsupported screenshot binary must not prevent
            # exercising the update and checking the worker's shutdown.
            failure = None
            for stage in ("initial", "updated"):
                if stage == "updated":
                    client.stdin.write("update\n")
                    client.stdin.flush()
                if tool and failure is None:
                    try:
                        observe(stage, tool, capture_env, root, client)
                    except Exception as error:
                        failure = error
            output, _ = client.communicate(timeout=10)
            if client.returncode != 0 or "uploads, update and shutdown OK" not in output:
                raise RuntimeError(f"Wayland client failed: {output}")
            if weston.poll() is not None:
                raise RuntimeError("Weston exited before client cleanup")
            print(output, end="", flush=True)
            if failure:
                raise failure


def terminate(signum, _frame):
    # Unwind both subprocess contexts if the job is cancelled.
    raise SystemExit(128 + signum)


signal.signal(signal.SIGTERM, terminate)
with tempfile.TemporaryDirectory(prefix="lgtk-weston.", dir="/tmp") as folder:
    root = Path(folder)
    try:
        exercise(root)
    except Exception:
        if (root / "weston.log").exists():
            print((root / "weston.log").read_text(), file=sys.stderr)
        raise
