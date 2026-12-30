"""The cases of scripts/test-profile-evidence.sh: test-profile-evidence.py FOLDER [USER GROUP].

With USER and GROUP it runs as root, in a mount namespace where /opt is empty, and installs the set there.
"""
import contextlib
import copy
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True  # a new folder in the checkout would make it dirty
ROOT = Path(__file__).resolve().parents[1]
WORK = Path(sys.argv[1])
USER = sys.argv[2:4]
CHECKOUT, SET = WORK / "checkout", Path("/opt/lean-gtk") if USER else WORK / "set"
EVIDENCE = WORK / "evidence.json"
passed = failed = 0


def check(name, ok, detail=""):
    global passed, failed
    passed, failed = passed + bool(ok), failed + (not ok)
    if not ok:
        print(f"  FAIL {name}: {detail}")


def run(*command, ok=True, home="home"):
    """As the user, never as root."""
    become = ["setpriv", "--reuid", USER[0], "--regid", USER[1], "--clear-groups"] if USER else []
    env = {**os.environ, "PATH": f"{WORK}/bin:{os.environ['PATH']}", "HOME": str(WORK / home)}
    p = subprocess.run([*become, *map(str, command)], capture_output=True, text=True, cwd=CHECKOUT, env=env)
    if ok and p.returncode:
        raise SystemExit(f"test-profile-evidence: {command}: {p.stdout}{p.stderr}")
    return p


def tool(*args, **more):
    p = run(sys.executable, "-I", CHECKOUT / "scripts/profile-evidence.py", *args, ok=False, **more)
    return p.returncode, p.stdout + p.stderr


def reasons(text):
    return {x.split(":")[1].strip() for x in text.splitlines() if x.startswith("refused: ")}


def git(*args):
    return run("git", "-c", "user.name=test", "-c", "user.email=test@example.invalid", "-c", "commit.gpgsign=false", *args).stdout


def expect(name, wanted, folder=None, evidence=None):
    """verify has to refuse, for exactly these reasons."""
    path = EVIDENCE
    if evidence is not None:
        path = WORK / "planted.json"
        path.write_text(evidence if isinstance(evidence, str) else json.dumps(evidence))
        path.chmod(0o644)
    code, text = tool("verify", folder or SET, path)
    check(name, code == 1 and reasons(text) == set(wanted) and text.rstrip().endswith('camera? "unknown"')
          and "ACCEPTED" not in text, f"exit {code}, wanted {wanted}: {text}")


def module(root):
    spec = importlib.util.spec_from_file_location("evidence", root / "scripts/profile-evidence.py")
    e = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(e)
    return e


KERNEL = module(ROOT).system()
if KERNEL["core_pattern"] != "a file":
    print("test-profile-evidence: SKIPPED, this system gives core files to a program, so every set is refused")
    sys.exit(0)
# The calls that have no control on this kernel. The fixtures come from one that has none of the four.
NEED = json.loads((ROOT / "docs/restricted-policy.json").read_text())["tests"]["controls_need"]
WITHOUT = sorted(c for c, option in NEED.items() if KERNEL["options"][option] == "not set")


def prepare():
    """A checkout of its own, so that a dirty tree of the real one does not matter, and a set built from it."""
    for d in ("bin", "checkout/docs", "checkout/apps", "checkout/LeanGtk/App", "checkout/.lake/build/bin"):
        (WORK / d).mkdir(parents=True)
    for d in ("c", "scripts"):
        shutil.copytree(ROOT / d, CHECKOUT / d, ignore=shutil.ignore_patterns("__pycache__"))
    for f in ("apps/SealedHello.lean", "LeanGtk/App/Hello.lean", "docs/restricted-policy.json", "lean-toolchain",
              ".lake/build/bin/sealed-hello"):
        shutil.copy2(ROOT / f, CHECKOUT / f)
    (CHECKOUT / ".gitignore").write_text(".lake/\n")
    # `lake build` has already run in the real checkout.
    (WORK / "bin/lake").write_text('#!/bin/sh\n[ "$*" = "build sealed-hello" ]\n')
    (WORK / "bin/lake").chmod(0o755)
    if USER:
        for p in (WORK, *WORK.rglob("*")):
            os.chown(p, int(USER[0]), int(USER[1]), follow_symlinks=False)
    git("init", "-q")
    git("add", ".")
    git("commit", "-q", "-m", "one")
    staged = WORK / "staged"
    run("scripts/restricted-hello.sh", "--stage", SET, staged)
    SET.mkdir(mode=0o755)
    for f in staged.iterdir():
        shutil.copyfile(f, SET / f.name)
        (SET / f.name).chmod(0o644 if f.suffix else 0o755)


def logs(name, change=lambda which, text: text, commit=None, end=0):
    """The results of the fixtures, as if they had come from this set."""
    folder = WORK / name
    folder.mkdir()
    digest = [subprocess.run(["sha256sum", SET / f], capture_output=True, text=True).stdout[:64] for f in ("launch", "sealed-hello")]
    head = " ".join(["evidence:", commit or git("rev-parse", "HEAD").strip(), *digest])
    for which in ("sealed", "restricted", "sanitize", "display"):
        text = (ROOT / f"scripts/profile-evidence-fixtures/{which}.log").read_text()
        text = re.sub("^  NO CONTROL.*\n", "", text, flags=re.M)
        if which == "restricted" and WITHOUT:
            text = f"  NO CONTROL, because this kernel does not have them: {' '.join(WITHOUT)}\n{text}"
        text = change(which, text.replace("@LAUNCHER@", digest[0]).replace("@PROGRAM@", digest[1]))
        (folder / f"{which}.log").write_text(f"{head}\n{text}\nevidence: exit {end}\n")
        os.chmod(folder / f"{which}.log", 0o644)
    folder.chmod(0o755)
    return folder


def records():
    code, text = tool("record", SET, EVIDENCE, "--logs", logs("logs"))
    if code:
        raise SystemExit(f"test-profile-evidence: record: {text}")
    check("the evidence does not name the checkout", str(WORK / "checkout") not in EVIDENCE.read_text())

    if USER:
        return

    def refused(name, reason, change=lambda which, text: text, **more):
        out = WORK / "none.json"
        code, text = tool("record", SET, out, "--logs", logs("logs " + name, change, **more))
        check("record, " + name, code == 1 and reasons(text) == {reason} and not out.exists(), text)

    # A set in the home folder of the user, whose path would tell the name.
    code, text = tool("record", SET, WORK / "none.json", "--logs", WORK / "logs", home=".")
    check("record, a set in the home folder", (code, reasons(text)) == (1, {"privacy"}), text)

    def swap(where, old, new):
        def change(which, text):
            if which != where:
                return text
            if old not in text:
                raise SystemExit(f"test-profile-evidence: {old!r} is not in the fixture {where}")
            return text.replace(old, new)
        return change
    refused("a failed check", "tests", swap("restricted", "interrupted: 5 checks passed, 0 failed", "interrupted: 4 checks passed, 1 failed"))
    refused("a line FAIL", "tests", swap("restricted", "test-restricted: all", "  FAIL x: y\ntest-restricted: all"))
    refused("skipped tests", "tests", lambda which, text: "test-restricted: SKIPPED, the launcher refuses this kernel (65)" if which == "restricted" else text)
    refused("an end with an error", "tests", end=1)
    refused("no list of extensions", "tests", swap("display", "number of extensions", "number"))
    refused("no tested files", "tests", lambda which, text: re.sub("^tested: .*\n", "", text, flags=re.M))
    refused("other tested files", "tests", lambda which, text: re.sub("^(tested: ).{64}", r"\g<1>" + "0" * 64, text, flags=re.M))
    refused("results of another commit", "tests", commit="0" * 40)
    if WITHOUT:
        refused("a lost line about a missing control", "skip", lambda which, text: re.sub(".*NO CONTROL.*\n", "", text))
    refused("a lost skip of sanitize.sh", "skip", lambda which, text: re.sub("  SKIPPED c/win/lgtk_wasapi.c.*\n", "", text))
    refused("a skip of the sandbox", "skip", swap("sanitize", "SKIPPED c/win/lgtk_wasapi.c:", "SKIPPED c/lgtk_seal.c:"))
    refused("a skip for another reason", "skip", swap("sanitize", "c/win/lgtk_wasapi.c: needs Windows", "c/win/lgtk_wasapi.c: too slow"))
    refused("no run of Seal.c", "tests", swap("sanitize", "Linux sandbox: filter tables, hashes, launcher checks and the seal OK", ""))
    (CHECKOUT / "new").write_text("x")
    refused("a dirty tree", "source")
    (CHECKOUT / "new").unlink()
    program = CHECKOUT / ".lake/build/bin/sealed-hello"
    data = program.read_bytes()
    program.write_bytes(data + b"\0")
    refused("a set that this checkout does not build", "source")
    program.write_bytes(data)


def edited():
    """One change of the evidence for each part."""
    good = json.loads(EVIDENCE.read_text())

    def plant(name, wanted, change):
        e = copy.deepcopy(good)
        change(e)
        if json.dumps(e) == json.dumps(good):
            raise SystemExit(f"test-profile-evidence: {name} changes nothing")
        expect(name, wanted, evidence=e)

    def put(path, value):
        def change(e):
            *way, last = path
            for k in way:
                e = e[k]
            e[last] = value
        return change
    none = "0" * 64
    plant("unknown schema", ["schema"], put(["schema"], 2))
    plant("schema true", ["schema"], put(["schema"], True))
    plant("unknown part", ["schema"], put(["more"], 1))
    for part in good:
        plant(f"no {part}", ["schema"], lambda e: e.pop(part))
    for part in good["tests"]:
        plant(f"no tests.{part}", ["schema"], lambda e: e["tests"].pop(part))
    expect("a key twice", ["schema"], evidence=json.dumps(good)[:-1] + ', "schema": 1}')
    expect("no JSON", ["schema"], evidence="{")
    plant("dirty source", ["source"], put(["source", "clean"], False))
    plant("another commit", ["source"], put(["source", "commit"], "0" * 40))
    plant("another policy", ["policy"], put(["policy"], none))
    for stage in ("stage1", "stage2"):
        plant(f"another {stage}", ["filter"], lambda e: put(["filters", stage, "bytes"], "00" + good["filters"][stage]["bytes"][2:])(e))
    plant("shared memory", ["configuration"], lambda e: put(["configuration", "start"], good["configuration"]["start"].replace("false", "true"))(e))
    plant("another environment", ["configuration"], put(["configuration", "environment"], "{ display, authority, NULL }"))
    plant("another argument form", ["configuration"], put(["configuration", "arguments"], "{ NULL }"))
    plant("another profile", ["configuration"], put(["configuration", "profile"], "⟨[.display]⟩"))
    for name in ("launcher", "program"):
        def change(e):
            e["files"][name]["sha256"] = none
            e["tests"]["sealed"]["tested"][name] = e["tests"]["restricted"]["tested"][name] = none
        plant(f"another {name}", [name], change)
    plant("another header", ["header"], put(["files", "header", "sha256"], none))
    plant("another loader", ["loader"], put(["files", "loader", "sha256"], none))
    for i in range(5):
        plant(f"another library {i}", ["library"], put(["files", "libraries", i, "sha256"], none))
    plant("a missing library", ["library"], lambda e: e["files"]["libraries"].pop())
    plant("another place", ["program"], put(["files", "program", "path"], "/none"))
    plant("another Lean", ["toolchain"], put(["toolchain", "lean"], "x"))
    plant("other flags", ["toolchain"], put(["toolchain", "launcher_flags"], "-O2"))
    for name in good["system"]:
        plant(f"another {name}", ["system"] if name != "options" or not WITHOUT else ["system", "skip"], put(["system", name], {} if name == "options" else 1))
    plant("fewer checks", ["tests"], put(["tests", "sealed", "passed"], 74))
    plant("a failed check", ["tests"], put(["tests", "sealed", "failed"], 1))
    plant("a failed attack test", ["tests"], put(["tests", "restricted", "failed"], 1))
    plant("a missing group", ["tests"], lambda e: e["tests"]["restricted"]["groups"].pop("after"))
    plant("a missing control", ["tests"], lambda e: e["tests"]["restricted"]["groups"]["after"].update(controls=1))
    plant("a missing attack", ["tests"], lambda e: e["tests"]["restricted"]["attacks"].pop())
    plant("tests of another program", ["tests"], put(["tests", "sealed", "tested", "program"], none))
    plant("Seal.c without stage 2", ["tests"], lambda e: e["tests"]["seal_c"].pop("stage2"))
    plant("fewer functions", ["tests"], put(["tests", "sanitize", "exercised"], 1))
    if WITHOUT:
        plant("a kernel option", ["skip", "system"], put(["system", "options", NEED[WITHOUT[0]]], "y"))
        plant("a hidden missing control", ["skip"], put(["tests", "restricted", "without_control"], WITHOUT[1:]))
    else:
        print("  SKIPPED: a missing control. This kernel has all of them, or does not show its options")
    plant("a missing control that the kernel has", ["skip"], lambda e: e["tests"]["restricted"]["without_control"].append("openat"))
    plant("a hidden skip", ["skip"], lambda e: e["tests"]["sanitize"]["skips"].pop())
    plant("no display", ["tests"], put(["tests", "display", "extensions"], []))


def sets():
    """The files themselves. The set is copied to another folder, so the paths of the launcher and header differ too."""
    def other(name, wanted, change):
        folder = WORK / ("set " + name)
        shutil.copytree(SET, folder)
        change(folder)
        expect("set, " + name, wanted, folder)

    def flip(path, data=b"\0"):
        path.write_bytes(path.read_bytes() + data)
    moved = {"launcher", "header"}
    other("moved", moved, lambda d: None)
    other("no launcher", ["set"], lambda d: (d / "launch").unlink())
    other("pins header without a library", ["pins header"],
          lambda d: (d / "lgtk_pins.h").write_text(re.sub(r".*libm\.so.*\n", "", (d / "lgtk_pins.h").read_text())))

    def compile_with(d, source, header):
        run("cc", *"-std=c11 -O2 -static -Wall -Wextra -Werror".split(), "-I" + str(source), "-I" + str(header),
            source / "lgtk_launch.c", "-o", d / "launch")

    def weak(d):
        source = WORK / "weak"
        shutil.copytree(CHECKOUT / "c", source)
        text = (source / "lgtk_seal.h").read_text()
        new = text.replace("PASS(execve), PASS(faccessat)", "PASS(socket), PASS(execve), PASS(faccessat)")
        if new == text:
            raise SystemExit("test-profile-evidence: the filter has another form")
        (source / "lgtk_seal.h").write_text(new)
        compile_with(d, source, SET)
    other("a launcher with a weaker filter", moved | {"filter"}, weak)

    def replaced(which):
        def change(d):
            """Another file of the same kind, with a header and a launcher that agree with it."""
            header = d / "lgtk_pins.h"
            old = re.search(rf'"([^"]*/{which})"', header.read_text())[1]
            new = d / which
            shutil.copyfile(old, new)
            flip(new)
            import hashlib
            numbers = ", ".join(map(str, hashlib.sha256(new.read_bytes()).digest()))
            path = str(new).replace(" ", "\\040")
            header.write_text(re.sub(rf'    \{{ "{re.escape(old)}", .*', lambda _: f'    {{ "{path}", {{ {numbers} }} }},', header.read_text()))
            compile_with(d, CHECKOUT / "c", d)
        return change
    for which, name in (("sealed-hello", "program"), ("ld-linux-aarch64.so.1", "loader"), ("libm.so.6", "library")):
        other(f"another {name} with its own launcher", moved | {name}, replaced(which))

    # In place, one file at a time.
    for name, wanted in (("launch", ["launcher"]), ("lgtk_pins.h", ["header"]), ("sealed-hello", ["pins header", "program"])):
        path = SET / name
        data = path.read_bytes()
        flip(path, b"\n")
        expect(f"in place, {name}", wanted)
        path.write_bytes(data)


def checkouts():
    (CHECKOUT / "new").write_text("x")
    expect("an untracked file", ["source"])
    (CHECKOUT / "new").unlink()
    seal = CHECKOUT / "c/lgtk_seal.h"
    text = seal.read_text()
    seal.write_text(text.replace("REFUSE(ENOSYS)", "ALLOW", 1))
    expect("a changed filter without a new policy", ["policy"])
    seal.write_text(text)
    main = CHECKOUT / "apps/SealedHello.lean"
    text = main.read_text()
    main.write_text(text.replace("sharedMemory := false", "sharedMemory := true"))
    code, _ = tool("policy")
    git("commit", "-q", "-a", "-m", "two")
    expect("a changed configuration with a new policy", ["source", "policy", "configuration"])
    git("reset", "-q", "--hard", "HEAD~")
    check("the policy can be written", code == 0)


def accepted(name, code, text):
    check(name, code == 0 and "ACCEPTED" in text and "No, not by itself: " in text and text.count("  assumed: ") >= 6, f"{code}: {text}")


def mocked():
    """The owners, without root: os.lstat says what the case wants."""
    e = module(CHECKOUT)
    real = os.lstat

    def verify(change=lambda path, values: None):
        def lstat(path, **more):
            values = list(real(path, **more))
            values[4], values[0] = 0, values[0] & ~0o022
            change(str(path), values)
            return os.stat_result(values)
        e.os.lstat, out = lstat, io.StringIO()
        try:
            with contextlib.redirect_stdout(out):
                code = e.verify(SET, EVIDENCE)
        finally:
            e.os.lstat = real
        return code, out.getvalue()
    accepted("mock, all belongs to root", *verify())
    for path in (SET, SET.parent, Path("/"), SET / "launch", SET / "lgtk_pins.h", SET / "sealed-hello"):
        def owner(p, values):
            if p == str(path):
                values[4] = 1000

        def mode(p, values):
            if p == str(path):
                values[0] |= 0o020
        for what, change in (("another owner", owner), ("writable for a group", mode)):
            code, text = verify(change)
            check(f"mock, {path.name or '/'}, {what}", code == 3 and len(re.findall("^not pinned: ", text, re.M)) == 1 and "ACCEPTED" not in text, text)
    # What the hash of the evidence hides in the cases above: a file that agrees with false evidence.
    s, tables = e.read_set(SET), e.load(e.POLICY)["filters"]
    check("mock, the set agrees with itself", not list(e.consistent(s, tables)))
    for name, part, old in (("a launcher without a pin", "launcher", bytes.fromhex(s["pins"][4][1])),
                            ("a launcher for another path", "launcher", s["pins"][4][0].encode()),
                            ("a launcher with another filter", "launcher", bytes.fromhex(tables["stage1"]["bytes"])),
                            ("a program with another filter", "program", bytes.fromhex(tables["stage2"]["bytes"]))):
        got = list(e.consistent({**s, part: s[part].replace(old, bytes(len(old)))}, tables))
        check("mock, " + name, len(got) == 1 and part in got[0], got)
    here, evidence = e.system(), json.loads(EVIDENCE.read_text())
    evidence["system"]["core_pattern"] = "a program"
    e.system = lambda: {**here, "core_pattern": "a program"}
    got = list(e.compare(evidence, s, e.load(e.POLICY), e.source()))
    check("mock, core files go to a program", len(got) == 1 and "core file" in got[0], got)
    e.system, user = lambda: here, os.geteuid
    e.os.geteuid = lambda: 0
    code, text = verify()
    e.os.geteuid = user
    check("mock, run by root", code == 3 and "root runs this" in text, text)
    # In a user namespace everything of this user seems to belong to root.
    p = run("unshare", "-Ur", sys.executable, "-I", CHECKOUT / "scripts/profile-evidence.py", "verify", SET, EVIDENCE, ok=False)
    if "unshare" in p.stderr:
        print("  SKIPPED: a user namespace, which this system refuses")
    else:
        check("user namespace", p.returncode == 3 and "user namespace" in p.stdout, p.stdout + p.stderr)


def owned():
    """For real, in /opt of this mount namespace."""
    def verify(folder=SET):
        return tool("verify", folder, EVIDENCE)
    accepted("root, installed", *verify())
    for command in (["sh", "-c", 'echo >> "$0"', SET / "launch"], ["mv", SET / "launch", SET / "old"], ["touch", SET / "new"]):
        check("root, the user cannot change it", run(*command, ok=False).returncode != 0, command)
    accepted("root, after that", *verify())
    for path in (SET, SET.parent, SET / "launch", SET / "lgtk_pins.h", SET / "sealed-hello"):
        old = path.stat()
        for what, do in (("another owner", lambda: os.chown(path, int(USER[0]), 0)), ("writable for all", lambda: path.chmod(0o777))):
            do()
            code, text = verify()
            check(f"root, {path.name}, {what}", code == 3 and "ACCEPTED" not in text, text)
            os.chown(path, 0, 0)
            path.chmod(old.st_mode & 0o7777)
    accepted("root, repaired", *verify())
    code, text = tool("verify", SET, EVIDENCE)
    p = subprocess.run([sys.executable, "-I", ROOT / "scripts/profile-evidence.py", "verify", SET, EVIDENCE], capture_output=True, text=True)
    check("root, run by root itself", p.returncode != 0 and "ACCEPTED" not in p.stdout, p.stdout + p.stderr)


prepare()
records()
if USER:
    owned()
else:
    code, text = tool("verify", SET, EVIDENCE)
    check("unchanged, but of this user", code == 3 and "does not belong to root" in text and not reasons(text), text)
    edited()
    sets()
    checkouts()
    code, text = tool("verify", SET, EVIDENCE)
    check("unchanged at the end", code == 3, text)
    mocked()
if USER:  # so that the user can delete it
    for p in (WORK, *WORK.rglob("*")):
        os.chown(p, int(USER[0]), int(USER[1]), follow_symlinks=False)
print(f"test-profile-evidence{', owned by root' if USER else ''}: {passed} checks passed, {failed} failed")
sys.exit(bool(failed))
