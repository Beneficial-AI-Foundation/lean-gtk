"""Evidence for the sandbox of docs/restricted-linux.md, "A pinned installation". Run with python3 -I.

  profile-evidence.py record SET OUT [--logs FOLDER]   run the tests on the set and write one evidence file
  profile-evidence.py verify SET EVIDENCE              compare a set with an evidence file
  profile-evidence.py policy [--check]                 write or check the derived part of docs/restricted-policy.json

SET is the folder with `launch` and `lgtk_pins.h`, which name the program. verify ends with
  0  everything agrees, and no user but root can change a file of the set
  3  everything agrees, but the set is not pinned against its user: the answer is "unknown"
  1  refused: the answer is "unknown"
An evidence file has no signature. It is worth as much as the way by which it came.
"""
import argparse
import ctypes
import getpass
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import socket
import stat
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
POLICY = ROOT / "docs" / "restricted-policy.json"
SCHEMA = 1
HERE = "<checkout>"
SOURCES = ["apps/SealedHello.lean", "c/lgtk_launch.c", "c/lgtk_seal.c", "c/lgtk_seal.h", "scripts/restricted-hello.sh",
           "scripts/sandbox-pins.py"]
FLAGS = "-std=c11 -O2 -static -Wall -Wextra -Werror"
OPTIONS = ["CONFIG_SECURITY_LANDLOCK", "CONFIG_SECCOMP_FILTER", "CONFIG_IO_URING", "CONFIG_SECURITY_YAMA",
           "CONFIG_CROSS_MEMORY_ATTACH", "CONFIG_USERFAULTFD", "CONFIG_ARM64_POE"]
LOGS = {"sealed": ["scripts/test-sealed-hello.sh"], "restricted": ["scripts/test-restricted.sh"],
        "sanitize": ["scripts/sanitize.sh"], "display": ["scripts/with-xvfb.sh", "xdpyinfo"]}


class Refused(Exception):
    pass


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run(*command, **more):
    p = subprocess.run(command, capture_output=True, text=True, cwd=ROOT, **more)
    if p.returncode:
        raise Refused(f"{command[0]} failed ({p.returncode}): {(p.stderr or p.stdout).strip()[-300:]}")
    return p.stdout.strip()


def load(path):
    def unique(pairs):
        if len({k for k, _ in pairs}) != len(pairs):
            raise Refused(f"schema: a key appears twice in {Path(path).name}")
        return dict(pairs)
    try:
        return json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=unique)
    except (OSError, ValueError) as e:
        raise Refused(f"schema: {Path(path).name} cannot be read: {e}")


# ---- the policy ----

def filters():
    """Both tables as the bytes that the kernel gets."""
    with tempfile.TemporaryDirectory() as d:
        (Path(d) / "dump.c").write_text(
            '#define _GNU_SOURCE\n#include <stdio.h>\n#include "lgtk_seal.h"\nint main(int argc, char **argv) {\n'
            "    (void)argv;\n"
            "    if (argc == 1) fwrite(lgtk_stage1, 1, sizeof(lgtk_stage1), stdout);\n"
            "    else fwrite(lgtk_stage2, 1, sizeof(lgtk_stage2), stdout);\n    return 0;\n}\n")
        run(os.environ.get("CC", "cc"), "-std=c11", "-Ic", d + "/dump.c", "-o", d + "/dump")
        tables = [subprocess.run([d + "/dump", *more], check=True, capture_output=True).stdout for more in ([], ["2"])]
    return {f"stage{i}": {"instructions": len(t) // 8, "bytes": t.hex()} for i, t in enumerate(tables, 1)}


def derived():
    def one(path, pattern):
        found = re.findall(pattern, (ROOT / path).read_text(encoding="utf-8"), re.S)
        if len(found) != 1:
            raise Refused(f"configuration: {path} has another form")
        return " ".join(found[0].split())
    return {
        "configuration": {
            "start": one("apps/SealedHello.lean", r"IO UInt32 :=\n(.*?)(?:\n\n|\Z)"),
            "profile": one("LeanGtk/App/Hello.lean", r"def profile : Windows\.Restricted\.Profile where\n\s*policy := (\S+[^\n]*)"),
            "environment": one("c/lgtk_launch.c", r"char \*environment\[\] = (\{.*?\});"),
            "arguments": one("c/lgtk_launch.c", r"char \*arguments\[\] = (\{.*?\});"),
        },
        "filters": filters(),
        "sources": {p: digest((ROOT / p).read_bytes()) for p in SOURCES},
    }


def policy(check):
    now = load(POLICY)
    new = {**now, **derived()}
    if check:
        for part in ("configuration", "filters", "sources"):
            if now.get(part) != new[part]:
                raise Refused(f"policy: {part} of {POLICY.name} is not what the sources say. Review the change, "
                              "then run scripts/profile-evidence.py policy")
    else:
        POLICY.write_text(json.dumps(new, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    return new


# ---- the set ----

def read_pins(text):
    pins = []
    for path, numbers in re.findall(r'^    \{ "([^"]*)", \{ ([\d, ]+) \} \},$', text, re.M):
        path = re.sub(r"\\(\d{3})", lambda m: chr(int(m[1], 8)), path).encode("latin-1").decode()
        pins.append((path, bytes(map(int, numbers.split(", "))).hex()))
    if len(pins) != 7 or not all(p.startswith("/") for p, _ in pins):
        raise Refused("pins header: it does not name a program, a loader and five libraries")
    return pins


def public(path):
    """The path without the place of the checkout, which has the name of the user."""
    return path.replace(str(ROOT), HERE)


def read_set(folder):
    folder = Path(folder).absolute()
    try:
        header = (folder / "lgtk_pins.h").read_text(encoding="ascii")
        launcher = (folder / "launch").read_bytes()
        pins = read_pins(header)
        contents = [Path(p).read_bytes() for p, _ in pins]
    except (OSError, UnicodeError) as e:
        raise Refused(f"set: {e}")
    return {"folder": folder, "launcher": launcher, "program": contents[0], "pins": pins,
            "paths": [folder / "launch", folder / "lgtk_pins.h", *(Path(p) for p, _ in pins)],
            "files": {
                "launcher": {"path": public(str(folder / "launch")), "sha256": digest(launcher)},
                "header": {"path": public(str(folder / "lgtk_pins.h")), "sha256": digest(public(header).encode())},
                "program": {"path": public(pins[0][0]), "sha256": digest(contents[0])},
                "loader": {"path": pins[1][0], "sha256": digest(contents[1])},
                "libraries": [{"path": p, "sha256": digest(c)} for (p, _), c in zip(pins[2:], contents[2:])],
            }}


def consistent(s, policy_filters):
    """The launcher has these pins and the first filter, and the program has the second."""
    for (path, wanted), have in zip(s["pins"], [s["files"]["program"], s["files"]["loader"], *s["files"]["libraries"]]):
        if have["sha256"] != wanted:
            yield f"pins header: {public(path)} has another hash than the header says"
        if bytes.fromhex(wanted) not in s["launcher"] or path.encode() + b"\0" not in s["launcher"]:
            yield f"launcher: it was not compiled with the pin of {public(path)}"
    if bytes.fromhex(policy_filters["stage1"]["bytes"]) not in s["launcher"]:
        yield "filter: the launcher does not contain the first filter of the policy"
    if bytes.fromhex(policy_filters["stage2"]["bytes"]) not in s["program"]:
        yield "filter: the program does not contain the second filter of the policy"


def writable(paths):
    """Why somebody other than root could replace a file: every folder on the way counts, links included."""
    try:
        whole = Path("/proc/self/uid_map").read_text().split() == ["0", "0", "4294967295"]
    except OSError:
        whole = False
    if not whole:
        yield "in this user namespace the owners of files cannot be seen"
    if os.geteuid() == 0:
        yield "root runs this, and root can write to everything. Run it as the user who will start the program"
    seen, todo = set(), [Path(p) for p in paths]
    while todo:
        p = todo.pop()
        if p in seen:
            continue
        seen.add(p)
        if p != p.parent:
            todo.append(p.parent)
        st = os.lstat(p)
        if st.st_uid != 0:
            yield f"{public(str(p))} does not belong to root"
        if stat.S_ISLNK(st.st_mode):
            todo.append(Path(os.path.normpath(p.parent / os.readlink(p))))
        elif st.st_mode & 0o022:
            yield f"{public(str(p))} can be written by others than its owner"


# ---- the system ----

def system():
    libc = ctypes.CDLL(None, use_errno=True)
    libc.syscall.restype = ctypes.c_long

    def landlock(flag):
        return libc.syscall(ctypes.c_long(444), None, ctypes.c_size_t(0), ctypes.c_uint(flag))

    def text(path):
        try:
            return Path(path).read_text().strip()
        except OSError:
            return "unknown"
    config = ""
    try:
        import gzip
        config = gzip.decompress(Path("/proc/config.gz").read_bytes()).decode()
    except OSError:
        config = text(f"/boot/config-{platform.release()}")
    options = {}
    for name in OPTIONS:
        m = re.search(rf"^{name}=(\S+)$", config, re.M)
        options[name] = m[1] if m else "not set" if "CONFIG_" in config else "unknown"
    core = text("/proc/sys/kernel/core_pattern")
    return {"system": platform.system(), "architecture": platform.machine(), "kernel": platform.release(),
            "page_size": os.sysconf("SC_PAGESIZE"), "landlock_abi": landlock(1), "landlock_errata": landlock(2),
            "seccomp_actions": text("/proc/sys/kernel/seccomp/actions_avail").split(), "options": options,
            # A program or a path could name somebody.
            "core_pattern": "a program" if core.startswith("|") else "a file" if core != "unknown" else core}


def packages(paths):
    """{path: "package version"} where dpkg knows the file."""
    known = {}
    for path in paths:
        known[path] = "unknown"
        try:
            owner = subprocess.run(["dpkg", "-S", os.path.realpath(path)], capture_output=True, text=True, check=True).stdout
            name = [x for x in owner.splitlines() if not x.startswith("diversion")][0].rsplit(": ", 1)[0]
            known[path] = subprocess.run(["dpkg-query", "-W", "-f", "${Package} ${Version}", name],
                                         capture_output=True, text=True, check=True).stdout
        except (OSError, subprocess.CalledProcessError, IndexError):
            pass
    return known


def source():
    return {"commit": run("git", "rev-parse", "HEAD"), "clean": not run("git", "status", "--porcelain")}


# ---- the tests ----

def output_of(name, folder, head, tested_set):
    """The output of one test, from a run now or from a log of this program about the same files."""
    log = folder / f"{name}.log"
    if log.exists():
        text = log.read_text(encoding="utf-8")
        if not text.startswith(head + "\n"):
            raise Refused(f"tests: {log.name} is about another source or another set")
    else:
        print(f"profile-evidence: running {' '.join(LOGS[name])}", file=sys.stderr, flush=True)
        env = {**os.environ, "LGTK_SEALED_SET": str(tested_set)}
        p = subprocess.run(LOGS[name], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, cwd=ROOT, env=env)
        text = f"{head}\n{p.stdout}\nevidence: exit {p.returncode}\n"
        log.write_text(text, encoding="utf-8")
    if not text.endswith("\nevidence: exit 0\n"):
        raise Refused(f"tests: {name} failed, see {log.name}")
    return text


def numbers(pattern, text, what):
    m = re.search(pattern, text, re.M)
    if not m:
        raise Refused(f"tests: no result of {what}")
    return m


def results(texts):
    sealed, restricted, sanitize, display = (texts[n] for n in LOGS)
    out = {}
    m = numbers(r"^sealed-hello: (\d+) checks passed, (\d+) failed$", sealed, "test-sealed-hello.sh")
    out["sealed"] = {"passed": int(m[1]), "failed": int(m[2]), "tested": tested(sealed)}
    numbers(r"^test-restricted: all attacks refused, with their controls", restricted, "test-restricted.sh")
    groups = {}
    for m in re.finditer(r"^([a-z ]+): (\d+) checks passed, (\d+) failed, (\d+) controls, ", restricted, re.M):
        groups[m[1]] = {"passed": int(m[2]), "failed": int(m[3]), "controls": int(m[4])}
    missing = " ".join(re.findall(r"^  NO CONTROL, because this kernel does not have them: (.*)$", restricted, re.M))
    out["restricted"] = {
        "groups": groups, "without_control": sorted(set(missing.split())), "tested": tested(restricted),
        "attacks": sorted(set(re.findall(r"^  refused after the seal, on both threads: (.*?) \[[^]]*\]$", restricted, re.M))),
        "failed": len(re.findall(r"^\s*FAIL\b", restricted, re.M))}
    stages = {f"stage{m[1]}": {"instructions": int(m[2]), "calls": int(m[3]), "changes_noticed": int(m[4])} for m in
              re.finditer(r"^stage (\d): (\d+) instructions, (\d+) calls as on the page, (\d+) changes noticed", sanitize, re.M)}
    numbers(r"^Linux sandbox: filter tables, hashes, launcher checks and the seal OK$", sanitize, "Tests/Backend/Seal.c")
    numbers(r"^sanitize: OK$", sanitize, "sanitize.sh")
    m = numbers(r"^  (\d+) functions exercised here, (\d+) SKIPPED$", sanitize, "sanitize.sh")
    out["seal_c"] = stages
    out["sanitize"] = {"exercised": int(m[1]), "skipped": int(m[2]), "skips": [
        {"file": a, "reason": b, "functions": int(c)}
        for a, b, c in re.findall(r"^  SKIPPED (\S+): (.*) \((\d+) functions\)$", sanitize, re.M)]}
    names = re.search(r"^number of extensions:\s*(\d+)\n((?:    \S.*\n)+)", display, re.M)
    if not names:
        raise Refused("tests: no result of xdpyinfo")
    out["display"] = {"server": "Xvfb, private", "release": numbers(r"^vendor release number:\s*(\d+)$", display, "xdpyinfo")[1],
                      "extensions": sorted(x.strip() for x in names[2].splitlines())}
    return out


def tested(text):
    """The files that the test scripts say they started. All of them have to be the same."""
    found = set(re.findall(r"^tested: ([0-9a-f]{64}) ([0-9a-f]{64})$", text, re.M))
    if len(found) != 1:
        raise Refused("tests: they do not say which files were tested")
    return dict(zip(("launcher", "program"), found.pop()))


def record(folder, out, logs):
    rules = policy(check=True)
    s, src = read_set(folder), source()
    for problem in consistent(s, rules["filters"]):
        raise Refused(problem)
    if not src["clean"]:
        raise Refused("source: the tree is not clean")
    # The files are what this source gives, and not only something that passes the tests.
    with tempfile.TemporaryDirectory() as d:
        run("scripts/restricted-hello.sh", "--stage", os.path.dirname(s["pins"][0][0]), d)
        for name, have in (("launch", s["launcher"]), ("sealed-hello", s["program"])):
            if (Path(d) / name).read_bytes() != have:
                raise Refused(f"source: {name} of the set is not what this checkout builds")
    with tempfile.TemporaryDirectory() as d:
        where = Path(logs) if logs else Path(d)
        where.mkdir(parents=True, exist_ok=True)
        head = f"evidence: {src['commit']} {s['files']['launcher']['sha256']} {s['files']['program']['sha256']}"
        found = results({name: output_of(name, where, head, s["folder"]) for name in LOGS})
    known = packages(p for p, _ in s["pins"][1:])
    files = s["files"]
    for f in (files["loader"], *files["libraries"]):
        f["package"] = known[f["path"]]
    cc = os.environ.get("CC", "cc")
    if source() != src or read_set(folder)["files"]["launcher"]["sha256"] != files["launcher"]["sha256"]:
        raise Refused("source: the source or the set changed during the tests")
    evidence = {
        "schema": SCHEMA, "source": src, "policy": digest(POLICY.read_bytes()), "files": files,
        "filters": rules["filters"], "configuration": rules["configuration"],
        "toolchain": {"lean": (ROOT / "lean-toolchain").read_text().strip(), "cc": run(cc, "--version").splitlines()[0],
                      "launcher_flags": FLAGS},
        "system": system(), "tests": found}
    text = json.dumps(evidence, indent=1, sort_keys=True) + "\n"
    words = {getpass.getuser(), socket.gethostname()} - {"root", "localhost", ""}
    # What comes from this machine. The rest is copied from the public source, where a word such as "lean" is no name.
    local = json.dumps([files, evidence["system"], found, evidence["toolchain"]["cc"]])
    if str(Path.home()) in text or any(re.search(rf"(?<![\w-]){re.escape(w)}(?![\w-])", local) for w in words):
        raise Refused("privacy: the evidence would name the user, the home folder or the machine")
    problems = list(compare(evidence, s, rules, src))
    if problems:
        raise Refused(problems[0])
    Path(out).write_text(text, encoding="utf-8")
    print(f"profile-evidence: wrote {Path(out).name}")


# ---- the comparison ----

SHAPE = {"schema", "source", "policy", "files", "filters", "configuration", "toolchain", "system", "tests"}


def compare(e, s, rules, src):
    """Every reason to refuse. A part that is missing or has another form is one."""
    if e["source"].get("clean") is not True:
        yield "source: the evidence was made from a tree that was not clean"
    if e["source"].get("commit") != src["commit"]:
        yield "source: the evidence is about another commit than this checkout"
    if not src["clean"]:
        yield "source: this checkout is not clean"
    if e["policy"] != digest(POLICY.read_bytes()):
        yield "policy: the evidence was made with another policy"
    if e["filters"] != rules["filters"]:
        yield "filter: the evidence has other filters than the policy"
    if e["configuration"] != rules["configuration"]:
        yield "configuration: the evidence is about another configuration"
    yield from consistent(s, rules["filters"])
    for name in ("launcher", "header", "program", "loader"):
        a, b = e["files"][name], s["files"][name]
        if (a["path"], a["sha256"]) != (b["path"], b["sha256"]):
            yield f"{name}: not the file of the evidence"
    if [(f["path"], f["sha256"]) for f in e["files"]["libraries"]] != [(f["path"], f["sha256"]) for f in s["files"]["libraries"]]:
        yield "library: not the files of the evidence"
    if e["toolchain"]["lean"] != (ROOT / "lean-toolchain").read_text().strip() or e["toolchain"]["launcher_flags"] != FLAGS \
            or not e["toolchain"]["cc"]:
        yield "toolchain: not the one of this checkout"
    now = system()
    for name in sorted(now.keys() | e["system"].keys()):
        if now.get(name) != e["system"].get(name):
            yield f"system: {name} is not that of the evidence"
    if now["core_pattern"] != "a file":
        yield "system: a core file would go to a program, which was not tested"
    yield from judge(e, rules["tests"])


def judge(e, wanted):
    t = e["tests"]
    files = {n: e["files"][n]["sha256"] for n in ("launcher", "program")}
    if t["sealed"]["passed"] != wanted["sealed"] or t["sealed"]["failed"] != 0:
        yield "tests: test-sealed-hello failed or has another number of checks"
    r = t["restricted"]
    if r["failed"] != 0 or {k: {**v} for k, v in r["groups"].items()} != \
            {k: {**v, "failed": 0} for k, v in wanted["groups"].items()}:
        yield "tests: test-restricted failed, or a group or a control is missing"
    if r["attacks"] != wanted["attacks"]:
        yield "tests: the list of attacks is not that of the policy"
    if t["sealed"]["tested"] != files or r["tested"] != files:
        yield "tests: they were run with other files"
    options = e["system"]["options"]
    for call in r["without_control"]:
        if options.get(wanted["controls_need"].get(call)) != "not set":
            yield f"skip: {call} has no control, and the kernel does not explain it"
    for call in wanted["always_reported"]:
        if options.get(wanted["controls_need"][call]) == "not set" and call not in r["without_control"]:
            yield f"skip: hidden, {call} cannot have a control on this kernel"
    for stage, f in e["filters"].items():
        x = t["seal_c"].get(stage)
        if not x or x["instructions"] != f["instructions"] or not x["calls"] or not x["changes_noticed"]:
            yield f"tests: Seal.c did not run {stage}"
    z = t["sanitize"]
    if z["exercised"] < wanted["sanitize_exercised"]:
        yield "tests: sanitize.sh exercised fewer functions than the policy asks for"
    if sum(x["functions"] for x in z["skips"]) != z["skipped"]:
        yield "skip: hidden, the skips of sanitize.sh do not add up"
    for x in z["skips"]:
        if not x["file"].startswith(tuple(wanted["skips"].get(x["reason"], ()))):
            yield f"skip: {x['file']} was skipped without a reason that the policy knows"
    if t["display"]["server"] != "Xvfb, private" or not t["display"]["extensions"]:
        yield "tests: the display server of the tests is not known"


def verify(folder, path):
    if (platform.system(), platform.machine()) != ("Linux", "aarch64"):
        raise Refused(f"system: {platform.system()} {platform.machine()} has no tested sandbox")
    e = load(path)
    if not isinstance(e, dict) or type(e.get("schema")) is not int or e["schema"] != SCHEMA:
        raise Refused("schema: unknown version")
    if e.keys() != SHAPE:
        raise Refused("schema: a part is missing or unknown")
    rules = policy(check=True)
    s = read_set(folder)
    try:
        problems = list(compare(e, s, rules, source()))
    except (KeyError, TypeError, AttributeError, ValueError) as error:
        raise Refused(f"schema: a part is missing or has another form ({type(error).__name__}: {error})")
    if problems:
        for p in problems:
            print(f"refused: {p}")
        print('profile-evidence: REFUSED. Can this program open my camera? "unknown"')
        return 1
    loose = list(dict.fromkeys(writable(s["paths"])))
    if loose:
        for p in loose:
            print(f"not pinned: {p}")
        print("profile-evidence: the files agree with the evidence, but they are not pinned against their user. A real\n"
              "installation belongs to root, with every folder above it, and nobody else can write to it.\n"
              'Can this program open my camera? "unknown"')
        return 3
    print(f"profile-evidence: ACCEPTED for {s['folder']}/launch on Linux {e['system']['kernel']} {e['system']['architecture']}.")
    print(f"Can this program open my camera? {rules['answer']}")
    for a in rules["assumptions"]:
        print(f"  assumed: {a}")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)
    a = sub.add_parser("record")
    a.add_argument("set")
    a.add_argument("out")
    a.add_argument("--logs")
    a = sub.add_parser("verify")
    a.add_argument("set")
    a.add_argument("evidence")
    a = sub.add_parser("policy")
    a.add_argument("--check", action="store_true")
    args = parser.parse_args()
    try:
        if args.command == "record":
            record(args.set, args.out, args.logs)
        elif args.command == "verify":
            return verify(args.set, args.evidence)
        else:
            policy(args.check)
            print("profile-evidence: the policy agrees with the sources")
    except (Refused, OSError, subprocess.CalledProcessError) as e:
        print(f"refused: {e}")
        print('profile-evidence: REFUSED. Can this program open my camera? "unknown"' if args.command == "verify"
              else "profile-evidence: FAILED, nothing was written")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
