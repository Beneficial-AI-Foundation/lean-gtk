#!/usr/bin/env bash
# Reproduce the bundled fonts from hash-pinned GitHub releases (Plan.md §10).
# Run Python from the project root, never from the temporary download directory.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
exec python3 -I - "$@" <<'PY'
import argparse
import hashlib
from pathlib import Path
import subprocess
import tempfile
import zipfile

target = Path("assets/fonts")
sources = {
    "Inter-4.1.zip": (
        "https://github.com/rsms/inter/releases/download/v4.1/Inter-4.1.zip",
        {"Inter-OFL.txt": "LICENSE.txt",
         **{f"Inter-{face}.ttf": f"extras/ttf/Inter-{face}.ttf"
            for face in ("Regular", "Medium", "SemiBold", "Bold", "Italic")}}),
    "JetBrainsMono-2.304.zip": (
        "https://github.com/JetBrains/JetBrainsMono/releases/download/v2.304/JetBrainsMono-2.304.zip",
        {"JetBrainsMono-OFL.txt": "OFL.txt",
         "JetBrainsMono-Regular.ttf": "fonts/ttf/JetBrainsMono-Regular.ttf"}),
}


def manifest(name, required):
    hashes = {}
    for line in (target / name).read_text(encoding="ascii").splitlines():
        digest, key = line.split()
        if key in hashes or len(digest) != 64 or any(c not in "0123456789abcdef" for c in digest):
            raise SystemExit(f"invalid {name} entry: {key}")
        hashes[key] = digest
    if hashes.keys() != set(required):
        raise SystemExit(f"unexpected file list in {name}")
    return hashes


def valid(path, digest):
    return (path.is_file() and not path.is_symlink()
            and hashlib.sha256(path.read_bytes()).hexdigest() == digest)


cli = argparse.ArgumentParser(prog="scripts/fetch-fonts.sh",
                              description="Fetch and verify missing or changed fonts and licences.")
modes = cli.add_mutually_exclusive_group()
modes.add_argument("--check", action="store_true", help="verify the checkout offline")
modes.add_argument("--fetch", action="store_true", help="verify both fresh downloads even if cached")
args = cli.parse_args()
archives = manifest("ARCHIVE-SHA256SUMS", sources)
files = manifest("SHA256SUMS", [key for _, entries in sources.values() for key in entries])
stale = [name for name, digest in files.items() if not valid(target / name, digest)]
if args.check and stale:
    raise SystemExit(f"missing or changed bundled files: {', '.join(stale)}")
if args.fetch or stale:
    # Keep staged files on the destination filesystem for atomic per-file replacement.
    with tempfile.TemporaryDirectory(dir=target) as tmp:
        for archive, (url, entries) in sources.items():
            if not args.fetch and not any(name in stale for name in entries):
                continue
            path = Path(tmp) / archive
            subprocess.run(["curl", "--proto", "=https", "--proto-redir", "=https",
                            "--fail", "--silent", "--show-error", "--location", "--retry", "3",
                            "--output", str(path), url], check=True)
            if not valid(path, archives[archive]):
                raise SystemExit(f"archive SHA-256 mismatch: {archive}")
            # Only read known entries. No archive-controlled path is written to disk.
            with zipfile.ZipFile(path) as z:
                for name, member in entries.items():
                    dest = Path(tmp) / name
                    dest.write_bytes(z.read(member))
                    if not valid(dest, files[name]):
                        raise SystemExit(f"member SHA-256 mismatch: {member}")
            print(f"{archive}: verified archive and selected members")
        for name in stale:
            (Path(tmp) / name).replace(target / name)
print("fonts: verified six TrueType faces and two OFL licences")
PY
