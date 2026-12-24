#!/usr/bin/env python3
"""Regenerate specs.csv from the PRIMARY SPEC docstrings (Plan.md §6.1).

    python3 -I scripts/make_specs_csv.py            write specs.csv at the repository root
    python3 -I scripts/make_specs_csv.py --stdout   print it instead
    python3 -I scripts/make_specs_csv.py --check    exit 1 if specs.csv is out of date
    python3 -I scripts/make_specs_csv.py --list     print the full name of every PRIMARY spec

Ported from nes-lean `SRC/TOOLS/make_specs_csv.py` (commit
359e024d70121465856aab42316147600bb4aa9d, MIT). Standard library only.

Reads LeanGtk/Spec/<Category>/<Group>.lean. Categories come in the order Security, Privacy,
Stability, Correctness; groups alphabetically; specs in file order. A group's topic is its file
name in plain English (`HitTesting` -> `Hit testing`). Columns: Folder (category), Topic (group),
Specification description (the docstring after `PRIMARY SPEC`, whitespace collapsed), Lean name
(the proof, `LeanGtk.Proofs.<suffix>` for the spec `LeanGtk.Spec.<suffix>`). A category or topic
row precedes its specs, as in nes-lean; with no specs the file is the header line alone.

The source scan is deliberately simple; scripts/specgraph.lean checks the same facts from the
elaborated environment and scripts/check-specs.sh compares the two lists of PRIMARY specs.
"""
import csv
import io
import os
import re
import sys

REPO = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
SPEC_DIR = os.path.join(REPO, 'LeanGtk', 'Spec')
CSV_PATH = os.path.join(REPO, 'specs.csv')
CATS = ['Security', 'Privacy', 'Stability', 'Correctness']
HEADER = ['Folder', 'Topic', 'Specification description', 'Lean name']

DOC_PRIMARY = re.compile(r'/--\s*PRIMARY SPEC\b(.*?)-/', re.S)
DEF_AFTER = re.compile(r'\s*def\s+(\S+)\s*:\s*Prop\b')
NS_LINE = re.compile(r'^\s*(namespace|section|end)\b[ \t]*([^\s-]*)', re.M)


class SpecError(Exception):
    pass


def strip_comments(text):
    """Blank out `--` line comments and non-doc block comments, keeping offsets."""
    out = list(text)
    i, n = 0, len(text)
    while i < n:
        if text.startswith('/--', i) or text.startswith('/-!', i):
            j = text.find('-/', i + 3)
            i = n if j < 0 else j + 2
        elif text.startswith('/-', i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith('/-', j):
                    depth, j = depth + 1, j + 2
                elif text.startswith('-/', j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            for k in range(i, j):
                if out[k] != '\n':
                    out[k] = ' '
            i = j
        elif text.startswith('--', i):
            j = text.find('\n', i)
            j = n if j < 0 else j
            for k in range(i, j):
                out[k] = ' '
            i = j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == '\\' else 1
            i = j + 1
        else:
            i += 1
    return ''.join(out)


def namespace_at(text, pos):
    """The current namespace at offset `pos`, following namespace/section/end lines."""
    stack = []  # (kind, name)
    for m in NS_LINE.finditer(text, 0, pos):
        kind, name = m.group(1), m.group(2)
        if kind in ('namespace', 'section'):
            stack.append((kind, name))
        elif stack:
            stack.pop()
    return '.'.join(name for kind, name in stack if kind == 'namespace' and name)


def full_name(text, pos, name):
    if name.startswith('_root_.'):
        return name[len('_root_.'):]
    ns = namespace_at(text, pos)
    return f'{ns}.{name}' if ns else name


def topic_of(group):
    words = re.findall(r'[A-Z]+[0-9]*(?![a-z])|[A-Z][a-z0-9]*|[a-z][a-z0-9]*|[0-9]+', group)
    if not words:
        return group
    return ' '.join([words[0]] + [w if w.isupper() and len(w) > 1 else w.lower() for w in words[1:]])


def specs_in(path):
    """[(description, spec full name)] for the PRIMARY specs of one file, in file order."""
    text = strip_comments(open(path, encoding='utf-8').read())
    out = []
    for m in DOC_PRIMARY.finditer(text):
        d = DEF_AFTER.match(text, m.end())
        line = text.count('\n', 0, m.start()) + 1
        if not d:
            raise SpecError(f'{path}:{line}: a PRIMARY SPEC docstring must be followed by `def <name> : Prop`')
        name = full_name(text, m.start(), d.group(1))
        if not name.startswith('LeanGtk.Spec.') or name.startswith('LeanGtk.Spec.Parts.'):
            raise SpecError(f'{path}:{line}: spec {name} is not in namespace LeanGtk.Spec')
        desc = ' '.join(m.group(1).split())
        if not desc:
            raise SpecError(f'{path}:{line}: spec {name} has an empty description')
        out.append((desc, name))
    return out


def collect():
    """[(category, group, [(description, spec name)])] in output order."""
    groups = []
    if not os.path.isdir(SPEC_DIR):
        return groups
    for root, _dirs, files in os.walk(SPEC_DIR):
        for f in files:
            if not f.endswith('.lean'):
                continue
            rel = os.path.relpath(os.path.join(root, f), SPEC_DIR).split(os.sep)
            if len(rel) != 2 or rel[0] not in CATS:
                raise SpecError(f'LeanGtk/Spec/{"/".join(rel)}: expected LeanGtk/Spec/<Category>/<Group>.lean '
                                f'with Category in {CATS}')
    for cat in CATS:
        d = os.path.join(SPEC_DIR, cat)
        if not os.path.isdir(d):
            continue
        for f in sorted(x for x in os.listdir(d) if x.endswith('.lean')):
            groups.append((cat, f[:-5], specs_in(os.path.join(d, f))))
    return groups


def render(groups):
    buf = io.StringIO()
    w = csv.writer(buf, lineterminator='\n')
    w.writerow(HEADER)
    last_cat = None
    for cat, group, items in groups:
        if not items:
            continue
        if cat != last_cat:
            w.writerow([cat, '', '', ''])
            last_cat = cat
        w.writerow(['', topic_of(group), '', ''])
        for desc, name in items:
            w.writerow(['', '', desc, 'LeanGtk.Proofs.' + name[len('LeanGtk.Spec.'):]])
    return buf.getvalue()


def main(argv):
    # The same bytes on Windows, where Python would write CRLF in the code page of the system.
    for stream in (sys.stdout, sys.stderr):
        stream.reconfigure(encoding='utf-8', newline='\n')
    mode = argv[1] if len(argv) > 1 else '--write'
    if mode not in ('--write', '--stdout', '--check', '--list') or len(argv) > 2:
        print(__doc__, file=sys.stderr)
        return 2
    try:
        groups = collect()
    except SpecError as e:
        print(f'error: {e}', file=sys.stderr)
        return 1
    names = [n for _c, _g, items in groups for _d, n in items]
    dups = sorted({n for n in names if names.count(n) > 1})
    if dups:
        print(f'error: PRIMARY specs declared more than once: {dups}', file=sys.stderr)
        return 1
    if mode == '--list':
        for n in sorted(names):
            print(n)
        return 0
    text = render(groups)
    if mode == '--stdout':
        sys.stdout.write(text)
    elif mode == '--write':
        with open(CSV_PATH, 'w', encoding='utf-8', newline='') as f:
            f.write(text)
    else:
        try:
            current = open(CSV_PATH, encoding='utf-8', newline='').read()
        except FileNotFoundError:
            current = None
        if current != text:
            print('error: specs.csv is out of date; run python3 -I scripts/make_specs_csv.py',
                  file=sys.stderr)
            return 1
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
