"""Lean 4.36 generated C guard (Plan §8, task 15.3).

Check direct calls in generated functions. Copy-on-write is dynamic. In
addition to explicit copies, reject the visible sharing pattern of retaining
a buffer before a destructive update on the same C variable. This conservative
check cannot see aliases passed in by callers. Keep runtime sharing tests.
"""

from pathlib import Path
import re
import sys


# Preserve offsets and line numbers while hiding braces and calls in literals.
QUOTED = re.compile(r"""//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'""", re.S)
FUNCTION = re.compile(
    r"^(?:LEAN_EXPORT\s+|static\s+)?\w+\s*\*?\s+(\w+)\s*\([^(){};]*\)\s*\{", re.M)
BRACE = re.compile(r"[{}]")
LITERAL = re.compile(r"\blean_cstr_to_nat\s*\(")
ARITH = re.compile(
    r"\b(?:lean_(?:int|nat)_(?:big_|overflow_)?|l_(?:Nat|Int)_)"
    r"(?:add|sub|mul|div|div_exact|ediv|mod|emod|neg|neg_succ_of_nat|abs|pred|succ|"
    r"gcd|log|log2|pow|powmod|land|lor|lxor|xor|shiftl|shiftr|shiftLeft|shiftRight)"
    r"(?:___\w+)?\s*\(")
BOX = re.compile(r"\b(?:lean_box_(?:uint\d+|usize|float\d*)|\w+___boxed)\s*\(")
COPY = re.compile(
    r"\b(?:lean_\w*(?:copy\w*array|array\w*copy)\w*|"
    r"lean_(?:byte_|float_)?array_(?:mk|data)|lean_ensure_exclusive_array|"
    r"lean_sarray_ensure_exclusive|"
    r"l_(?:Byte|Float)?Array_(?:copy|extract|append|toList)\w*|memcpy|memmove)\s*\(")
RETAIN = re.compile(r"\blean_inc(?:_ref)?(?:_n)?\s*\(\s*(\w+)\b")
UPDATE = re.compile(
    r"\blean_(?:byte_|float_)?array_(?:[fu]?set|[fu]?swap|push|pop)\s*\(\s*(\w+)\b")


def inspect(text, wanted):
    """Return (line, enclosing symbol, reason) for each violation."""
    if not wanted and "lean_cstr_to_nat" not in text:
        return []
    code = QUOTED.sub(lambda m: re.sub(r"[^\n]", " ", m[0]), text)
    missing = set(wanted)
    errors = []
    literals = {m.start() for m in LITERAL.finditer(code)}
    for fn in FUNCTION.finditer(code):
        name = fn[1]
        if name not in wanted and not literals:
            continue
        depth = 1
        for token in BRACE.finditer(code, fn.end()):
            depth += 1 if token[0] == "{" else -1
            if depth == 0:
                end = token.start()
                break
        else:
            raise ValueError(f"unterminated function {name}")

        def report(pos, reason):
            errors.append((code.count("\n", 0, pos) + 1, name, reason))

        for call in LITERAL.finditer(code, fn.end(), end):
            literals.remove(call.start())
            if not name.startswith(("_init_", "initialize_")):
                report(call.start(), "lean_cstr_to_nat outside initializer")
        if name not in wanted:
            continue
        missing.discard(name)
        for pattern, label in [(ARITH, "boxed arithmetic"), (BOX, "scalar boxing"),
                               (COPY, "array copy")]:
            for call in pattern.finditer(code, fn.end(), end):
                report(call.start(), f"{label} in {call[0][:-1].strip()}")
        retained = set()
        previous = fn.end()
        for update in UPDATE.finditer(code, fn.end(), end):
            retained.update(RETAIN.findall(code, previous, update.start()))
            if update[1] in retained:
                report(update.start(), f"array retained before update of {update[1]}")
            previous = update.end()
    for pos in sorted(literals):
        errors.append((code.count("\n", 0, pos) + 1, "?", "unclassified lean_cstr_to_nat"))
    for name in sorted(missing):
        errors.append((0, name, "missing hot function definition"))
    return errors


def check():
    # Derive the inventory from current sources so removed modules' old C
    # cannot poison the gate. The Lake default and tests build emit these.
    files = [Path("LeanGtk.lean")]
    for directory in ["LeanGtk", "Tests", "apps"]:
        files.extend(sorted(Path(directory).rglob("*.lean")))
    sources = {}
    for source in files:
        path = source.relative_to("apps") if source.parts[0] == "apps" else source
        sources[".".join(path.with_suffix("").parts)] = source

    hot = {}
    for line in Path("scripts/codegen-hot.txt").read_text().splitlines():
        fields = line.partition("#")[0].split()
        if not fields:
            continue
        module, name = fields
        if module not in sources or name in hot.setdefault(module, set()):
            raise ValueError(f"unknown module or duplicate entry {line}")
        hot[module].add(name)
    if not hot:
        raise ValueError("empty hot function list")

    failures = 0
    for module, source in sources.items():
        path = Path(".lake/build/ir", *module.split(".")).with_suffix(".c")
        text = path.read_text(encoding="utf-8")
        if not text.startswith(f"// Lean compiler output\n// Module: {module}\n"):
            raise ValueError(f"unexpected generated file {path}")
        for line, name, reason in inspect(text, hot.get(module, set())):
            print(f"{path}:{line}: {reason} in {name} ({source})", file=sys.stderr)
            failures += 1
    count = sum(map(len, hot.values()))
    print(f"codegen: {len(sources)} modules, {count} hot functions, {failures} violations")
    return int(failures != 0)


def self_test():
    base = """
static lean_object* _init_l_const___closed__0(void){
{ return lean_cstr_to_nat("4294967296"); }
}
LEAN_EXPORT lean_object* initialize_project(uint8_t builtin) {
return lean_cstr_to_nat("4294967296");
}
lean_object* hot(lean_object*);
lean_object* cold(lean_object* a){ return lean_nat_add(a,a); }
"""
    hot = """LEAN_EXPORT lean_object* hot(lean_object* a)
{
/* } lean_nat_add(a,a); */ // lean_cstr_to_nat(
const char* msg = "lean_copy_sarray(a,42) {";
if (ok) { return lean_byte_array_fset(a,i,x); }
return a;
}
"""
    cases = [
        (base + hot, []),
        (base, ["missing hot"]),
        (base + hot + 'void helper_init_x(void){ lean_cstr_to_nat\n("7"); }', ["lean_cstr"]),
        (base + hot.replace("return a;", "lean_int_mul(a,a); lean_nat_add(a,a);"),
         ["boxed arithmetic", "boxed arithmetic"]),
        (base + hot.replace("return a;", "lean_box_uint32(x); l_f___boxed(a);"),
         ["scalar boxing", "scalar boxing"]),
        (base + hot.replace("return a;", "lean_copy_expand_array_nonlinear(a,0);"
                            "lean_copy_sarray(a,cap); lean_byte_array_copy_slice(a,b);"),
         ["array copy"] * 3),
        (base + hot.replace("if (ok)", "lean_inc_ref(a); if (ok)"), ["array retained"]),
        (base + hot.replace("if (ok)", "lean_inc_ref(b); if (ok)"), []),
    ]
    for index, (text, expected) in enumerate(cases):
        found = [reason for _, _, reason in inspect(text, {"hot"})]
        if len(found) != len(expected) or any(not f.startswith(e) for f, e in zip(found, expected)):
            raise ValueError(f"self-test {index} expected {expected}, got {found}")
    print(f"codegen: {len(cases)} self-tests passed")


if __name__ == "__main__":
    try:
        if sys.argv[1:] == ["--self-test"]:
            self_test()
        elif len(sys.argv) == 1:
            sys.exit(check())
        else:
            sys.exit("usage: python3 -I scripts/codegen.py [--self-test]")
    except (OSError, ValueError) as error:
        sys.exit(f"codegen: {error}")
