#!/usr/bin/env bash
# Tests scripts/fuzz-campaign.py with a fake fuzz executable. Builds nothing. Under a minute.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
case "$(uname -s)" in MINGW*|MSYS*|CYGWIN*)
  echo "test-fuzz-campaign: a campaign needs POSIX signals and process groups; use Linux or macOS" >&2
  exit 2 ;;
esac
work="$(mktemp -d "${TMPDIR:-/tmp}/fuzz-campaign-test.XXXXXX")"
campaign=""
cleanup() {
  if [ -n "$campaign" ]; then
    kill -TERM "$campaign" 2>/dev/null || true
    wait "$campaign" 2>/dev/null || true
  fi
  rm -rf "$work"
}
trap cleanup EXIT

checks=0
fail() { echo "test-fuzz-campaign: FAILED: $1" >&2; if [ -f "$work/log" ]; then cat "$work/log" >&2; fi; exit 1; }
ok() { checks=$((checks + 1)); echo "ok $1"; }
has() { grep -q -- "$2" "$1" || fail "$3: no '$2'"; }

# What each target of the fake does. Clean chunks use 0.1 s of CPU time and write one line to a
# ledger of their own, so that the counts of the campaign can be compared with something else.
cat > "$work/fake" <<'PY'
#!/usr/bin/env python3
import os, signal, sys, time
target, cases, seed, start = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
word = {"wav": "files", "x11": "streams"}.get(target, "cases")
print("%s seed=%d start=%s %s=%d" % (target, seed, start, word, cases), flush=True)
if target == "png":      # fails in every third chunk
    if seed % 3 == 0:
        print("FAIL wrong pixel, replay: lake exe fuzz png 1 %d 17" % seed, file=sys.stderr)
        sys.exit(1)
if target == "dbus":     # crashes
    os.kill(os.getpid(), signal.SIGSEGV)
if target == "font":     # hangs, and does not listen
    signal.signal(signal.SIGTERM, signal.SIG_IGN)
    time.sleep(600)
if target == "desktop":  # says FAIL, but exits with 0
    print("FAIL no number")
if target == "wayland":  # ends early without a word
    sys.exit(0)
if target == "x11":      # needs too much memory
    data = bytearray(os.urandom(1 << 20) * 200)
    time.sleep(600)
while time.process_time() < 0.1:
    pass
with open(os.environ["FAKE_LEDGER"], "a") as f:
    f.write("%s %d %d\n" % (target, seed, cases))
print("%s {} elapsedMs=1" % target)
PY
chmod +x "$work/fake"
export FAKE_LEDGER="$work/ledger"
: > "$FAKE_LEDGER"

run() { # directory, options…
  local dir="$1"; shift
  scripts/fuzz.sh --campaign "$dir" --binary "$work/fake" --jobs 4 "$@"
}
code_of() { local code=0; "$@" > "$work/log" 2>&1 || code=$?; echo "$code"; }

# 1. A clean campaign.
[ "$(code_of run "$work/clean" --cpu-hours 0.0005 --targets wav,events)" = 0 ] || fail "clean run"
has "$work/log" "complete, no failure" "clean run"
[ "$(code_of run "$work/clean" --cpu-hours 0.0005 --targets wav,events)" = 0 ] || fail "again"
[ "$(code_of scripts/fuzz.sh --summary "$work/clean")" = 0 ] || fail "summary of a clean run"
has "$work/log" "| wav |" "summary"
ok "a clean campaign ends with 0, and running it again does nothing"

# 2. Every kind of failure is found, and the others go on.
bad="png,dbus,font,desktop,wayland,x11,events"
code="$(code_of run "$work/bad" --cpu-hours 0.0004 --targets "$bad" --wall 2 --memory-mb 150 --max-failures 2)"
[ "$code" = 1 ] || fail "failures must give the exit code 1, not $code"
[ "$(code_of scripts/fuzz.sh --summary "$work/bad")" = 1 ] || fail "summary with failures"
has "$work/log" "png, chunk .*wrong pixel" "failure"
has "$work/log" 'replay: `lake exe fuzz png 1 [0-9]* 17`' "failure"
has "$work/log" "dbus, chunk .*crashed with signal SIGSEGV" "crash"
has "$work/log" 'replay: `lake exe fuzz dbus 20000 [0-9]* 0`' "crash"
has "$work/log" "font, chunk .*still running after 2 s" "hang"
has "$work/log" "desktop, chunk .*FAIL no number" "FAIL with exit code 0"
has "$work/log" "wayland, chunk .*does not say that all cases ran" "a silent end"
has "$work/log" "x11, chunk .*MB of memory" "memory"
has "$work/log" "| dbus | 0:00:00 | 0 % | 0 | 0 | 2 (given up) |" "a failed chunk counts as clean"
has "$work/log" "| events | .* | 0 |" "the good target"
output="$(sed -n 's/^  \* output: //p' "$work/log" | head -1)"
[ -s "$output" ] || fail "the output of a failure is kept"
ok "failure, crash, hang, FAIL with 0, silent end and memory are recorded; the exit code is 1"

# 3. Stopped in the middle, killed in the middle, and continued.
chunks() { python3 -I -c 'import json,sys; print(len(json.load(open(sys.argv[1]))["chunks"]))' "$1/state.json" 2>/dev/null || echo 0; }
# With exec, $! is the campaign. Some builds of bash keep a shell in between, and the signals would end that.
begin() {
  (exec scripts/fuzz.sh --campaign "$work/stop" --binary "$work/fake" --jobs 4 \
    --cpu-hours 0.0025 --targets wav,pulse,events) > "$work/log" 2>&1 &
  campaign=$!
}
wait_for() {
  local tries=0
  while [ "$(chunks "$work/stop")" -lt "$1" ]; do
    tries=$((tries + 1)); [ "$tries" -lt 200 ] || fail "no progress"
    sleep 0.05
  done
}
# The fake runs in Python, so a real campaign on the same machine does not count here.
children() { ps -axo command= | grep -c -E '[Pp]ython.* \./fuzz (wav|pulse|events) [0-9]+ [0-9]+ 0$' || true; }
begin; wait_for 5
# One look can fall between two chunks when the machine is busy.
seen=0
for ((i = 0; i < 40 && seen == 0; i++)); do seen="$(children)"; done
[ "$seen" -gt 0 ] || fail "this test does not see the children"
[ "$(code_of scripts/fuzz.sh --summary "$work/stop")" = 0 ] || fail "summary while it runs"
has "$work/log" "Campaign: running" "summary while it runs"
[ "$(code_of run "$work/stop" --cpu-hours 0.0025 --targets wav,pulse,events)" = 2 ] || fail "two at once"
has "$work/log" "is running in" "two at once"
kill -TERM "$campaign"; code=0; wait "$campaign" || code=$?; campaign=""
[ "$code" = 3 ] || fail "a stopped campaign must give 3, not $code"
[ "$(children)" = 0 ] || fail "children are left after SIGTERM"
first="$(chunks "$work/stop")"
ok "SIGTERM ends the campaign with 3 after $first chunks and leaves no child"

begin; wait_for $((first + 5))
kill -KILL "$campaign"; wait "$campaign" 2>/dev/null || true; campaign=""
second="$(chunks "$work/stop")"
[ "$second" -gt "$first" ] || fail "the second session did nothing"
[ "$(code_of run "$work/stop" --cpu-hours 0.0025 --targets wav,pulse,events)" = 0 ] || fail "end after two stops"
python3 -I - "$work/stop/state.json" "$FAKE_LEDGER" "$work/log" <<'PY' || fail "wrong counts"
import json, re, sys
state = json.load(open(sys.argv[1]))
ran = [tuple(x.split()) for x in open(sys.argv[2])]
said = open(sys.argv[3]).read()
chunks = state["chunks"]
keys = [(c["target"], c["number"]) for c in chunks]
assert len(set(keys)) == len(keys), "a chunk is there twice"
assert len({c["seed"] for c in chunks}) == len(chunks), "a seed is there twice"
for t in state["settings"]["targets"]:
    numbers = sorted(n for u, n in keys if u == t)
    assert numbers == list(range(len(numbers))), "a chunk is missing"
for c in chunks:
    assert (c["target"], str(c["seed"]), str(c["cases"])) in ran, "a chunk that never ended counts"
    assert c["verdict"] == "clean" and 0.1 <= c["cpu"] < 1, "wrong CPU time %r" % c["cpu"]
cases, clean = map(int, re.search(r"\| \*\*all\*\* \|[^|]*\|[^|]*\| (\d+) \| (\d+) \| 0 \|", said).groups())
assert cases == sum(c["cases"] for c in chunks) and clean == len(chunks), "wrong sums"
assert sum(c["cpu"] for c in chunks) >= 9, "less CPU time than asked for"
assert len(state["sessions"]) == 3
PY
ok "after SIGTERM and SIGKILL ($second chunks) the campaign ends, and every chunk counts once"

# 4. No mixing of two campaigns.
refused() { # why, options…
  local why="$1"; shift
  [ "$(code_of run "$work/clean" "$@")" = 2 ] || fail "$why must be refused"
  has "$work/log" "$why was" "$why"
}
refused cpu_hours --cpu-hours 1 --targets wav,events
refused targets --cpu-hours 0.0005 --targets wav
refused seed --cpu-hours 0.0005 --targets wav,events --seed 7
cp "$work/fake" "$work/fake.old"
echo "# another binary" >> "$work/fake"
refused binary --cpu-hours 0.0005 --targets wav,events
cp "$work/fake.old" "$work/fake"
cp "$work/clean/state.json" "$work/state.old"
sed 's/"commit": "[^"]*"/"commit": "0000"/' "$work/state.old" > "$work/clean/state.json"
refused commit --cpu-hours 0.0005 --targets wav,events
cp "$work/state.old" "$work/clean/state.json"
[ "$(code_of run "$work/clean" --cpu-hours 0.0005 --targets wav,events)" = 0 ] || fail "restored"
mkdir "$work/other"; echo x > "$work/other/file"
[ "$(code_of run "$work/other" --cpu-hours 1)" = 2 ] || fail "a directory with other files"
[ "$(code_of scripts/fuzz.sh --summary "$work/other")" = 2 ] || fail "a summary of nothing"
[ "$(code_of run "$work/new" --cpu-hours 0)" = 2 ] || fail "no CPU time"
[ "$(code_of run "$work/new" --cpu-hours 1 --targets nothing)" = 2 ] || fail "an unknown target"
ok "other settings, another binary, another commit and foreign directories are refused"

# 5. The wall limit of the plain use.
limited() { python3 -I scripts/fuzz-campaign.py --limit "$@"; }
[ "$(code_of limited 1 -- sleep 30)" = 124 ] || fail "the limit"
[ "$(code_of limited 0 -- true)" = 0 ] || fail "no limit"
[ "$(code_of limited 9 -- sh -c 'exit 7')" = 7 ] || fail "the exit code"
[ "$(code_of limited 9 -- sh -c 'kill -SEGV $$')" = 139 ] || fail "a crash"
ok "the wall limit of a single run"

echo "test-fuzz-campaign: PASS ($checks checks)"
