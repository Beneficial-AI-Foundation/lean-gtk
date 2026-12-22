#!/usr/bin/env bash
# Run a command against a private sound server, as with-xvfb.sh does for X
# (docs/sound-plan.md section 9). Never uses the caller's sound server, session bus or
# display.
#
# Usage: scripts/with-pulse.sh [--server pulse|pipewire] [--default-sink cap|null] CMD [ARGS...]
#
#   --server pulse      (default) a private PulseAudio daemon
#   --server pipewire   private PipeWire + WirePlumber + pipewire-pulse (graph rate 48000)
#   --default-sink S    the sink a client gets when it names none (default: cap)
#
# Both servers offer the same two sinks:
#
#   cap    a pipe sink: signed 16-bit little-endian, mono, written to a FIFO.
#          PulseAudio: 44100 Hz, not clocked (it renders as fast as the FIFO is read, and
#          stalls when nobody reads it). PipeWire: 48000 Hz, clocked.
#   null   a null sink: signed 16-bit little-endian, stereo, 48000 Hz, clocked.
#          PulseAudio's renders in blocks of up to 2 s while it has no stream, so the first
#          bytes of a new stream can be taken up to 2 s late.
#
# CMD runs with the caller's environment plus:
#
#   LGTK_PULSE         marker, "KIND:SOCKET" (like LGTK_XVFB)
#   LGTK_PULSE_KIND    pulse | pipewire
#   LGTK_PULSE_SOCKET  absolute path of the server's native-protocol Unix socket
#   LGTK_PULSE_COOKIE  a file of exactly 256 bytes: PulseAudio's cookie. pipewire-pulse
#                      ignores cookies; there the file holds 256 random bytes
#   LGTK_PULSE_FIFO    the FIFO of the pipe sink "cap"
#   LGTK_PULSE_RATE    the rate at which "cap" is byte-exact: 44100 (pulse), 48000 (pipewire)
#   LGTK_PULSE_PID     pid of the process that serves the socket (to kill it in a test)
#   LGTK_PULSE_DIR     the private directory; the server logs are $LGTK_PULSE_DIR/*.log.
#                      It is removed when the script exits
#   PULSE_SERVER       "unix:$LGTK_PULSE_SOCKET", and
#   PULSE_COOKIE       "$LGTK_PULSE_COOKIE". These two replace the caller's values so that
#                      a client that follows the standard lookup (the toolkit's driver)
#                      reaches the private server and cannot fall through to the caller's
#                      own server under $XDG_RUNTIME_DIR. A test that wants another server
#                      or no cookie overrides them for its own command.
#
# The servers themselves get an empty environment with a private HOME, XDG_RUNTIME_DIR,
# XDG_CONFIG_HOME and XDG_STATE_HOME, no display and no reachable message bus. CMD keeps
# its DISPLAY, so `with-xvfb.sh with-pulse.sh app` works.
#
# Exit status: that of CMD. Otherwise 2 for a usage error, 1 when a server that is present
# fails to start, and 77 when there is no server to run: then CMD is not run and one line
# on stderr says why. With CI set and not empty a missing server is a failure (1), not 77.
# On exit, error or signal (INT, TERM, HUP: CMD is terminated first) the servers are
# stopped and the private directory is removed. A watchdog does the same within about 2 s
# if the script itself is killed with KILL; CMD is then left to whoever killed the script.
# Only the processes this script started are signalled.
#
# Where the server comes from:
#   1. the installed binaries (pulseaudio; or pipewire, pipewire-pulse and wireplumber);
#   2. else the extraction fallback (sound-plan section 13, decision 6): the Debian
#      packages are fetched with `apt-get download` (apt checks them against the signed
#      repository index; nothing else is downloaded) and unpacked with `dpkg -x` into a
#      per-user cache, built in a temporary sibling directory and renamed into place.
#      Nothing is installed and nothing outside the cache changes.
#
#   LGTK_PULSE_ROOT         the cache (default ${XDG_CACHE_HOME:-$HOME/.cache}/lean-gtk/sound-root);
#                           the roots are $LGTK_PULSE_ROOT/pulse and $LGTK_PULSE_ROOT/pipewire
#   LGTK_PULSE_NO_FALLBACK  when not empty, forbid step 2: installed servers only (for CI)
#   LGTK_PULSE_KEEP         when not empty, keep the private directory and print its path
#
# A root is fetched once and then reused; delete $LGTK_PULSE_ROOT to fetch it again.
set -euo pipefail
me=with-pulse.sh
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)

usage() {
  echo "usage: $me [--server pulse|pipewire] [--default-sink cap|null] CMD [ARGS...]" >&2
  exit 2
}

kind=pulse
default_sink=cap
while [ "$#" -gt 0 ]; do
  case "$1" in
    --server) [ "$#" -ge 2 ] || usage; kind=$2; shift 2 ;;
    --server=*) kind=${1#--server=}; shift ;;
    --default-sink) [ "$#" -ge 2 ] || usage; default_sink=$2; shift 2 ;;
    --default-sink=*) default_sink=${1#--default-sink=}; shift ;;
    -h|--help) sed -n '2,/^set -euo/{/^set -euo/d;s/^# \{0,1\}//;p;}' "${BASH_SOURCE[0]}"; exit 0 ;;
    --) shift; break ;;
    -*) usage ;;
    *) break ;;
  esac
done
[ "$#" -gt 0 ] || usage
case "$kind" in pulse|pipewire) ;; *) usage ;; esac
case "$default_sink" in cap|null) ;; *) usage ;; esac

# No server to run: skip, or fail under CI. CMD is not run.
missing() {
  if [ -n "${CI:-}" ]; then
    echo "$me: $1 (CI is set, so this is a failure)" >&2
    exit 1
  fi
  echo "$me: skipped: $1" >&2
  exit 77
}
die() { echo "$me: $1" >&2; exit 1; }

case "$kind" in
  pulse)
    bins=(pulseaudio)
    pkgs=(pulseaudio libtdb1 libspeexdsp1)
    twin=libpulse0 ;;        # fetched at the daemon's own version when the repository has it
  pipewire)
    bins=(pipewire pipewire-pulse wireplumber)
    pkgs=(pipewire pipewire-bin pipewire-pulse libpipewire-0.3-0t64 libpipewire-0.3-modules
          libspa-0.2-modules wireplumber libwireplumber-0.5-0 liblua5.4-0)
    twin= ;;
esac
arch=$(dpkg-architecture -qDEB_HOST_MULTIARCH 2>/dev/null || echo "$(uname -m)-linux-gnu")

# ---------------------------------------------------------------------------------------
# Locate the server: root="" means the installed one, otherwise an extracted root.

installed() {
  local b
  for b in "${bins[@]}"; do command -v "$b" >/dev/null 2>&1 || return 1; done
}

stamp_name=.lgtk-sound-root
stamp_line="lgtk-sound-root 1 $kind $arch ${pkgs[*]} $twin"

root_ready() { [ -f "$1/$stamp_name" ] && [ "$(head -n 1 "$1/$stamp_name")" = "$stamp_line" ]; }

# The libraries an extracted server needs must all resolve, from the root or the system.
root_links() {
  local r=$1 lib="$1/usr/lib/$arch" files f out
  command -v ldd >/dev/null 2>&1 || return 0
  case "$kind" in
    pulse)
      local mods
      mods=$(echo "$r"/usr/lib/pulse-*/modules)
      files=("$r/usr/bin/pulseaudio" "$mods/module-native-protocol-unix.so"
             "$mods/module-pipe-sink.so" "$mods/module-null-sink.so")
      out=$(LD_LIBRARY_PATH="$lib:$lib/pulseaudio:$mods" ldd "${files[@]}" 2>&1) || true ;;
    pipewire)
      files=("$r/usr/bin/pipewire" "$r/usr/bin/wireplumber"
             "$lib/pipewire-0.3/libpipewire-module-protocol-pulse.so"
             "$lib/pipewire-0.3/libpipewire-module-pipe-tunnel.so")
      out=$(LD_LIBRARY_PATH="$lib" ldd "${files[@]}" 2>&1) || true ;;
  esac
  for f in "${files[@]}"; do
    [ -e "$f" ] || { why="the extracted packages lack ${f#"$r"}"; return 1; }
  done
  if grep -q 'not found' <<<"$out"; then
    why=$(grep 'not found' <<<"$out" | awk '{print $1}' | sort -u | tr '\n' ' ')
    why="the extracted server needs libraries this machine lacks: $why"
    return 1
  fi
}

# Download and unpack into a temporary sibling of the root, then rename it into place.
build_root() {
  local dest=$1 tmp deb version
  command -v apt-get >/dev/null 2>&1 || { why="no apt-get for the extraction fallback"; return 1; }
  command -v dpkg >/dev/null 2>&1 || { why="no dpkg for the extraction fallback"; return 1; }
  tmp=$(mktemp -d "$cache/.tmp-$kind.XXXXXX") || { why="cannot write to $cache"; return 1; }
  mkdir "$tmp/debs" "$tmp/root"
  if ! (cd "$tmp/debs" && timeout 300 apt-get -q -o APT::Get::AllowUnauthenticated=false \
          download "${pkgs[@]}") >"$tmp/apt.log" 2>&1; then
    why=$(grep -m 1 -E '^(E|W):|403|Blocked' "$tmp/apt.log" || tail -n 1 "$tmp/apt.log")
    why="apt-get download failed: $why"
    rm -rf "$tmp"
    return 1
  fi
  if [ -n "$twin" ]; then
    # Optional: the client library at the daemon's version, so the two match. Without it
    # the daemon uses the installed one.
    version=$(dpkg-deb -f "$(echo "$tmp"/debs/"${pkgs[0]}"_*.deb)" Version 2>/dev/null || true)
    [ -z "$version" ] || (cd "$tmp/debs" && timeout 120 apt-get -q \
        -o APT::Get::AllowUnauthenticated=false download "$twin=$version") >>"$tmp/apt.log" 2>&1 || true
  fi
  for deb in "$tmp"/debs/*.deb; do
    if ! dpkg -x "$deb" "$tmp/root" 2>>"$tmp/apt.log"; then
      why="dpkg -x failed for $(basename "$deb")"
      rm -rf "$tmp"
      return 1
    fi
  done
  if ! root_links "$tmp/root"; then rm -rf "$tmp"; return 1; fi
  { echo "$stamp_line"; (cd "$tmp/debs" && sha256sum -- *.deb); } >"$tmp/root/$stamp_name"
  # An older layout is moved aside. Without a lock two callers can get here together:
  # the first rename wins and the second caller uses the winner's root.
  if [ -e "$dest" ] && ! root_ready "$dest"; then mv "$dest" "$tmp/stale"; fi
  mv -T "$tmp/root" "$dest" 2>/dev/null || true
  rm -rf "$tmp"
  root_ready "$dest" || { why="could not put the extracted root at $dest"; return 1; }
}

root=
why=
if ! installed; then
  [ -z "${LGTK_PULSE_NO_FALLBACK:-}" ] \
    || missing "${bins[*]} not installed and LGTK_PULSE_NO_FALLBACK forbids the extraction fallback"
  cache=${LGTK_PULSE_ROOT:-${XDG_CACHE_HOME:-${HOME:-}/.cache}/lean-gtk/sound-root}
  case "$cache" in
    /*) ;;
    *) missing "${bins[*]} not installed and no cache directory for the extraction fallback" ;;
  esac
  root=$cache/$kind
  if ! root_ready "$root"; then
    mkdir -p "$cache" 2>/dev/null || missing "${bins[*]} not installed and $cache cannot be created"
    if command -v flock >/dev/null 2>&1; then
      exec {lock}>"$cache/.lock"
      flock -w 600 "$lock" || missing "${bins[*]} not installed and $cache/.lock stayed locked"
    fi
    root_ready "$root" || build_root "$root" || missing "${bins[*]} not installed; $why"
    if [ -n "${lock:-}" ]; then exec {lock}>&-; fi
  fi
fi

# ---------------------------------------------------------------------------------------
# The private directory, the watchdog and the cleanup.

command -v setsid >/dev/null 2>&1 || die "setsid not found (util-linux)"
command -v python3 >/dev/null 2>&1 \
  || die "python3 not found (needed to check that the server is ready)"

dir=$(mktemp -d "${TMPDIR:-/tmp}/lgp.XXXXXX")
case "$dir" in
  *[!A-Za-z0-9_./+-]*)
    rmdir "$dir"
    die "the temporary directory $dir has characters the server configuration cannot quote" ;;
esac
pids=()
cmd_pid=

# If this script is killed outright, its end of the pipe closes and the watchdog, in its
# own session, stops the servers and removes the directory. A normal exit tells it "done".
exec {watch}> >(exec setsid bash -c '
  trap "" INT TERM HUP
  word=
  read -r word || true
  [ "$word" = done ] && exit 0
  [ -f "$1/pids" ] || exit 0
  while read -r pid; do kill -TERM "$pid" 2>/dev/null; done <"$1/pids"
  sleep 2
  while read -r pid; do kill -KILL "$pid" 2>/dev/null; done <"$1/pids"
  [ -n "$2" ] || rm -rf "$1"
' with-pulse-watchdog "$dir" "${LGTK_PULSE_KEEP:-}" >/dev/null 2>&1)

# A child of this shell that has exited stays visible to `kill -0` until it is waited for,
# so "alive" also looks at its state.
alive() {
  kill -0 "$1" 2>/dev/null || return 1
  ! grep -q '^State:[[:space:]]*Z' "/proc/$1/status" 2>/dev/null
}

# terminate SECONDS PID...: TERM, then KILL for whatever is left after SECONDS; reaps them.
terminate() {
  local limit=$(($1 * 20)) i pid any
  shift
  [ "$#" -gt 0 ] || return 0
  kill -TERM "$@" 2>/dev/null || true
  for ((i = 0; i < limit; i++)); do
    any=0
    for pid in "$@"; do
      if alive "$pid"; then any=1; fi
    done
    [ "$any" -eq 1 ] || break
    sleep 0.05
  done
  kill -KILL "$@" 2>/dev/null || true
  wait "$@" 2>/dev/null || true
}

stop_servers() {
  terminate 3 ${pids[@]+"${pids[@]}"}
  pids=()
}

cleanup() {
  local status=$?
  trap - EXIT
  trap '' INT TERM HUP
  stop_servers
  rm -f "$dir/pids"
  if [ -n "${LGTK_PULSE_KEEP:-}" ]; then
    echo "$me: kept $dir" >&2
  else
    rm -rf "$dir"
  fi
  echo done >&"$watch" 2>/dev/null || true
  exec {watch}>&-
  exit "$status"
}

# A signal stops CMD first (an interrupt is passed on as TERM: a background child of a
# shell ignores INT), then the EXIT trap cleans up.
on_signal() {
  trap '' INT TERM HUP
  if [ -n "$cmd_pid" ]; then terminate 5 "$cmd_pid"; fi
  exit "$1"
}
trap cleanup EXIT
trap 'on_signal 130' INT
trap 'on_signal 143' TERM
trap 'on_signal 129' HUP

fail_start() {
  echo "$me: $1" >&2
  local log
  for log in "$dir"/*.log; do
    [ -s "$log" ] || continue
    echo "$me: last lines of ${log##*/}:" >&2
    tail -n 15 "$log" >&2
  done
  exit 1
}

# Start one server in its own session with an empty environment. $1 is its log name; the
# rest is `VAR=value ... program args`.
start() {
  local log=$1
  shift
  (cd / && exec setsid env -i PATH="$PATH" LANG=C \
      HOME="$dir/home" XDG_RUNTIME_DIR="$dir/run" XDG_CONFIG_HOME="$dir/home/.config" \
      XDG_STATE_HOME="$dir/state" XDG_CACHE_HOME="$dir/home/.cache" \
      XDG_DATA_HOME="$dir/home/.local/share" \
      DBUS_SESSION_BUS_ADDRESS="unix:path=$dir/no-session-bus" \
      DBUS_SYSTEM_BUS_ADDRESS="unix:path=$dir/no-system-bus" \
      "$@") >"$dir/$log.log" 2>&1 </dev/null {watch}>&- &
  pids+=("$!")
  echo "$!" >>"$dir/pids"
}

# wait_socket PATH PID NAME: the socket appears within 10 s, or the start has failed.
wait_socket() {
  local i
  for ((i = 0; i < 200; i++)); do
    [ -S "$1" ] && return 0
    alive "$2" || fail_start "$3 exited before its socket appeared"
    sleep 0.05
  done
  fail_start "$3 did not create $1 within 10 s"
}

mkdir -p "$dir/home/.config" "$dir/run" "$dir/state"
chmod 700 "$dir" "$dir/run"
fifo=$dir/fifo
cookie=$dir/cookie
lib=$root/usr/lib/$arch

case "$kind" in
  pulse)
    socket=$dir/run/native
    rate=44100
    : >"$dir/daemon.conf"       # so that no daemon.conf of the machine or the caller applies
    {
      echo "load-module module-pipe-sink sink_name=cap file=$fifo format=s16le rate=44100 channels=1"
      echo "load-module module-null-sink sink_name=null format=s16le rate=48000 channels=2"
      echo "load-module module-native-protocol-unix socket=$socket auth-cookie=$cookie"
    } >"$dir/startup.pa"
    server_env=(PULSE_CONFIG="$dir/daemon.conf" PULSE_RUNTIME_PATH="$dir/run"
                PULSE_STATE_PATH="$dir/state")
    server_cmd=(pulseaudio)
    server_args=()
    if [ -n "$root" ]; then
      modules=$(echo "$root"/usr/lib/pulse-*/modules)
      # libprotocol-native.so sits next to the modules and is not on the default search path.
      server_env+=(LD_LIBRARY_PATH="$lib:$lib/pulseaudio:$modules")
      server_cmd=("$root/usr/bin/pulseaudio")
      server_args=(--dl-search-path="$modules")
    fi
    start pulse "${server_env[@]}" "${server_cmd[@]}" -n --daemonize=no --use-pid-file=no \
      --exit-idle-time=-1 --disallow-exit --high-priority=no --realtime=no \
      --disable-shm=yes --enable-memfd=no --log-target=stderr --log-level=info \
      ${server_args[@]+"${server_args[@]}"} -F "$dir/startup.pa"
    server_pid=${pids[0]}
    wait_socket "$socket" "$server_pid" pulseaudio
    ;;
  pipewire)
    socket=$dir/run/pulse/native
    rate=48000
    share=$root/usr/share
    [ -f "$share/pipewire/pipewire.conf" ] || fail_start "no pipewire.conf under $share/pipewire"
    # A private configuration directory: the stock files plus two additions. With
    # PIPEWIRE_CONFIG_DIR set, PipeWire reads no other configuration.
    mkdir -p "$dir/conf/pipewire.conf.d" "$dir/conf/pipewire-pulse.conf.d"
    cp -R "$share/pipewire/." "$dir/conf/"
    cat >"$dir/conf/pipewire.conf.d/10-lgtk.conf" <<EOF
context.properties = {
    default.clock.rate          = 48000
    default.clock.allowed-rates = [ 48000 ]
}
EOF
    cat >"$dir/conf/pipewire-pulse.conf.d/10-lgtk.conf" <<EOF
pulse.cmd = [
    { cmd = "load-module" args = "module-pipe-sink sink_name=cap file=$fifo format=s16le rate=48000 channels=1" }
    { cmd = "load-module" args = "module-null-sink sink_name=null format=s16le rate=48000 channels=2" }
]
EOF
    head -c 256 /dev/urandom >"$cookie"
    server_env=(PIPEWIRE_CONFIG_DIR="$dir/conf")
    bin=
    if [ -n "$root" ]; then
      bin=$root/usr/bin/
      server_env+=(LD_LIBRARY_PATH="$lib" PIPEWIRE_MODULE_DIR="$lib/pipewire-0.3"
                   SPA_PLUGIN_DIR="$lib/spa-0.2" SPA_DATA_DIR="$share/spa-0.2"
                   WIREPLUMBER_MODULE_DIR="$lib/wireplumber-0.5"
                   WIREPLUMBER_DATA_DIR="$share/wireplumber"
                   WIREPLUMBER_CONFIG_DIR="$share/wireplumber")
    fi
    # Messages about D-Bus and RTKit in the logs are expected: there is no bus to reach.
    start pipewire "${server_env[@]}" "${bin}pipewire"
    wait_socket "$dir/run/pipewire-0" "${pids[0]}" pipewire
    # The "policy" profile links streams to sinks and opens no hardware. WirePlumber 0.4
    # (Ubuntu 24.04) has no profiles; its policy.conf does the same, but without the two
    # modules that keep the default sink.
    wp_args=(-p policy)
    wp_help=$(env "${server_env[@]}" "${bin}wireplumber" --help 2>/dev/null) || true
    if [[ $wp_help != *--profile* ]]; then
      wp_args=(-c policy.conf)
      mkdir -p "$dir/home/.config/wireplumber/policy.lua.d"
      echo 'load_module("metadata") load_module("default-nodes", {["use-persistent-storage"] = false})' \
        >"$dir/home/.config/wireplumber/policy.lua.d/10-lgtk.lua"
    fi
    start wireplumber "${server_env[@]}" "${bin}wireplumber" "${wp_args[@]}"
    start pipewire-pulse "${server_env[@]}" "${bin}pipewire-pulse"
    server_pid=${pids[2]}
    wait_socket "$socket" "$server_pid" pipewire-pulse
    ;;
esac
[ "${#socket}" -le 107 ] \
  || fail_start "the socket path $socket is longer than 107 bytes; use a shorter TMPDIR"

# Ready means: the server authenticates a client that sends the cookie, both sinks exist,
# and the default sink is the one asked for.
probe() { python3 -I "$here/pulse-probe.py" "$@" --socket "$socket" --cookie "$cookie" {watch}>&-; }
cookie_ready() { [ -f "$cookie" ] && [ "$(wc -c <"$cookie")" -eq 256 ]; }
for ((i = 0; i < 200; i++)); do
  cookie_ready && break
  sleep 0.05
done
cookie_ready || fail_start "the $kind server wrote no cookie of 256 bytes to $cookie"
probe wait --sink cap --timeout 15 >"$dir/ready.log" 2>&1 \
  && probe wait --sink null --timeout 15 >>"$dir/ready.log" 2>&1 \
  && probe default-sink "$default_sink" --timeout 15 >>"$dir/ready.log" 2>&1 \
  || fail_start "the $kind server did not become ready"
[ -p "$fifo" ] || fail_start "the pipe sink did not create $fifo"

# ---------------------------------------------------------------------------------------
# Run CMD. It is a background child so that a signal reaches the traps at once; `<&0`
# keeps its standard input.

env LGTK_PULSE="$kind:$socket" LGTK_PULSE_KIND="$kind" LGTK_PULSE_SOCKET="$socket" \
    LGTK_PULSE_COOKIE="$cookie" LGTK_PULSE_FIFO="$fifo" LGTK_PULSE_RATE="$rate" \
    LGTK_PULSE_PID="$server_pid" LGTK_PULSE_DIR="$dir" \
    PULSE_SERVER="unix:$socket" PULSE_COOKIE="$cookie" \
    "$@" <&0 {watch}>&- &
cmd_pid=$!
status=0
wait "$cmd_pid" || status=$?
cmd_pid=
exit "$status"
