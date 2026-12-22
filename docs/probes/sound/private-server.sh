#!/usr/bin/env bash
# The feasibility probe of docs/sound-plan.md section 3, kept as its record. The maintained
# tools are scripts/with-pulse.sh (private server; it also fetches and extracts the
# packages) and scripts/pulse-probe.py (the client that was pulse_probe.py, pulse_ctl.py
# and pulse_auth_race.py here: subcommands play, ctl and auth-race).
#
# Start or stop a private sound server by hand. Every file lives under DIR; the caller's
# own sound server, session bus and display are never consulted.
#
#   private-server.sh pulse    DIR [ROOT]   PulseAudio: pipe sink "cap" (s16le mono 44100)
#                                           and null sink "null" (s16le stereo 48000)
#   private-server.sh pipewire DIR [ROOT]   PipeWire + WirePlumber + pipewire-pulse
#   private-server.sh stop     DIR
#
# ROOT is where the packages live: "/" when they are installed, or the directory that
# `dpkg -x` extracted them into. Extraction needs no root and leaves the system untouched:
#
#   mkdir debs root && (cd debs && apt-get download pulseaudio libtdb1 libspeexdsp1 \
#       pipewire pipewire-bin pipewire-pulse libpipewire-0.3-modules \
#       wireplumber libwireplumber-0.5-0 liblua5.4-0 pulseaudio-utils)
#   for d in debs/*.deb; do dpkg -x "$d" root; done
#
# On success the script prints the native socket (and, for PulseAudio, the cookie and the
# FIFO of the pipe sink). Keep DIR short: a Unix socket path holds at most 107 bytes.
set -euo pipefail
usage() { sed -n '2,24p' "${BASH_SOURCE[0]}" >&2; exit 2; }
(( $# >= 2 )) || usage
mode=$1
dir=$(mkdir -p "$2" && cd "$2" && pwd)
root=${3:-/}
root=${root%/}
arch=$(dpkg-architecture -qDEB_HOST_MULTIARCH 2>/dev/null || echo "$(uname -m)-linux-gnu")
lib="$root/usr/lib/$arch"

clean_env() {
  unset DISPLAY WAYLAND_DISPLAY DBUS_SESSION_BUS_ADDRESS PULSE_SERVER PULSE_COOKIE
  export HOME="$dir/home" XDG_RUNTIME_DIR="$dir/run" XDG_CONFIG_HOME="$dir/home/.config"
  export XDG_STATE_HOME="$dir/state"
  mkdir -p "$HOME" "$XDG_RUNTIME_DIR" "$XDG_STATE_HOME"
  chmod 700 "$XDG_RUNTIME_DIR"
}

wait_for() {
  for _ in $(seq 100); do
    [ -S "$1" ] && return 0
    sleep 0.05
  done
  echo "private-server: $1 did not appear; see the logs in $dir" >&2
  exit 1
}

case "$mode" in
  pulse)
    clean_env
    modules=$(echo "$root"/usr/lib/pulse-*/modules)
    [ -d "$modules" ] || { echo "private-server: no PulseAudio modules under $root" >&2; exit 1; }
    # libprotocol-native.so sits next to the modules and is not on the default search path.
    export LD_LIBRARY_PATH="$lib:$lib/pulseaudio:$modules"
    export PULSE_RUNTIME_PATH="$dir/run" PULSE_STATE_PATH="$dir/state"
    setsid "$root/usr/bin/pulseaudio" -n --daemonize=no --use-pid-file=no --exit-idle-time=-1 \
      --disallow-exit --high-priority=no --realtime=no --dl-search-path="$modules" \
      --log-target="file:$dir/pulse.log" --log-level=info \
      -L "module-native-protocol-unix socket=$dir/run/native" \
      -L "module-pipe-sink sink_name=cap file=$dir/fifo format=s16le rate=44100 channels=1" \
      -L "module-null-sink sink_name=null format=s16le rate=48000 channels=2" \
      >"$dir/pulse.out" 2>&1 &
    echo "$!" >>"$dir/pids"
    wait_for "$dir/run/native"
    echo "socket=$dir/run/native"
    echo "cookie=$HOME/.config/pulse/cookie"
    echo "fifo=$dir/fifo"
    ;;
  pipewire)
    clean_env
    export LD_LIBRARY_PATH="$lib" PATH="$root/usr/bin:$PATH"
    export PIPEWIRE_MODULE_DIR="$lib/pipewire-0.3" PIPEWIRE_CONFIG_DIR="$root/usr/share/pipewire"
    # The SPA plugins come from libspa-0.2-modules; fall back to the system copy.
    if [ -d "$lib/spa-0.2" ]; then export SPA_PLUGIN_DIR="$lib/spa-0.2"
    else export SPA_PLUGIN_DIR="/usr/lib/$arch/spa-0.2"; fi
    export WIREPLUMBER_MODULE_DIR="$lib/wireplumber-0.5"
    export WIREPLUMBER_DATA_DIR="$root/usr/share/wireplumber"
    export WIREPLUMBER_CONFIG_DIR="$root/usr/share/wireplumber"
    # Messages about D-Bus, RTKit, BlueZ and libcamera in the logs are expected here.
    setsid pipewire >"$dir/pipewire.log" 2>&1 &
    echo "$!" >>"$dir/pids"
    wait_for "$dir/run/pipewire-0"
    setsid wireplumber >"$dir/wireplumber.log" 2>&1 &
    echo "$!" >>"$dir/pids"
    setsid pipewire-pulse >"$dir/pipewire-pulse.log" 2>&1 &
    echo "$!" >>"$dir/pids"
    wait_for "$dir/run/pulse/native"
    echo "socket=$dir/run/pulse/native"
    echo "sink=auto_null   # until a sink is loaded, e.g. with pactl load-module module-pipe-sink"
    ;;
  stop)
    [ -f "$dir/pids" ] || exit 0
    while read -r pid; do kill -TERM "$pid" 2>/dev/null || true; done <"$dir/pids"
    rm -f "$dir/pids"
    ;;
  *) usage ;;
esac
