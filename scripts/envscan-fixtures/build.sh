#!/usr/bin/env bash
# Compile the environment-scan fixtures (task 0.3) into OUTDIR with `lean -o` (they import only
# Init; a few seconds). Run from anywhere; needs the toolchain (`lake env`).
#   scripts/envscan-fixtures/build.sh OUTDIR
# The fixtures are never part of the Lake build (outside the LeanGtk/ and Tests/ globs) nor of
# the source scan (only top-level scripts/*.lean). Some plant `sorry` on purpose: their
# "declaration uses 'sorry'" warnings are expected and silenced here.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
out="${1:?usage: build.sh OUTDIR}"
mkdir -p "$out"
out="$(cd "$out" && pwd)"
# Dependency order (a module after its imports).
mods=(
  LeanGtk/Driver/Fonts
  LeanGtk/Driver/Mac LeanGtk/Driver/Wayland LeanGtk/Driver/Worker
  LeanGtk/Driver/Posix LeanGtk/Driver/Assets LeanGtk/Driver/Audio LeanGtk/Driver/MacAudio
  EnvFx/Core/Clean EnvFx/Proofs/Clean EnvFx/Proofs/Native EnvFx/Core/Sorry EnvFx/Core/AuxSorry
  EnvFx/Core/Axiom EnvFx/Core/Extern EnvFx/Core/ImplBy EnvFx/Core/Unsafe EnvFx/Core/Partial
  EnvFx/Core/Io EnvFx/Core/FakeTwin EnvFx/Driver/Run EnvFx/Driver/Sorry EnvFx/Core/Step
  EnvFx/Core/Leak EnvFx/Core/Peek EnvFx/Core/Init
  FxDemoLeak FxDemoDisplay SealedHello FxSealed FxSealedMixed FxAppClean FxAppLeak FxAppPeek FxAppInit TestsFxMain)
cd "$here/../.."
lp="$(lake env printenv LEAN_PATH)"
# Windows separates search paths with a semicolon and needs its own form of the directory.
sep=:
lib="$out"
if command -v cygpath >/dev/null 2>&1; then sep=';'; lib="$(cygpath -m "$out")"; fi
for m in "${mods[@]}"; do
  mkdir -p "$out/$(dirname "$m")"
  if ! LEAN_PATH="$lib$sep$lp" lake env lean -R "$here" -o "$out/$m.olean" "$here/$m.lean" \
      >"$out/build.log" 2>&1; then
    cat "$out/build.log" >&2
    echo "envscan fixtures: cannot compile $m" >&2
    exit 1
  fi
done
echo "envscan fixtures: ${#mods[@]} modules compiled into $out"
