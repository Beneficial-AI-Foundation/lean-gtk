# shellcheck shell=bash
# Sourced by the scripts/macos-*.sh that build C clients of the native shims (Plan.md §3.4, §4.13).
#   LGTK_SANITIZE=address,undefined,float-cast-overflow   builds shims and C clients with sanitizers.
#   LGTK_COVERAGE=DIR   (with it) also counts calls: leaves each program NAME and NAME.profraw in DIR.
# Clients in Lean are left out then: leanc has no sanitizer runtime. The address sanitizer of
# Apple does not look for leaks. Sets `instrument`, for compiling and for linking.
instrument=()
if [[ -n "${LGTK_SANITIZE:-}" ]]; then
    instrument=(-g -O1 -U_FORTIFY_SOURCE -fno-omit-frame-pointer
        "-fsanitize=$LGTK_SANITIZE" -fno-sanitize-recover=all)
    export ASAN_OPTIONS="${ASAN_OPTIONS:-strict_string_checks=1:detect_stack_use_after_return=1}"
    export UBSAN_OPTIONS="${UBSAN_OPTIONS:-print_stacktrace=1}"
    if [[ -n "${LGTK_COVERAGE:-}" ]]; then
        instrument+=(-fprofile-instr-generate -fcoverage-mapping -fprofile-update=atomic)
    fi
elif [[ -n "${LGTK_COVERAGE:-}" ]]; then
    echo "macos-sanitize: LGTK_COVERAGE needs LGTK_SANITIZE" >&2
    exit 2
fi
