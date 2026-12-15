# Plan.md §3.4. BASH_ENV for the link argument test only. Simulate the
# Darwin tools up to the final leanc call, recording one argument per line.
uname() { echo Darwin; }
lean() { echo /lean; }
cc() { :; }
xcrun() {
    [[ "$1" == --sdk && "$2" == macosx ]] || return 1
    case "$3" in
        --show-sdk-path) printf '%s\n' "$SDK_FIXTURE" ;;
        clang) : ;;
        *) return 1 ;;
    esac
}
lake() {
    case "$1 $2" in
        'query LeanGtk:static') echo 'Lean library.a' ;;
        'env lean') : ;;
        'env leanc')
            if [[ "$3" == -Dmain=* ]]; then return 0; fi
            [[ "$3" == */client.o && "$4" == */bridge.o && "$5" == */appkit.o ]] || return 1
            shift 5
            printf '%s\n' "$@" > "$LINK_ARGS"
            ;;
        *) return 1 ;;
    esac
}
