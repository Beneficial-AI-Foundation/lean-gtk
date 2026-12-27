# Plan.md §3.4. BASH_ENV for the link argument test only. Simulate the
# Darwin tools up to the final leanc call, recording one argument per line.
uname() { echo Darwin; }
lean() { echo /lean; }
cc() { :; }
sw_vers() { [[ "$1" == -productVersion ]] && echo 15.6.1; }
xcrun() {
    [[ "$1" == --sdk && "$2" == macosx ]] || return 1
    case "$3" in
        --show-sdk-path) printf '%s\n' "$SDK_FIXTURE" ;;
        clang) : ;;
        --find) [[ "$4" == ld ]] && printf '%s\n' "$SDK_FIXTURE/usr/bin/ld" ;;
        *) return 1 ;;
    esac
}
lake() {
    case "$1 $2" in
        'query LeanGtk:static') echo 'Lean library.a' ;;
        'env lean') : ;;
        'env leanc')
            if [[ "$3" == -Dmain=* || "$3" == -c ]]; then return 0; fi
            if [[ "$3" == */client.o && "$4" == */sound.o && "$5" == */audio.o ]]; then
                shift 5
                printf '%s\n' "$@" > "$LINK_ARGS"
                echo "$MACOSX_DEPLOYMENT_TARGET" > "$LINK_ARGS.target"
                return 0
            fi
            [[ "$3" == */client.o && "$4" == */bridge.o && "$5" == */appkit.o &&
                "$6" == */sound.o && "$7" == */audio.o ]] || return 1
            shift 7
            printf '%s\n' "$@" > "$LINK_ARGS"
            echo "$MACOSX_DEPLOYMENT_TARGET" > "$LINK_ARGS.target"
            ;;
        *) return 1 ;;
    esac
}
