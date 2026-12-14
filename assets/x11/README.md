# X11 keysym input

The unmodified `keysymdef.h` is from `/usr/include/X11/keysymdef.h` in
`x11proto-dev` version `2024.1-1+deb13u0+dhi0`. Its copyright and permission
notices appear in the header, in LICENSE and in the generated table.

Run `python3 -I scripts/gen-keysyms.py` from the project root to regenerate
`LeanGtk/Backend/X11/Keysym.lean` offline. Use `--check` to verify that the
source matches the pinned SHA-256 and the generated output matches byte for
byte. No installed X11 header or host Unicode database is needed.

The table uses the header's Unicode annotations, including the parenthesized
legacy approximations and angle-bracket keypad annotations. It omits symbols
without a Unicode assignment. Single-symbol case pairs come from matching
SMALL and CAPITAL letter names in the pinned input. Explicit second-level
symbols supplied by the server take precedence.
