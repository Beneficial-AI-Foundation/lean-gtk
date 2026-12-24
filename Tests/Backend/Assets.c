/* Plan.md §3.4, §10. The copy of the linked font bytes, on both sides of the last index.
   Tests/Font/Assets.lean checks which face each index is. Run by scripts/sanitize.sh. */
#include <lean/lean.h>
#include <stdio.h>
#include <string.h>

extern void lean_initialize_runtime_module(void);
extern lean_obj_res lgtk_font_bytes(uint8_t);

int main(void) {
    int faces = 0;
    lean_initialize_runtime_module();
    for (int i = 0; i < 256; i++) {
        lean_object *b = lgtk_font_bytes((uint8_t)i);
        size_t n = lean_sarray_size(b);
        int font = n > 12 && !memcmp(lean_sarray_cptr(b), "\0\1\0\0", 4);
        lean_dec(b);
        if (font ? i != faces : n != 0) {
            fprintf(stderr, "font index %d: %zu bytes\n", i, n);
            return 1;
        }
        faces += font;
    }
    printf("linked fonts: %d faces, every other index empty\n", faces);
    return faces ? 0 : 1;
}
